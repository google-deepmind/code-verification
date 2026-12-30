/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs

import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Lowering.RulesSimd
import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Shift, Mul/Div, Atomic, & Misc/SIMD Lowering Soundness (`ProofLib.X86.Lowering.CertShiftMisc`)

Soundness of `stepShiftInsn?`, `stepShldShrdInsn?`, `stepMulDivInsn?`, `stepCmpxchgAddrOps?`, and
`stepMiscInsn?`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

set_option hygiene false in
local macro "split_step" : tactic => `(tactic| (split at hStep <;> try contradiction))
set_option hygiene false in
local macro "unpack_step" : tactic =>
  `(tactic| (simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩))

private def shiftArithBinOp (op : X86.ShiftOp) : BinOp :=
  match op with | .shl => .shl | .shr => .lshr | _ => .ashr
private def shiftArithOfVal (op : X86.ShiftOp) (sf cf aSign : Bool) : Bool :=
  match op with | .shl => sf ^^ cf | .shr => aSign | _ => false
private theorem cert_wpOps_shiftImmArithCoreOps (ctx : X86L1Ctx x86V4Arch)
    {op : X86.ShiftOp} {sz : OpSize} {va : VarId} {count : Nat}
    {sOps rest : List Op} {nS vRes vCf vPf vZf vSf : Nat} {vOf? : Option Nat}
    {env : List Val} {k : List Val → X86.SepProp} {aW : BitVec (opSizeW sz).bits}
    (hIsArith : op = .shl ∨ op = .shr ∨ op = .sar)
    (hPosC : 0 < count) (hLtW : count < (opSizeW sz).bits)
    (hCore : shiftImmArithCoreOps op (opSizeW sz) va count = (sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?))
    (hGetA : envGet env va = .int (opSizeW sz) aW) :
    let w := opSizeW sz
    let bop : BinOp := shiftArithBinOp op
    let resW : BitVec w.bits := evalBinOp bop w aW (BitVec.ofNat w.bits count)
    let cfBit : Nat := if op == .shl then w.bits - count else count - 1
    let cfVal : Bool := aW.getLsbD cfBit
    let zfVal : Bool := resW == BitVec.ofNat w.bits 0
    let sfVal : Bool := evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)
    let pfVal : Bool := bvPopcnt (resW.truncate 8) % 2 == 0
    let ofVal : Bool := shiftArithOfVal op sfVal cfVal (evalCmpPred .slt w aW (BitVec.ofNat w.bits 0))
    ∃ xsS : List Val, xsS.length = nS ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (sOps ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xsS ++ env) k ∧
      envGet (xsS ++ env) vRes = .int w resW ∧
      envGet (xsS ++ env) vCf = .bool cfVal ∧
      envGet (xsS ++ env) vPf = .bool pfVal ∧
      envGet (xsS ++ env) vZf = .bool zfVal ∧
      envGet (xsS ++ env) vSf = .bool sfVal ∧
      (∀ vOf, vOf? = some vOf → count = 1 ∧ envGet (xsS ++ env) vOf = .bool ofVal) := by
  intro w bop resW cfBit cfVal zfVal sfVal pfVal ofVal
  have hCfBitLt : cfBit < w.bits := by dsimp only [cfBit, w]; split <;> omega
  have hBitNe : ∀ (w0 : W) (x : BitVec w0.bits) (k0 : Nat),
      (((x >>> k0) &&& BitVec.ofNat w0.bits 1) != BitVec.ofNat w0.bits 0) = x.getLsbD k0 := by
    intro w0 x k0
    have hn : 0 < w0.bits := by cases w0 <;> decide
    cases hB : x.getLsbD k0
    · simp only [bne_eq_false_iff_eq]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
      cases i with
      | zero => simp [hB]
      | succ j =>
          have h1lt : 1 < 2 ^ (j + 1) := by
            have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show 1 ≤ j + 1 by omega); omega
          simp [Nat.testBit_lt_two_pow h1lt]
    · simp only [bne_iff_ne]; intro hEq
      have h0 := congrArg (fun v => v.getLsbD 0) hEq; simp [hB, hn] at h0
  unfold shiftImmArithCoreOps at hCore
  simp only [envGet, List.getD_eq_getElem?_getD] at hGetA
  let xsBase : List Val :=
    [.bool cfVal, .int w (aW >>> cfBit &&& BitVec.ofNat w.bits 1),
     .int w (BitVec.ofNat w.bits 1), .int w (aW >>> cfBit),
     .int w (BitVec.ofNat w.bits cfBit), .bool sfVal, .bool zfVal,
     .int w (BitVec.ofNat w.bits 0), .int w resW, .int w (BitVec.ofNat w.bits count)]
  let xsPf : List Val :=
    if w == .w8 then .bool pfVal :: xsBase else .bool pfVal :: .int .w8 (resW.truncate 8) :: xsBase
  have hCntM : count % w.bits = count := Nat.mod_eq_of_lt hLtW
  have hCfM : cfBit % w.bits = cfBit := Nat.mod_eq_of_lt hCfBitLt
  have hBneXor0 : ∀ a b : Bool, (a != b) = (a ^^ b) := by decide
  by_cases hC1 : count = 1
  · rcases hIsArith with rfl | rfl | rfl <;> cases sz <;>
      (simp only [opSizeW, W.bits, reduceCtorEq, ↓reduceIte, beq_iff_eq.mpr hC1, Prod.mk.injEq] at hCore
       rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       refine ⟨.bool ofVal :: xsPf, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
         fun vOf hv => by injection hv with hv; subst hv; exact ⟨hC1, rfl⟩⟩
       have hCntM' := hCntM; have hCfM' := hCfM
       simp only [w, opSizeW, W.bits, cfBit, show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl,
         show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl,
         show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hCntM' hCfM'
       simp only [xsPf, xsBase, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
         envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
         hGetA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, opSizeW, W.bits, ↓reduceDIte,
         show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl,
         show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl,
         show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl,
         show (W.w8 == W.w8) = true from rfl, show (W.w16 == W.w8) = false from rfl,
         show (W.w32 == W.w8) = false from rfl, show (W.w64 == W.w8) = false from rfl,
         BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 8),
         Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32),
         Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64),
         hCntM', hCfM', resW, bop, cfBit, w, cfVal, pfVal, zfVal, sfVal, ofVal, BitVec.truncate,
         List.cons_append, List.nil_append, hBneXor0]
       congr 1; simp only [List.cons.injEq, Val.bool.injEq, Val.int.injEq]; repeat' constructor
       all_goals first | rfl | exact hBitNe _ _ _ | (congr 1; exact hBitNe _ _ _))
  · rcases hIsArith with rfl | rfl | rfl <;> cases sz <;>
      (simp only [opSizeW, W.bits, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
         beq_eq_false_iff_ne.mpr hC1, Prod.mk.injEq] at hCore
       rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       refine ⟨xsPf, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun _ hv => by cases hv⟩
       have hCntM' := hCntM; have hCfM' := hCfM
       simp only [w, opSizeW, W.bits, cfBit, show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl,
         show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl,
         show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hCntM' hCfM'
       simp only [xsPf, xsBase, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
         envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
         hGetA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, opSizeW, W.bits, ↓reduceDIte,
         show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl,
         show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl,
         show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl,
         show (W.w8 == W.w8) = true from rfl, show (W.w16 == W.w8) = false from rfl,
         show (W.w32 == W.w8) = false from rfl, show (W.w64 == W.w8) = false from rfl,
         BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 8),
         Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32),
         Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64),
         hCntM', hCfM', resW, bop, shiftArithBinOp, cfBit, w, cfVal, pfVal, zfVal, sfVal, BitVec.truncate,
         List.cons_append, List.nil_append]
       congr 1; simp only [List.cons.injEq, Val.bool.injEq, Val.int.injEq]; repeat' constructor
       all_goals first | rfl | exact hBitNe _ _ _)
private theorem cert_shiftArith_res_eq {op : X86.ShiftOp} {sz : OpSize}
    (aW : BitVec (opSizeW sz).bits) {count : Nat}
    (hIsArith : op = .shl ∨ op = .shr ∨ op = .sar) (hLtW : count < (opSizeW sz).bits) :
    let w := opSizeW sz
    let bop : BinOp := shiftArithBinOp op
    let resW : BitVec w.bits := evalBinOp bop w aW (BitVec.ofNat w.bits count)
    (match op with
     | .shl => (aW.zeroExtend 64 <<< count) &&& X86.opSizeMask sz
     | .shr => aW.zeroExtend 64 >>> count
     | _    => ((X86.sext64 sz (aW.zeroExtend 64)).sshiftRight count) &&& X86.opSizeMask sz) =
    resW.zeroExtend 64 := by
  intro w bop resW
  have hle : w.bits ≤ 64 := by cases sz <;> decide
  have hCntMod : (BitVec.ofNat w.bits count).toNat % w.bits = count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLtW (by cases sz <;> decide)), Nat.mod_eq_of_lt hLtW]
  have hSext : X86.sext64 sz (aW.zeroExtend 64) = aW.signExtend 64 := by
    have hTr : (aW.zeroExtend 64).truncate (opSizeW sz).bits = aW := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [BitVec.truncate, BitVec.zeroExtend, hj, show j < 64 by have := hle; dsimp only [w] at this; omega]
    cases sz with
    | B8 | W16 | D32 => simp only [X86.sext64]; exact congrArg (BitVec.signExtend 64) hTr
    | Q64 => simp only [X86.sext64, BitVec.zeroExtend]; exact (BitVec.signExtend_eq_setWidth_of_le aW (by decide : 64 ≤ (opSizeW .Q64).bits)).symm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hIsArith with rfl | rfl | rfl
  · simp only [resW, evalBinOp, bop, shiftArithBinOp, hCntMod, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, cert_opSizeMask_getLsbD sz i hi, hi, decide_true, Bool.true_and]
    by_cases hlt : i < (opSizeW sz).bits
    · simp only [w, hlt, decide_true, Bool.and_true, Bool.true_and]
      by_cases hc : i < count <;> simp [hc, show i - count < 64 by omega, show i - count < (opSizeW sz).bits by omega]
    · simp [w, hlt]
  · simp only [resW, evalBinOp, bop, shiftArithBinOp, hCntMod, BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hlt : i < (opSizeW sz).bits
    · simp only [w]
      by_cases h2 : count + i < (opSizeW sz).bits
      · simp [h2, show count + i < 64 by have := hle; dsimp only [w] at this; omega]
      · simp [cert_getLsbD_ge aW (count + i) (by omega)]
    · simp [w, cert_getLsbD_ge aW (count + i) (by omega)]
  · simp only [resW, evalBinOp, bop, shiftArithBinOp, hCntMod, hSext, BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
      cert_opSizeMask_getLsbD sz i hi, hi, decide_true, Bool.true_and]
    by_cases hlt : i < (opSizeW sz).bits
    · simp only [w, hlt, decide_true, Bool.and_true]
      have hN64 : ¬ (64 ≤ i) := by omega
      have hNW : ¬ ((opSizeW sz).bits ≤ i) := by omega
      by_cases h2 : count + i < (opSizeW sz).bits
      · cases sz <;>
          (simp only [opSizeW, W.bits] at hNW
           simp [W.bits, opSizeW, hN64, hNW, show count + i < 64 by have := hle; dsimp only [w] at this; omega])
      · have hMsbSext : (BitVec.signExtend 64 aW).msb = aW.msb := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
          cases sz with
          | B8 | W16 | D32 => simp [opSizeW, W.bits]
          | Q64 => simp only [show (64 - 1 : Nat) < 64 by decide, decide_true, Bool.true_and, opSizeW, W.bits, ↓reduceIte]; exact (BitVec.msb_eq_getLsbD_last aW).symm
        by_cases h64 : count + i < 64 <;>
          (cases sz <;> (simp only [opSizeW, W.bits] at hNW h2; first | (exfalso; omega) | (simp [W.bits, opSizeW, h2, h64, hN64, hNW]; try exact hMsbSext)))
    · simp [w, hlt]

set_option maxHeartbeats 800000 in
private theorem cert_envAgrees_killAllFlags_gpr {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {d : Reg64} {n : Nat} {res64 : BitVec 64}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hHead : envGet (xs ++ env) 0 = .int .w64 res64)
    (hGprD : rbF.readReg64 d = res64)
    (hGprNe : ∀ r, r ≠ d → rbF.readReg64 r = rb.readReg64 r)
    (hXmm : ∀ x, rbF.readXmm x = rb.readXmm x) (hDf : rbF.rflags.df = rb.rflags.df)
    (hVecHi : ∀ x, rbF.readYmmHi x = rb.readYmmHi x) :
    x86EnvAgrees (((m.shift n).killAll
      [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0).toMap (xs ++ env) rbF := by
  change x86EnvAgrees (((m.shift n).killAll
    [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany [(.gpr d, 0)]).toMap _ _
  refine cert_envAgrees_killAll_setMany (ks := [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; rw [hHead]; simp [x86LocEnv, hGprD]
  · intro l hNotU hNotK; cases l with
    | gpr r => simp [x86LocEnv, hGprNe r (fun h => by subst h; simp at hNotU)]
    | xmm x => simp [x86LocEnv, hXmm]
    | ymmHi x => simp [x86LocEnv, hVecHi]
    | flag f => cases f with
      | df => simp [x86LocEnv, hDf]
      | cf | pf | af | zf | sf | of => simp at hNotK
private theorem cert_envAgrees_shift_arith_optOf {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {n : Nat} {vCf vPf vZf vSf : VarId} {vOf? : Option VarId} {cfV pfV zfV sfV ofV : Bool}
    {d? : Option (Reg64 × VarId × BitVec 64)} {count : Nat}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 { af := true, of := count != 1 }
      ((match d? with | some (d, _, res64) => rb.writeReg64 d res64 | none => rb).setRFlags
        { cf := cfV, pf := pfV, af := false, zf := zfV, sf := sfV,
          of := if count == 1 then ofV else false, df := rb.rflags.df })
      rbF)
    (hReg : ∀ d vR res64, d? = some (d, vR, res64) → envGet (xs ++ env) vR = .int .w64 res64)
    (hCf : envGet (xs ++ env) vCf = .bool cfV) (hPf : envGet (xs ++ env) vPf = .bool pfV)
    (hZf : envGet (xs ++ env) vZf = .bool zfV) (hSf : envGet (xs ++ env) vSf = .bool sfV)
    (hOf : ∀ vOf, vOf? = some vOf → count = 1 ∧ envGet (xs ++ env) vOf = .bool ofV) :
    let mBase := ((m.shift n).killAll [.flag .af, .flag .of]).setMany
      ((match d? with | some (d, vR, _) => [(.gpr d, vR)] | none => []) ++
       [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf)])
    x86EnvAgrees (match vOf? with | some vOf => mBase.set (.flag .of) vOf | none => mBase).toMap (xs ++ env) rbF := by
  intro mBase
  have hAgGpr : ∀ r, rbF.readReg64 r = (match d? with | some (d, _, res64) => rb.writeReg64 d res64 | none => rb).readReg64 r :=
    fun r => by simpa using cert_ag_gpr hAg r (by simp)
  have hAgXmm : ∀ x, rbF.readXmm x = rb.readXmm x := fun x => by
    have := cert_ag_xmm hAg x; cases d? <;> simpa using this
  have hAgVecHi : ∀ x, rbF.readYmmHi x = rb.readYmmHi x := fun x => by
    have := cert_ag_vecHi hAg x; cases d? with
    | none => exact this
    | some p => exact this
  have hAgCf : rbF.rflags.cf = cfV := by simpa using (cert_ag_cf hAg (by rfl)).symm
  have hAgPf : rbF.rflags.pf = pfV := by simpa using (cert_ag_pf hAg (by rfl)).symm
  have hAgZf : rbF.rflags.zf = zfV := by simpa using (cert_ag_zf hAg (by rfl)).symm
  have hAgSf : rbF.rflags.sf = sfV := by simpa using (cert_ag_sf hAg (by rfl)).symm
  have hAgDf : rbF.rflags.df = rb.rflags.df := by simpa using (cert_ag_df hAg).symm
  have hMain : ∀ (us : List (X86Loc × VarId)),
      (∀ l v, (l, v) ∈ us → envGet (xs ++ env) v = x86LocEnv rbF l) →
      (∀ l, l ∉ us.map Prod.fst → l ∉ ([.flag .af, .flag .of] : List X86Loc) → x86LocEnv rbF l = x86LocEnv rb l) →
      x86EnvAgrees (((m.shift n).killAll [.flag .af, .flag .of]).setMany us).toMap (xs ++ env) rbF :=
    fun us hu hp => cert_envAgrees_killAll_setMany (ks := [.flag .af, .flag .of]) hag hlen hu hp
  have hFinish : ∀ (us0 : List (X86Loc × VarId)),
      (∀ l v, (l, v) ∈ us0 → envGet (xs ++ env) v = x86LocEnv rbF l) →
      (∀ l, l ∉ us0.map Prod.fst → l ∉ ([.flag .af, .flag .of] : List X86Loc) → x86LocEnv rbF l = x86LocEnv rb l) →
      let m0 := ((m.shift n).killAll [.flag .af, .flag .of]).setMany us0
      x86EnvAgrees (match vOf? with | some vOf => m0.set (.flag .of) vOf | none => m0).toMap (xs ++ env) rbF := by
    intro us0 hu hp m0
    cases hOfCase : vOf? with
    | none => exact hMain us0 hu hp
    | some vOf =>
        rcases hOf vOf hOfCase with ⟨hC1, hGetOf⟩
        have hAgOf : rbF.rflags.of = ofV := by simpa [hC1] using (cert_ag_of hAg (by simp [hC1])).symm
        dsimp only [m0]
        rw [show (((m.shift n).killAll [.flag .af, .flag .of]).setMany us0).set (.flag .of) vOf =
            ((m.shift n).killAll [.flag .af, .flag .of]).setMany (us0 ++ [(.flag .of, vOf)]) by simp [SymLocs.setMany]]
        refine hMain _ (fun l v hm => ?_) (fun l hNotU hNotK => hp l (by intro h; exact hNotU (by simp [h])) hNotK)
        rcases List.mem_append.mp hm with h1 | h2
        · exact hu l v h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩; exact hGetOf.trans (by simp [x86LocEnv, hAgOf])
  refine hFinish _ (fun l v hm => ?_) (fun l hNotU hNotK => ?_)
  · cases d? with
    | none =>
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hCf.trans (by simp [x86LocEnv, hAgCf])
      · exact hPf.trans (by simp [x86LocEnv, hAgPf])
      · exact hZf.trans (by simp [x86LocEnv, hAgZf])
      · exact hSf.trans (by simp [x86LocEnv, hAgSf])
    | some p =>
      rcases p with ⟨d, vR, res64⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨hL, hV⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · subst hL; subst hV; exact (hReg d _ res64 rfl).trans (by simp [x86LocEnv, hAgGpr])
      · exact hCf.trans (by simp [x86LocEnv, hAgCf])
      · exact hPf.trans (by simp [x86LocEnv, hAgPf])
      · exact hZf.trans (by simp [x86LocEnv, hAgZf])
      · exact hSf.trans (by simp [x86LocEnv, hAgSf])
  · cases l with
    | gpr r =>
      cases d? with
      | none => simp [x86LocEnv, hAgGpr]
      | some p => rcases p with ⟨d, vR, res64⟩; simp [x86LocEnv, hAgGpr, cert_readReg64_writeReg64_ne (r := r) (d := d) (fun h => by subst h; simp at hNotU)]
    | xmm x => simp [x86LocEnv, hAgXmm]
    | ymmHi x => simp [x86LocEnv, hAgVecHi]
    | flag f => cases f with
      | df => simp [x86LocEnv, hAgDf]
      | af | of => simp at hNotK
      | cf | pf | zf | sf => cases d? with | none => simp at hNotU | some p => rcases p with ⟨_, _, _⟩; simp at hNotU
private theorem cert_rot_bits_eq (sz : OpSize) (isL : Bool) (aW : BitVec (opSizeW sz).bits) (rot : Nat)
    (hRotLt : rot < (opSizeW sz).bits) :
    (if isL then (((aW.zeroExtend 64 <<< rot) ||| (aW.zeroExtend 64 >>> ((opSizeW sz).bits - rot))) &&& X86.opSizeMask sz)
     else (((aW.zeroExtend 64 >>> rot) ||| (aW.zeroExtend 64 <<< ((opSizeW sz).bits - rot))) &&& X86.opSizeMask sz)) =
    (if isL then aW.rotateLeft rot else aW.rotateRight rot).zeroExtend 64 := by
  have hle : (opSizeW sz).bits ≤ 64 := by cases sz <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases isL
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      cert_opSizeMask_getLsbD sz i hi, hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateRight_of_lt hRotLt]
    by_cases hlt : i < (opSizeW sz).bits
    · simp only [hlt, decide_true, Bool.and_true, Bool.true_and]
      by_cases h1 : i < (opSizeW sz).bits - rot
      · simp [h1, show rot + i < (opSizeW sz).bits by omega, show rot + i < 64 by omega]
      · simp [h1, show i - ((opSizeW sz).bits - rot) < 64 by omega, show i - ((opSizeW sz).bits - rot) < (opSizeW sz).bits by omega,
          cert_getLsbD_ge aW (rot + i) (by omega)]
    · simp [hlt, show ¬ i < (opSizeW sz).bits - rot by omega]
  · simp only [↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      cert_opSizeMask_getLsbD sz i hi, hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft_of_le hRotLt]
    by_cases hlt : i < (opSizeW sz).bits
    · simp only [hlt, decide_true, Bool.and_true, Bool.true_and]
      by_cases h1 : i < rot
      · simp [h1, show (opSizeW sz).bits - rot + i < (opSizeW sz).bits by omega, show (opSizeW sz).bits - rot + i < 64 by omega]
      · simp [h1, show i - rot < 64 by omega, show i - rot < (opSizeW sz).bits by omega,
          cert_getLsbD_ge aW ((opSizeW sz).bits - rot + i) (by omega)]
    · simp [hlt, show ¬ i < rot by omega]
private theorem stepShiftInsn?_sound_reg (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.ShiftOp} {sz : OpSize}
    {dst : X86.RmOperand} {cnt : X86.ShiftCount}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift op sz dst cnt, bs.length))
    (hNotMem : ∀ addr, dst ≠ .mem addr)
    (hStep : stepShiftInsn? ctx.lm m rspAllocaOff? op sz dst cnt = some (expOps, nPush, mNext)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  have hGenericImm : ∀ (rawCount : Nat),
      stepShiftGenericImm? m op sz dst rawCount = some (expOps, nPush, mNext) →
      (∀ s : X86.State, X86.readShiftCount s cnt = rawCount) →
      X86L1StepSim ctx (X86.codeAt pc bs) pc
        (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
    intro rawCount hG hReadCnt
    unfold stepShiftGenericImm? at hG; dsimp only at hG
    let count : Nat := rawCount &&& (if sz == .Q64 then 63 else 31)
    cases hRm : rmRegOfSize? sz dst with
    | none => simp [hRm] at hG
    | some d =>
        rw [hRm] at hG; dsimp only at hG; split at hG
        · cases hG
        · cases hLkD : m.lookup (.gpr d) with
          | none => simp [hLkD] at hG
          | some vD =>
              rw [hLkD] at hG; dsimp only at hG; change (if (count == 0) = true then _ else _) = _ at hG
              by_cases hC0 : count = 0
              · simp only [beq_iff_eq.mpr hC0, ↓reduceIte] at hG
                by_cases hD32 : sz = .D32
                · subst hD32; simp only [Option.some.injEq, Prod.mk.injEq] at hG; rcases hG with ⟨rfl, _, rfl⟩
                  refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
                  have hVD := cert_lookup_gpr hag hLkD; let res64 := ((rb.readReg64 d).truncate 32).zeroExtend 64
                  refine ⟨rb.writeReg64 d res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
                  · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1
                    have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 ((rb.readReg64 d).truncate (opSizeW .D32).bits)
                    rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hRa, hReadCnt s,
                      show (rawCount &&& if (OpSize.D32 == OpSize.Q64) = true then 63 else 31) = 0 from hC0, hWrm, X86.EvalResult.pure, hRipS])
                    subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64, certRes64, res64, opSizeW, W.bits, hRun]
                  · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
                    exact ⟨[.int .w64 res64, .int .w32 ((rb.readReg64 d).truncate 32)] ++ env,
                      by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVD, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil, res64]; exact X86.Entails.rfl,
                      cert_envAgrees_gpr hag (n := 2) rfl rfl⟩
                · have hG' : some ([], 0, m) = some (expOps, nPush, mNext) := by cases sz with | D32 => exact absurd rfl hD32 | B8 | W16 | Q64 => exact hG
                  simp only [Option.some.injEq, Prod.mk.injEq] at hG'; rcases hG' with ⟨rfl, _, rfl⟩
                  refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag =>
                    ⟨rb, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => ?_, fun rbF hAg => by
                      rw [X86Regs.agreeExcept_zero_iff.mp hAg]; exact ⟨env, by simp [cert_wpOps_nil]; exact X86.Entails.rfl, hag⟩⟩
                  have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1
                  have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 ((rb.readReg64 d).truncate (opSizeW sz).bits)
                  have hRegS : s.readReg64 d = rb.readReg64 d := by rw [← hRb]; rfl
                  have hId : s.writeReg64 d (certRes64 (rb.readReg64 d) sz ((rb.readReg64 d).truncate (opSizeW sz).bits)) = s := by
                    rw [← hRegS]
                    have hbv : certRes64 (s.readReg64 d) sz ((s.readReg64 d).truncate (opSizeW sz).bits) = s.readReg64 d := by
                      cases sz with
                      | D32 => exact absurd rfl hD32 | Q64 => rfl
                      | W16 =>
                          apply BitVec.eq_of_getLsbD_eq; intro i hi
                          have hm : ∀ j : Fin 64, (0xFFFFFFFFFFFF0000#64 : BitVec 64).getLsbD j.val = decide (16 ≤ j.val) := by decide
                          simp only [certRes64, opSizeW, W.bits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hm ⟨i, hi⟩]
                          by_cases hlt : i < 16 <;> simp [hlt, show (16 ≤ i) ↔ ¬(i < 16) by omega]
                      | B8 =>
                          apply BitVec.eq_of_getLsbD_eq; intro i hi
                          have hm : ∀ j : Fin 64, (0xFFFFFFFFFFFFFF00#64 : BitVec 64).getLsbD j.val = decide (8 ≤ j.val) := by decide
                          simp only [certRes64, opSizeW, W.bits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hm ⟨i, hi⟩]
                          by_cases hlt : i < 8 <;> simp [hlt, show (8 ≤ i) ↔ ¬(i < 8) by omega]
                    rw [hbv]; exact cert_cpu_writeReg64_readReg64 s d
                  rw [hRegS] at hRa hWrm
                  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hRa, hReadCnt s,
                    show (rawCount &&& if (sz == OpSize.Q64) = true then 63 else 31) = 0 from hC0, hWrm, hId, X86.EvalResult.pure, hRipS])
                  subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, hRun]
              · simp only [beq_eq_false_iff_ne.mpr hC0, Bool.false_eq_true, ↓reduceIte] at hG
                have hArith : ∀ (op : X86.ShiftOp), (op = .shl ∨ op = .shr ∨ op = .sar) →
                    X86.decode bs = some (.shift op sz dst cnt, bs.length) →
                    (if decide (count < (opSizeW sz).bits) then
                      let (tOps, nT, va) := truncGprSizeOps sz vD
                      let (sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?) := shiftImmArithCoreOps op (opSizeW sz) va count
                      let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + nS) vRes
                      let nTot := nT + nS + nW
                      let mBase := ((m.shift nTot).killAll [.flag .af, .flag .of]).setMany
                        [(.gpr d, vRes64), (.flag .cf, vCf + nW), (.flag .pf, vPf + nW), (.flag .zf, vZf + nW), (.flag .sf, vSf + nW)]
                      let mNext := match vOf? with | some vOf => mBase.set (.flag .of) (vOf + nW) | none => mBase
                      some (tOps ++ sOps ++ wOps, nTot, mNext)
                     else none) = some (expOps, nPush, mNext) →
                    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
                    intro op hIsArith hdec hG
                    by_cases hLtW : count < (opSizeW sz).bits
                    · simp only [decide_eq_true hLtW, ↓reduceIte] at hG
                      generalize hTr : truncGprSizeOps sz vD = trP; rcases trP with ⟨tOps, nT, va⟩
                      generalize hCore : shiftImmArithCoreOps op (opSizeW sz) va count = coreT; rcases coreT with ⟨sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?⟩
                      generalize hWr : writeGprSizeOps sz (vD + nT + nS) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                      rw [hTr] at hG; dsimp only at hG; rw [hCore] at hG; dsimp only at hG; rw [hWr] at hG; dsimp only at hG
                      simp only [Option.some.injEq, Prod.mk.injEq] at hG; rcases hG with ⟨rfl, _, rfl⟩
                      refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
                      have hVD := cert_lookup_gpr hag hLkD
                      have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d) (rest := sOps ++ wOps) (k := k) hVD
                      rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsT, hXsTLen, hWpT, hGetA⟩
                      let aW := (rb.readReg64 d).truncate (opSizeW sz).bits; let w := opSizeW sz
                      let resW := evalBinOp (shiftArithBinOp op) w aW (BitVec.ofNat w.bits count)
                      let cfBit := if op == X86.ShiftOp.shl then w.bits - count else count - 1
                      let cfVal := aW.getLsbD cfBit; let zfVal := resW == BitVec.ofNat w.bits 0
                      let sfVal := evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)
                      let pfVal := bvPopcnt (resW.truncate 8) % 2 == 0
                      let ofVal := shiftArithOfVal op sfVal cfVal (evalCmpPred .slt w aW (BitVec.ofNat w.bits 0))
                      obtain ⟨xsS, hXsSLen, hWpS, hResS, hCfS, hPfS, hZfS, hSfS, hOfS⟩ :=
                        cert_wpOps_shiftImmArithCoreOps ctx (rest := wOps) (k := k) hIsArith (by omega) hLtW hCore hGetA
                      have hOld : envGet (xsS ++ (xsT ++ env)) (vD + nT + nS) = .int .w64 (rb.readReg64 d) := by
                        rw [← List.append_assoc, show vD + nT + nS = vD + (xsS ++ xsT).length by rw [List.length_append, hXsSLen, hXsTLen]; ac_rfl, envGet_append_right]; exact hVD
                      have hW := cert_wpOps_writeGprSizeOps ctx sz (vD + nT + nS) vRes (rb.readReg64 d) resW (rest := []) (k := k) hOld hResS
                      rw [hWr] at hW; dsimp only at hW; rcases hW with ⟨xsW, hXsWLen, hWpW, hGet64⟩
                      let res64 := certRes64 (rb.readReg64 d) sz resW
                      have hle : w.bits ≤ 64 := by cases sz <;> decide
                      have hge8 : 8 ≤ w.bits := by cases sz <;> decide
                      have hShiftRes := cert_shiftArith_res_eq aW hIsArith hLtW
                      let flags : X86.RFlags := { cf := cfVal, pf := pfVal, af := false, zf := zfVal, sf := sfVal, of := if count == 1 then ofVal else false, df := rb.rflags.df }
                      let uf : X86.RFlagsMask := { af := true, of := count != 1 }
                      refine ⟨(rb.writeReg64 d res64).setRFlags flags, 0#16, uf, fun s hRun hRipS hRb => ?_, fun rbF hAg => ⟨(xsW ++ xsS ++ xsT) ++ env, ?_, ?_⟩⟩
                      · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1
                        have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 resW
                        rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                        have hSzW : sz.bits = w.bits := by cases sz <;> rfl
                        have hZextCf : (aW.zeroExtend 64).getLsbD cfBit = cfVal := by
                          have hCbLt : cfBit < w.bits := by dsimp only [cfBit, w]; split <;> omega
                          simp [cfVal, BitVec.zeroExtend, Nat.lt_of_lt_of_le hCbLt hle]
                        have hZextSf : (resW.zeroExtend 64).getLsbD (w.bits - 1) = sfVal := by rw [cert_zext_getLsbD_last hle resW (by cases sz <;> decide), cert_getLsbD_last_eq_slt]
                        have hZextASf : (aW.zeroExtend 64).getLsbD (w.bits - 1) = evalCmpPred .slt w aW (BitVec.ofNat w.bits 0) := by rw [cert_zext_getLsbD_last hle aW (by cases sz <;> decide), cert_getLsbD_last_eq_slt]
                        have hZextPf : X86.parity8 ((resW.zeroExtend 64).truncate 8) = pfVal := by rw [cert_zext_trunc8 hge8]; exact cert_parity8_eq _
                        have hZextZf : (resW.zeroExtend 64 == 0#64) = zfVal := by simp [zfVal, cert_zext_eq_zero hle]
                        have hBneXor : ∀ a b : Bool, (a != b) = (a ^^ b) := by decide
                        have hNotGeW : ¬ (w.bits ≤ count) := by dsimp only [w] at hLtW ⊢; omega
                        rcases hIsArith with rfl | rfl | rfl <;>
                          (have hSR := hShiftRes; dsimp only at hSR; change _ = resW.zeroExtend 64 at hSR
                           have hZCf := hZextCf
                           simp only [cfBit, show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl,
                             show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl,
                             show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hZCf
                           (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hRa, hReadCnt s,
                             show (rb.readReg64 d).truncate (opSizeW sz).bits = aW from rfl,
                             show rawCount &&& (if sz == .Q64 then 63 else 31) = count from rfl,
                             beq_eq_false_iff_ne.mpr hC0, hSzW, hNotGeW, show count ≤ w.bits by dsimp only [w]; omega, hSR,
                             hZCf, hZextSf, hZextASf, hZextPf, hZextZf, hWrm, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl,
                             hRipS, res64, flags, uf, ofVal, shiftArithOfVal, hBneXor, Bool.false_eq_true, ↓reduceIte])
                           subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags,
                             X86Regs.writeReg64, X86Regs.setRFlags, hRun, hNotGeW])
                      · rw [List.append_assoc, hWpT, hWpS, show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]; simpa [List.append_assoc] using X86.Entails.rfl
                      · have hSh : ∀ v, envGet ((xsW ++ xsS ++ xsT) ++ env) (v + nW) = envGet (xsS ++ (xsT ++ env)) v := fun v => by
                          rw [show (xsW ++ xsS ++ xsT) ++ env = xsW ++ (xsS ++ (xsT ++ env)) by simp [List.append_assoc], ← hXsWLen, envGet_append_shift]
                        have hRes := cert_envAgrees_shift_arith_optOf
                          (n := nT + nS + nW) (d? := some (d, vRes64, res64)) (vOf? := vOf?.map (· + nW)) (count := count) (xs := xsW ++ xsS ++ xsT) hag
                          (by simp [hXsWLen, hXsSLen, hXsTLen]; omega) hAg
                          (fun _ _ _ h => by cases h; simpa [List.append_assoc] using hGet64)
                          (by rw [hSh]; exact hCfS) (by rw [hSh]; exact hPfS) (by rw [hSh]; exact hZfS) (by rw [hSh]; exact hSfS)
                          (fun v hv => by cases hC' : vOf? with | none => simp [hC'] at hv | some v0 =>
                            simp only [hC', Option.map_some, Option.some.injEq] at hv; subst hv
                            rcases hOfS v0 hC' with ⟨h1, h2⟩; exact ⟨h1, by rw [hSh]; exact h2⟩)
                        cases vOf? <;> simpa [List.cons_append, List.nil_append] using hRes
                    · simp [decide_eq_false hLtW] at hG
                have hRot : ∀ (op : X86.ShiftOp), (op = .rol ∨ op = .ror) →
                    X86.decode bs = some (.shift op sz dst cnt, bs.length) →
                    (match truncGprSizeOps sz vD with
                    | (tOps, nT, va) =>
                        match rotateImmCoreOps (op == .rol) (opSizeW sz) va count with
                        | (rOps, nR, vRes, vCf) =>
                            match writeGprSizeOps sz (vD + nT + nR) vRes with
                            | (wOps, nW, vRes64) =>
                                let nTot := nT + nR + nW
                                let mNext := ((m.shift nTot).kill (.flag .of)).setMany [(.gpr d, vRes64), (.flag .cf, vCf + nW)]
                                some (tOps ++ rOps ++ wOps, nTot, mNext)) = some (expOps, nPush, mNext) →
                    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
                  intro op hIsRot hdec hG
                  generalize hTr : truncGprSizeOps sz vD = trP; rcases trP with ⟨tOps, nT, va⟩
                  generalize hCore : rotateImmCoreOps (op == .rol) (opSizeW sz) va count = coreT; rcases coreT with ⟨rOps, nR, vRes, vCf⟩
                  generalize hWr : writeGprSizeOps sz (vD + nT + nR) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                  rw [hTr] at hG; dsimp only at hG; rw [hCore] at hG; dsimp only at hG; rw [hWr] at hG; dsimp only at hG
                  simp only [Option.some.injEq, Prod.mk.injEq] at hG; rcases hG with ⟨rfl, _, rfl⟩
                  refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
                  have hVD := cert_lookup_gpr hag hLkD
                  have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d) (rest := rOps ++ wOps) (k := k) hVD
                  rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsT, hXsTLen, hWpT, hGetA⟩
                  let aW := (rb.readReg64 d).truncate (opSizeW sz).bits; let w := opSizeW sz
                  let isL := op == .rol; let bop : BinOp := if isL then .rol else .ror
                  let resW := evalBinOp bop w aW (BitVec.ofNat w.bits count)
                  let cfVal := if isL then resW.getLsbD 0 else resW.getLsbD (w.bits - 1)
                  have hCoreEval : ∃ xsR : List Val, xsR.length = nR ∧
                      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (rOps ++ wOps) (xsT ++ env) k =
                        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit wOps (xsR ++ (xsT ++ env)) k ∧
                      envGet (xsR ++ (xsT ++ env)) vRes = .int w resW ∧ envGet (xsR ++ (xsT ++ env)) vCf = .bool cfVal := by
                    have hBit0Ne : ∀ {n : Nat}, 0 < n → ∀ (x : BitVec n), ((x &&& BitVec.ofNat n 1) != BitVec.ofNat n 0) = x.getLsbD 0 := fun hn x => by
                      cases hB : x.getLsbD 0
                      · simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
                        cases i with | zero => rw [hB]; simp | succ j =>
                          simp [Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show 1 ≤ j + 1 by omega); omega : 1 < 2 ^ (j + 1))]
                      · simp only [bne_iff_ne]; intro hEq; have h0 := congrArg (fun v => v.getLsbD 0) hEq
                        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hB, hn, decide_true, Bool.true_and, Nat.testBit_zero, show (1 : Nat) % 2 = 1 from rfl, show (0 : Nat) % 2 = 0 from rfl] at h0; cases h0
                    unfold rotateImmCoreOps at hCore; simp only [envGet, List.getD_eq_getElem?_getD] at hGetA
                    rcases hIsRot with rfl | rfl
                    · simp only [show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl, ↓reduceIte, Prod.mk.injEq] at hCore
                      rcases hCore with ⟨rfl, rfl, rfl, rfl⟩
                      let xsR : List Val := [.bool cfVal, .int w (BitVec.ofNat w.bits 0), .int w (resW &&& BitVec.ofNat w.bits 1), .int w (BitVec.ofNat w.bits 1), .int w resW, .int w (BitVec.ofNat w.bits count)]
                      refine ⟨xsR, rfl, ?_, rfl, rfl⟩
                      cases sz <;>
                        (simp only [xsR, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, ↓reduceIte, envGetList, List.map,
                           envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hGetA, evalCorePureOp, evalBinOp,
                           evalCmpPred, argAt, Val.asInt, opSizeW, W.bits, ↓reduceDIte, show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl,
                           resW, bop, isL, w, cfVal, aW, BitVec.truncate, List.cons_append, List.nil_append]
                         congr 1
                         simp only [List.cons.injEq, Val.bool.injEq, Val.int.injEq]
                         repeat' constructor
                         all_goals first | rfl | exact hBit0Ne (by decide) _)
                    · simp only [show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hCore
                      rcases hCore with ⟨rfl, rfl, rfl, rfl⟩
                      let xsR : List Val := [.bool cfVal, .int w (BitVec.ofNat w.bits 0), .int w resW, .int w (BitVec.ofNat w.bits count)]
                      refine ⟨xsR, rfl, ?_, rfl, rfl⟩
                      cases sz <;>
                        (simp only [xsR, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, envGetList, List.map,
                           envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hGetA, evalCorePureOp, evalBinOp,
                           evalCmpPred, argAt, Val.asInt, opSizeW, W.bits, ↓reduceDIte, show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl,
                           resW, bop, isL, w, cfVal, aW, BitVec.truncate, List.cons_append, List.nil_append]
                         congr 1
                         simp only [List.cons.injEq, Val.bool.injEq]
                         repeat' constructor
                         all_goals first | rfl | exact (cert_getLsbD_last_eq_slt w _).symm)
                  rcases hCoreEval with ⟨xsR, hXsRLen, hWpR, hResR, hCfR⟩
                  have hOld : envGet (xsR ++ (xsT ++ env)) (vD + nT + nR) = .int .w64 (rb.readReg64 d) := by
                    rw [← List.append_assoc, show vD + nT + nR = vD + (xsR ++ xsT).length by rw [List.length_append, hXsRLen, hXsTLen]; ac_rfl, envGet_append_right]; exact hVD
                  have hW := cert_wpOps_writeGprSizeOps ctx sz (vD + nT + nR) vRes (rb.readReg64 d) resW (rest := []) (k := k) hOld hResR
                  rw [hWr] at hW; dsimp only at hW; rcases hW with ⟨xsW, hXsWLen, hWpW, hGet64⟩
                  let res64 := certRes64 (rb.readReg64 d) sz resW
                  have hle : w.bits ≤ 64 := by cases sz <;> decide
                  have hRotMod : (BitVec.ofNat w.bits count).toNat % w.bits = count % w.bits := by
                    rw [BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd _ (by cases sz <;> decide)
                  have hRotLt : count % w.bits < w.bits := Nat.mod_lt _ (by cases sz <;> decide)
                  have hRotRes : (if count % w.bits == 0 then aW.zeroExtend 64
                      else if isL then (((aW.zeroExtend 64 <<< (count % w.bits)) ||| (aW.zeroExtend 64 >>> (w.bits - count % w.bits))) &&& X86.opSizeMask sz)
                      else (((aW.zeroExtend 64 >>> (count % w.bits)) ||| (aW.zeroExtend 64 <<< (w.bits - count % w.bits))) &&& X86.opSizeMask sz)) = resW.zeroExtend 64 := by
                    by_cases hR0 : count % w.bits = 0
                    · rcases hIsRot with rfl | rfl <;>
                        (simp only [resW, evalBinOp, bop, isL, show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl,
                           show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl, Bool.false_eq_true, ↓reduceIte, hRotMod, hR0, beq_self_eq_true]
                         congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [w, hi])
                    · rw [beq_eq_false_iff_ne.mpr hR0, ite_eq_right (fun h => absurd h Bool.false_ne_true), cert_rot_bits_eq sz isL aW (count % w.bits) hRotLt]
                      rcases hIsRot with rfl | rfl <;>
                        simp only [resW, evalBinOp, bop, isL, hRotMod, show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl,
                          show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  let ofVal := if count == 1 then (if isL then resW.getLsbD (w.bits - 1) != cfVal else resW.getLsbD (w.bits - 1) != resW.getLsbD (w.bits - 2)) else rb.rflags.of
                  let flags : X86.RFlags := { rb.rflags with cf := cfVal, of := ofVal }; let uf : X86.RFlagsMask := { of := count != 1 }
                  refine ⟨(rb.writeReg64 d res64).setRFlags flags, 0#16, uf, fun s hRun hRipS hRb => ?_, fun rbF hAg => ⟨(xsW ++ xsR ++ xsT) ++ env, ?_, ?_⟩⟩
                  · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1
                    have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 resW
                    rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                    have hSzW : sz.bits = w.bits := by cases sz <;> rfl
                    have hBit0 : (resW.zeroExtend 64).getLsbD 0 = resW.getLsbD 0 := by simp [BitVec.zeroExtend, show 0 < w.bits by cases sz <;> decide]
                    have hBitHi : (resW.zeroExtend 64).getLsbD (w.bits - 1) = resW.getLsbD (w.bits - 1) := cert_zext_getLsbD_last hle resW (by cases sz <;> decide)
                    have hBitHi2 : (resW.zeroExtend 64).getLsbD (w.bits - 2) = resW.getLsbD (w.bits - 2) := by
                      simp [BitVec.zeroExtend, show w.bits - 2 < w.bits by cases sz <;> decide, show w.bits - 2 < 64 by cases sz <;> decide]
                    rcases hIsRot with rfl | rfl <;>
                      (have hRR := hRotRes; simp only [isL, show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl,
                         show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hRR
                       (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hRa, hReadCnt s,
                         show (rb.readReg64 d).truncate (opSizeW sz).bits = aW from rfl, show rawCount &&& (if sz == .Q64 then 63 else 31) = count from rfl,
                         beq_eq_false_iff_ne.mpr hC0, hSzW, hRR, hBit0, hBitHi, hBitHi2, hWrm, show s.rflags = rb.rflags by rw [← hRb]; rfl,
                         hRipS, res64, flags, uf, ofVal, cfVal, isL, show (X86.ShiftOp.rol == X86.ShiftOp.rol) = true from rfl,
                         show (X86.ShiftOp.ror == X86.ShiftOp.rol) = false from rfl, Bool.false_eq_true, ↓reduceIte])
                       subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, hRun])
                  · rw [List.append_assoc, hWpT, hWpR, show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]; simpa [List.append_assoc] using X86.Entails.rfl
                  · have hAgGpr : ∀ r, rbF.readReg64 r = (rb.writeReg64 d res64).readReg64 r := fun r => by simpa using cert_ag_gpr hAg r (by simp)
                    change x86EnvAgrees (((m.shift (nT + nR + nW)).killAll [.flag .of]).setMany [(.gpr d, vRes64), (.flag .cf, vCf + nW)]).toMap _ _
                    refine cert_envAgrees_killAll_setMany (ks := [.flag .of]) hag (by simp [hXsWLen, hXsRLen, hXsTLen]; omega) ?_ ?_
                    · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · simpa [List.append_assoc, x86LocEnv, hAgGpr, res64] using hGet64
                      · rw [show (xsW ++ xsR ++ xsT) ++ env = xsW ++ (xsR ++ (xsT ++ env)) by simp [List.append_assoc], ← hXsWLen, envGet_append_shift, hCfR]
                        simp [x86LocEnv, ← cert_ag_cf hAg (by rfl), flags]
                    · intro l hNotU hNotK; cases l with
                      | gpr r => simp [x86LocEnv, hAgGpr, cert_readReg64_writeReg64_ne (r := r) (d := d) (fun h => by subst h; simp at hNotU)]
                      | xmm x => simpa [x86LocEnv] using cert_ag_xmm hAg x
                      | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
                      | flag f => cases f with
                        | cf => simp at hNotU | of => simp at hNotK
                        | pf => simp [x86LocEnv, ← cert_ag_pf hAg (by rfl), flags]
                        | af => simp [x86LocEnv, ← cert_ag_af hAg (by rfl), flags]
                        | zf => simp [x86LocEnv, ← cert_ag_zf hAg (by rfl), flags]
                        | sf => simp [x86LocEnv, ← cert_ag_sf hAg (by rfl), flags]
                        | df => simp [x86LocEnv, ← cert_ag_df hAg, flags]
                cases op with
                | rcl | rcr => simp at hG
                | shl => exact hArith .shl (Or.inl rfl) hdec hG
                | shr => exact hArith .shr (Or.inr (Or.inl rfl)) hdec hG
                | sar => exact hArith .sar (Or.inr (Or.inr rfl)) hdec hG
                | rol => exact hRot .rol (Or.inl rfl) hdec hG
                | ror => exact hRot .ror (Or.inr rfl) hdec hG
  unfold stepShiftInsn? at hStep
  split_step
  cases cnt with
  | cl =>
      have hCl : ∀ (op : X86.ShiftOp) (sz : OpSize) (d : Reg64),
          (op = .shl ∨ op = .shr ∨ op = .sar ∨ op = .rol ∨ op = .ror) → (sz = .Q64 ∨ sz = .D32) →
          X86.decode bs = some (.shift op sz (.reg d) .cl, bs.length) → regNotRsp d = true →
          ∀ (vD vC : VarId), m.lookup (.gpr d) = some vD → m.lookup (.gpr .rcx) = some vC →
          let bop : BinOp := match op with | .shl => .shl | .shr => .lshr | .sar => .ashr | .rol => .rol | _ => .ror
          let ops := match sz with
            | .Q64 => [.pure (.bin bop .w64) [vD, vC]]
            | _ => [.pure (.trunc .w64 .w32) [vD], .pure (.trunc .w64 .w32) [vC + 1], .pure (.bin bop .w32) [1, 0], .pure (.zext .w32 .w64) [0]]
          let nP := match sz with | .Q64 => 1 | _ => 4
          let mN := ((m.shift nP).killAll [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0
          X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mN.toMap ops := by
        intro op sz d hOp hSz hdec _ vD vC hD hC bop ops nP mN
        refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
        have hVD := cert_lookup_gpr hag hD; have hVC := cert_lookup_gpr hag hC
        let w : W := opSizeW sz; let aW := (rb.readReg64 d).truncate w.bits; let cW := (rb.readReg64 .rcx).truncate w.bits
        let resW := evalBinOp bop w aW cW; let res64 := resW.zeroExtend 64
        have hle : w.bits ≤ 64 := by rcases hSz with rfl | rfl <;> decide
        have hSzW : sz.bits = w.bits := by rcases hSz with rfl | rfl <;> rfl
        have hCountEq : (((rb.readReg64 .rcx).truncate 8).toNat &&& (if sz == .Q64 then 63 else 31)) = cW.toNat % w.bits := by
          rcases hSz with rfl | rfl
          · simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte, cW, w, opSizeW, W.bits, BitVec.truncate, BitVec.toNat_setWidth,
              show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64)]
          · simp only [show (OpSize.D32 == OpSize.Q64) = false from rfl, Bool.false_eq_true, ↓reduceIte, cW, w, opSizeW, W.bits, BitVec.truncate, BitVec.toNat_setWidth,
              show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32)]
        have hLtW : cW.toNat % w.bits < w.bits := Nat.mod_lt _ (by rcases hSz with rfl | rfl <;> decide)
        have hResEq : ∀ (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
            let res := X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s
            res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
            res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
            res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.state.rflags.df = rb.rflags.df ∧
            res.state.xmms = s.xmms ∧ (∀ r, r ≠ d → res.state.readReg64 r = rb.readReg64 r) ∧ res.state.readReg64 d = res64 := by
          intro s hRun hRipS hRb
          have hRegGet : ∀ r, s.regs.get r = rb.readReg64 r := fun r => by rw [← hRb]; rfl
          have hDfS : s.rflags.df = rb.rflags.df := by rw [← hRb]; rfl
          have hClS : (s.readReg8 .cl).toNat = ((rb.readReg64 .rcx).truncate 8).toNat := by rw [← hRb]; rfl
          have hReadA : X86.readRmOperand s sz (.reg d) bs.length = .ok (aW.zeroExtend 64) := by
            rcases hSz with rfl | rfl
            · simp [X86.readRmOperand, X86.CpuState.readRegSize, show ∀ r, s.readReg64 r = rb.readReg64 r from hRegGet, aW, w, opSizeW, W.bits, BitVec.zeroExtend]
            · simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, hRegGet, aW, w, opSizeW, W.bits, BitVec.zeroExtend, BitVec.truncate]
          have hWriteA : ∀ v, X86.writeRmOperand s sz (.reg d) v bs.length = .ok (s.writeReg64 d (if sz == .Q64 then v else (v.truncate 32).zeroExtend 64)) := fun v => by
            rcases hSz with rfl | rfl <;> simp [X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, BitVec.zeroExtend, BitVec.truncate, show (OpSize.Q64 == OpSize.Q64) = true from rfl, show (OpSize.D32 == OpSize.Q64) = false from rfl]
          have hWriteRes : (if sz == .Q64 then res64 else (res64.truncate 32).zeroExtend 64) = res64 := by
            rcases hSz with rfl | rfl
            · rfl
            · simp only [show (OpSize.D32 == OpSize.Q64) = false from rfl, Bool.false_eq_true, ↓reduceIte, res64]
              congr 1; exact trunc_zext_of_le (src := .w32) (dst := .w64) (by decide) resW
          by_cases hZ : cW.toNat % w.bits = 0
          · have hRes0 : aW = resW := by
              dsimp only [resW, evalBinOp, bop]; rw [hZ]; apply BitVec.eq_of_getLsbD_eq; intro i hi
              rcases hOp with rfl | rfl | rfl | rfl | rfl <;> simp [hi]
            have hA64 : aW.zeroExtend 64 = res64 := congrArg (BitVec.zeroExtend 64) hRes0
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hReadA, X86.readShiftCount, hClS, hCountEq,
              beq_iff_eq.mpr hZ, ↓reduceIte, hWriteA, hA64, hWriteRes, X86.EvalResult.pure,
              X86.CpuState.setRip, X86.CpuState.writeReg64, hRun, hRipS, hDfS, true_and])
            exact ⟨fun r hr => by simp [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr, hRegGet], by simp [X86.CpuState.readReg64, cert_regFile_get_set_self]⟩
          · have hShEq : (match op with
                | .shl => (aW.zeroExtend 64 <<< (cW.toNat % w.bits)) &&& X86.opSizeMask sz
                | .shr => aW.zeroExtend 64 >>> (cW.toNat % w.bits)
                | .sar => ((X86.sext64 sz (aW.zeroExtend 64)).sshiftRight (cW.toNat % w.bits)) &&& X86.opSizeMask sz
                | .rol => (((aW.zeroExtend 64 <<< (cW.toNat % w.bits)) ||| (aW.zeroExtend 64 >>> (w.bits - cW.toNat % w.bits))) &&& X86.opSizeMask sz)
                | _    => (((aW.zeroExtend 64 >>> (cW.toNat % w.bits)) ||| (aW.zeroExtend 64 <<< (w.bits - cW.toNat % w.bits))) &&& X86.opSizeMask sz)) = res64 := by
              have hDvd : (opSizeW sz).bits ∣ 2 ^ (opSizeW sz).bits := by rcases hSz with rfl | rfl <;> decide
              rcases hOp with rfl | rfl | rfl | rfl | rfl
              · have hM := cert_shiftArith_res_eq (op := .shl) (sz := sz) (count := cW.toNat % w.bits) aW (Or.inl rfl) hLtW
                simpa [w, res64, resW, evalBinOp, bop, shiftArithBinOp, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hDvd, Nat.mod_eq_of_lt hLtW] using hM
              · have hM := cert_shiftArith_res_eq (op := .shr) (sz := sz) (count := cW.toNat % w.bits) aW (Or.inr (Or.inl rfl)) hLtW
                simpa [w, res64, resW, evalBinOp, bop, shiftArithBinOp, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hDvd, Nat.mod_eq_of_lt hLtW] using hM
              · have hM := cert_shiftArith_res_eq (op := .sar) (sz := sz) (count := cW.toNat % w.bits) aW (Or.inr (Or.inr rfl)) hLtW
                simpa [w, res64, resW, evalBinOp, bop, shiftArithBinOp, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hDvd, Nat.mod_eq_of_lt hLtW] using hM
              · simpa [w, res64, resW, evalBinOp, bop] using cert_rot_bits_eq sz true aW (cW.toNat % w.bits) hLtW
              · simpa [w, res64, resW, evalBinOp, bop] using cert_rot_bits_eq sz false aW (cW.toNat % w.bits) hLtW
            rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
              ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hReadA, X86.readShiftCount, hClS, hCountEq,
                 beq_eq_false_iff_ne.mpr hZ, hSzW, Nat.mod_eq_of_lt hLtW, Nat.not_le.mpr hLtW, Bool.false_eq_true, ↓reduceIte,
                 hShEq, hWriteA, hWriteRes, X86.CpuState.setRFlags, X86.CpuState.setRip, X86.CpuState.writeReg64, hRun, hRipS, hDfS, true_and])
               exact ⟨fun r hr => by simp [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr, hRegGet], by simp [X86.CpuState.readReg64, cert_regFile_get_set_self]⟩)
        let dummyState : X86.State := { regs := rb.regs, rip := pc, rflags := rb.rflags, xmms := rb.xmms, vecHi := rb.vecHi, mxcsr := rb.mxcsr, fsBase := 0#64, gsBase := 0#64, mem := AsmCore.Mem.empty, status := .Running, os := {} }
        let res0 := X86.execInstPure (.shift op sz (.reg d) .cl) bs.length dummyState
        refine ⟨X86Regs.ofState res0.state, 0#16, res0.undefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
        · have h1 := hResEq s hRun hRipS hRb; have h0 := hResEq dummyState rfl rfl (by cases rb; rfl)
          have hClEq : s.readReg8 .cl = dummyState.readReg8 .cl := by dsimp only [dummyState]; rw [← hRb]; rfl
          have hRegDGet : s.regs.get d = dummyState.regs.get d := by dsimp only [dummyState]; rw [← hRb]; rfl
          have hFlEq0 : s.rflags = dummyState.rflags := by dsimp only [dummyState]; rw [← hRb]; rfl
          have hMxEq0 : s.mxcsr = dummyState.mxcsr := by dsimp only [dummyState]; rw [← hRb]; rfl
          have hVecEq0 : s.vecHi = dummyState.vecHi := by dsimp only [dummyState]; rw [← hRb]; rfl
          have hFields : (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).undefFlags = res0.undefFlags ∧
              (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).state.rflags = res0.state.rflags ∧
              (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).state.mxcsr = res0.state.mxcsr ∧
              (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).state.vecHi = res0.state.vecHi := by
            rcases hSz with rfl | rfl
            · by_cases hZ0 : (dummyState.readReg8 .cl).toNat &&& 63 = 0 <;> rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShift, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand,
                  X86.CpuState.readRegSize, X86.CpuState.readReg64, X86.CpuState.writeRegSize, X86.CpuState.writeReg64,
                  X86.CpuState.setRFlags, X86.CpuState.setRip, X86.EvalResult.pure, show (OpSize.Q64 == OpSize.Q64) = true from rfl, hClEq, hRegDGet, hFlEq0, hMxEq0, hVecEq0, hZ0])
            · by_cases hZ0 : (dummyState.readReg8 .cl).toNat &&& 31 = 0 <;> rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShift, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand,
                  X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
                  X86.CpuState.setRFlags, X86.CpuState.setRip, X86.EvalResult.pure, show (OpSize.D32 == OpSize.Q64) = false from rfl, hClEq, hRegDGet, hFlEq0, hMxEq0, hVecEq0, hZ0])
          have hGprs : (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).state.regs = res0.state.regs :=
            cert_regFile_ext fun r => by
              by_cases hr : r = d
              · subst hr; exact h1.2.2.2.2.2.2.2.2.2.2.trans h0.2.2.2.2.2.2.2.2.2.2.symm
              · exact (h1.2.2.2.2.2.2.2.2.2.1 r hr).trans (h0.2.2.2.2.2.2.2.2.2.1 r hr).symm
          have hXmms : (X86.execInstPure (.shift op sz (.reg d) .cl) bs.length s).state.xmms = res0.state.xmms := by
            rw [h1.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1]; dsimp only [dummyState]; rw [← hRb]; rfl
          exact ⟨h1.1, h1.2.1, by simp only [X86Regs.ofState, hGprs, hFields.2.1, hXmms, hFields.2.2.1, hFields.2.2.2],
            h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, hFields.1⟩
        · have h0 := hResEq dummyState rfl rfl (by cases rb; rfl)
          have hAgGpr : ∀ r, rbF.readReg64 r = res0.state.readReg64 r := fun r => cert_ag_gpr hAg r (by simp)
          have hAgXmm : ∀ x, rbF.readXmm x = rb.readXmm x := fun x => by
            rw [cert_ag_xmm hAg x]; simp only [res0, X86Regs.ofState, X86Regs.readXmm, h0.2.2.2.2.2.2.2.2.1]; rfl
          have hAgVecHi : ∀ x, rbF.readYmmHi x = rb.readYmmHi x := fun x => by
            rw [cert_ag_vecHi hAg x]
            have hv : res0.state.vecHi = dummyState.vecHi := by
              rcases hSz with rfl | rfl
              · by_cases hZ0 : (dummyState.readReg8 .cl).toNat &&& 63 = 0 <;> rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShift, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand,
                    X86.CpuState.readRegSize, X86.CpuState.readReg64, X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip,
                    X86.EvalResult.pure, show (OpSize.Q64 == OpSize.Q64) = true from rfl, hZ0])
              · by_cases hZ0 : (dummyState.readReg8 .cl).toNat &&& 31 = 0 <;> rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShift, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand,
                    X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.setRFlags, X86.CpuState.setRip,
                    X86.EvalResult.pure, show (OpSize.D32 == OpSize.Q64) = false from rfl, hZ0])
            simp only [X86Regs.ofState, X86Regs.readYmmHi, hv]; rfl
          have hAgDf : rbF.rflags.df = rb.rflags.df := (cert_ag_df hAg).symm.trans h0.2.2.2.2.2.2.2.1
          rcases hSz with rfl | rfl
          · refine ⟨[.int .w64 res64] ++ env, ?_, cert_envAgrees_killAllFlags_gpr hag rfl rfl
              (by rw [hAgGpr, h0.2.2.2.2.2.2.2.2.2.2]) (fun r hr => by rw [hAgGpr, h0.2.2.2.2.2.2.2.2.2.1 r hr]) hAgXmm hAgDf hAgVecHi⟩
            rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
              (simp [ops, bop, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVD, hVC, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil, res64, resW, aW, cW, w, opSizeW, W.bits]; exact X86.Entails.rfl)
          · refine ⟨[.int .w64 res64, .int .w32 resW, .int .w32 cW, .int .w32 aW] ++ env, ?_, cert_envAgrees_killAllFlags_gpr hag rfl rfl
              (by rw [hAgGpr, h0.2.2.2.2.2.2.2.2.2.2]) (fun r hr => by rw [hAgGpr, h0.2.2.2.2.2.2.2.2.2.1 r hr]) hAgXmm hAgDf hAgVecHi⟩
            rcases hOp with rfl | rfl | rfl | rfl | rfl <;>
              (simp [ops, bop, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVD, hVC, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil, res64, resW, aW, cW, w, opSizeW, W.bits, BitVec.zeroExtend, BitVec.truncate]; exact X86.Entails.rfl)
      cases op <;> cases sz <;> cases dst <;> dsimp only at hStep <;>
        first
        | cases hStep
        | (split at hStep <;> cases hStep)
        | (rename_i d; split_step; split_step; rename_i hNotRsp; split_step; rename_i vD vC hD hC; unpack_step
           exact hCl _ _ d (by simp) (by simp) hdec hNotRsp vD vC hD hC)
  | one =>
      cases dst with
      | mem addr => exact False.elim (hNotMem addr rfl)
      | reg _ | reg8 _ => cases op <;> (try cases sz) <;> (dsimp only at hStep; exact hGenericImm 1 hStep (fun _ => rfl))
  | imm imm =>
      cases dst with
      | mem addr => exact False.elim (hNotMem addr rfl)
      | reg8 _ => cases op <;> (try cases sz) <;> (dsimp only at hStep; exact hGenericImm imm.toNat hStep (fun _ => rfl))
      | reg d =>
          cases op with
          | shl | rol | ror | rcl | rcr => dsimp only at hStep; exact hGenericImm imm.toNat hStep (fun _ => rfl)
          | shr =>
              cases sz with
              | B8 | W16 | D32 => dsimp only at hStep; exact hGenericImm imm.toNat hStep (fun _ => rfl)
              | Q64 =>
                  dsimp only at hStep; split_step; rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                  split_step; rename_i vD hD; unpack_step
                  rw [show ((m.shift 14).setMany [(.gpr d, 12), (.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]).toMap = shiftImm64LocMap m.toMap d by rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; rfl]
                  exact l1_rule_shr64_imm ctx hext hpos hle15 hdec hCond.1.2 hCond.2 hD
          | sar =>
              cases sz with
              | B8 | W16 | D32 => dsimp only at hStep; exact hGenericImm imm.toNat hStep (fun _ => rfl)
              | Q64 =>
                  dsimp only at hStep; split_step; rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                  split_step; rename_i vD hD; unpack_step
                  rw [show ((m.shift 14).setMany [(.gpr d, 12), (.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]).toMap = shiftImm64LocMap m.toMap d by rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; rfl]
                  exact l1_rule_sar64_imm ctx hext hpos hle15 hdec hCond.1.2 hCond.2 hD

set_option maxHeartbeats 800000 in
private theorem stepShiftMemImm?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.ShiftOp} {sz : OpSize}
    {addr : X86.MemAddr} {cnt : X86.ShiftCount} {rawCount : Nat}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift op sz (.mem addr) cnt, bs.length))
    (hReadCnt : ∀ s : X86.State, X86.readShiftCount s cnt = rawCount)
    (hStep : stepShiftMemImm? m rspAllocaOff? op sz addr rawCount = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  have hIsArith : op = .shl ∨ op = .shr ∨ op = .sar := by
    cases op <;> simp [stepShiftMemImm?] at hStep ⊢
  unfold stepShiftMemImm? at hStep
  dsimp only at hStep
  let count : Nat := rawCount &&& (if sz == .Q64 then 63 else 31)
  let w : W := opSizeW sz
  let mw : MemW := opSizeMemW sz
  have hArithMatch :
      (if decide (0 < count) && decide (count < w.bits) then
        match memAddrOps m rspAllocaOff? addr with
        | none => none
        | some (aOps, nA) =>
            let (sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?) := shiftImmArithCoreOps op w 0 count
            let nTot := nA + 1 + nS + 2
            let tailOps : List Op :=
              [ .casAtm mw .seqCst .seqCst (nS + 1) nS vRes
              , .pure (.cmp .eq w) [0, nS + 1]
              , .assert 0 ]
            let mBase := ((m.shift nTot).killAll [.flag .af, .flag .of]).setMany
              [(.flag .cf, vCf + 2), (.flag .pf, vPf + 2),
               (.flag .zf, vZf + 2), (.flag .sf, vSf + 2)]
            let mNext := match vOf? with
              | some vOf => mBase.set (.flag .of) (vOf + 2)
              | none => mBase
            some (aOps ++ [.load mw 0] ++ sOps ++ tailOps, nTot, mNext)
      else none) = some (expOps, nPush, mNext) := by rcases hIsArith with rfl | rfl | rfl <;> exact hStep
  by_cases hCntOk : 0 < count ∧ count < w.bits
  · rcases hCntOk with ⟨hPosC, hLtW⟩
    have hC0 : count ≠ 0 := by omega
    simp only [decide_eq_true hPosC, decide_eq_true hLtW, Bool.and_self, ↓reduceIte] at hArithMatch
    cases hAddr : memAddrOps m rspAllocaOff? addr with
    | none => rw [hAddr] at hArithMatch; cases hArithMatch
    | some pA =>
        rcases pA with ⟨aOps, nA⟩
        rw [hAddr] at hArithMatch; dsimp only at hArithMatch
        generalize hCore : shiftImmArithCoreOps op w 0 count = coreT
        rcases coreT with ⟨sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?⟩
        rw [hCore] at hArithMatch
        simp only [Option.some.injEq, Prod.mk.injEq] at hArithMatch
        rcases hArithMatch with ⟨rfl, _, rfl⟩
        let tailOps : List Op := [.casAtm mw .seqCst .seqCst (nS + 1) nS vRes, .pure (.cmp .eq w) [0, nS + 1], .assert 0]
        intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx (rest := [.load mw 0] ++ sOps ++ tailOps) (k := k) hag hG hAddr
        let eff := addrEff rb addr; let env1 : List Val := .int .w64 eff :: (xsA ++ env)
        rw [show aOps ++ [.load mw 0] ++ sOps ++ tailOps = aOps ++ ([.load mw 0] ++ sOps ++ tailOps) by simp [List.append_assoc], hWpA]
        have hWpLoad : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ([.load mw 0] ++ sOps ++ tailOps) env1 k ⊢
            (x86V4Arch.emitLeak ctx.lm (.memRead eff mw) ∗
              uninitBupd x86IpmLogic
                ((∃ₛ (q : Dfrac) (bs0 : List (BitVec 8)), ⌜bs0.length = mw.bytes⌝ ∗ X86.ptsTo eff q bs0 ∗ (X86.ptsTo eff q bs0 -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (sOps ++ tailOps) (Val.decodeLE mw bs0 :: env1) k)) ∨ₛ
                 (X86.ptsToUninit eff mw.bytes ∗ ∀ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ -∗ X86.ptsTo eff .full bs0 -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (sOps ++ tailOps) (Val.decodeLE mw bs0 :: env1) k))) := by
          simp only [List.cons_append, List.nil_append, wpOps, wpOp, env1, cert_envGet_cons_zero, Val.as64]
          cases hlm : ctx.lm
          · exact X86.Entails.rfl
          · simp only [ctx.emitLeakTraced_eq hlm]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
        refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWpLoad))) ?_
        refine X86.Reaches.mono_pre (by sep_perm) (reaches_peel_wpLoad (lm := ctx.lm) (addr := eff) (mw := mw)
          (F := X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)
          (kPost := fun bs0 => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (sOps ++ tailOps) (Val.decodeLE mw bs0 :: env1) k) fun q bs0 hLen0 => ?_)
        refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsTo eff q bs0 ∗ (X86.ptsTo eff q bs0 -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (sOps ++ tailOps) (Val.decodeLE mw bs0 :: env1) k)) ∗ X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)) (X86.sepConj_mono_left _ (X86.sepImp_mp_symm _ _))) ?_
        obtain ⟨aW, hValDec0, _⟩ := cert_decodeLE_readOpSize (sz := sz) hLen0; rw [hValDec0]
        let env2 : List Val := .int w aW :: env1; let bop : BinOp := shiftArithBinOp op
        let resW : BitVec w.bits := evalBinOp bop w aW (BitVec.ofNat w.bits count)
        let cfBit : Nat := if op == .shl then w.bits - count else count - 1; let cfVal : Bool := aW.getLsbD cfBit
        let pfVal : Bool := bvPopcnt (resW.truncate 8) % 2 == 0; let zfVal : Bool := resW == BitVec.ofNat w.bits 0
        let sfVal : Bool := evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)
        let ofVal : Bool := shiftArithOfVal op sfVal cfVal (evalCmpPred .slt w aW (BitVec.ofNat w.bits 0))
        obtain ⟨xsS, hXsSLen, hWpS, hResS, hCfS, hPfS, hZfS, hSfS, hOfS⟩ :=
          cert_wpOps_shiftImmArithCoreOps ctx (env := env2) (aW := aW) (rest := tailOps) (k := k) hIsArith hPosC hLtW hCore rfl
        rw [hWpS]; let env3 : List Val := xsS ++ env2
        have hAddr3 : (envGet env3 (nS + 1)).as64 = eff := by rw [show nS + 1 = 1 + xsS.length by omega]; exact congrArg Val.as64 (envGet_append_shift xsS env2 1)
        have hExp3 : envGet env3 nS = .int w aW := by rw [show nS = 0 + xsS.length by omega]; exact envGet_append_shift xsS env2 0
        have hRes3 : envGet env3 vRes = .int w resW := hResS
        have hWpCas : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps env3 k =
            (x86V4Arch.emitLeak ctx.lm (.memRead eff mw) ∗ ∃ₛ memBs : List (BitVec 8),
              let matched := decide (Val.decodeLE mw memBs = .int w aW)
              ⌜memBs.length = mw.bytes⌝ ∗ (if matched then x86V4Arch.emitLeak ctx.lm (.memWrite eff mw) else X86.emp) ∗ X86.ptsTo eff .full memBs ∗
              (X86.ptsTo eff .full (if matched then Val.encodeLE mw (.int w resW) else memBs) -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)) := by
          cases hlm : ctx.lm with
          | erased => simp only [tailOps, wpOps, wpOp, hAddr3, hExp3, hRes3]; congr 1; congr 1; funext memBs; cases decide (Val.decodeLE mw memBs = .int w aW) <;> rfl
          | traced => simp only [tailOps, wpOps, wpOp, hAddr3, hExp3, hRes3, ctx.emitLeakTraced_eq hlm]; congr 1; congr 1; funext memBs; cases decide (Val.decodeLE mw memBs = .int w aW) <;> rfl
        rw [hWpCas]
        refine X86.Reaches.mono_pre (by
          exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_right (x86V4Arch.emitLeak ctx.lm (.memRead eff mw)) _) :
            _ ⊢ ((∃ₛ memBs : List (BitVec 8),
                let matched := decide (Val.decodeLE mw memBs = .int w aW)
                ⌜memBs.length = mw.bytes⌝ ∗ (if matched then x86V4Arch.emitLeak ctx.lm (.memWrite eff mw) else X86.emp) ∗ X86.ptsTo eff .full memBs ∗
                (X86.ptsTo eff .full (if matched then Val.encodeLE mw (.int w resW) else memBs) -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)) ∗
              X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)) ?_
        refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun memBs => ?_)
        dsimp only
        refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hMemLen => ?_)
        refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_elim_right (if decide (Val.decodeLE mw memBs = .int w aW) = true then x86V4Arch.emitLeak ctx.lm (.memWrite eff mw) else X86.emp) _)) ?_
        obtain ⟨aW1, hValDec1, hReadMem1⟩ := cert_decodeLE_readOpSize (sz := sz) hMemLen
        have hGetExp4 : envGet (Val.decodeLE mw memBs :: env3) (nS + 1) = .int w aW := by rw [cert_envGet_cons_succ]; exact hExp3
        by_cases hMatch : aW1 = aW
        · subst hMatch
          rw [show decide (Val.decodeLE mw memBs = .int w aW1) = true by rw [hValDec1, decide_eq_true_eq], ite_eq_left rfl]
          let nextBs := Val.encodeLE mw (.int w resW); have hNextLen : nextBs.length = memBs.length := by rw [hMemLen]; exact Val.encodeLE_length mw _
          have hle : w.bits ≤ 64 := by cases sz <;> decide
          have hge8 : 8 ≤ w.bits := by cases sz <;> decide
          have hShiftRes := cert_shiftArith_res_eq aW1 hIsArith hLtW
          let flags : X86.RFlags := { cf := cfVal, pf := pfVal, af := false, zf := zfVal, sf := sfVal, of := if count == 1 then ofVal else false, df := rb.rflags.df }
          let uf : X86.RFlagsMask := { af := true, of := count != 1 }
          have hSmall : nextBs.length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; cases mw <;> decide
          have hReach : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo eff .full memBs)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf (rb.setRFlags flags) rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗ X86.ptsTo eff .full nextBs) := by
            refine X86.Reaches.step_mem_write_ptsTo hext hpos hle15 hdec hNextLen fun s hRun hRipS hRb hCanW hCanR hRead => ?_
            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hRa : X86.readRmOperand s sz (.mem addr) bs.length = .ok (aW1.zeroExtend 64) := by simp [X86.readRmOperand, hEff, hReadMem1 s.mem eff (by rwa [hMemLen] at hCanR) hRead]
            have hSzW : sz.bits = w.bits := by cases sz <;> rfl
            have hNotGeW : ¬ (w.bits ≤ count) := by dsimp only [w] at *; omega
            have hLeWW : count ≤ w.bits := by dsimp only [w] at *; omega
            have hLtWW : count < w.bits := by dsimp only [w] at *; omega
            have hZextCf : (aW1.zeroExtend 64).getLsbD cfBit = cfVal := by
              have hCbLt : cfBit < w.bits := by dsimp only [cfBit, w] at *; split <;> omega
              simp [cfVal, BitVec.zeroExtend, Nat.lt_of_lt_of_le hCbLt hle]
            have hZextSf : (resW.zeroExtend 64).getLsbD (w.bits - 1) = sfVal := by rw [cert_zext_getLsbD_last hle resW (by cases sz <;> decide), cert_getLsbD_last_eq_slt]
            have hZextASf : (aW1.zeroExtend 64).getLsbD (w.bits - 1) = evalCmpPred .slt w aW1 (BitVec.ofNat w.bits 0) := by rw [cert_zext_getLsbD_last hle aW1 (by cases sz <;> decide), cert_getLsbD_last_eq_slt]
            have hZextPf : X86.parity8 ((resW.zeroExtend 64).truncate 8) = pfVal := by rw [cert_zext_trunc8 hge8]; exact cert_parity8_eq _
            have hZextZf : (resW.zeroExtend 64 == 0#64) = zfVal := by simp [zfVal, cert_zext_eq_zero hle]
            have hBneXor : ∀ a b : Bool, (a != b) = (a ^^ b) := by decide
            have hWop : X86.writeOpSize s.mem sz eff (resW.zeroExtend 64) = some (s.mem.writeBytes eff nextBs) := cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff resW (by rwa [show nextBs.length = sz.bytes by rw [hNextLen, hMemLen]; cases sz <;> rfl] at hCanW)
            have hWrm : X86.writeRmOperand s sz (.mem addr) (resW.zeroExtend 64) bs.length = .ok (s.setMem (s.mem.writeBytes eff nextBs)) := by simp [X86.writeRmOperand, hEff, hWop]
            have hExec : (X86.execInstPure (.shift op sz (.mem addr) cnt) bs.length s) = { state := ((s.setMem (s.mem.writeBytes eff nextBs)).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length), undefGpr := 0#16, undefFlags := uf } := by
              rcases hIsArith with rfl | rfl | rfl <;>
                (have hSR := hShiftRes; dsimp only at hSR; change _ = resW.zeroExtend 64 at hSR
                 have hZCf := hZextCf; simp only [cfBit, show (X86.ShiftOp.shl == X86.ShiftOp.shl) = true from rfl, show (X86.ShiftOp.shr == X86.ShiftOp.shl) = false from rfl, show (X86.ShiftOp.sar == X86.ShiftOp.shl) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hZCf
                 (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShift, hRa, hReadCnt s, show rawCount &&& (if sz == .Q64 then 63 else 31) = count from rfl, beq_eq_false_iff_ne.mpr hC0, hSzW, hNotGeW, hLeWW, hLtWW, hSR, hZCf, hZextSf, hZextASf, hZextPf, hZextZf, hWrm, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, hRipS, flags, uf, ofVal, shiftArithOfVal, hBneXor, Bool.false_eq_true, ↓reduceIte]); simp [])
            rw [hExec]; exact ⟨hRun, rfl, by subst hRb; rfl, fun a => X86.mem_writeBytes_perm s.mem eff nextBs a, fun a => X86.mem_writeBytes_anon s.mem eff nextBs a, fun i hi => X86.mem_writeBytes_in s.mem eff nextBs hSmall i hi, fun a hout => X86.mem_writeBytes_cells_out s.mem eff nextBs hSmall hout, rfl, rfl, rfl, rfl, rfl⟩
          refine X86.Reaches.conseq (by
              have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt pc bs))
              exact X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt pc bs ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ X86.ptsTo eff .full memBs ∗ (X86.ptsTo eff .full nextBs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)))) (X86.Entails.trans (X86.sepConj_mono_left _ hDCode) (by sep_perm)))
            (fun pc' => ?_) (X86.Reaches.frame (X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff .full nextBs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)) hReach)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf (rb.setRFlags flags) rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗ X86.ptsTo eff .full nextBs ∗ X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff .full nextBs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k))))
            (X86.pure_sepConj_elim_left fun hpc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun rbF => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hAg => ?_)))
          let envFinal : List Val := .bool true :: Val.decodeLE mw memBs :: env3
          have hCmpAssert : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k ⊢ k envFinal := by
            have hT : evalCmpPred .eq w aW1 aW1 = true := by simp [evalCmpPred]
            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map]
            change wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.assert 0] (evalCorePureOp ctx.ab ctx.envCtx.symAddr (x86V4Arch.tlsBase ctx.v4Cfg) (.cmp .eq w) [Val.decodeLE mw memBs, envGet (Val.decodeLE mw memBs :: env3) (nS + 1)] :: Val.decodeLE mw memBs :: env3) k ⊢ k envFinal
            dsimp only [envFinal, mw, w]; rw [hGetExp4, hValDec1]
            simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, w, ↓reduceDIte, hT, wpOps, wpOp, envGet, Val.asBool]; exact X86.sepConj_elim_right _ _
          have hEnvFinalEq : envFinal = ([Val.bool true, Val.int w aW1] ++ xsS ++ [Val.int w aW1, Val.int .w64 eff] ++ xsA) ++ env := by dsimp only [envFinal, env3, env2, env1, mw, w]; rw [hValDec1]; simp [List.append_assoc]
          have hPfxLen : ([Val.bool true, Val.int w aW1] ++ xsS ++ [Val.int w aW1, Val.int .w64 eff] ++ xsA).length = nA + 1 + nS + 2 := by simp only [List.length_append, List.length_cons, List.length_nil, hXsSLen]; omega
          have hEnvShift2 : ∀ idx, envGet envFinal (idx + 2) = envGet env3 idx := fun idx => by simp [envFinal, envGet]
          have hag' : x86EnvAgrees (match vOf? with | some vOf => (((m.shift (nA + 1 + nS + 2)).killAll [.flag .af, .flag .of]).setMany [(.flag .cf, vCf + 2), (.flag .pf, vPf + 2), (.flag .zf, vZf + 2), (.flag .sf, vSf + 2)]).set (.flag .of) (vOf + 2) | none => ((m.shift (nA + 1 + nS + 2)).killAll [.flag .af, .flag .of]).setMany [(.flag .cf, vCf + 2), (.flag .pf, vPf + 2), (.flag .zf, vZf + 2), (.flag .sf, vSf + 2)]).toMap envFinal rbF := by
            have hRes := cert_envAgrees_shift_arith_optOf (n := nA + 1 + nS + 2) (d? := none) (vOf? := vOf?.map (· + 2)) (count := count) (xs := [Val.bool true, Val.int w aW1] ++ xsS ++ [Val.int w aW1, Val.int .w64 eff] ++ xsA) hag hPfxLen hAg (fun _ _ _ h => by cases h) (by rw [← hEnvFinalEq, hEnvShift2]; exact hCfS) (by rw [← hEnvFinalEq, hEnvShift2]; exact hPfS) (by rw [← hEnvFinalEq, hEnvShift2]; exact hZfS) (by rw [← hEnvFinalEq, hEnvShift2]; exact hSfS) (fun v hv => by cases hC' : vOf? with | none => simp [hC'] at hv | some v0 => simp only [hC', Option.map_some, Option.some.injEq] at hv; subst hv; rcases hOfS v0 hC' with ⟨h1, h2⟩; exact ⟨h1, by rw [← hEnvFinalEq, hEnvShift2]; exact h2⟩)
            rw [hEnvFinalEq]; cases vOf? <;> simpa [List.nil_append, ← hEnvFinalEq] using hRes
          refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt pc bs ∗ X86.regsOwn rbF ∗ x86V4Arch.ditInv ctx.lm) ∗
              (X86.ptsTo eff .full nextBs ∗ (X86.ptsTo eff .full nextBs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hCmpAssert)) ?_
          exact X86.Entails.trans (by sep_perm) (l1_pack_post (pcPost := fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) hag' hpc')
        · rw [show decide (Val.decodeLE mw memBs = .int w aW) = false by rw [hValDec1, decide_eq_false_iff_not]; intro hEq; exact hMatch (by injection hEq), ite_eq_right Bool.false_ne_true]
          have hFalse : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k ⊢ ⌜False⌝ := by
            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map]
            change wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.assert 0] (evalCorePureOp ctx.ab ctx.envCtx.symAddr (x86V4Arch.tlsBase ctx.v4Cfg) (.cmp .eq w) [Val.decodeLE mw memBs, envGet (Val.decodeLE mw memBs :: env3) (nS + 1)] :: Val.decodeLE mw memBs :: env3) k ⊢ ⌜False⌝
            dsimp only [mw, w]; rw [hGetExp4, hValDec1]
            simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, w, ↓reduceDIte, show evalCmpPred .eq w aW1 aW = false by simp [evalCmpPred, beq_eq_false_iff_ne.mpr hMatch], wpOps, wpOp, envGet, Val.asBool]
            exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim fun h : false = true => False.elim (Bool.noConfusion h))
          exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsTo eff .full memBs ∗ (X86.ptsTo eff .full memBs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.cmp .eq w) [0, nS + 1], .assert 0] (Val.decodeLE mw memBs :: env3) k)) ∗ X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)) (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hFalse))) (X86.Reaches.pure_left False.elim)
  · have hF : (decide (0 < count) && decide (count < w.bits)) = false := by
      by_cases h1 : 0 < count
      · simp [h1, show ¬ count < w.bits from fun hc => hCntOk ⟨h1, hc⟩]
      · simp [h1]
    rw [hF] at hArithMatch; cases hArithMatch

/-- Soundness of `stepShiftInsn?` (reg & mem destinations). -/
public theorem stepShiftInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.ShiftOp} {sz : OpSize}
    {dst : X86.RmOperand} {cnt : X86.ShiftCount}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift op sz dst cnt, bs.length))
    (hStep : stepShiftInsn? ctx.lm m rspAllocaOff? op sz dst cnt = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  cases dst with
  | reg _ | reg8 _ =>
      exact cert_stepSim_to_guard
        (stepShiftInsn?_sound_reg ctx hext hpos hle15 hdec (fun _ h => by cases h) hStep)
  | mem addr =>
      unfold stepShiftInsn? at hStep
      split_step
      cases cnt with
      | cl => cases op <;> cases sz <;> (dsimp only at hStep; split at hStep <;> cases hStep)
      | one =>
          have hM : (if ctx.lm != .erased then none else stepShiftMemImm? m rspAllocaOff? op sz addr 1) =
              some (expOps, nPush, mNext) := by
            cases op <;> cases sz <;> exact hStep
          split at hM
          · cases hM
          · exact stepShiftMemImm?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hM
      | imm imm =>
          have hM : (if ctx.lm != .erased then none else stepShiftMemImm? m rspAllocaOff? op sz addr imm.toNat) =
              some (expOps, nPush, mNext) := by
            cases op <;> cases sz <;> exact hStep
          split at hM
          · cases hM
          · exact stepShiftMemImm?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hM

/-- Soundness of `stepShldShrdInsn?` (`shld`/`shrd`, `Q64`/`D32`, imm & `%cl`). -/
public theorem stepShldShrdInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {isLeft : Bool} {sz : OpSize}
    {dst : X86.RmOperand} {src : Reg64} {cnt : X86.ShiftCount}
    {m mNext : SymLocs} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some ((if isLeft then X86.Instr.shld else X86.Instr.shrd) sz dst src cnt, bs.length))
    (hStep : stepShldShrdInsn? ctx.lm m isLeft sz dst src cnt = some (expOps, nPush, mNext)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepShldShrdInsn? at hStep
  cases sz <;> cases dst <;> cases cnt <;> try (dsimp only at hStep; cases hStep)
  · rename_i d; dsimp only at hStep; split_step; split_step; split_step; rename_i vD vS vC hD hS hC; unpack_step
    refine cert_l1_pure_undef ctx hext hpos hle15 hdec (hdet := by cases isLeft <;> rfl) (hnoHi32 := by cases isLeft <;> rfl) fun rb env k hag => ?_
    have hVD := cert_lookup_gpr hag hD; have hVS := cert_lookup_gpr hag hS; have hVC := cert_lookup_gpr hag hC
    let d32 := (rb.readReg64 d).truncate 32; let s32 := (rb.readReg64 src).truncate 32
    let c32 := (rb.readReg64 .rcx).truncate 32 &&& 31#32
    let comb32 : BitVec 32 := if isLeft then (d32 <<< c32.toNat) ||| (s32 >>> (32 - c32.toNat)) else (d32 >>> c32.toNat) ||| (s32 <<< (32 - c32.toNat))
    let res32 := if c32 == 0#32 then d32 else comb32; let res64 := res32.zeroExtend 64
    let dummyState : X86.State := { regs := rb.regs, rip := pc, rflags := rb.rflags, xmms := rb.xmms, vecHi := rb.vecHi, mxcsr := rb.mxcsr, fsBase := 0#64, gsBase := 0#64, mem := AsmCore.Mem.empty, status := .Running, os := {} }
    let res0 := X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length dummyState
    have hLt32 : c32.toNat < 32 := Nat.lt_of_le_of_lt (show c32.toNat ≤ 31 from Nat.and_le_right) (by decide)
    have hEval : ∀ (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
        let res := X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s
        res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ res.state.mem = s.mem ∧
        res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
        res.state.rflags.df = rb.rflags.df ∧ res.state.xmms = s.xmms ∧
        (∀ r, r ≠ d → res.state.readReg64 r = rb.readReg64 r) ∧ res.state.readReg64 d = res64 := by
      intro s hRun hRipS hRb
      have hRegS : ∀ r, s.readReg64 r = rb.readReg64 r := fun r => by rw [← hRb]; rfl
      have hRegGet : ∀ r, s.regs.get r = rb.readReg64 r := hRegS
      have hCntEq : (X86.readShiftCount s .cl &&& 31) = c32.toNat := by
        rw [X86.readShiftCount, cert_readReg8_low s (r := .cl) rfl]; dsimp only [X86.Reg8.toReg64]; rw [hRegS .rcx]
        simp only [c32, BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 by rfl, show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSzNe : (OpSize.D32 == OpSize.Q64) = false := rfl
      by_cases hZ : c32.toNat = 0
      · have hZ32 : c32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hZ)
        cases isLeft <;>
          ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand, X86.writeRmOperand,
             X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
             X86.CpuState.setRip, hSzNe, hCntEq, hZ32, hRegGet, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl,
             X86.EvalResult.pure, hRun, hRipS, res64, res32, d32])
           exact ⟨fun r hr => by simp only [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr]; exact hRegS r, by simp [X86.CpuState.readReg64, cert_regFile_get_set_self]⟩)
      · have hNe32 : (c32 == 0#32) = false := by simp [beq_eq_false_iff_ne]; intro he; exact hZ (by simp [he])
        cases isLeft <;>
          ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand, X86.writeRmOperand,
             X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
             X86.CpuState.setRFlags, X86.CpuState.setRip, X86.OpSize.bits, hSzNe, hCntEq, beq_eq_false_iff_ne.mpr hZ,
             hNe32, show ¬ (c32.toNat > 32) by omega, show (c32.toNat == 32) = false by simp [beq_eq_false_iff_ne]; omega,
             hRegGet, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, hRun, hRipS, res64, res32, comb32, d32, s32])
           refine ⟨fun r hr => by simp only [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr]; exact hRegS r, ?_⟩
           simp only [X86.CpuState.readReg64, cert_regFile_get_set_self]
           apply BitVec.eq_of_getLsbD_eq; intro i hi
           simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_setWidth, cert_opSizeMask_getLsbD .D32 i hi, opSizeW, W.bits, hi, decide_true, Bool.true_and]
           by_cases hlt : i < 32
           · simp only [hlt, decide_true, Bool.and_true, Bool.true_and]
             try (by_cases hc : i < 32 - c32.toNat
                  · simp [hc, show c32.toNat + i < 64 by omega, show c32.toNat + i < 32 by omega, show ¬ (32 - c32.toNat ≤ i) by omega]
                  · simp [hc, show ¬ (c32.toNat + i < 32) by omega, show 32 - c32.toNat ≤ i by omega, show i - (32 - c32.toNat) < 32 by omega, show i - (32 - c32.toNat) < 64 by omega])
             try (by_cases hc : i < c32.toNat
                  · simp [hc, show ¬ (c32.toNat ≤ i) by omega, show 32 - c32.toNat + i < 32 by omega, show 32 - c32.toNat + i < 64 by omega]
                  · simp [hc, show c32.toNat ≤ i by omega, show i - c32.toNat < 32 by omega, show i - c32.toNat < 64 by omega, show ¬ (32 - c32.toNat + i < 32) by omega])
           · simp [hlt, show ¬ (c32.toNat + i < 32) by omega, show ¬ (32 - c32.toNat + i < 32) by omega])
    refine ⟨X86Regs.ofState res0.state, 0#16, res0.undefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
    · have h1 := hEval s hRun hRipS hRb; have h0 := hEval dummyState rfl rfl (by cases rb; rfl)
      have hSzNe : (OpSize.D32 == OpSize.Q64) = false := rfl
      have hClS : s.readReg8 .cl = dummyState.readReg8 .cl := by simp only [dummyState, ← hRb, X86Regs.ofState]; rfl
      have hRegD : s.regs.get d = dummyState.regs.get d := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hRegS : s.regs.get src = dummyState.regs.get src := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hFlS : s.rflags = dummyState.rflags := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hMxS : s.mxcsr = dummyState.mxcsr := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hVecS : s.vecHi = dummyState.vecHi := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hFields : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).undefFlags = res0.undefFlags ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).state.rflags = res0.state.rflags ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).state.mxcsr = res0.state.mxcsr ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).state.vecHi = res0.state.vecHi := by
        cases isLeft <;>
          ((dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShldShrd, X86.readShiftCount, X86.readRmOperand,
             X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, hClS, hRegD, hRegS, hFlS, hSzNe, Bool.false_eq_true, ↓reduceIte])
           split <;> (try split) <;> simp [X86.EvalResult.pure, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.setRFlags, X86.CpuState.setRip, hFlS, hMxS, hVecS])
      have hGprs : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).state.regs = res0.state.regs :=
        cert_regFile_ext fun r => by
          by_cases hr : r = d
          · subst hr; exact h1.2.2.2.2.2.2.2.2.2.2.trans h0.2.2.2.2.2.2.2.2.2.2.symm
          · exact (h1.2.2.2.2.2.2.2.2.2.1 r hr).trans (h0.2.2.2.2.2.2.2.2.2.1 r hr).symm
      have hXmms : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .D32 (.reg d) src .cl) bs.length s).state.xmms = res0.state.xmms := by
        rw [h1.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1]; simp only [dummyState, ← hRb, X86Regs.ofState]
      exact ⟨h1.1, h1.2.1, by simp only [X86Regs.ofState, hGprs, hFields.2.1, hXmms, hFields.2.2.1, hFields.2.2.2], h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, hFields.1⟩
    · have h0 := hEval dummyState rfl rfl (by cases rb; rfl)
      have hSub32 : (32#32 - c32).toNat % 32 = (32 - c32.toNat) % 32 := by rw [BitVec.toNat_sub]; simp; omega
      have hRes32Eq : (if c32 == 0#32 then d32 else
          if isLeft then (d32 <<< (c32.toNat % 32)) ||| (s32 >>> ((32#32 - c32).toNat % 32))
          else (d32 >>> (c32.toNat % 32)) ||| (s32 <<< ((32#32 - c32).toNat % 32))) = res32 := by
        by_cases hZ : c32 = 0#32
        · simp [hZ, res32]
        · have hPos : 0 < c32.toNat := by
            by_cases h0' : c32.toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq h0') hZ
            · omega
          rw [beq_eq_false_iff_ne.mpr hZ, Nat.mod_eq_of_lt hLt32, hSub32, Nat.mod_eq_of_lt (by omega)]; simp [res32, comb32, beq_eq_false_iff_ne.mpr hZ]
      let r32s := if isLeft then d32 <<< (c32.toNat % 32) else d32 >>> (c32.toNat % 32)
      let r32t := if isLeft then s32 >>> ((32#32 - c32).toNat % 32) else s32 <<< ((32#32 - c32).toNat % 32)
      let xsSh : List Val := [.int .w64 res64, .int .w32 res32, .int .w32 (r32s ||| r32t), .int .w32 r32t, .int .w32 r32s,
        .int .w32 (32#32 - c32), .int .w32 32#32, .bool (c32 == 0#32), .int .w32 0#32, .int .w32 c32, .int .w32 31#32,
        .int .w32 ((rb.readReg64 .rcx).truncate 32), .int .w32 s32, .int .w32 d32]
      refine ⟨xsSh ++ env, ?_, cert_envAgrees_killAllFlags_gpr hag rfl rfl
        (by rw [cert_ag_gpr hAg d (by simp)]; exact h0.2.2.2.2.2.2.2.2.2.2)
        (fun r hr => by rw [cert_ag_gpr hAg r (by simp)]; exact h0.2.2.2.2.2.2.2.2.2.1 r hr)
        (fun x => (cert_ag_xmm hAg x).trans (by rw [X86Regs.readXmm, X86Regs.ofState, h0.2.2.2.2.2.2.2.2.1]; rfl))
        ((cert_ag_df hAg).symm.trans h0.2.2.2.2.2.2.2.1)
        (fun x => (cert_ag_vecHi hAg x).trans (by
          have hv : res0.state.vecHi = dummyState.vecHi := by
            cases isLeft <;>
              ((dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShldShrd, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, show (OpSize.D32 == OpSize.Q64) = false from rfl, Bool.false_eq_true, ↓reduceIte])
               split <;> (try split) <;> simp [X86.EvalResult.pure, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.setRFlags, X86.CpuState.setRip])
          simp only [X86Regs.readYmmHi, X86Regs.ofState, hv]; rfl))⟩
      cases isLeft <;> by_cases hZ : c32 = 0#32
      all_goals
        first
        | (have hEq : d32 = res32 := by rw [← hRes32Eq]; simp [hZ]
           simp only [xsSh, r32s, r32t, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
             envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             hVD, hVS, hVC, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, Val.ty, W.bits, ↓reduceDIte,
             cert_wpOps_nil, show (rb.readReg64 d).truncate 32 = d32 from rfl, show (rb.readReg64 src).truncate 32 = s32 from rfl,
             show (rb.readReg64 .rcx).truncate 32 &&& 31#32 = c32 from rfl, beq_iff_eq.mpr hZ, hEq, res64]; exact X86.Entails.rfl)
        | (have hEq : (r32s ||| r32t) = res32 := by rw [← hRes32Eq]; simp [r32s, r32t, beq_eq_false_iff_ne.mpr hZ]
           simp only [xsSh, r32s, r32t, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
             envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             hVD, hVS, hVC, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, Val.ty, W.bits, ↓reduceDIte,
             cert_wpOps_nil, show (rb.readReg64 d).truncate 32 = d32 from rfl, show (rb.readReg64 src).truncate 32 = s32 from rfl,
             show (rb.readReg64 .rcx).truncate 32 &&& 31#32 = c32 from rfl, beq_eq_false_iff_ne.mpr hZ, res64]
           simp only [r32s, r32t, Bool.false_eq_true, ↓reduceIte] at hEq; rw [hEq]; exact X86.Entails.rfl)
  · rename_i d; dsimp only at hStep; split_step; split_step; split_step; rename_i vD vS vC hD hS hC; unpack_step
    refine cert_l1_pure_undef ctx hext hpos hle15 hdec (hdet := by cases isLeft <;> rfl) (hnoHi32 := by cases isLeft <;> rfl) fun rb env k hag => ?_
    have hVD := cert_lookup_gpr hag hD; have hVS := cert_lookup_gpr hag hS; have hVC := cert_lookup_gpr hag hC
    let d64 := rb.readReg64 d; let s64 := rb.readReg64 src; let c64 := rb.readReg64 .rcx &&& 63#64
    let comb64 : BitVec 64 := if isLeft then (d64 <<< c64.toNat) ||| (s64 >>> (64 - c64.toNat)) else (d64 >>> c64.toNat) ||| (s64 <<< (64 - c64.toNat))
    let res64 := if c64 == 0#64 then d64 else comb64
    let dummyState : X86.State := { regs := rb.regs, rip := pc, rflags := rb.rflags, xmms := rb.xmms, vecHi := rb.vecHi, mxcsr := rb.mxcsr, fsBase := 0#64, gsBase := 0#64, mem := AsmCore.Mem.empty, status := .Running, os := {} }
    let res0 := X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length dummyState
    have hLt64 : c64.toNat < 64 := Nat.lt_of_le_of_lt (show c64.toNat ≤ 63 from Nat.and_le_right) (by decide)
    have hEval : ∀ (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
        let res := X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s
        res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ res.state.mem = s.mem ∧
        res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
        res.state.rflags.df = rb.rflags.df ∧ res.state.xmms = s.xmms ∧
        (∀ r, r ≠ d → res.state.readReg64 r = rb.readReg64 r) ∧ res.state.readReg64 d = res64 := by
      intro s hRun hRipS hRb
      have hRegS : ∀ r, s.readReg64 r = rb.readReg64 r := fun r => by rw [← hRb]; rfl
      have hCntEq : (X86.readShiftCount s .cl &&& 63) = c64.toNat := by
        rw [X86.readShiftCount, cert_readReg8_low s (r := .cl) rfl]; dsimp only [X86.Reg8.toReg64]; rw [hRegS .rcx]
        simp only [c64, BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by rfl, show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSzEq : (OpSize.Q64 == OpSize.Q64) = true := rfl
      by_cases hZ : c64.toNat = 0
      · have hZ64 : c64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hZ)
        cases isLeft <;>
          ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand, X86.writeRmOperand,
             X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.setRip,
             hSzEq, hCntEq, hZ64, hRegS, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, X86.EvalResult.pure, hRun, hRipS, res64, d64])
           exact ⟨fun r hr => by simp only [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr]; exact hRegS r, by simp [X86.CpuState.readReg64, cert_regFile_get_set_self]⟩)
      · have hNe64 : (c64 == 0#64) = false := by simp [beq_eq_false_iff_ne]; intro he; exact hZ (by simp [he])
        cases isLeft <;>
          ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand, X86.writeRmOperand,
             X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.setRFlags,
             X86.CpuState.setRip, X86.OpSize.bits, hSzEq, hCntEq, beq_eq_false_iff_ne.mpr hZ, hNe64,
             show ¬ (c64.toNat > 64) by omega, show (c64.toNat == 64) = false by simp [beq_eq_false_iff_ne]; omega,
             hRegS, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, hRun, hRipS, X86.opSizeMask, cert_and_mask64, res64, comb64, d64, s64])
           exact ⟨fun r hr => by simp only [X86.CpuState.readReg64, cert_regFile_get_set_ne _ _ hr]; exact hRegS r, by simp [X86.CpuState.readReg64, cert_regFile_get_set_self]⟩)
    refine ⟨X86Regs.ofState res0.state, 0#16, res0.undefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
    · have h1 := hEval s hRun hRipS hRb; have h0 := hEval dummyState rfl rfl (by cases rb; rfl)
      have hSzEq : (OpSize.Q64 == OpSize.Q64) = true := rfl
      have hClS : s.readReg8 .cl = dummyState.readReg8 .cl := by simp only [dummyState, ← hRb, X86Regs.ofState]; rfl
      have hRegD : s.readReg64 d = dummyState.readReg64 d := by simp only [dummyState, ← hRb, X86Regs.ofState]; rfl
      have hRegS : s.readReg64 src = dummyState.readReg64 src := by simp only [dummyState, ← hRb, X86Regs.ofState]; rfl
      have hFlS : s.rflags = dummyState.rflags := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hMxS : s.mxcsr = dummyState.mxcsr := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hVecS : s.vecHi = dummyState.vecHi := by simp only [dummyState, ← hRb, X86Regs.ofState]
      have hFields : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).undefFlags = res0.undefFlags ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).state.rflags = res0.state.rflags ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).state.mxcsr = res0.state.mxcsr ∧
          (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).state.vecHi = res0.state.vecHi := by
        cases isLeft <;>
          ((dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShldShrd, X86.readShiftCount, X86.readRmOperand,
             X86.writeRmOperand, X86.CpuState.readRegSize, hClS, hRegD, hRegS, hFlS, hSzEq, Bool.false_eq_true, ↓reduceIte])
           split <;> (try split) <;> simp [X86.EvalResult.pure, X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip, hFlS, hMxS, hVecS])
      have hGprs : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).state.regs = res0.state.regs :=
        cert_regFile_ext fun r => by
          by_cases hr : r = d
          · subst hr; exact h1.2.2.2.2.2.2.2.2.2.2.trans h0.2.2.2.2.2.2.2.2.2.2.symm
          · exact (h1.2.2.2.2.2.2.2.2.2.1 r hr).trans (h0.2.2.2.2.2.2.2.2.2.1 r hr).symm
      have hXmms : (X86.execInstPure ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg d) src .cl) bs.length s).state.xmms = res0.state.xmms := by
        rw [h1.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1]; simp only [dummyState, ← hRb, X86Regs.ofState]
      exact ⟨h1.1, h1.2.1, by simp only [X86Regs.ofState, hGprs, hFields.2.1, hXmms, hFields.2.2.1, hFields.2.2.2], h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, hFields.1⟩
    · have h0 := hEval dummyState rfl rfl (by cases rb; rfl)
      have hSub64 : (64#64 - c64).toNat % 64 = (64 - c64.toNat) % 64 := by rw [BitVec.toNat_sub]; simp; omega
      have hRes64Eq : (if c64 == 0#64 then d64 else
          if isLeft then (d64 <<< (c64.toNat % 64)) ||| (s64 >>> ((64#64 - c64).toNat % 64))
          else (d64 >>> (c64.toNat % 64)) ||| (s64 <<< ((64#64 - c64).toNat % 64))) = res64 := by
        by_cases hZ : c64 = 0#64
        · simp [hZ, res64]
        · have hPos : 0 < c64.toNat := by
            by_cases h0' : c64.toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq h0') hZ
            · omega
          rw [beq_eq_false_iff_ne.mpr hZ, Nat.mod_eq_of_lt hLt64, hSub64, Nat.mod_eq_of_lt (by omega)]; simp [res64, comb64, beq_eq_false_iff_ne.mpr hZ]
      let r64s := if isLeft then d64 <<< (c64.toNat % 64) else d64 >>> (c64.toNat % 64)
      let r64t := if isLeft then s64 >>> ((64#64 - c64).toNat % 64) else s64 <<< ((64#64 - c64).toNat % 64)
      let xsSh : List Val := [.int .w64 res64, .int .w64 (r64s ||| r64t), .int .w64 r64t, .int .w64 r64s,
        .int .w64 (64#64 - c64), .int .w64 64#64, .bool (c64 == 0#64), .int .w64 0#64, .int .w64 c64, .int .w64 63#64]
      refine ⟨xsSh ++ env, ?_, cert_envAgrees_killAllFlags_gpr hag rfl rfl
        (by rw [cert_ag_gpr hAg d (by simp)]; exact h0.2.2.2.2.2.2.2.2.2.2)
        (fun r hr => by rw [cert_ag_gpr hAg r (by simp)]; exact h0.2.2.2.2.2.2.2.2.2.1 r hr)
        (fun x => (cert_ag_xmm hAg x).trans (by rw [X86Regs.readXmm, X86Regs.ofState, h0.2.2.2.2.2.2.2.2.1]; rfl))
        ((cert_ag_df hAg).symm.trans h0.2.2.2.2.2.2.2.1)
        (fun x => (cert_ag_vecHi hAg x).trans (by
          have hv : res0.state.vecHi = dummyState.vecHi := by
            cases isLeft <;>
              ((dsimp only [res0, X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalShldShrd, X86.readShiftCount, X86.readRmOperand, X86.writeRmOperand, X86.CpuState.readRegSize, show (OpSize.Q64 == OpSize.Q64) = true from rfl, Bool.false_eq_true, ↓reduceIte])
               split <;> (try split) <;> simp [X86.EvalResult.pure, X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip])
          simp only [X86Regs.readYmmHi, X86Regs.ofState, hv]; rfl))⟩
      cases isLeft <;> by_cases hZ : c64 = 0#64
      all_goals
        first
        | (have hEq : d64 = res64 := by rw [← hRes64Eq]; simp [hZ]
           simp only [xsSh, r64s, r64t, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
             envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             hVD, hVS, hVC, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, Val.ty, W.bits, ↓reduceDIte,
             cert_wpOps_nil, show rb.readReg64 d = d64 from rfl, show rb.readReg64 src = s64 from rfl,
             show rb.readReg64 .rcx &&& 63#64 = c64 from rfl, beq_iff_eq.mpr hZ, hEq]; exact X86.Entails.rfl)
        | (have hEq : (r64s ||| r64t) = res64 := by rw [← hRes64Eq]; simp [r64s, r64t, beq_eq_false_iff_ne.mpr hZ]
           simp only [xsSh, r64s, r64t, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
             envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             hVD, hVS, hVC, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, Val.ty, W.bits, ↓reduceDIte,
             cert_wpOps_nil, show rb.readReg64 d = d64 from rfl, show rb.readReg64 src = s64 from rfl,
             show rb.readReg64 .rcx &&& 63#64 = c64 from rfl, beq_eq_false_iff_ne.mpr hZ]
           simp only [r64s, r64t, Bool.false_eq_true, ↓reduceIte] at hEq; rw [hEq]; exact X86.Entails.rfl)
  · -- Q64 reg .imm
    rename_i d imm
    by_cases hNz : 1 ≤ (imm.toNat &&& 63)
    · by_cases hNotRsp : regNotRsp d = true
      · simp only [hNotRsp, decide_eq_true hNz, Bool.and_true, ↓reduceIte] at hStep
        cases hD : m.lookup (.gpr d) with
        | none => simp [hD] at hStep
        | some vD =>
            cases hS : m.lookup (.gpr src) with
            | none => simp [hD, hS] at hStep
            | some vS =>
                simp only [hD, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, _, rfl⟩
                rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]
                exact l1_rule_shld_shrd64_reg_imm ctx hext hpos hle15 hNz hdec hD hS
      · simp [hNotRsp] at hStep
    · have hZero : (imm.toNat &&& 63) = 0 := by omega
      by_cases hNotRsp : regNotRsp d = true
      · simp only [hNotRsp, decide_eq_false hNz, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true hZero, Bool.and_true, Option.some.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, _, rfl⟩
        exact l1_rule_shld_shrd64_reg_zero ctx hext hpos hle15 hZero hdec
      · simp [hNotRsp] at hStep

private theorem cert_bvClz_go_eq {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ k, k ≤ n →
      bvClz.go v k = match X86.highestSetBitAux v64 k with
        | none => n | some idx => n - 1 - idx
  | 0, _ => by simp [X86.highestSetBitAux, bvClz.go]
  | k + 1, hk => by
      simp only [X86.highestSetBitAux, bvClz.go, hbits k (by omega)]
      split
      · rfl
      · have ih := cert_bvClz_go_eq v v64 hbits k (by omega)
        cases h : X86.highestSetBitAux v64 k <;> simp_all

private theorem cert_bvCtz_go_eq {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ rem, rem ≤ n →
      bvCtz.go v (n - rem) rem = match X86.lowestSetBitAux v64 n rem with
        | none => n | some idx => idx
  | 0, _ => by simp [X86.lowestSetBitAux, bvCtz.go]
  | rem + 1, hr => by
      simp only [X86.lowestSetBitAux, bvCtz.go, hbits (n - (rem + 1)) (by omega)]
      split
      · rfl
      · have hNext : n - (rem + 1) + 1 = n - rem := by omega
        rw [hNext]
        exact cert_bvCtz_go_eq v v64 hbits rem (by omega)
private theorem cert_bvClz_go_le {n : Nat} (v : BitVec n) : ∀ k, k ≤ n → bvClz.go v k ≤ n
  | 0, _ => by simp [bvClz.go]
  | k + 1, hk => by
      simp only [bvClz.go]
      split
      · omega
      · exact cert_bvClz_go_le v k (by omega)
private theorem cert_bvCtz_go_le {n : Nat} (v : BitVec n) : ∀ rem, rem ≤ n → bvCtz.go v (n - rem) rem ≤ n
  | 0, _ => by simp [bvCtz.go]
  | rem + 1, hr => by
      simp only [bvCtz.go]
      split
      · omega
      · have hNext : n - (rem + 1) + 1 = n - rem := by omega
        rw [hNext]
        exact cert_bvCtz_go_le v rem (by omega)

private theorem cert_lowestSetBitAux_none_iff {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ rem, rem ≤ n →
      (X86.lowestSetBitAux v64 n rem = none ↔ ∀ j, n - rem ≤ j → j < n → v.getLsbD j = false)
  | 0, _ => by simp [X86.lowestSetBitAux]; omega
  | rem + 1, hr => by
      simp only [X86.lowestSetBitAux, hbits (n - (rem + 1)) (by omega)]
      split
      · rename_i hT
        constructor
        · intro h; cases h
        · intro hall; have := hall (n - (rem + 1)) (by omega) (by omega); simp [hT] at this
      · rename_i hF
        rw [cert_lowestSetBitAux_none_iff v v64 hbits rem (by omega)]
        constructor
        · intro hall j hlo hhi
          by_cases heq : j = n - (rem + 1)
          · subst heq; exact Bool.eq_false_iff.mpr hF
          · exact hall j (by omega) hhi
        · intro hall j hlo hhi; exact hall j (by omega) hhi

private theorem cert_lowestSetBitAux_ne_none {n : Nat} {v : BitVec n} {v64 : BitVec 64}
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) (hne : v ≠ 0#n) :
    X86.lowestSetBitAux v64 n n ≠ none := by
  intro hNone
  have hall := (cert_lowestSetBitAux_none_iff v v64 hbits n (Nat.le_refl _)).mp hNone
  apply hne; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simpa using hall j (by omega) hj

private theorem cert_bvPopcnt_go_eq {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ k acc, k ≤ n →
      (List.range k).foldl (fun a i => if v.getLsbD i then a + 1 else a) acc =
        X86.countOnesAux v64 k acc := by
  have hAdd : ∀ (k a d : Nat), X86.countOnesAux v64 k (a + d) = X86.countOnesAux v64 k a + d := by
    intro k; induction k with
    | zero => intro a d; rfl
    | succ k ih =>
        intro a d; simp only [X86.countOnesAux]
        split
        · rw [show a + d + 1 = (a + 1) + d by omega]; exact ih (a + 1) d
        · exact ih a d
  intro k; induction k with
  | zero => intro acc _; simp [X86.countOnesAux]
  | succ k ih =>
      intro acc hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih acc (by omega)]
      simp only [X86.countOnesAux, hbits k (by omega)]
      split
      · exact (hAdd k acc 1).symm
      · rfl

private theorem cert_sInt_Q64 (x : BitVec 64) : X86.sInt .Q64 x = x.toInt := by
  have hMask : x &&& X86.opSizeMask .Q64 = x := by rw [X86.opSizeMask, cert_and_mask64]
  simp only [X86.sInt, hMask, X86.OpSize.bits, BitVec.toInt, Int.ofNat_eq_natCast,
    show (1 <<< (64 - 1) : Nat) = 2 ^ 63 by decide, show (1 <<< 64 : Nat) = 2 ^ 64 by decide]
  have hlt := x.isLt
  split <;> split <;> omega
private theorem cert_sInt_D32 (x : BitVec 32) : X86.sInt .D32 (x.zeroExtend 64) = x.toInt := by
  have hMod : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x))).toNat = x.toNat := by
    rw [cert_zext_toNat (by decide)]
    have htr : (x.zeroExtend 64).truncate 32 = x := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi]
    rw [htr]
  simp only [X86.sInt, X86.OpSize.bits, X86.opSizeMask, cert_and_mask32, hMod, BitVec.toInt, Int.ofNat_eq_natCast,
    show (1 <<< (32 - 1) : Nat) = 2 ^ 31 by decide, show (1 <<< 32 : Nat) = 2 ^ 32 by decide]
  have hlt0 := x.isLt
  split <;> split <;> omega

private theorem cert_wpOps_div32CoreOps (ctx : X86L1Ctx x86V4Arch)
    {vRdx vRax vSrc32 : VarId} {env : List Val} {k : List Val → X86.SepProp}
    {rdx64 rax64 : BitVec 64} {src32 : BitVec 32}
    (hD : envGet env vRdx = .int .w64 rdx64)
    (hA : envGet env vRax = .int .w64 rax64)
    (hS : envGet env vSrc32 = .int .w32 src32) :
    let dividend : BitVec 64 := ((rdx64.truncate 32).zeroExtend 64 <<< 32) ||| (rax64.truncate 32).zeroExtend 64
    let div64 : BitVec 64 := src32.zeroExtend 64
    let quot64 : BitVec 64 := dividend / div64
    let rem64 : BitVec 64 := dividend % div64
    ∃ xs : List Val, xs.length = 13 ∧
      envGet (xs ++ env) 1 = .int .w64 quot64 ∧
      envGet (xs ++ env) 0 = .int .w64 rem64 ∧
      (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        (div32CoreOps vRdx vRax vSrc32) env k ⊢
        ⌜src32 ≠ 0#32 ∧ (rdx64.truncate 32).ult src32 = true⌝ ∗ k (xs ++ env)) := by
  intro dividend div64 quot64 rem64
  let rdx32 := rdx64.truncate 32
  let rax32 := rax64.truncate 32
  let ne0 := src32 != 0#32
  let ult := rdx32.ult src32
  let rdxZ := rdx32.zeroExtend 64
  let hi := rdxZ <<< 32
  let raxZ := rax32.zeroExtend 64
  let xs : List Val :=
    [ .int .w64 rem64, .int .w64 quot64, .int .w64 div64, .int .w64 dividend
    , .int .w64 raxZ, .int .w64 hi, .int .w64 32#64, .int .w64 rdxZ
    , .bool ult, .bool ne0, .int .w32 0#32, .int .w32 rax32, .int .w32 rdx32 ]
  refine ⟨xs, rfl, rfl, rfl, ?_⟩
  unfold div32CoreOps
  simp only [envGetList, cert_envGet_cons_zero,
    cert_envGet_cons_succ, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
    List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hD, hA, hS, wpOps, wpOp, BinOp.isDiv, BinOp.isSignedDiv, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    BitVec.zeroExtend, BitVec.setWidth_eq, show (32#64 : BitVec 64).toNat % 64 = 32 by decide]
  refine X86.pure_sepConj_elim_left fun hNe => ?_
  refine X86.pure_sepConj_elim_left fun hUlt => ?_
  have hNe' : src32 ≠ 0#32 := by simpa using hNe
  have hDivNe0 : ((BitVec.setWidth 64 src32).toNat == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    apply hNe'
    apply BitVec.eq_of_toNat_eq
    have hz : (BitVec.zeroExtend 64 src32).toNat = src32.toNat := cert_zext_toNat (by decide) src32
    simpa [BitVec.zeroExtend] using hz.symm.trans h0
  refine X86.pure_sepConj_intro_left ⟨hNe', hUlt⟩ ?_
  simp only [xs, dividend, div64, quot64, rem64, rdxZ, raxZ, hi, rdx32, rax32, ne0, ult,
    List.cons_append, BitVec.zeroExtend, W.bits, hDivNe0, Bool.false_eq_true, ↓reduceIte]
  cases hlm : ctx.lm with
  | erased => exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)
  | traced => simp only [ctx.emitLeakTraced_eq hlm]; exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)

private theorem cert_div32_arith (rdx32 rax32 src32 : BitVec 32)
    (hNe : src32 ≠ 0#32) (hUlt : rdx32.ult src32 = true) :
    let dividend : Nat := (rdx32.zeroExtend 64).toNat <<< 32 ||| (rax32.zeroExtend 64).toNat
    let divNat : Nat := (src32.zeroExtend 64).toNat
    let dividendBv : BitVec 64 := (rdx32.zeroExtend 64 <<< 32) ||| rax32.zeroExtend 64
    let divBv : BitVec 64 := src32.zeroExtend 64
    src32.zeroExtend 64 ≠ 0#64 ∧
    dividend / divNat < 2 ^ 32 ∧
    (BitVec.ofNat 32 (dividend / divNat)).zeroExtend 64 = dividendBv / divBv ∧
    (BitVec.ofNat 32 (dividend % divNat)).zeroExtend 64 = dividendBv % divBv := by
  intro dividend divNat dividendBv divBv
  have hSrcPos : 0 < src32.toNat := by
    by_cases h0 : src32.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) hNe
    · omega
  have hRdxLt : rdx32.toNat < src32.toNat := by simpa [BitVec.ult] using hUlt
  have hRdxZ : (rdx32.zeroExtend 64).toNat = rdx32.toNat := cert_zext_toNat (by decide) rdx32
  have hRaxZ : (rax32.zeroExtend 64).toNat = rax32.toNat := cert_zext_toNat (by decide) rax32
  have hSrcZ : (src32.zeroExtend 64).toNat = src32.toNat := cert_zext_toNat (by decide) src32
  have hDivBv : dividendBv.toNat = dividend := by
    dsimp only [dividendBv, dividend]
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hRdxZ, hRaxZ,
      Nat.mod_eq_of_lt (by have := rdx32.isLt; omega)]
  have hDivNat : divBv.toNat = divNat := rfl
  have hAddOr : dividend = rdx32.toNat * 2 ^ 32 + rax32.toNat := by
    dsimp only [dividend]; rw [hRdxZ, hRaxZ, Nat.shiftLeft_eq]
    have hlt := rax32.isLt
    have hDisj : (rdx32.toNat * 2 ^ 32) ||| rax32.toNat = rdx32.toNat * 2 ^ 32 + rax32.toNat := by
      have hAnd0 : (rdx32.zeroExtend 64 <<< 32 &&& rax32.zeroExtend 64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_zero]
        by_cases h32 : i < 32
        · simp [show ¬ (32 ≤ i) by omega]
        · simp [h32, cert_getLsbD_ge rax32 i (by omega)]
      have h1 : (rdx32.zeroExtend 64 <<< 32 ||| rax32.zeroExtend 64).toNat =
          (rdx32.zeroExtend 64 <<< 32 + rax32.zeroExtend 64).toNat :=
        congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0).symm
      rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, hRdxZ, hRaxZ,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := rdx32.isLt; omega),
        Nat.mod_eq_of_lt (by have := rdx32.isLt; omega)] at h1
      exact h1
    exact hDisj
  have hQuotLt : dividend / divNat < 2 ^ 32 := by
    have hD : divNat = src32.toNat := hSrcZ
    rw [hAddOr, hD]
    have hlt := rax32.isLt
    have hMul : (rdx32.toNat + 1) * 2 ^ 32 ≤ src32.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm src32.toNat (2 ^ 32)]; omega)
  have hRemLt : dividend % divNat < 2 ^ 32 := by
    have hD : divNat = src32.toNat := hSrcZ
    have h1 := Nat.mod_lt dividend (by omega : 0 < divNat)
    have h2 := src32.isLt; omega
  refine ⟨fun h => Nat.ne_of_gt hSrcPos (by have := congrArg BitVec.toNat h; simp [hSrcZ] at this; exact this),
    hQuotLt, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [cert_zext_toNat (by decide), BitVec.toNat_udiv, hDivBv, hDivNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hQuotLt]
  · apply BitVec.eq_of_toNat_eq
    rw [cert_zext_toNat (by decide), BitVec.toNat_umod, hDivBv, hDivNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hRemLt]
private theorem cert_mulSOvf64 (a b : BitVec 64) :
    ((X86.sInt .Q64 a * X86.sInt .Q64 b) != X86.sInt .Q64 (BitVec.ofInt 64 (X86.sInt .Q64 a * X86.sInt .Q64 b) &&& X86.opSizeMask .Q64)) =
    evalOvfPred .mulS .w64 a b := by
  rw [cert_sInt_Q64, cert_sInt_Q64, X86.opSizeMask, cert_and_mask64, cert_sInt_Q64]
  simp only [evalOvfPred, W.bits]
  by_cases hIn : -(9223372036854775808 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < (9223372036854775808 : Int)
  · have hToInt : (BitVec.ofInt 64 (a.toInt * b.toInt)).toInt = a.toInt * b.toInt := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hToInt, bne_self_eq_false, eq_comm, decide_eq_false_iff_not]; omega
  · have hNe : a.toInt * b.toInt ≠ (BitVec.ofInt 64 (a.toInt * b.toInt)).toInt := by
      have h1 := (BitVec.ofInt 64 (a.toInt * b.toInt)).le_toInt
      have h2 := (BitVec.ofInt 64 (a.toInt * b.toInt)).toInt_lt
      omega
    rw [bne_iff_ne.mpr hNe, eq_comm, decide_eq_true_iff]; omega
private theorem cert_mulSOvf32 (a b : BitVec 32) :
    ((X86.sInt .D32 (a.zeroExtend 64) * X86.sInt .D32 (b.zeroExtend 64)) !=
      X86.sInt .D32 (BitVec.ofInt 64 (X86.sInt .D32 (a.zeroExtend 64) * X86.sInt .D32 (b.zeroExtend 64)) &&& X86.opSizeMask .D32)) =
    evalOvfPred .mulS .w32 a b := by
  have hMask : BitVec.ofInt 64 (a.toInt * b.toInt) &&& X86.opSizeMask .D32 =
      (BitVec.ofInt 32 (a.toInt * b.toInt)).zeroExtend 64 := by
    simp only [X86.opSizeMask]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, cert_zext_toNat (by decide), BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have h32 : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    rw [h32, Nat.and_two_pow_sub_one_eq_mod]
    have h1 : (a.toInt * b.toInt) % (2 ^ 64 : Int) ≥ 0 := Int.emod_nonneg _ (by decide)
    have h2 : (a.toInt * b.toInt) % (2 ^ 32 : Int) ≥ 0 := Int.emod_nonneg _ (by decide)
    omega
  rw [cert_sInt_D32, cert_sInt_D32, hMask, cert_sInt_D32]
  simp only [evalOvfPred, W.bits]
  by_cases hIn : -(2147483648 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < (2147483648 : Int)
  · have hToInt : (BitVec.ofInt 32 (a.toInt * b.toInt)).toInt = a.toInt * b.toInt := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hToInt, bne_self_eq_false, eq_comm, decide_eq_false_iff_not]; omega
  · have hNe : a.toInt * b.toInt ≠ (BitVec.ofInt 32 (a.toInt * b.toInt)).toInt := by
      have h1 := (BitVec.ofInt 32 (a.toInt * b.toInt)).le_toInt
      have h2 := (BitVec.ofInt 32 (a.toInt * b.toInt)).toInt_lt
      omega
    rw [bne_iff_ne.mpr hNe, eq_comm, decide_eq_true_iff]; omega
private theorem cert_ofIntMul64 (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = a * b := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
private theorem cert_ofIntMul32 (a b : BitVec 32) :
    BitVec.ofInt 64 (a.toInt * b.toInt) &&& X86.opSizeMask .D32 = (a * b).zeroExtend 64 := by
  have h1 : (BitVec.ofInt 32 (a.toInt * b.toInt)) = a * b := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [← h1]; simp only [X86.opSizeMask]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, cert_zext_toNat (by decide), BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h32 : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [h32, Nat.and_two_pow_sub_one_eq_mod]
  have h1' : (a.toInt * b.toInt) % (2 ^ 64 : Int) ≥ 0 := Int.emod_nonneg _ (by decide)
  have h2' : (a.toInt * b.toInt) % (2 ^ 32 : Int) ≥ 0 := Int.emod_nonneg _ (by decide)
  omega
public theorem cert_l1_div32_mem (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {addr : X86.MemAddr}
    {m : SymLocs} {rspAllocaOff? : Option Int} {aOps : List Op} {nA vD vA : Nat}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .D32 (.mem addr), bs.length))
    (hD : m.lookup (.gpr .rdx) = some vD) (hA : m.lookup (.gpr .rax) = some vA)
    (hEvalAddr : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (rest : List Op),
      (∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) →
      x86EnvAgrees m.toMap env rb →
      ∃ (eff : BitVec 64) (xsA : List Val), xsA.length + 1 = nA ∧
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 eff :: (xsA ++ env)) k ∧
        (∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s addr bs.length = eff)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap
      (((m.shift (nA + 14)).killAll [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany
        [(.gpr .rax, 1), (.gpr .rdx, 0)]).toMap
      (aOps ++ [.load .w32 0] ++ div32CoreOps (vD + nA + 1) (vA + nA + 1) 0) := by
  rw [show aOps ++ [.load .w32 0] ++ div32CoreOps (vD + nA + 1) (vA + nA + 1) 0 =
      aOps ++ (.load .w32 0 :: div32CoreOps (vD + nA + 1) (vA + nA + 1) 0) by simp [List.append_assoc]]
  intro rb env k hG; refine l1_start fun hag => ?_
  have hVD := cert_lookup_gpr hag hD; have hVA := cert_lookup_gpr hag hA
  obtain ⟨eff, xsA, hXsALen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load .w32 0 :: div32CoreOps (vD + nA + 1) (vA + nA + 1) 0) hG hag
  rw [hWpA, wpOps]
  let rest : List (BitVec 8) → X86.SepProp := fun memBs =>
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (div32CoreOps (vD + nA + 1) (vA + nA + 1) 0) (Val.decodeLE .w32 memBs :: .int .w64 eff :: (xsA ++ env)) k
  have hWpLoad : wpOp x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load .w32 0)
      (.int .w64 eff :: (xsA ++ env))
      (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        (div32CoreOps (vD + nA + 1) (vA + nA + 1) 0) env' k) ⊢
      (x86V4Arch.emitLeak ctx.lm (.memRead eff .w32) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = MemW.bytes .w32⌝ ∗
            X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) ∨ₛ
           (X86.ptsToUninit eff (MemW.bytes .w32) ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = MemW.bytes .w32⌝ -∗ X86.ptsTo eff .full memBs -∗ rest memBs))) := by
    dsimp only [rest]; cases hlm : ctx.lm
    · exact X86.Entails.rfl
    · simp only [wpOp, ctx.emitLeakTraced_eq hlm]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWpLoad))) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (reaches_peel_wpLoad (lm := ctx.lm) (addr := eff) (mw := .w32)
      (F := X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm) (kPost := rest) fun dq memBs hMemLen => ?_)
  let src32 := AsmCore.word32OfBytesLE memBs 0
  let rdx32 := (rb.readReg64 .rdx).truncate 32; let rax32 := (rb.readReg64 .rax).truncate 32
  let env0 := Val.decodeLE .w32 memBs :: .int .w64 eff :: (xsA ++ env)
  have hVD0 : envGet env0 (vD + nA + 1) = .int .w64 (rb.readReg64 .rdx) := by
    rw [show env0 = (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA) ++ env by rfl,
      cert_envGet_append_ge (by simp [hXsALen]),
      show vD + nA + 1 - (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA).length = vD by simp [hXsALen]]; exact hVD
  have hVA0 : envGet env0 (vA + nA + 1) = .int .w64 (rb.readReg64 .rax) := by
    rw [show env0 = (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA) ++ env by rfl,
      cert_envGet_append_ge (by simp [hXsALen]),
      show vA + nA + 1 - (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA).length = vA by simp [hXsALen]]; exact hVA
  obtain ⟨xs, hXsLen, hGetQ, hGetR, hEnt⟩ := cert_wpOps_div32CoreOps ctx
    (vRdx := vD + nA + 1) (vRax := vA + nA + 1) (vSrc32 := 0)
    (env := env0) (k := k) (rdx64 := rb.readReg64 .rdx) (rax64 := rb.readReg64 .rax) (src32 := src32)
    hVD0 hVA0 (by simp [env0, Val.decodeLE, src32])
  by_cases hOk : src32 ≠ 0#32 ∧ rdx32.ult src32 = true
  · rcases hOk with ⟨hNe, hUlt⟩
    rcases cert_div32_arith rdx32 rax32 src32 hNe hUlt with ⟨hSrcZNe, hQuotLt, hQEq, hREq⟩
    let dividendBv : BitVec 64 := (rdx32.zeroExtend 64 <<< 32) ||| rax32.zeroExtend 64
    let divBv : BitVec 64 := src32.zeroExtend 64
    let rb' := (rb.writeReg64 .rax (dividendBv / divBv)).writeReg64 .rdx (dividendBv % divBv)
    have hstep := X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length) (q := dq) (rb := rb) (rb' := rb')
      (ug := 0#16) (uf := X86.RFlagsMask.all) hext hpos hle15 hdec fun s hRun hRipS hRb hCan hRead => by
        have hR32 : s.mem.read32 eff = src32 := cert_read32_of_memBs hMemLen hRead
        have hRegGet : ∀ r, s.regs.get r = rb.readReg64 r := fun r => by rw [← hRb]; rfl
        have hNotGe : ¬ ((rdx32.zeroExtend 64).toNat <<< 32 ||| (rax32.zeroExtend 64).toNat) /
            (src32.zeroExtend 64).toNat ≥ 1 <<< 32 := by omega
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand,
          X86.readOpSize, X86.OpSize.bytes, hEffS s hRipS hRb, hMemLen ▸ hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hR32,
          X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeReg32, X86.OpSize.bits, hRegGet,
          show (rb.readReg64 .rdx).truncate 32 = rdx32 from rfl, show (rb.readReg64 .rax).truncate 32 = rax32 from rfl,
          beq_eq_false_iff_ne.mpr hSrcZNe, hNotGe, hQEq, hREq, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip,
          X86Regs.writeReg64, rb', dividendBv, divBv])
        subst hRb; simp [X86Regs.ofState]
    have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
    refine X86.Reaches.conseq
      (X86.Entails.trans (Q := X86.codeAt pc bs ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs))) (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)))
      (fun pc' => ?_)
      (X86.Reaches.frame (X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) hstep)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ ?_)
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.all rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
         (X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗ (X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs))))) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun rbFinal => ?_)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hAg => ?_)
    have hAgFinal := cert_envAgrees_rax_rdx_allFlags hag (n := nA + 14)
      (xs := xs ++ (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA)) (by simp [hXsLen, hXsALen]; omega) hAg
      (by rw [List.append_assoc]; exact hGetQ) (by rw [List.append_assoc]; exact hGetR)
    refine X86.Entails.trans
      (by sep_perm : _ ⊢ ((X86.codeAt pc bs ∗ X86.regsOwn rbFinal ∗ x86V4Arch.ditInv ctx.lm) ∗
         (X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)))) ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) (X86.Entails.trans hEnt (X86.sepConj_elim_right _ _)))) ?_
    exact X86.Entails.trans (by sep_perm)
      (by simpa [List.append_assoc, env0] using l1_pack_post (pcPost := fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) hAgFinal rfl)
  · refine X86.Reaches.mono_pre
      (X86.Entails.trans
        (by sep_perm : _ ⊢ ((X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) ∗
          (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)))
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hEnt))
          (by sep_perm : _ ⊢ (⌜src32 ≠ 0#32 ∧ rdx32.ult src32 = true⌝ ∗ _)))) ?_
    exact X86.Reaches.pure_left fun h => False.elim (hOk h)

set_option maxHeartbeats 800000 in
/-- Soundness of `stepMulDivInsn?` (`mul`, `imul1`, `imul2`, `imul3`, `div`, `cdqe`, `cdq`, `cqo`). -/
public theorem stepMulDivInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hStep : stepMulDivInsn? ctx.lm m rspAllocaOff? inst = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMulDivInsn? at hStep
  cases inst with
  | imul2 sz dst src =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · rename_i sR; split_step; split_step; rename_i vD vS hD hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVD := cert_lookup_gpr hag hD; have hVS := cert_lookup_gpr hag hS
        let a32 := (rb.readReg64 dst).truncate 32; let b32 := (rb.readReg64 sR).truncate 32
        let ovf := evalOvfPred .mulS .w32 a32 b32; let res64 := (a32 * b32).zeroExtend 64
        refine ⟨(rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.int .w64 res64, .bool ovf, .int .w32 (a32 * b32), .int .w32 b32, .int .w32 a32] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVD, hVS, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a32, b32, ovf, res64]; exact X86.Entails.rfl,
           cert_envAgrees_dst_cf_of hag rfl hAg rfl rfl rfl⟩⟩
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul2, X86.evalImulBin, X86.readRmOperand,
          X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
          show ∀ r, s.regs.get r = rb.readReg64 r from fun r => by rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl,
          show (rb.readReg64 dst).truncate 32 = a32 from rfl, show (rb.readReg64 sR).truncate 32 = b32 from rfl, cert_mulSOvf32])
        simp only [cert_sInt_D32, cert_ofIntMul32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide),
          hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, ovf, res64]
        subst hRb; simp [X86Regs.ofState]
      · rename_i addr; split_step; split_step; rename_i vD aOps nA hD hAddr; unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w32) hext hpos hle15 hdec fun rb env k hG hag => ?_
        have hVD := cert_lookup_gpr hag hD
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let a32 := (rb.readReg64 dst).truncate 32; let b32 := AsmCore.word32OfBytesLE memBs 0
        let ovf := evalOvfPred .mulS .w32 a32 b32; let res64 := (a32 * b32).zeroExtend 64
        refine ⟨(rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ?_⟩
        · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul2, X86.evalImulBin, X86.readRmOperand, X86.readOpSize,
            X86.OpSize.bytes, hEff, hCan, Bool.not_true, cert_read32_of_memBs hMemLen hRead, X86.CpuState.readRegSize, X86.CpuState.readReg32,
            X86.CpuState.writeRegSize, X86.CpuState.writeReg32, show s.rflags = rb.rflags by rw [← hRb]; rfl, cert_mulSOvf32,
            hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags,
            ovf, res64, Bool.false_eq_true, ↓reduceIte])
          simp only [cert_sInt_D32, cert_ofIntMul32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), a32, b32]
          subst hRb; simp [X86Regs.ofState, X86Regs.readReg64]
        · have hVDShift : envGet (Val.decodeLE .w32 memBs :: .int .w64 eff :: (xsA ++ env)) (vD + nA + 1) = .int .w64 (rb.readReg64 dst) := by
            rw [show Val.decodeLE .w32 memBs :: .int .w64 eff :: (xsA ++ env) = (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA) ++ env by rfl,
              cert_envGet_append_ge (by simp [hXsALen]; try omega), show vD + nA + 1 - (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA).length = vD by simp [hXsALen]; try omega]; exact hVD
          simp only [Val.decodeLE] at hVDShift
          exact ⟨([.int .w64 res64, .bool ovf, .int .w32 (a32 * b32), .int .w32 a32, .int .w32 b32, .int .w64 eff] ++ xsA) ++ env,
            by simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_zero, cert_envGet_cons_succ, hVDShift,
                 evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
                 cert_wpOps_nil, List.cons_append, List.nil_append, a32, b32, ovf, res64]; exact X86.Entails.rfl,
            cert_envAgrees_dst_cf_of hag (by simp [hXsALen]) hAg rfl rfl rfl⟩
      · split_step; split_step; rename_i vD vS hD hS; unpack_step
        rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_imul_reg64 ctx hext hpos hle15 hdec hD hS)
      · rename_i addr; split_step; split_step; rename_i vD aOps nA hD hAddr; unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w64) hext hpos hle15 hdec fun rb env k hG hag => ?_
        have hVD := cert_lookup_gpr hag hD
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let a64 := rb.readReg64 dst; let b64 := AsmCore.word64OfBytesLE memBs 0; let ovf := evalOvfPred .mulS .w64 a64 b64
        refine ⟨(rb.writeReg64 dst (a64 * b64)).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ?_⟩
        · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul2, X86.evalImulBin, X86.readRmOperand, X86.readOpSize,
            X86.OpSize.bytes, hEff, hCan, Bool.not_true, cert_read64_of_memBs hMemLen hRead, X86.CpuState.readRegSize, X86.CpuState.writeRegSize,
            show s.readReg64 dst = rb.readReg64 dst by rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl, cert_mulSOvf64,
            hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64,
            X86Regs.setRFlags, ovf, Bool.false_eq_true, ↓reduceIte])
          simp only [cert_sInt_Q64, cert_ofIntMul64, X86.opSizeMask, cert_and_mask64, a64, b64]; subst hRb; simp [X86Regs.ofState, X86Regs.readReg64]
        · have hVDShift : envGet (Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ env)) (vD + nA + 1) = .int .w64 a64 := by
            rw [show Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ env) = (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA) ++ env by rfl,
              cert_envGet_append_ge (by simp [hXsALen]; try omega), show vD + nA + 1 - (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA).length = vD by simp [hXsALen]; try omega]; exact hVD
          simp only [Val.decodeLE] at hVDShift
          exact ⟨([.bool ovf, .int .w64 (a64 * b64), .int .w64 b64, .int .w64 eff] ++ xsA) ++ env,
            by simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_zero, cert_envGet_cons_succ, hVDShift,
                 evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
                 cert_wpOps_nil, List.cons_append, List.nil_append, a64, b64, ovf]; exact X86.Entails.rfl,
            cert_envAgrees_dst_cf_of hag (by simp [hXsALen]) hAg rfl rfl rfl⟩
  | imul3 sz dst src imm =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · rename_i sR; split_step; split_step; rename_i vS hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVS := cert_lookup_gpr hag hS
        let a32 := (rb.readReg64 sR).truncate 32; let b32 := imm.truncate 32
        let ovf := evalOvfPred .mulS .w32 a32 b32; let res64 := (a32 * b32).zeroExtend 64
        refine ⟨(rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.int .w64 res64, .bool ovf, .int .w32 (a32 * b32), .int .w32 b32, .int .w32 a32] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVS, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a32, b32, ovf, res64]; exact X86.Entails.rfl,
           cert_envAgrees_dst_cf_of hag rfl hAg rfl rfl rfl⟩⟩
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul3, X86.evalImulBin, X86.readRmOperand, X86.CpuState.readRegSize,
          X86.CpuState.readReg32, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, show imm &&& X86.opSizeMask .D32 = b32.zeroExtend 64 by rw [X86.opSizeMask, cert_and_mask32],
          show s.rflags = rb.rflags by rw [← hRb]; rfl, cert_mulSOvf32, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, ovf, res64])
        simp only [cert_sInt_D32, cert_ofIntMul32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), a32, b32]; subst hRb; simp [X86Regs.ofState, X86Regs.readReg64]
      · rename_i addr; split_step; split_step; rename_i aOps nA hAddr; unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w32) hext hpos hle15 hdec fun rb env k hG hag => ?_
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let a32 := AsmCore.word32OfBytesLE memBs 0; let b32 := imm.truncate 32
        let ovf := evalOvfPred .mulS .w32 a32 b32; let res64 := (a32 * b32).zeroExtend 64
        refine ⟨(rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg =>
          ⟨([.int .w64 res64, .bool ovf, .int .w32 (a32 * b32), .int .w32 b32, .int .w32 a32, .int .w64 eff] ++ xsA) ++ env,
           by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a32, b32, ovf, res64]; exact X86.Entails.rfl,
           cert_envAgrees_dst_cf_of hag (by simp [hXsALen]) hAg rfl rfl rfl⟩⟩
        have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul3, X86.evalImulBin, X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes,
          hEff, hCan, Bool.not_true, cert_read32_of_memBs hMemLen hRead, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
          show imm &&& X86.opSizeMask .D32 = b32.zeroExtend 64 by rw [X86.opSizeMask, cert_and_mask32], show s.rflags = rb.rflags by rw [← hRb]; rfl,
          cert_mulSOvf32, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, ovf, res64, Bool.false_eq_true, ↓reduceIte])
        simp only [cert_sInt_D32, cert_ofIntMul32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), a32, b32]; subst hRb; simp [X86Regs.ofState]
      · rename_i sR; split_step; split_step; rename_i vS hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVS := cert_lookup_gpr hag hS; let a64 := rb.readReg64 sR; let ovf := evalOvfPred .mulS .w64 a64 imm
        refine ⟨(rb.writeReg64 dst (a64 * imm)).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.bool ovf, .int .w64 (a64 * imm), .int .w64 imm] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVS, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a64, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_dst_cf_of hag rfl hAg rfl rfl rfl⟩⟩
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul3, X86.evalImulBin, X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize,
          show imm &&& X86.opSizeMask .Q64 = imm by rw [X86.opSizeMask, cert_and_mask64], show s.readReg64 sR = rb.readReg64 sR by rw [← hRb]; rfl,
          show s.rflags = rb.rflags by rw [← hRb]; rfl, cert_mulSOvf64, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64,
          X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, ovf])
        simp only [cert_sInt_Q64, cert_ofIntMul64, X86.opSizeMask, cert_and_mask64, a64]; subst hRb; simp [X86Regs.ofState, X86Regs.readReg64]
      · rename_i addr; split_step; split_step; rename_i aOps nA hAddr; unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w64) hext hpos hle15 hdec fun rb env k hG hag => ?_
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let a64 := AsmCore.word64OfBytesLE memBs 0; let ovf := evalOvfPred .mulS .w64 a64 imm
        refine ⟨(rb.writeReg64 dst (a64 * imm)).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg =>
          ⟨([.bool ovf, .int .w64 (a64 * imm), .int .w64 imm, .int .w64 a64, .int .w64 eff] ++ xsA) ++ env,
           by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a64, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_dst_cf_of hag (by simp [hXsALen]) hAg rfl rfl rfl⟩⟩
        have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalImul3, X86.evalImulBin, X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes,
          hEff, hCan, Bool.not_true, cert_read64_of_memBs hMemLen hRead, X86.CpuState.writeRegSize,
          show imm &&& X86.opSizeMask .Q64 = imm by rw [X86.opSizeMask, cert_and_mask64], show s.rflags = rb.rflags by rw [← hRb]; rfl,
          cert_mulSOvf64, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64,
          X86Regs.setRFlags, ovf, Bool.false_eq_true, ↓reduceIte])
        simp only [cert_sInt_Q64, cert_ofIntMul64, X86.opSizeMask, cert_and_mask64, a64]; subst hRb; simp [X86Regs.ofState]
  | mulDiv op sz src =>
      cases op <;> cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · rename_i sR; split_step; rename_i vA vS hA hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVA := cert_lookup_gpr hag hA; have hVS := cert_lookup_gpr hag hS
        let a32 := (rb.readReg64 .rax).truncate 32; let b32 := (rb.readReg64 sR).truncate 32
        let lo32 := a32 * b32; let hi32 := evalBinOp .mulhU .w32 a32 b32; let ovf := hi32 != 0#32
        refine ⟨((rb.writeReg64 .rax (lo32.zeroExtend 64)).writeReg64 .rdx (hi32.zeroExtend 64)).setRFlags { rb.rflags with cf := ovf, of := ovf },
          0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.int .w64 (hi32.zeroExtend 64), .int .w64 (lo32.zeroExtend 64), .bool ovf, .int .w32 0#32, .int .w32 hi32, .int .w32 lo32, .int .w32 b32, .int .w32 a32] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVA, hVS, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, cert_wpOps_nil, a32, b32, lo32, hi32, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_rax_rdx_cf_of hag rfl hAg rfl rfl rfl rfl⟩⟩
        have hLo : (BitVec.ofNat 64 ((a32.zeroExtend 64).toNat * (b32.zeroExtend 64).toNat) &&& X86.opSizeMask .D32).truncate 32 = lo32 := by
          simp only [X86.opSizeMask, cert_zext_toNat (by decide) a32, cert_zext_toNat (by decide) b32]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]; simp [lo32, BitVec.toNat_mul]
        have hHi : (BitVec.ofNat 64 (((a32.zeroExtend 64).toNat * (b32.zeroExtend 64).toNat) >>> 32) &&& X86.opSizeMask .D32) = hi32.zeroExtend 64 := by
          simp only [X86.opSizeMask, hi32, evalBinOp, cert_zext_toNat (by decide) a32, cert_zext_toNat (by decide) b32, Nat.shiftRight_eq_div_pow]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, cert_zext_toNat (by decide), show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod]
          have hQuotLt : a32.toNat * b32.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt a32.isLt b32.isLt)
          rw [Nat.mod_eq_of_lt (by omega : a32.toNat * b32.toNat / 2 ^ 32 < 2 ^ 64), Nat.mod_eq_of_lt hQuotLt]
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeReg32, X86.OpSize.bits, show ∀ r, s.regs.get r = rb.readReg64 r from fun r => by rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl,
          show (rb.readReg64 .rax).truncate 32 = a32 from rfl, show (rb.readReg64 sR).truncate 32 = b32 from rfl,
          hLo, hHi, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide) hi32, show (hi32.zeroExtend 64 != 0#64) = ovf by simp only [ovf, bne, cert_zext_eq_zero (n := 32) (by decide)],
          hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, lo32, hi32, ovf])
        subst hRb; simp [X86Regs.ofState]
      · rename_i sR; split_step; rename_i vA vS hA hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVA := cert_lookup_gpr hag hA; have hVS := cert_lookup_gpr hag hS
        let a64 := rb.readReg64 .rax; let b64 := rb.readReg64 sR; let lo64 := a64 * b64; let hi64 := evalBinOp .mulhU .w64 a64 b64; let ovf := hi64 != 0#64
        refine ⟨((rb.writeReg64 .rax lo64).writeReg64 .rdx hi64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.bool ovf, .int .w64 0#64, .int .w64 hi64, .int .w64 lo64] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVA, hVS, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, cert_wpOps_nil, a64, b64, lo64, hi64, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_rax_rdx_cf_of hag rfl hAg rfl rfl rfl rfl⟩⟩
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand, X86.CpuState.readRegSize, X86.OpSize.bits,
          show s.readReg64 .rax = a64 by dsimp only [a64]; rw [← hRb]; rfl, show s.readReg64 sR = b64 by dsimp only [b64]; rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl,
          show BitVec.ofNat 64 (a64.toNat * b64.toNat) &&& X86.opSizeMask .Q64 = lo64 by rw [X86.opSizeMask, cert_and_mask64]; apply BitVec.eq_of_toNat_eq; simp [lo64],
          show BitVec.ofNat 64 ((a64.toNat * b64.toNat) >>> 64) &&& X86.opSizeMask .Q64 = hi64 by rw [X86.opSizeMask, cert_and_mask64, Nat.shiftRight_eq_div_pow]; rfl,
          hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, lo64, hi64, ovf])
        subst hRb; simp [X86Regs.ofState]
      · rename_i addr; split_step; rename_i vA aOps nA hA hAddr; unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w64) hext hpos hle15 hdec fun rb env k hG hag => ?_
        have hVA := cert_lookup_gpr hag hA
        obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let a64 := rb.readReg64 .rax; let b64 := AsmCore.word64OfBytesLE memBs 0; let lo64 := a64 * b64; let hi64 := evalBinOp .mulhU .w64 a64 b64; let ovf := hi64 != 0#64
        refine ⟨((rb.writeReg64 .rax lo64).writeReg64 .rdx hi64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ?_⟩
        · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR64 : s.mem.read64 eff = b64 := cert_read64_of_memBs hMemLen hRead
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes, hEff, hCan, Bool.not_true,
            hR64, X86.CpuState.readRegSize, X86.OpSize.bits, show s.readReg64 .rax = a64 by dsimp only [a64]; rw [← hRb]; rfl,
            show s.rflags = rb.rflags by rw [← hRb]; rfl, show BitVec.ofNat 64 (a64.toNat * b64.toNat) &&& X86.opSizeMask .Q64 = lo64 by rw [X86.opSizeMask, cert_and_mask64]; apply BitVec.eq_of_toNat_eq; simp [lo64],
            show BitVec.ofNat 64 ((a64.toNat * b64.toNat) >>> 64) &&& X86.opSizeMask .Q64 = hi64 by rw [X86.opSizeMask, cert_and_mask64, Nat.shiftRight_eq_div_pow]; rfl,
            hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, lo64, hi64, ovf, Bool.false_eq_true, ↓reduceIte])
          subst hRb; simp [X86Regs.ofState]
        · have hVAShift : envGet (Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ env)) (vA + nA + 1) = .int .w64 a64 := by
            rw [show Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ env) = (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA) ++ env by rfl,
              cert_envGet_append_ge (by simp [hXsALen]; try omega), show vA + nA + 1 - (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA).length = vA by simp [hXsALen]; try omega]; exact hVA
          simp only [Val.decodeLE] at hVAShift
          exact ⟨([.bool ovf, .int .w64 0#64, .int .w64 hi64, .int .w64 lo64, .int .w64 b64, .int .w64 eff] ++ xsA) ++ env,
            by simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_zero, cert_envGet_cons_succ, hVAShift,
                 evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
                 cert_wpOps_nil, List.cons_append, List.nil_append, a64, b64, lo64, hi64, ovf]; exact X86.Entails.rfl,
            cert_envAgrees_rax_rdx_cf_of hag (by simp [hXsALen]) hAg rfl rfl rfl rfl⟩
      · rename_i sR; split_step; rename_i vA vS hA hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVA := cert_lookup_gpr hag hA; have hVS := cert_lookup_gpr hag hS
        let a32 := (rb.readReg64 .rax).truncate 32; let b32 := (rb.readReg64 sR).truncate 32
        let lo32 := a32 * b32; let hi32 := evalBinOp .mulhS .w32 a32 b32; let ovf := evalOvfPred .mulS .w32 a32 b32
        refine ⟨((rb.writeReg64 .rax (lo32.zeroExtend 64)).writeReg64 .rdx (hi32.zeroExtend 64)).setRFlags { rb.rflags with cf := ovf, of := ovf },
          0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.int .w64 (hi32.zeroExtend 64), .int .w64 (lo32.zeroExtend 64), .bool ovf, .int .w32 hi32, .int .w32 lo32, .int .w32 b32, .int .w32 a32] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVA, hVS, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a32, b32, lo32, hi32, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_rax_rdx_cf_of hag rfl hAg rfl rfl rfl rfl⟩⟩
        let prod : Int := a32.toInt * b32.toInt
        let prodU : Nat := if prod < 0 then (Int.ofNat (1 <<< 64) + prod).toNat else prod.toNat
        have hProdRange : -(2 ^ 62 : Int) ≤ prod ∧ prod ≤ (2 ^ 62 : Int) := by
          have := a32.le_toInt; have := a32.toInt_lt; have := b32.le_toInt; have := b32.toInt_lt
          have hAbsP : prod.natAbs ≤ 2 ^ 62 := by dsimp only [prod]; rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (show a32.toInt.natAbs ≤ 2 ^ 31 by omega) (show b32.toInt.natAbs ≤ 2 ^ 31 by omega)) (by decide)
          omega
        have hProdUInt : (prodU : Int) = if prod < 0 then (2 ^ 64 : Int) + prod else prod := by dsimp only [prodU]; simp only [Int.ofNat_eq_natCast, show (1 <<< 64 : Nat) = 2 ^ 64 by decide]; split <;> omega
        have hLo : (BitVec.ofNat 64 prodU &&& X86.opSizeMask .D32) = lo32.zeroExtend 64 := by
          rw [← cert_ofIntMul32 a32 b32]; simp only [X86.opSizeMask]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          have : (prodU : Int) % (2 ^ 64 : Int) = prod % (2 ^ 64 : Int) := by rw [hProdUInt]; split <;> omega
          rw [show prodU % 2 ^ 64 = (prod % (2 ^ 64 : Int)).toNat by omega]; rfl
        have hHi : (BitVec.ofNat 64 (prodU >>> 32) &&& X86.opSizeMask .D32).truncate 32 = hi32 := by
          simp only [X86.opSizeMask, hi32, evalBinOp, W.bits, Nat.shiftRight_eq_div_pow]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofInt, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : prodU / 2 ^ 32 < 2 ^ 64)]
          have hEdiv : ((prodU / 2 ^ 32 : Nat) : Int) % (2 ^ 32 : Int) = (prod / (2 ^ 32 : Int)) % (2 ^ 32 : Int) := by rw [Int.natCast_ediv, hProdUInt]; split <;> omega
          have hnn : 0 ≤ (prod / (2 ^ 32 : Int)) % (2 ^ 32 : Int) := Int.emod_nonneg _ (by decide)
          have hCast : (((prodU / 2 ^ 32) % 2 ^ 32 : Nat) : Int) = ((prodU / 2 ^ 32 : Nat) : Int) % (2 ^ 32 : Int) := by rw [Int.natCast_emod]; rfl
          dsimp only [prod] at hEdiv hnn; omega
        have hOvfEq : (a32.toInt * b32.toInt != lo32.toInt) = ovf := by have h1 := cert_mulSOvf32 a32 b32; rw [cert_sInt_D32, cert_sInt_D32, cert_ofIntMul32, cert_sInt_D32] at h1; exact h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeReg32, X86.OpSize.bits, show ∀ r, s.regs.get r = rb.readReg64 r from fun r => by rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl,
          show (rb.readReg64 .rax).truncate 32 = a32 from rfl, show (rb.readReg64 sR).truncate 32 = b32 from rfl, cert_sInt_D32,
          show (if a32.toInt * b32.toInt < 0 then (Int.ofNat (1 <<< (2 * 32)) + a32.toInt * b32.toInt).toNat else (a32.toInt * b32.toInt).toNat) = prodU from rfl,
          hLo, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide) lo32, hHi, hOvfEq, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, lo32, hi32, ovf])
        subst hRb; simp [X86Regs.ofState]
      · rename_i sR; split_step; rename_i vA vS hA hS; unpack_step
        refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
        have hVA := cert_lookup_gpr hag hA; have hVS := cert_lookup_gpr hag hS
        let a64 := rb.readReg64 .rax; let b64 := rb.readReg64 sR; let lo64 := a64 * b64; let hi64 := evalBinOp .mulhS .w64 a64 b64; let ovf := evalOvfPred .mulS .w64 a64 b64
        refine ⟨((rb.writeReg64 .rax lo64).writeReg64 .rdx hi64).setRFlags { rb.rflags with cf := ovf, of := ovf }, 0#16, X86.mulUndefFlags, fun s hRun hRipS hRb => ?_, fun rbF hAg =>
          ⟨[.bool ovf, .int .w64 hi64, .int .w64 lo64] ++ env,
           by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVA, hVS, evalCorePureOp, evalBinOp, argAt, Val.asInt, cert_wpOps_nil, a64, b64, lo64, hi64, ovf]; exact X86.Entails.rfl,
           cert_envAgrees_rax_rdx_cf_of hag rfl hAg rfl rfl rfl rfl⟩⟩
        let prod : Int := a64.toInt * b64.toInt; let prodU : Nat := if prod < 0 then (Int.ofNat (1 <<< 128) + prod).toNat else prod.toNat
        have hProdRange : -(2 ^ 126 : Int) ≤ prod ∧ prod ≤ (2 ^ 126 : Int) := by
          have := a64.le_toInt; have := a64.toInt_lt; have := b64.le_toInt; have := b64.toInt_lt
          have hAbsP : prod.natAbs ≤ 2 ^ 126 := by dsimp only [prod]; rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (show a64.toInt.natAbs ≤ 2 ^ 63 by omega) (show b64.toInt.natAbs ≤ 2 ^ 63 by omega)) (by decide)
          omega
        have hProdUInt : (prodU : Int) = if prod < 0 then (2 ^ 128 : Int) + prod else prod := by dsimp only [prodU]; simp only [Int.ofNat_eq_natCast, show (1 <<< 128 : Nat) = 2 ^ 128 by decide]; split <;> omega
        have hLo : BitVec.ofNat 64 prodU &&& X86.opSizeMask .Q64 = lo64 := by
          dsimp only [lo64]; rw [X86.opSizeMask, cert_and_mask64, ← cert_ofIntMul64 a64 b64]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          have : (prodU : Int) % (2 ^ 64 : Int) = prod % (2 ^ 64 : Int) := by rw [hProdUInt]; split <;> omega
          omega
        have hHi : BitVec.ofNat 64 (prodU >>> 64) &&& X86.opSizeMask .Q64 = hi64 := by
          rw [X86.opSizeMask, cert_and_mask64, Nat.shiftRight_eq_div_pow]; simp only [hi64, evalBinOp, W.bits]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          have hEdiv : ((prodU / 2 ^ 64 : Nat) : Int) % (2 ^ 64 : Int) = (prod / (2 ^ 64 : Int)) % (2 ^ 64 : Int) := by rw [Int.natCast_ediv, hProdUInt]; split <;> omega
          have hnn : 0 ≤ (prod / (2 ^ 64 : Int)) % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
          have hCast : (((prodU / 2 ^ 64) % 2 ^ 64 : Nat) : Int) = ((prodU / 2 ^ 64 : Nat) : Int) % (2 ^ 64 : Int) := by rw [Int.natCast_emod]; rfl
          dsimp only [prod] at hEdiv hnn; omega
        have hOvfEq : (a64.toInt * b64.toInt != lo64.toInt) = ovf := by have h1 := cert_mulSOvf64 a64 b64; rw [cert_sInt_Q64, cert_sInt_Q64, X86.opSizeMask, cert_and_mask64, cert_ofIntMul64, cert_sInt_Q64] at h1; exact h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand, X86.CpuState.readRegSize, X86.OpSize.bits,
          show s.readReg64 .rax = a64 by dsimp only [a64]; rw [← hRb]; rfl, show s.readReg64 sR = b64 by dsimp only [b64]; rw [← hRb]; rfl, show s.rflags = rb.rflags by rw [← hRb]; rfl, cert_sInt_Q64,
          show (if a64.toInt * b64.toInt < 0 then (Int.ofNat (1 <<< (2 * 64)) + a64.toInt * b64.toInt).toNat else (a64.toInt * b64.toInt).toNat) = prodU from rfl,
          hLo, hHi, hOvfEq, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, lo64, hi64, ovf])
        subst hRb; simp [X86Regs.ofState]
      · -- div D32 reg
        rename_i sR; split_step; split_step; rename_i vD vA vS hD hA hS; unpack_step
        intro rb env k _; refine l1_start fun hag => ?_
        have hVD := cert_lookup_gpr hag hD; have hVA := cert_lookup_gpr hag hA; have hVS := cert_lookup_gpr hag hS
        let rdx32 := (rb.readReg64 .rdx).truncate 32; let rax32 := (rb.readReg64 .rax).truncate 32
        let src32 := (rb.readReg64 sR).truncate 32
        rw [show ([.pure (.trunc .w64 .w32) [vS]] ++ div32CoreOps (vD + 1) (vA + 1) 0) =
            .pure (.trunc .w64 .w32) [vS] :: div32CoreOps (vD + 1) (vA + 1) 0 from rfl,
          cert_wpOps_pure_cons ctx _ _ _ _ _ rfl]
        simp only [envGetList, List.map, hVS, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
          Option.getD_some, Val.asInt, ↓reduceDIte]
        obtain ⟨xs, hXsLen, hGetQ, hGetR, hEnt⟩ := cert_wpOps_div32CoreOps ctx
          (vRdx := vD + 1) (vRax := vA + 1) (vSrc32 := 0) (env := .int .w32 src32 :: env) (k := k)
          (rdx64 := rb.readReg64 .rdx) (rax64 := rb.readReg64 .rax) (src32 := src32) (by simpa using hVD) (by simpa using hVA) rfl
        refine X86.Reaches.mono_pre
          (P' := ⌜src32 ≠ 0#32 ∧ rdx32.ult src32 = true⌝ ∗
            (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ k (xs ++ .int .w32 src32 :: env)))
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hEnt))) (by sep_perm)) ?_
        refine X86.Reaches.pure_left fun ⟨hNe, hUlt⟩ => ?_
        rcases cert_div32_arith rdx32 rax32 src32 hNe hUlt with ⟨hSrcZNe, hQuotLt, hQEq, hREq⟩
        let dividendBv : BitVec 64 := (rdx32.zeroExtend 64 <<< 32) ||| rax32.zeroExtend 64
        let divBv : BitVec 64 := src32.zeroExtend 64
        let rb' := (rb.writeReg64 .rax (dividendBv / divBv)).writeReg64 .rdx (dividendBv % divBv)
        refine X86.Reaches.mono_pre (P' := X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ k (xs ++ .int .w32 src32 :: env)) (by sep_perm)
          (reaches_lift_undef
            (X86.Reaches.step_pure (rb := rb) (rb' := rb') (ug := 0#16) (uf := X86.RFlagsMask.all)
              hext hpos hle15 hdec fun s hRun hRipS hRb => by
                have hRegGet : ∀ r, s.regs.get r = rb.readReg64 r := fun r => by rw [← hRb]; rfl
                have hNotGe : ¬ ((rdx32.zeroExtend 64).toNat <<< 32 ||| (rax32.zeroExtend 64).toNat) / (src32.zeroExtend 64).toNat ≥ 1 <<< 32 := by omega
                (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMulDiv, X86.readRmOperand,
                  X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.CpuState.writeReg32, X86.OpSize.bits, hRegGet,
                  show (rb.readReg64 .rdx).truncate 32 = rdx32 from rfl, show (rb.readReg64 .rax).truncate 32 = rax32 from rfl,
                  show (rb.readReg64 sR).truncate 32 = src32 from rfl, beq_eq_false_iff_ne.mpr hSrcZNe,
                  Bool.false_eq_true, ↓reduceIte, hNotGe, hQEq, hREq, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip,
                  X86Regs.writeReg64, rb', dividendBv, divBv])
                subst hRb; simp [X86Regs.ofState])
            (fun rbF hAg => ⟨(xs ++ [.int .w32 src32]) ++ env, by rw [List.append_assoc]; exact X86.Entails.rfl,
              cert_envAgrees_rax_rdx_allFlags hag (by simp [hXsLen]) hAg
                (by rw [List.append_assoc]; exact hGetQ) (by rw [List.append_assoc]; exact hGetR), rfl⟩))
      · -- div D32 mem
        rename_i addr; split_step; split_step; rename_i vD vA aOps nA hD hA hAddr; unpack_step
        exact cert_l1_div32_mem ctx hext hpos hle15 hdec hD hA fun rb env k rest hG hag => by
          obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx (rest := rest) (k := k) hag hG hAddr
          exact ⟨addrEff rb addr, xsA, hXsALen, hWpA, fun s _ hRb => by
            rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]⟩
      · -- div Q64 reg (existing `l1_rule_div_reg64`)
        cases hlm : ctx.lm with
        | traced =>
          rw [hlm, show (LeakModel.traced != LeakModel.erased) = true from rfl] at hStep
          simp at hStep
        | erased =>
          rw [hlm, show (LeakModel.erased != LeakModel.erased) = false from rfl] at hStep
          simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          split_step; rename_i vD vA vS hD hA hS; unpack_step
          rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]
          intro rb env k _
          exact X86.Reaches.conseq (X86.Entails.refl _)
            (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
              X86.sepConj_mono_left _ (X86.pure_elim fun h => X86.pure_intro h.1)))
            (l1_rule_div_reg64 ctx hlm hext hpos hle15 hdec hD hA hS rb env k trivial)
  | signExt op =>
      cases op with
      | cdqe =>
          dsimp only at hStep
          split_step; rename_i vA hA; unpack_step
          rw [SymLocs.toMap_set, SymLocs.toMap_shift]
          exact cert_stepSim_to_guard (l1_rule_cdqe ctx hext hpos hle15 hdec hA)
      | cdq =>
          dsimp only at hStep
          split_step; rename_i vA hA; unpack_step
          rw [SymLocs.toMap_set, SymLocs.toMap_shift]
          exact cert_stepSim_to_guard (l1_rule_cdq ctx hext hpos hle15 hdec hA)
      | cqo =>
          dsimp only at hStep
          split_step; rename_i vA hA; unpack_step
          rw [SymLocs.toMap_set, SymLocs.toMap_shift]
          exact cert_stepSim_to_guard (l1_rule_cqo ctx hext hpos hle15 hdec hA)
      | cbw | cwde | cwd => simp at hStep
  | _ => simp at hStep
public theorem cert_read128_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 16)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read128 addr = AsmCore.word128OfBytesLE memBs 0 := by
  have hLo := cert_read64_of_memBs (m := m) (addr := addr) (memBs := memBs.take 8)
    (by simp [hlen])
    (fun i hi => by
      have hi' : i < memBs.length := by simp [hlen] at hi; omega
      simpa [List.getElem_take] using hread i hi')
  have hHi := cert_read64_of_memBs (m := m) (addr := addr + 8#64) (memBs := memBs.drop 8)
    (by simp [hlen])
    (fun i hi => by
      have hi' : 8 + i < memBs.length := by simp [hlen] at hi; omega
      have hA : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hA, hread (8 + i) hi', List.getElem_drop])
  simp only [AsmCore.Mem.read128, AsmCore.word128OfBytesLE, hLo, hHi]
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  cases rest with
  | cons _ _ => simp at hlen
  | nil => rfl
public theorem cert_envAgrees_xmm {m : SymLocs} {rb : X86Regs} {env xs : List Val}
    {n : Nat} {dst : XmmReg} {v : BitVec 128}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hHead : envGet (xs ++ env) 0 = .v128 v) :
    x86EnvAgrees ((m.shift n).set (.xmm dst) 0).toMap (xs ++ env) (rb.writeXmm dst v) := by
  have hSetEq : ((m.shift n).set (.xmm dst) 0) = ((m.shift n).killAll []).setMany [(.xmm dst, 0)] := rfl
  rw [hSetEq]
  refine cert_envAgrees_killAll_setMany (ks := []) hag hlen ?_ ?_
  · intro l v' hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    simpa [x86LocEnv, cert_readXmm_writeXmm_self] using hHead
  · intro l hNotU _
    cases l with
    | gpr _ => rfl
    | flag f => cases f <;> rfl
    | xmm x =>
        have hNe : x ≠ dst := by intro heq; subst heq; simp at hNotU
        simp [x86LocEnv, cert_readXmm_writeXmm_ne hNe]
    | ymmHi _ => rfl

private theorem cert_l1_sib_align16_load_xmm (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m : SymLocs} {rspAllocaOff? : Option Int} {addr : X86.MemAddr}
    {aOps tailOps : List Op} {nA nTail : Nat} {dst : XmmReg}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hAddr : memAddrOps m rspAllocaOff? addr = some (aOps, nA))
    (hBody : ∀ (rb : X86Regs) (env xsA : List Val) (k : List Val → X86.SepProp)
      (memBs : List (BitVec 8)) (eff : BitVec 64),
      addr.seg = .none → addr.ripRel = false → addr.addr32 = false →
      eff = (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
        (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) + addr.disp →
      (eff &&& 15#64) = 0#64 →
      x86EnvAgrees m.toMap env rb → xsA.length + 1 = nA → memBs.length = 16 →
      let v128 := AsmCore.word128OfBytesLE memBs 0
      let envPost := .v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
        .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)
      ∃ (vOut : BitVec 128) (xsT : List Val),
        xsT.length = nTail ∧
        envGet (xsT ++ envPost) 0 = .v128 vOut ∧
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          s.mem.canRead eff 16 = true → s.mem.read128 eff = v128 →
          let res := X86.execInstPure inst bs.length s
          res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
          X86Regs.ofState res.state = rb.writeXmm dst vOut ∧ res.state.mem = s.mem ∧
          res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
          res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none) ∧
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps envPost k ⊢
          k (xsT ++ envPost)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap ((m.shift (nA + 5 + nTail)).set (.xmm dst) 0).toMap
      (aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
        .assert 0, .load .w128 4] ++ tailOps) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
  let eff : BitVec 64 :=
    (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
    (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) + addr.disp
  rw [List.append_assoc, hWpA]
  simp only [List.cons_append, cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv,
    envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, ↓reduceDIte]
  refine X86.Reaches.mono_pre (P' := ⌜((eff &&& 15#64) == 0#64) = true⌝ ∗
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load .w128 4 :: tailOps)
          (.bool ((eff &&& 15#64) == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
            .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k)) (by
    change (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
      (⌜((eff &&& 15#64) == 0#64) = true⌝ ∗
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load .w128 4 :: tailOps)
          (.bool ((eff &&& 15#64) == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
            .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k)) ⊢ _
    sep_perm) ?_
  refine X86.Reaches.pure_left fun hAlign => ?_
  have hAl0 : (eff &&& 15#64) = 0#64 := beq_iff_eq.mp hAlign
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
  refine X86.Reaches.mono_pre X86.Entails.rfl (reaches_lift_load fun dq memBs hMemLen => ?_)
  have hLen16 : memBs.length = 16 := by simpa [MemW.bytes] using hMemLen
  obtain ⟨vOut, xsT, hXsTLen, hHead, hEval, hTailWp⟩ :=
    hBody rb env xsA k memBs eff hSeg hRip hA32 rfl hAl0 hag hXsALen hLen16
  let v128 := AsmCore.word128OfBytesLE memBs 0
  let envPost := Val.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
    .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm dst vOut, xsT ++ envPost, ?_, ?_, ?_, rfl⟩
  · exact cert_reaches_strip_agreeExcept
      (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length) (q := dq) (rb := rb)
        (rb' := rb.writeXmm dst vOut) hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun s hRun hRipS hRb hCan hRead =>
          hEval s hRun hRipS hRb (by simpa [hLen16] using hCan) (cert_read128_of_memBs hLen16 hRead))
  · simpa only [Val.decodeLE, hAlign, v128, envPost] using hTailWp
  · have hEnvEq : xsT ++ envPost =
        (xsT ++ [.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64),
          .int .w64 15#64, .int .w64 eff] ++ xsA) ++ env := by simp [envPost, List.append_assoc]
    rw [hEnvEq]
    exact cert_envAgrees_xmm hag (by simp [hXsTLen, hXsALen]; omega) (by simpa [hEnvEq] using hHead)

/-- Shared soundness for `[lock] cmpxchg [addr], src` across all widths (`B8`/`W16`/`D32`/`Q64`),
    parameterized by address evaluation so both SIB and RIP-relative forms share one proof. -/
public theorem stepCmpxchgAddrOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr} {sz : OpSize}
    {addr : X86.MemAddr} {src : X86.RmOperand} {srcReg : Reg64}
    {m mNext : SymLocs} {guard : X86Regs → List Val → Prop}
    {aOps : List Op} {nA nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEvalEq : ∀ s : X86.State,
      X86.execInstPure inst bs.length s = X86.evalCmpxchg sz (.mem addr) src bs.length s)
    (hRmSrc : rmRegOfSize? sz src = some srcReg)
    (hEvalAddr : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (rest : List Op),
      guard rb env → x86EnvAgrees m.toMap env rb →
      ∃ (eff : BitVec 64) (xsA : List Val),
        xsA.length + 1 = nA ∧
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 eff :: (xsA ++ env)) k ∧
        (∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s addr bs.length = eff))
    (hStep : stepCmpxchgAddrOps? m sz srcReg aOps nA = some (expOps, nPush, mNext))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepCmpxchgAddrOps? at hStep
  cases hLkA : m.lookup (.gpr .rax) with
  | none => simp [hLkA] at hStep
  | some vRax =>
      cases hLkS : m.lookup (.gpr srcReg) with
      | none => simp [hLkA, hLkS] at hStep
      | some vSrc =>
          rw [hLkA, hLkS] at hStep; dsimp only at hStep
          generalize hE : truncGprSizeOps sz (vRax + nA) = eP
          rcases eP with ⟨eOps, nE, vExp⟩
          generalize hD : truncGprSizeOps sz (vSrc + nA + nE) = dP
          rcases dP with ⟨dOps, nD, vDes⟩
          rw [hE, hD] at hStep; dsimp only at hStep
          cases hC : aluCoreOps .sub (opSizeW sz) (vExp + nD + 1) 0 none with
          | none => simp [hC] at hStep
          | some tC =>
              rcases tC with ⟨cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf⟩
              rw [hC] at hStep; dsimp only at hStep
              generalize hW : writeGprSizeOps sz (vRax + nA + nE + nD + 1 + nC) nC = wP
              rcases wP with ⟨wOps, nW, vNewRax64⟩
              rw [hW] at hStep
              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, _, rfl⟩
              let selOp : Op := .pure (.select (.int .w64))
                [vZf + nW, vRax + nA + nE + nD + 1 + nC + nW, vNewRax64]
              rw [show aOps ++ eOps ++ dOps ++ [.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes] ++
                    cOps ++ wOps ++ [selOp] =
                  (aOps ++ eOps ++ dOps) ++
                    (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp])) by
                  simp [List.append_assoc]]
              refine cert_l1_mem_cas ctx (mw := opSizeMemW sz) ?_
              intro rb env k hG hag
              obtain ⟨eff, xsA, hXsALen, hWpA, hEffS⟩ :=
                hEvalAddr rb env k (eOps ++ dOps ++
                  (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp]))) hG hag
              let pfxA : List Val := .int .w64 eff :: xsA
              have hPfxALen : pfxA.length = nA := by simp [pfxA, hXsALen]
              have hVRaxA : envGet (pfxA ++ env) (vRax + nA) = .int .w64 (rb.readReg64 .rax) := by
                rw [← hPfxALen, envGet_append_right]; exact hag (.gpr .rax) vRax hLkA
              have hTE := cert_wpOps_truncGprSizeOps ctx sz (vRax + nA) (rb.readReg64 .rax)
                (rest := dOps ++ (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp])))
                (k := k) hVRaxA
              rw [hE] at hTE; dsimp only at hTE
              rcases hTE with ⟨xsE, hXsELen, hWpE, hGetExp0⟩
              let expW : BitVec (opSizeW sz).bits := (rb.readReg64 .rax).truncate (opSizeW sz).bits
              have hVSrcAE : envGet (xsE ++ pfxA ++ env) (vSrc + nA + nE) = .int .w64 (rb.readReg64 srcReg) := by
                have hL : (xsE ++ pfxA).length = nA + nE := by simp [hXsELen, hPfxALen]; omega
                rw [Nat.add_assoc, ← hL, envGet_append_right]; exact hag (.gpr srcReg) vSrc hLkS
              have hTD := cert_wpOps_truncGprSizeOps ctx sz (vSrc + nA + nE) (rb.readReg64 srcReg)
                (rest := .casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp]))
                (k := k) hVSrcAE
              rw [hD] at hTD; dsimp only at hTD
              rcases hTD with ⟨xsD, hXsDLen, hWpD, hGetDes0⟩
              let desW : BitVec (opSizeW sz).bits := (rb.readReg64 srcReg).truncate (opSizeW sz).bits
              let pfxAED : List Val := xsD ++ xsE ++ pfxA
              have hPfxAEDLen : pfxAED.length = nA + nE + nD := by simp [pfxAED, hXsDLen, hXsELen, hPfxALen]; omega
              have hGetAddr : envGet (pfxAED ++ env) (nE + nD) = .int .w64 eff := by
                have hEq : pfxAED ++ env = (xsD ++ xsE) ++ (.int .w64 eff :: (xsA ++ env)) := by
                  simp [pfxAED, pfxA, List.append_assoc]
                rw [hEq, cert_envGet_append_ge (by simp [hXsDLen, hXsELen]; omega),
                  show nE + nD - (xsD ++ xsE).length = 0 by simp [hXsDLen, hXsELen]; omega]; rfl
              have hGetExp : envGet (pfxAED ++ env) (vExp + nD) = .int (opSizeW sz) expW := by
                have hEq : pfxAED ++ env = xsD ++ (xsE ++ pfxA ++ env) := by simp [pfxAED, List.append_assoc]
                rw [hEq, ← hXsDLen, envGet_append_right]
                simpa [List.append_assoc] using hGetExp0
              refine ⟨eff, .int (opSizeW sz) expW, .int (opSizeW sz) desW, pfxAED, ?_, ?_, hGetExp, ?_,
                fun memBs hMemLen => ?_⟩
              · rw [show (aOps ++ eOps ++ dOps) ++
                      (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp])) =
                    aOps ++ (eOps ++ dOps ++
                      (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp]))) by
                    simp [List.append_assoc],
                  hWpA]
                have hEq1 : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
                    (eOps ++ dOps ++ (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp])))
                    (pfxA ++ env) k =
                    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
                    (dOps ++ (.casAtm (opSizeMemW sz) .seqCst .seqCst (nE + nD) (vExp + nD) vDes :: (cOps ++ wOps ++ [selOp])))
                    (xsE ++ pfxA ++ env) k := by simpa [List.append_assoc] using hWpE
                simpa [pfxA, pfxAED, List.append_assoc] using hEq1.trans hWpD
              · rw [hGetAddr]
              · simpa [pfxAED, List.append_assoc] using hGetDes0
              · obtain ⟨oldW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: pfxAED
                have hPfx2Len : pfx2.length = nA + nE + nD + 1 := by simp [pfx2, hPfxAEDLen]
                have hGetOld0 : envGet (pfx2 ++ env) 0 = .int (opSizeW sz) oldW := by simpa [pfx2] using hValDec
                have hGetExp1 : envGet (pfx2 ++ env) (vExp + nD + 1) = .int (opSizeW sz) expW := by
                  simpa [pfx2, envGet_cons_succ] using hGetExp
                obtain ⟨xsC, hXsCLen, hWpC, _, hCfC, hPfC, hZfC, hSfC, hOfC⟩ :=
                  cert_wpOps_aluCoreOps ctx (op := .sub) (sz := sz) (a := expW) (b := oldW) (cin := false)
                    (rest := wOps ++ [selOp]) (k := k) hC hGetExp1 hGetOld0 (by intro _ h; cases h)
                have hM := cert_evalAlu_core_match .sub sz expW oldW false rb.rflags.df
                dsimp only at hM
                rcases hM with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                have hRaxC : envGet (xsC ++ pfx2 ++ env) (vRax + nA + nE + nD + 1 + nC) = .int .w64 (rb.readReg64 .rax) := by
                  have hL : (xsC ++ pfx2).length = nA + nE + nD + 1 + nC := by simp [hXsCLen, hPfx2Len]; omega
                  rw [show vRax + nA + nE + nD + 1 + nC = vRax + (xsC ++ pfx2).length by rw [hL]; simp only [Nat.add_assoc],
                    envGet_append_right]
                  exact hag (.gpr .rax) vRax hLkA
                have hOldC : envGet (xsC ++ pfx2 ++ env) nC = .int (opSizeW sz) oldW := by
                  rw [List.append_assoc, cert_envGet_append_ge (by omega), show nC - xsC.length = 0 by omega]
                  exact hGetOld0
                have hTW := cert_wpOps_writeGprSizeOps ctx sz (vRax + nA + nE + nD + 1 + nC) nC
                  (rb.readReg64 .rax) oldW (rest := [selOp]) (k := k) hRaxC hOldC
                rw [hW] at hTW; dsimp only at hTW
                rcases hTW with ⟨xsW, hXsWLen, hWpW, hGetNew64⟩
                let flags := (X86.computeSub sz (expW.zeroExtend 64) (oldW.zeroExtend 64) false rb.rflags.df).2
                have hSubZeroIff : (expW - oldW == 0#(opSizeW sz).bits) = (expW == oldW) := by
                  cases hE : (expW == oldW)
                  · have hNe : expW ≠ oldW := beq_eq_false_iff_ne.mp hE
                    refine beq_eq_false_iff_ne.mpr fun h0 => hNe ?_
                    have := congrArg (· + oldW) h0
                    simpa [BitVec.sub_add_cancel] using this
                  · have hEq : expW = oldW := beq_iff_eq.mp hE
                    subst hEq; simp
                have hMatchedIff : decide (Val.decodeLE (opSizeMemW sz) memBs = .int (opSizeW sz) expW) = flags.zf := by
                  rw [hValDec, hmZf]
                  simp only [certAluResW]
                  cases hEq : decide (oldW = expW)
                  · have hNe : oldW ≠ expW := of_decide_eq_false hEq
                    have hNeV : Val.int (opSizeW sz) oldW ≠ Val.int (opSizeW sz) expW :=
                      fun h => hNe (by cases h; rfl)
                    rw [decide_eq_false hNeV, hSubZeroIff, beq_eq_false_iff_ne.mpr (Ne.symm hNe)]
                  · have hE' : oldW = expW := of_decide_eq_true hEq
                    subst hE'; simp
                let newRax64 : BitVec 64 := certRes64 (rb.readReg64 .rax) sz oldW
                let finalRax : BitVec 64 := if flags.zf then rb.readReg64 .rax else newRax64
                let envW := xsW ++ xsC ++ pfx2 ++ env
                have hGetZfW : envGet envW (vZf + nW) = .bool flags.zf := by
                  have hEq : envW = xsW ++ (xsC ++ (pfx2 ++ env)) := by simp [envW, List.append_assoc]
                  rw [hEq, ← hXsWLen, envGet_append_right, hZfC, hmZf]
                have hGetRaxW : envGet envW (vRax + nA + nE + nD + 1 + nC + nW) = .int .w64 (rb.readReg64 .rax) := by
                  have hEq : envW = xsW ++ (xsC ++ pfx2 ++ env) := by simp [envW, List.append_assoc]
                  rw [hEq, ← hXsWLen, envGet_append_right]; exact hRaxC
                have hGetNewW : envGet envW vNewRax64 = .int .w64 newRax64 := by
                  simpa [envW, newRax64, List.append_assoc] using hGetNew64
                refine ⟨(rb.writeReg64 .rax finalRax).setRFlags flags,
                  (.int .w64 finalRax :: xsW ++ xsC ++ pfx2) ++ env, ?_, ?_, ?_⟩
                · have hCommon : ∀ (s : X86.State), s.rip = pc → X86Regs.ofState s = rb →
                      s.mem.canRead eff memBs.length = true → (∀ i (hi : i < memBs.length), s.mem.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
                      X86.evalAddr s addr bs.length = eff ∧
                      X86.readRmOperand s sz (.mem addr) bs.length = .ok (oldW.zeroExtend 64) ∧
                      X86.readRmOperand s sz src bs.length = .ok (desW.zeroExtend 64) ∧
                      s.readRegSize sz .rax = expW.zeroExtend 64 ∧ s.rflags.df = rb.rflags.df := fun s hRipS hRb hCanR hRead => by
                    have hEff := hEffS s hRipS hRb
                    have hRs : X86.readRmOperand s sz src bs.length = .ok (desW.zeroExtend 64) := by
                      simpa [desW, show s.readReg64 srcReg = rb.readReg64 srcReg by rw [← hRb]; rfl] using (cert_rmRegOfSize_spec s (n := bs.length) hRmSrc).1
                    have hAcc : s.readRegSize sz .rax = expW.zeroExtend 64 := by
                      have hRegA : s.regs.get .rax = rb.readReg64 .rax := by rw [← hRb]; rfl
                      cases sz <;> simp [X86.CpuState.readRegSize, X86.CpuState.readReg8, X86.CpuState.readReg16,
                        X86.CpuState.readReg32, X86.CpuState.readReg64, X86.Reg8.lowOfReg64, X86.Reg8.isHigh, X86.Reg8.toReg64,
                        hRegA, expW, opSizeW, W.bits] <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi])
                    exact ⟨hEff, by simp only [X86.readRmOperand, hEff, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead], hRs, hAcc, by rw [← hRb]; rfl⟩
                  rw [hMatchedIff]; cases hZf : flags.zf
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
                      (rb := rb) (rb' := (rb.writeReg64 .rax finalRax).setRFlags flags) hext hpos hle15 hdec rfl (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun s hRun hRipS hRb hCanW hCanR hRead => ?_)
                    obtain ⟨hEff, hRa, hRs, hAcc, hDfS⟩ := hCommon s hRipS hRb hCanR hRead
                    have hCW : s.mem.canWrite eff sz.bytes = true := by rwa [hMemLen, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW
                    have hWrRax : (s.writeRegSize sz .rax (oldW.zeroExtend 64)).regs = s.regs.set .rax newRax64 := by
                      have hRegA : s.readReg64 .rax = rb.readReg64 .rax := by rw [← hRb]; rfl
                      cases sz with
                      | B8 => have hW := (cert_rmRegOfSize_spec s (sz := .B8) (dst := .reg8 (Reg8.lowOfReg64 .rax)) (d := .rax) (n := bs.length) rfl).2 oldW; rw [hRegA] at hW; simp only [X86.writeRmOperand, Except.ok.injEq] at hW; exact congrArg X86.CpuState.regs hW
                      | W16 => have hW := (cert_rmRegOfSize_spec s (sz := .W16) (dst := .reg .rax) (d := .rax) (n := bs.length) rfl).2 oldW; rw [hRegA] at hW; simp only [X86.writeRmOperand, Except.ok.injEq] at hW; exact congrArg X86.CpuState.regs hW
                      | D32 => have hW := (cert_rmRegOfSize_spec s (sz := .D32) (dst := .reg .rax) (d := .rax) (n := bs.length) rfl).2 oldW; rw [hRegA] at hW; simp only [X86.writeRmOperand, Except.ok.injEq] at hW; exact congrArg X86.CpuState.regs hW
                      | Q64 => have hW := (cert_rmRegOfSize_spec s (sz := .Q64) (dst := .reg .rax) (d := .rax) (n := bs.length) rfl).2 oldW; rw [hRegA] at hW; simp only [X86.writeRmOperand, Except.ok.injEq] at hW; exact congrArg X86.CpuState.regs hW
                    have hStateEq : X86.execInstPure inst bs.length s =
                        { state := ((s.writeRegSize sz .rax (oldW.zeroExtend 64)).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length),
                          undefFlags := X86.RFlagsMask.none, undefGpr := 0#16 } := by
                      rw [hEvalEq s]; simp only [X86.evalCmpxchg, hRa, hRs, hAcc, hDfS, hEff, hCW, hRipS]
                      change (if flags.zf then _ else _) = _; simp [hZf, flags]
                    rw [hStateEq]
                    have hMemEq : (((s.writeRegSize sz .rax (oldW.zeroExtend 64)).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length)).mem = s.mem := by cases sz <;> rfl
                    have hRegEq : X86Regs.ofState (((s.writeRegSize sz .rax (oldW.zeroExtend 64)).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length)) =
                        (rb.writeReg64 .rax finalRax).setRFlags flags := by
                      apply X86Regs.ext
                      · simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, X86Regs.writeReg64, hWrRax, finalRax, hZf, ← hRb]
                      · cases sz <;> simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86.CpuState.writeRegSize, X86.CpuState.writeReg8, X86.CpuState.writeReg16, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86Regs.setRFlags, X86Regs.writeReg64, ← hRb]
                      · rfl
                      · cases sz <;> simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86.CpuState.writeRegSize, X86.CpuState.writeReg8, X86.CpuState.writeReg16, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86Regs.setRFlags, X86Regs.writeReg64, ← hRb]
                      · cases sz <;> simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86.CpuState.writeRegSize, X86.CpuState.writeReg8, X86.CpuState.writeReg16, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86Regs.setRFlags, X86Regs.writeReg64, ← hRb]
                    exact ⟨by cases sz <;> exact hRun, rfl, hRegEq, fun _ => by rw [hMemEq], fun _ => by rw [hMemEq],
                      fun i hi => by rw [hMemEq]; exact ⟨canRead_isLazyFree hCanR hi, hRead i hi⟩, fun _ _ => by rw [hMemEq],
                      by cases sz <;> rfl, by cases sz <;> rfl, by cases sz <;> rfl, rfl, rfl⟩
                  · simp only [↓reduceIte]
                    have hLenEq : (Val.encodeLE (opSizeMemW sz) (.int (opSizeW sz) desW)).length = memBs.length := by rw [hMemLen]; exact Val.encodeLE_length (opSizeMemW sz) _
                    have hSmall : (Val.encodeLE (opSizeMemW sz) (.int (opSizeW sz) desW)).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; cases sz <;> decide
                    refine step_mem_write_ptsTo_writeBytes hext hpos hle15 hdec hLenEq hSmall (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun s hRun hRipS hRb hCanW hCanR hRead => ?_
                    obtain ⟨hEff, hRa, hRs, hAcc, hDfS⟩ := hCommon s hRipS hRb hCanR hRead
                    have hWrt := cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff desW
                      (by rw [Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW; exact hCanW)
                    have hRaxId : rb.writeReg64 .rax finalRax = rb := by
                      apply X86Regs.ext <;> simp [X86Regs.writeReg64, finalRax, hZf]
                      exact X86.RegFile.ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
                    have hStateEq : X86.execInstPure inst bs.length s =
                        { state := ((s.setMem (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (.int (opSizeW sz) desW)))).setRFlags flags).setRip (pc + BitVec.ofNat 64 bs.length),
                          undefFlags := X86.RFlagsMask.none, undefGpr := 0#16 } := by
                      rw [hEvalEq s]; simp only [X86.evalCmpxchg, hRa, hRs, hAcc, hDfS, hRipS]
                      change (if flags.zf then _ else _) = _; simp [hZf, flags, X86.writeRmOperand, hEff, hWrt, X86.EvalResult.pure, X86.CpuState.setMem]
                    rw [hStateEq, hRaxId]; subst hRb; simp [X86Regs.ofState, X86Regs.setRFlags, X86.CpuState.setMem, X86.CpuState.setRFlags, X86.CpuState.setRip, hRun]
                · rw [show Val.decodeLE (opSizeMemW sz) memBs :: (pfxAED ++ env) = pfx2 ++ env by simp [pfx2], List.append_assoc, hWpC,
                    ← List.append_assoc, hWpW, show xsW ++ (xsC ++ pfx2 ++ env) = envW by simp [envW, List.append_assoc]]
                  simp only [selOp, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map_cons, List.map_nil,
                    hGetZfW, hGetRaxW, hGetNewW, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, Val.asBool, cert_wpOps_nil]
                  cases hZf : flags.zf <;> simp [finalRax, hZf, envW, Val.ty, List.append_assoc, X86.Entails.rfl]
                · have hSh : ∀ v, envGet ((.int .w64 finalRax :: xsW ++ xsC ++ pfx2) ++ env) (v + nW + 1) = envGet (xsC ++ (pfx2 ++ env)) v := fun v => by
                    rw [show (.int .w64 finalRax :: xsW ++ xsC ++ pfx2) ++ env = (.int .w64 finalRax :: xsW) ++ (xsC ++ (pfx2 ++ env)) by simp [List.append_assoc],
                        show v + nW + 1 = v + (.int .w64 finalRax :: xsW).length by simp [hXsWLen, Nat.add_assoc], envGet_append_right]
                  exact cert_envAgrees_killAf_reg_flags (xs := .int .w64 finalRax :: xsW ++ xsC ++ pfx2) hag
                    (by simp [hXsWLen, hXsCLen, hPfx2Len]; omega) (X86Regs.agreeExcept_refl 0#16 X86.RFlagsMask.none _) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
                    (by rw [hSh]; exact hCfC) (by rw [hSh]; exact hPfC) (by rw [hSh]; exact hZfC)
                    (by rw [hSh]; exact hSfC) (by rw [hSh]; exact hOfC) hmCf hmPf hmZf hmSf hmOf hmDf

set_option maxHeartbeats 800000 in
/-- Soundness of `stepMiscInsn?` (`cmovcc`, `setcc`, `bsr`/`bsf`/`tzcnt`/`lzcnt`/`popcnt`,
    `bitTest`, `movd`/`movq`, `sseMove128`, `sseBitwise`, `ssePackedInt`, `sseShuffle`,
    `sseShiftImm`, `pmovmskb`, `bswap`, `xchg`). -/
public theorem stepMiscInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hStep : stepMiscInsn? ctx.lm m rspAllocaOff? inst = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMiscInsn? at hStep
  cases inst with
  | cmovcc cc sz dst src =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · -- cmovcc D32 reg
        split_step
        rename_i hCond; simp only [Bool.and_eq_true] at hCond
        split_step; rename_i vD vS hD hS; unpack_step
        rw [SymLocs.toMap_set, SymLocs.toMap_shift]
        exact cert_stepSim_to_guard
          (l1_rule_cmovcc_reg32_reg32 ctx hext hpos hle15 hdec (condFlagsOkBool_sound hCond.2) hD hS)
      · -- cmovcc D32 mem
        rename_i addr; split_step; rename_i hCond; simp only [Bool.and_eq_true] at hCond
        split_step; rename_i vD aOps nA hD hAddr; unpack_step
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        refine cert_l1_mem_load_undef ctx (mw := .w32) hext hpos hle15 hdec fun rb env k hG hag => ?_
        have hVD := cert_lookup_gpr hag hD; obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let v32 := AsmCore.word32OfBytesLE memBs 0; let old32 := (rb.readReg64 dst).truncate 32
        let condB := X86.evalCond cc rb.rflags; let res32 := if condB then v32 else old32; let res64 := res32.zeroExtend 64
        refine ⟨rb.writeReg64 dst res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ?_⟩
        · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR32 : s.mem.read32 eff = v32 := cert_read32_of_memBs hMemLen hRead
          have hDD : (OpSize.D32 == OpSize.D32) = true := rfl
          cases hC : X86.evalCond cc rb.rflags <;>
            ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes, Bool.not_true, hDD, Bool.false_eq_true, ↓reduceIte,
               hEff, hCan, hR32, show s.rflags = rb.rflags by rw [← hRb]; rfl, hC, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.readReg32,
               trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, condB, res32, res64, old32, v32])
             try (subst hRb; simp [X86Regs.ofState, X86Regs.readReg64]))
        · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
          let env0 := Val.decodeLE .w32 memBs :: .int .w64 eff :: (xsA ++ env)
          have hL : (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA).length = nA + 1 := by simp only [List.length_cons]; omega
          have hag1 : x86EnvAgrees (m.shift (nA + 1)).toMap env0 rb := by
            rw [SymLocs.toMap_shift, show env0 = (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA) ++ env by rfl, ← hL]; exact x86EnvAgrees_push_list hag _
          let kLen := (condCodeEval cc (m.shift (nA + 1)).toMap).1.length
          let tailOps : List Op := [.pure (.trunc .w64 .w32) [vD + nA + 1 + kLen], .pure (.select (.int .w32)) [(condCodeEval cc (m.shift (nA + 1)).toMap).2 + 1, kLen + 1, 0], .pure (.zext .w32 .w64) [0]]
          obtain ⟨xsC, hXsCLen, hWpC, hGetCond⟩ := wpOps_condCodeEval ctx hag1 (by rw [SymLocs.toMap_shift]; exact cert_condFlagsOk_shift (nA + 1) (condFlagsOkBool_sound hCond.2)) (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps env' k)
          have hVDShift : envGet (xsC ++ env0) (vD + nA + 1 + kLen) = .int .w64 (rb.readReg64 dst) := by
            rw [show xsC ++ env0 = (xsC ++ (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA)) ++ env by simp [env0, List.append_assoc],
              show vD + nA + 1 + kLen = vD + (xsC ++ (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA)).length by rw [List.length_append, hXsCLen, hL]; ac_rfl, envGet_append_right]; exact hVD
          have hV32Shift : envGet (xsC ++ env0) kLen = .int .w32 v32 := by
            rw [cert_envGet_append_ge (by simp [kLen, hXsCLen]), show kLen - xsC.length = 0 by simp [kLen, hXsCLen]]; simp [env0, Val.decodeLE, v32]
          simp only [envGet, List.getD_eq_getElem?_getD] at hVDShift hGetCond hV32Shift
          refine ⟨([.int .w64 res64, .int .w32 res32, .int .w32 old32] ++ xsC ++ (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA)) ++ env, ?_,
            cert_envAgrees_gpr hag (n := nA + 1 + kLen + 3) (xs := [.int .w64 res64, .int .w32 res32, .int .w32 old32] ++ xsC ++ (Val.decodeLE .w32 memBs :: .int .w64 eff :: xsA))
              (by simp only [List.length_append, hXsCLen, hL]; dsimp only [kLen]; simp only [List.length_cons, List.length_nil]; omega) rfl⟩
          rw [cert_wpOps_append, hWpC]
          simp only [tailOps, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, envGet, hVDShift, hGetCond, hV32Shift, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, cert_wpOps_nil]
          cases hC : X86.evalCond cc rb.rflags <;> (simp [hC, condB, res32, res64, old32, Val.ty, env0, List.append_assoc]; exact X86.Entails.rfl)
      · -- cmovcc Q64 reg
        split_step; rename_i hCond; simp only [Bool.and_eq_true] at hCond
        split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
        exact cert_stepSim_to_guard (l1_rule_cmovcc_reg64_reg64 ctx hext hpos hle15 hdec (condFlagsOkBool_sound hCond.2) hD hS)
      · -- cmovcc Q64 mem
        rename_i addr; split_step; rename_i hCond; simp only [Bool.and_eq_true] at hCond
        split_step; rename_i vD aOps nA hD hAddr; unpack_step
        let c := condCodeEval cc (m.shift (nA + 1)).toMap; let kLen := c.1.length
        let tailOps : List Op := [.pure (.select (.int .w64)) [c.2, kLen, vD + nA + 1 + kLen]]
        rw [show aOps ++ [.load .w64 0] ++ c.1 ++ tailOps = aOps ++ (.load .w64 0 :: (c.1 ++ tailOps)) by simp [List.append_assoc]]
        refine cert_l1_mem_load_undef ctx (mw := .w64) hext hpos hle15 hdec fun rb env k hG hag => ?_
        have hVD := cert_lookup_gpr hag hD; obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
        let v64 := AsmCore.word64OfBytesLE memBs 0; let condB := X86.evalCond cc rb.rflags; let res64 := if condB then v64 else rb.readReg64 dst
        refine ⟨rb.writeReg64 dst res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ?_⟩
        · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR64 : s.mem.read64 eff = v64 := cert_read64_of_memBs hMemLen hRead
          have hQD : (OpSize.Q64 == OpSize.D32) = false := rfl
          cases hC : X86.evalCond cc rb.rflags
          · have hId : rb.writeReg64 dst (rb.readReg64 dst) = rb := by cases rb; simp [X86Regs.writeReg64, X86Regs.readReg64, cert_regFile_set_get_self]
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes, Bool.not_true, hQD, Bool.false_eq_true, ↓reduceIte,
              hEff, hCan, hR64, show s.rflags = rb.rflags by rw [← hRb]; rfl, hC, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, condB, res64, hId])
            subst hRb; simp [X86Regs.ofState]
          · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readRmOperand, X86.readOpSize, X86.OpSize.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hEff, hCan, hR64, show s.rflags = rb.rflags by rw [← hRb]; rfl, hC, X86.CpuState.writeRegSize, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64, condB, res64, v64])
            subst hRb; simp [X86Regs.ofState]
        · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
          let env0 := Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ env)
          have hL : (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA).length = nA + 1 := by simp only [List.length_cons]; omega
          have hag1 : x86EnvAgrees (m.shift (nA + 1)).toMap env0 rb := by
            rw [SymLocs.toMap_shift, show env0 = (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA) ++ env by rfl, ← hL]; exact x86EnvAgrees_push_list hag _
          obtain ⟨xsC, hXsCLen, hWpC, hGetCond⟩ := wpOps_condCodeEval ctx hag1 (by rw [SymLocs.toMap_shift]; exact cert_condFlagsOk_shift (nA + 1) (condFlagsOkBool_sound hCond.2)) (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps env' k)
          have hVDShift : envGet (xsC ++ env0) (vD + nA + 1 + kLen) = .int .w64 (rb.readReg64 dst) := by
            rw [show xsC ++ env0 = (xsC ++ (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA)) ++ env by simp [env0, List.append_assoc],
              show vD + nA + 1 + kLen = vD + (xsC ++ (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA)).length by rw [List.length_append, hXsCLen, hL]; ac_rfl, envGet_append_right]; exact hVD
          have hV64Shift : envGet (xsC ++ env0) kLen = .int .w64 v64 := by
            rw [cert_envGet_append_ge (by simp [kLen, c, hXsCLen]), show kLen - xsC.length = 0 by simp [kLen, c, hXsCLen]]; simp [env0, Val.decodeLE, v64]
          simp only [envGet, List.getD_eq_getElem?_getD] at hVDShift hGetCond hV64Shift
          refine ⟨([.int .w64 res64] ++ xsC ++ (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA)) ++ env, ?_,
            cert_envAgrees_gpr hag (n := nA + 1 + kLen + 1) (xs := [.int .w64 res64] ++ xsC ++ (Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA))
              (by simp only [List.length_append, hXsCLen, hL]; dsimp only [kLen, c]; simp only [List.length_cons, List.length_nil]; omega) rfl⟩
          rw [cert_wpOps_append, hWpC]
          simp only [tailOps, c, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, envGet, hVDShift, hGetCond, hV64Shift, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool, cert_wpOps_nil]
          cases hC : X86.evalCond cc rb.rflags <;> (simp [hC, condB, res64, Val.ty, env0, List.append_assoc]; exact X86.Entails.rfl)
  | setcc cc dst =>
      cases dst with
      | reg _ => simp at hStep
      | reg8 dst8 =>
          dsimp only at hStep; split_step; rename_i hCond; simp only [Bool.and_eq_true] at hCond
          cases hLk : m.lookup (.gpr dst8.toReg64) with
          | some vB =>
              simp only [hLk, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
              rw [SymLocs.toMap_set, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_setcc_reg8 ctx hext hpos hle15 hdec (condFlagsOkBool_sound hCond.2) hLk)
          | none =>
              simp only [hLk, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
              let m1 := (m.shift 1).set (.gpr dst8.toReg64) 0
              have hCond1 : condFlagsOk cc m1.toMap := by
                have hSh := cert_condFlagsOk_shift (cc := cc) 1 (condFlagsOkBool_sound hCond.2); rw [← SymLocs.toMap_shift] at hSh
                have hSame : ∀ f : X86Flag, m1.toMap (.flag f) = (m.shift 1).toMap (.flag f) := fun f => by simp [m1, SymLocs.toMap_set, setLocMap]
                cases cc <;> simp_all [condFlagsOk]
              have hInner := l1_rule_setcc_reg8 ctx (vBase := 0) hext hpos hle15 hdec hCond1 (by simp [m1, SymLocs.toMap_set, setLocMap])
              rw [SymLocs.toMap_set, SymLocs.toMap_shift]; intro rb env k _; refine l1_start fun hag => ?_
              have hAg1 : x86EnvAgrees m1.toMap (.int .w64 (rb.readReg64 dst8.toReg64) :: env) rb := fun l v hl => by
                simp only [m1, SymLocs.toMap_set, setLocMap] at hl
                by_cases hEq : l = .gpr dst8.toReg64
                · subst hEq; simp only [↓reduceIte, Option.some.injEq] at hl; subst hl; rfl
                · simp only [hEq, ↓reduceIte, SymLocs.toMap_shift, shiftLocMap] at hl
                  cases h0 : m.toMap l with | none => simp [h0] at hl | some v0 => rw [h0] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl; exact hag l v0 h0
              have hPeel : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef (.int .w64) :: setccReg8Ops cc dst8 m1.toMap 0) env k ⊢
                  wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (setccReg8Ops cc dst8 m1.toMap 0) (.int .w64 (rb.readReg64 dst8.toReg64) :: env) k := by
                simp only [wpOps, wpOp]
                exact X86.Entails.trans (X86.sepForall_elim _ (.int .w64 (rb.readReg64 dst8.toReg64)))
                  (X86.Entails.trans (X86.pure_sepConj_intro_left (φ := Val.ty (.int .w64 (rb.readReg64 dst8.toReg64)) = .int .w64) rfl X86.Entails.rfl) (X86.sepImp_mp_symm _ _))
              exact X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hPeel)))
                (X86.Entails.trans (X86.pure_sepConj_intro_left hAg1 X86.Entails.rfl) (by simp only [x86EnvMatch]; sep_perm)))
                (hInner rb (.int .w64 (rb.readReg64 dst8.toReg64) :: env) k trivial)
      | mem addr =>
          dsimp only at hStep; split_step; rename_i hCond; split_step; rename_i aOps nA hAddr; unpack_step
          let c := condCodeEval cc (m.shift nA).toMap; let kLen := c.1.length
          let tailOps : List Op := [.pure (.const .w8 1#8) [], .pure (.const .w8 0#8) [], .pure (.select (.int .w8)) [c.2 + 2, 1, 0]]
          rw [show aOps ++ c.1 ++ [.pure (.const .w8 1#8) [], .pure (.const .w8 0#8) [], .pure (.select (.int .w8)) [c.2 + 2, 1, 0], .store .w8 (kLen + 3) 0] =
              aOps ++ ((c.1 ++ tailOps) ++ [.store .w8 (kLen + 3) 0]) by simp [tailOps, List.append_assoc]]
          have hPre := cert_l1_sib_store ctx (mw := .w8) (pre := c.1 ++ tailOps) (vAddr := kLen + 3) (vVal := 0) hext hpos hle15 hdec hAddr
          simp only [tailOps, List.length_append, List.length_cons, List.length_nil] at hPre; rw [show nA + kLen + 3 = kLen + 3 + nA by omega]
          refine hPre fun rb env xsA k hSeg hRip hA32 hag hXsALen => ?_
          let eff := addrEff rb addr
          have hagA : x86EnvAgrees (m.shift nA).toMap (.int .w64 eff :: (xsA ++ env)) rb := by
            rw [SymLocs.toMap_shift, show .int .w64 eff :: (xsA ++ env) = (.int .w64 eff :: xsA) ++ env by rfl, ← show (.int .w64 eff :: xsA).length = nA by simp [hXsALen]]; exact x86EnvAgrees_push_list hag _
          obtain ⟨xsC, hXsCLen, hWpC, hGetCond⟩ := wpOps_condCodeEval ctx hagA (by rw [SymLocs.toMap_shift]; exact cert_condFlagsOk_shift nA (condFlagsOkBool_sound hCond))
            (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (tailOps ++ [.store .w8 (kLen + 3) 0]) env' k)
          let condB := X86.evalCond cc rb.rflags; let res8 : BitVec 8 := if condB then 1#8 else 0#8
          refine ⟨([.int .w8 res8, .int .w8 0#8, .int .w8 1#8] ++ xsC ++ [.int .w64 eff]) ++ xsA, .int .w8 res8, ?_, by simp [c, hXsCLen, hXsALen]; omega, fun s hRun hRipS hRb hCan => ?_⟩
          · rw [List.append_assoc, cert_wpOps_append, hWpC]
            have hAddrGet0 : (xsC ++ (.int .w64 eff :: (xsA ++ env)))[kLen]?.getD (.int .w64 0#64) = .int .w64 eff := by
              dsimp only [kLen, c]; rw [← hXsCLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            simp only [envGet, List.getD_eq_getElem?_getD] at hGetCond
            simp only [tailOps, c, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, envGet, hGetCond, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool]
            cases hC : X86.evalCond cc rb.rflags <;> (simp [hC, condB, res8, Val.ty, wpOps, wpOp, envGet, List.getD_eq_getElem?_getD, hAddrGet0, Val.as64, List.cons_append, List.append_assoc, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl)
          · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            subst hRb; simp only [X86Regs.ofState, MemW.bytes] at hCan
            cases hC : X86.evalCond cc s.rflags <;>
              (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand, X86.writeOpSize, hEff, hCan, hC, cert_writeBytes_eq_writeOpSize hCan, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, hRun, hRipS, condB, res8, eff])
  | bsr sz dst src =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsr_reg16 ctx hlm hext hpos hle15 hdec hD hS)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsr_reg32 ctx hlm hext hpos hle15 hdec hD hS)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsr_reg64 ctx hlm hext hpos hle15 hdec hD hS)
  | bsf sz dst src =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsf_reg16 ctx hlm hext hpos hle15 hdec hD hS)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsf_reg32 ctx hlm hext hpos hle15 hdec hD hS)
      · split_step; rename_i hLm; have hlm : ctx.lm = .erased := by cases h : ctx.lm <;> first | rfl | (rw [h] at hLm; exact absurd rfl hLm)
        split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bsf_reg64_pure ctx hlm hext hpos hle15 hdec hD hS)
  | tzcnt sz dst src =>
      cases sz <;> cases src <;> dsimp only at hStep <;> try (cases hStep)
      · rename_i sR; split_step; split_step; split_step; rename_i vS hS; unpack_step
        refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
        have hVS := cert_lookup_gpr hag hS
        let v32 := (rb.readReg64 sR).truncate 32
        by_cases hZero : v32 = 0#32
        · have hFalse : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
              [.pure (.trunc .w64 .w32) [vS], .pure (.const .w32 0#32) [], .pure (.cmp .ne .w32) [1, 0],
               .assert 0, .pure (.un .ctz .w32) [2], .pure (.zext .w32 .w64) [0]] env k ⊢ ⌜False⌝ := by
            simp only [envGetList, List.map, hVS, evalCorePureOp,
              argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Val.asInt, evalCmpPred, ↓reduceDIte, show (rb.readReg64 sR).truncate 32 = 0#32 from hZero,
              bne_self_eq_false, wpOps, wpOp, envGet, Val.asBool]
            exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim fun h : false = true => False.elim (Bool.noConfusion h))
          exact X86.Reaches.mono_pre
            (X86.Entails.trans (by sep_perm : _ ⊢ (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)))
              (X86.sepConj_mono_left _ hFalse))
            (X86.Reaches.pure_left False.elim)
        · let cntN := bvCtz v32; let cnt32 := BitVec.ofNat 32 cntN; let cnt64 := cnt32.zeroExtend 64
          have hBits : ∀ j, j < 32 → (v32.zeroExtend 64).getLsbD j = v32.getLsbD j :=
            fun j hj => by simp [BitVec.zeroExtend, hj, show j < 64 by omega]
          have hNeNone : X86.lowestSetBitAux (v32.zeroExtend 64) 32 32 ≠ none :=
            cert_lowestSetBitAux_ne_none hBits hZero
          obtain ⟨idx, hAux⟩ : ∃ idx, X86.lowestSetBitAux (v32.zeroExtend 64) 32 32 = some idx :=
            Option.ne_none_iff_exists'.mp hNeNone
          have hIdxEq : idx = cntN := by
            have h := cert_bvCtz_go_eq v32 (v32.zeroExtend 64) hBits 32 (Nat.le_refl _)
            rw [hAux] at h; exact h.symm
          have hStepR : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
                ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.all (rb.writeReg64 dst cnt64) rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
            refine X86.Reaches.step_pure_agree hext hpos hle15 hdec fun s hRun hRipS hRb => ?_
            have hRead : X86.readRmOperand s .D32 (.reg sR) bs.length = .ok (v32.zeroExtend 64) := by
              simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, show s.regs.get sR = rb.readReg64 sR by rw [← hRb]; rfl, v32]
            have hAgOf : ∀ (res : X86.EvalResult _ _) (s' : X86.State),
                res.state.regs = (rb.writeReg64 dst cnt64).regs →
                res.state.xmms = rb.xmms →
                res.state.rflags.df = rb.rflags.df →
                res.state.mxcsr = rb.mxcsr →
                res.state.vecHi = rb.vecHi →
                res.undefGpr = 0#16 →
                res.undefGprHi32 = 0#16 →
                res.Agrees s' →
                X86Regs.agreeExcept 0#16 X86.RFlagsMask.all (rb.writeReg64 dst cnt64) (X86Regs.ofState s') := by
              intro res s' hRegs hXmms hDf hMx hVecHi hUg hUgHi ⟨hagGpr, hagXmm, hagVecHi, _, _, hagFlg, hagMx, _, _, _, _, _, _⟩
              refine ⟨by rw [← hUg, ← hRegs]; rw [hUgHi] at hagGpr; exact X86.RegFile.agreeExcept_of_agreeExceptMask_zero hagGpr,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagXmm.trans hXmms,
                      ⟨by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all],
                       by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all],
                       by simpa [X86Regs.ofState, X86Regs.writeReg64] using hDf.symm.trans hagFlg.2.2.2.2.2.2⟩,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagMx.trans hMx,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagVecHi.trans hVecHi⟩
            have hRegsEq : s.regs.set dst (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx))) = (rb.writeReg64 dst cnt64).regs := by
              subst hRb; simp [X86Regs.ofState, X86Regs.writeReg64, hIdxEq, cnt64, cnt32, BitVec.truncate]
            cases hBmi : s.cpu.bmi1
            · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hBmi, Bool.false_eq_true, ↓reduceIte,
                X86.evalBitScan, hRead, X86.OpSize.bits, hAux, X86.CpuState.setRip, X86.CpuState.setRFlags,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hRun, hRipS])
              exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
                fun s' hag' => hAgOf _ s' hRegsEq (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) rfl rfl hag'⟩
            · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hBmi, Bool.false_eq_true, ↓reduceIte,
                X86.evalBitCount, hRead, X86.OpSize.bits, hAux, X86.CpuState.setRip, X86.CpuState.setRFlags,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hRun, hRipS])
              exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
                fun s' hag' => hAgOf _ s' hRegsEq (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) rfl rfl hag'⟩
          have hWp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
              [.pure (.trunc .w64 .w32) [vS], .pure (.const .w32 0#32) [], .pure (.cmp .ne .w32) [1, 0],
               .assert 0, .pure (.un .ctz .w32) [2], .pure (.zext .w32 .w64) [0]] env k ⊢
              k ([.int .w64 cnt64, .int .w32 cnt32, .bool true, .int .w32 0#32, .int .w32 v32] ++ env) := by
            have hNeB : (v32 != 0#32) = true := bne_iff_ne.mpr hZero
            simp only [envGetList, List.map, hVS, evalCorePureOp,
              argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Val.asInt, evalCmpPred, ↓reduceDIte, show (rb.readReg64 sR).truncate 32 = v32 from rfl,
              hNeB, wpOps, wpOp, envGet, Val.asBool, evalUnOp]
            exact X86.sepConj_elim_right _ _
          exact reaches_lift_undef hStepR fun rbF hAg =>
            ⟨[.int .w64 cnt64, .int .w32 cnt32, .bool true, .int .w32 0#32, .int .w32 v32] ++ env, hWp,
             cert_envAgrees_killAllFlags_gpr hag (n := 5) (res64 := cnt64) rfl rfl
               (by simpa [X86Regs.readReg64, X86Regs.writeReg64] using cert_ag_gpr hAg dst (by simp))
               (fun r hr => (cert_ag_gpr hAg r (by simp)).trans (cert_readReg64_writeReg64_ne hr))
               (fun x => by simpa [X86Regs.readXmm, X86Regs.writeReg64] using cert_ag_xmm hAg x)
               (by simpa [X86Regs.writeReg64] using (cert_ag_df hAg).symm)
               (fun x => by simpa [X86Regs.readYmmHi, X86Regs.writeReg64] using cert_ag_vecHi hAg x),
             rfl⟩
      · rename_i sR; split_step; split_step; split_step; rename_i vS hS; unpack_step
        refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
        have hVS := cert_lookup_gpr hag hS
        let v64 := rb.readReg64 sR
        by_cases hZero : v64 = 0#64
        · have hFalse : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
              [.pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [vS + 1, 0], .assert 0, .pure (.un .ctz .w64) [vS + 2]] env k ⊢ ⌜False⌝ := by
            simp only [envGetList, List.map, hVS, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, evalCmpPred, ↓reduceDIte,
              show rb.readReg64 sR = 0#64 from hZero, bne_self_eq_false, wpOps, wpOp, envGet, Val.asBool]
            exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim fun h : false = true => False.elim (Bool.noConfusion h))
          exact X86.Reaches.mono_pre
            (X86.Entails.trans (by sep_perm : _ ⊢ (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm)))
              (X86.sepConj_mono_left _ hFalse))
            (X86.Reaches.pure_left False.elim)
        · let cntN := bvCtz v64; let cnt64 := BitVec.ofNat 64 cntN
          have hNeNone : X86.lowestSetBitAux v64 64 64 ≠ none :=
            cert_lowestSetBitAux_ne_none (fun _ _ => rfl) hZero
          obtain ⟨idx, hAux⟩ : ∃ idx, X86.lowestSetBitAux v64 64 64 = some idx :=
            Option.ne_none_iff_exists'.mp hNeNone
          have hIdxEq : idx = cntN := by
            have h := cert_bvCtz_go_eq v64 v64 (fun _ _ => rfl) 64 (Nat.le_refl _)
            rw [hAux] at h; exact h.symm
          have hStepR : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
                ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.all (rb.writeReg64 dst cnt64) rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
            refine X86.Reaches.step_pure_agree hext hpos hle15 hdec fun s hRun hRipS hRb => ?_
            have hRead : X86.readRmOperand s .Q64 (.reg sR) bs.length = .ok v64 := by
              simp [X86.readRmOperand, X86.CpuState.readRegSize, show s.readReg64 sR = v64 by dsimp only [v64]; rw [← hRb]; rfl]
            have hAgOf : ∀ (res : X86.EvalResult _ _) (s' : X86.State),
                res.state.regs = (rb.writeReg64 dst cnt64).regs →
                res.state.xmms = rb.xmms →
                res.state.rflags.df = rb.rflags.df →
                res.state.mxcsr = rb.mxcsr →
                res.state.vecHi = rb.vecHi →
                res.undefGpr = 0#16 →
                res.undefGprHi32 = 0#16 →
                res.Agrees s' →
                X86Regs.agreeExcept 0#16 X86.RFlagsMask.all (rb.writeReg64 dst cnt64) (X86Regs.ofState s') := by
              intro res s' hRegs hXmms hDf hMx hVecHi hUg hUgHi ⟨hagGpr, hagXmm, hagVecHi, _, _, hagFlg, hagMx, _, _, _, _, _, _⟩
              refine ⟨by rw [← hUg, ← hRegs]; rw [hUgHi] at hagGpr; exact X86.RegFile.agreeExcept_of_agreeExceptMask_zero hagGpr,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagXmm.trans hXmms,
                      ⟨by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all],
                       by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all], by simp [X86.RFlagsMask.all],
                       by simpa [X86Regs.ofState, X86Regs.writeReg64] using hDf.symm.trans hagFlg.2.2.2.2.2.2⟩,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagMx.trans hMx,
                      by simpa [X86Regs.ofState, X86Regs.writeReg64] using hagVecHi.trans hVecHi⟩
            have hRegsEq : s.regs.set dst (BitVec.ofNat 64 idx) = (rb.writeReg64 dst cnt64).regs := by
              subst hRb; simp [X86Regs.ofState, X86Regs.writeReg64, hIdxEq, cnt64]
            cases hBmi : s.cpu.bmi1
            · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hBmi, Bool.false_eq_true, ↓reduceIte,
                X86.evalBitScan, hRead, X86.OpSize.bits, hAux, X86.CpuState.setRip, X86.CpuState.setRFlags,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg64, hRun, hRipS])
              exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
                fun s' hag' => hAgOf _ s' hRegsEq (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) rfl rfl hag'⟩
            · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hBmi, ↓reduceIte,
                X86.evalBitCount, hRead, X86.OpSize.bits, hAux, X86.CpuState.setRip, X86.CpuState.setRFlags,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg64, hRun, hRipS])
              exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
                fun s' hag' => hAgOf _ s' hRegsEq (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) (by rw [← hRb]; rfl) rfl rfl hag'⟩
          have hWp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
              [.pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [vS + 1, 0], .assert 0, .pure (.un .ctz .w64) [vS + 2]] env k ⊢
              k ([.int .w64 cnt64, .bool true, .int .w64 0#64] ++ env) := by
            have hNeB : (v64 != 0#64) = true := bne_iff_ne.mpr hZero
            simp only [envGetList, List.map, hVS, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, evalCmpPred, ↓reduceDIte,
              show rb.readReg64 sR = v64 from rfl, hNeB, wpOps, wpOp, envGet, Val.asBool, evalUnOp]
            exact X86.sepConj_elim_right _ _
          exact reaches_lift_undef hStepR fun rbF hAg =>
            ⟨[.int .w64 cnt64, .bool true, .int .w64 0#64] ++ env, hWp,
             cert_envAgrees_killAllFlags_gpr hag (n := 3) (res64 := cnt64) rfl rfl
               (by simpa [X86Regs.readReg64, X86Regs.writeReg64] using cert_ag_gpr hAg dst (by simp))
               (fun r hr => (cert_ag_gpr hAg r (by simp)).trans (cert_readReg64_writeReg64_ne hr))
               (fun x => by simpa [X86Regs.readXmm, X86Regs.writeReg64] using cert_ag_xmm hAg x)
               (by simpa [X86Regs.writeReg64] using (cert_ag_df hAg).symm)
               (fun x => by simpa [X86Regs.readYmmHi, X86Regs.writeReg64] using cert_ag_vecHi hAg x),
             rfl⟩
  | lzcnt _ _ _ | popcnt _ _ _ => cases hStep
  | bitTest op sz dst bit =>
      cases sz <;> cases dst <;> cases bit <;> dsimp only at hStep <;> try (cases hStep)
      · rename_i rD rB; split_step; split_step; rename_i vD vB hD hB; unpack_step
        cases op <;> exact cert_stepSim_to_guard (by
          simp only [SymLocs.toMap_setMany, SymLocs.toMap_shift]
          exact l1_rule_bitTest_reg32_reg ctx hext hpos hle15 hdec hD hB)
      · rename_i rD imm; split_step; split_step; rename_i vD hD; unpack_step
        cases op <;> exact cert_stepSim_to_guard (by
          simp only [SymLocs.toMap_setMany, SymLocs.toMap_shift]
          exact l1_rule_bitTest_reg32_imm ctx hext hpos hle15 hdec hD)
      · rename_i rD rB; split_step; split_step; rename_i vD vB hD hB; unpack_step
        cases op <;> exact cert_stepSim_to_guard (by
          simp only [SymLocs.toMap_setMany, SymLocs.toMap_shift]
          exact l1_rule_bitTest_reg64_reg ctx hext hpos hle15 hdec hD hB)
      · rename_i rD imm; split_step; split_step; rename_i vD hD; unpack_step
        cases op <;> exact cert_stepSim_to_guard (by
          simp only [SymLocs.toMap_setMany, SymLocs.toMap_shift]
          exact l1_rule_bitTest_reg64_imm ctx hext hpos hle15 hdec hD)
  | movdFromXmm dst src =>
      cases dst with
      | mem _ | reg8 _ => simp at hStep
      | reg d =>
          dsimp only at hStep; split_step; split_step; rename_i vS hS; unpack_step
          refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
          have hVS : envGet env vS = .v128 (rb.readXmm src) := hag (.xmm src) vS hS
          let lo32 : BitVec 32 := (rb.readXmm src).truncate 32; let res64 : BitVec 64 := lo32.zeroExtend 64
          refine ⟨rb.writeReg64 d res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => by
            have hExt : ((rb.readXmm src).extractLsb' 0 32).zeroExtend 64 = res64 := BitVec.eq_of_getLsbD_eq fun i hi => by simp [res64, lo32, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, show s.readXmm src = rb.readXmm src by rw [← hRb]; rfl, hExt, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, res64])
            subst hRb; simp [X86Regs.ofState], fun rbF hAg => by
            rw [X86Regs.agreeExcept_zero_iff.mp hAg]
            have hTr : ((rb.readXmm src).truncate 64).truncate 32 = lo32 := BitVec.eq_of_getLsbD_eq fun i hi => by simp [lo32, BitVec.truncate, hi]
            simp only [envGet, List.getD_eq_getElem?_getD] at hVS
            exact ⟨[.int .w64 res64, .int .w32 lo32] ++ env, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, envGet, List.getD_eq_getElem?_getD, hVS, evalCorePureOp, argAt, Val.asInt, hTr, cert_wpOps_nil, res64]; exact X86.Entails.rfl, cert_envAgrees_gpr hag (n := 2) rfl rfl⟩⟩
  | movqFromXmm dst src =>
      cases dst with
      | mem _ | reg8 _ => simp at hStep
      | reg d =>
          dsimp only at hStep; split_step; split_step; rename_i vS hS; unpack_step
          refine cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_)
          have hVS : envGet env vS = .v128 (rb.readXmm src) := hag (.xmm src) vS hS; let lo64 : BitVec 64 := (rb.readXmm src).truncate 64
          refine ⟨rb.writeReg64 d lo64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => by
            have hExt : (rb.readXmm src).extractLsb' 0 64 = lo64 := BitVec.eq_of_getLsbD_eq fun i hi => by simp [lo64, hi]
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.writeRmOperand, X86.CpuState.writeRegSize, show s.readXmm src = rb.readXmm src by rw [← hRb]; rfl, hExt, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64, lo64])
            subst hRb; simp [X86Regs.ofState], fun rbF hAg => by
            rw [X86Regs.agreeExcept_zero_iff.mp hAg]; simp only [envGet, List.getD_eq_getElem?_getD] at hVS
            exact ⟨[.int .w64 lo64] ++ env, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, envGet, List.getD_eq_getElem?_getD, hVS, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil, lo64]; exact X86.Entails.rfl, cert_envAgrees_gpr hag (n := 1) rfl rfl⟩⟩
  | sseMove128 kind dst src =>
      cases dst with
      | xmm d =>
          cases src with
          | xmm sR =>
              dsimp only at hStep; split_step; rename_i vS hS; unpack_step
              rw [SymLocs.toMap_set]; exact cert_stepSim_to_guard (l1_rule_sse_move128_reg ctx hext hpos hle15 hdec hS)
          | mem addr =>
              dsimp only at hStep; split_step; rename_i aOps nA hAddr
              by_cases hUnal : (kind == .movdqu || kind == .movups) = true
              · simp only [hUnal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                have hNotAl : (kind == .movaps || kind == .movdqa) = false := by cases kind <;> revert hUnal <;> decide
                refine cert_l1_mem_load_undef ctx (mw := .w128) (tail := []) hext hpos hle15 hdec fun rb env k hG hag => ?_
                obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
                let eff := addrEff rb addr; refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
                let v128 := AsmCore.word128OfBytesLE memBs 0
                refine ⟨rb.writeXmm d v128, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => by
                  have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                  have hR128 : s.mem.read128 eff = v128 := cert_read128_of_memBs (by simpa [MemW.bytes] using hMemLen) hRead
                  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128, hNotAl, X86.readXmmRm128, X86.readMem128, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEff, hCan, hR128, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm])
                  subst hRb; simp [X86Regs.ofState], fun rbF hAg => by
                  rw [X86Regs.agreeExcept_zero_iff.mp hAg]
                  exact ⟨(Val.decodeLE .w128 memBs :: .int .w64 eff :: xsA) ++ env, by simp [cert_wpOps_nil]; exact X86.Entails.rfl, cert_envAgrees_xmm hag (n := nA + 1) (xs := Val.decodeLE .w128 memBs :: .int .w64 eff :: xsA) (by simp [hXsALen]) rfl⟩⟩
              · simp only [hUnal, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                have hAl : (kind == .movaps || kind == .movdqa) = true := by cases kind <;> revert hUnal <;> decide
                intro rb env k hG; refine l1_start fun hag => ?_
                obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
                let eff := addrEff rb addr; rw [hWpA, cert_wpOps_align16_peel]
                refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.load .w128 4] (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k))) (X86.Reaches.pure_left fun hAlign => ?_)
                refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
                refine reaches_lift_load fun dq memBs hMemLen => ?_
                let v128 := AsmCore.word128OfBytesLE memBs 0
                refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm d v128, ([.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA) ++ env, ?_,
                  by simp [Val.decodeLE, hAlign, v128]; exact X86.Entails.rfl,
                  cert_envAgrees_xmm hag (n := nA + 5) (xs := [.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA) (by simp [hXsALen]) rfl, rfl⟩
                exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length) (q := dq) (rb := rb) (rb' := rb.writeXmm d v128) hext hpos hle15 hdec fun s hRun hRipS hRb hCan hRead => by
                  have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                  have hR128 : s.mem.read128 eff = v128 := cert_read128_of_memBs (by simpa [MemW.bytes] using hMemLen) hRead
                  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128, hAl, X86.readXmmRm128, X86.readMem128, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEff, beq_iff_eq.mp hAlign, show s.mem.canRead eff 16 = true by simpa [hMemLen] using hCan, hR128, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm])
                  subst hRb; simp [X86Regs.ofState])
      | mem addr =>
          cases src with
          | mem _ => simp at hStep
          | xmm sR =>
              dsimp only at hStep; split_step; rename_i vS aOps nA hLkS hAddr
              by_cases hUnal : (kind == .movdqu || kind == .movups) = true
              · simp only [hUnal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                have hNotAl : (kind == .movaps || kind == .movdqa) = false := by cases kind <;> revert hUnal <;> decide
                have hPre := cert_l1_sib_store ctx (mw := .w128) (pre := []) (vAddr := 0) (vVal := vS + nA) hext hpos hle15 hdec hAddr
                simp only [List.nil_append, List.length_nil, Nat.zero_add] at hPre
                refine hPre fun rb env xsA k hSeg hRip hA32 hag hXsALen => ?_
                let eff := addrEff rb addr
                have hVS : envGet (.int .w64 eff :: (xsA ++ env)) (vS + nA) = .v128 (rb.readXmm sR) := by
                  rw [← show (.int .w64 eff :: xsA).length = nA by simp [hXsALen], ← List.cons_append, envGet_append_shift, hag (.xmm sR) vS hLkS]; rfl
                refine ⟨.int .w64 eff :: xsA, .v128 (rb.readXmm sR), by simp only [wpOps, wpOp, hVS, Val.as64, List.cons_append, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl, by simp [hXsALen], fun s hRun hRipS hRb hCan => by
                  have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                  subst hRb; simp only [X86Regs.ofState, MemW.bytes] at hCan
                  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, hNotAl, X86.readXmmRm128, X86.writeMem128, hEff, hCan, X86.mem_write128_eq_writeBytes, Val.encodeLE, Val.as128, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86.CpuState.readXmm, X86Regs.readXmm, X86Regs.ofState, hRun, hRipS, eff])⟩
              · simp only [hUnal, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                have hAl : (kind == .movaps || kind == .movdqa) = true := by cases kind <;> revert hUnal <;> decide
                intro rb env k hG; refine l1_start fun hag => ?_
                obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
                let eff := addrEff rb addr; rw [hWpA, cert_wpOps_align16_peel]
                refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.store .w128 4 (vS + nA + 4)] (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k))) (X86.Reaches.pure_left fun hAlign => ?_)
                let ys : List Val := [.bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA
                have hYsLen : ys.length = nA + 4 := by simp [ys]; omega
                have hVS : envGet (ys ++ env) (vS + nA + 4) = .v128 (rb.readXmm sR) := by rw [show vS + nA + 4 = vS + ys.length by rw [hYsLen]; ac_rfl, envGet_append_right, hag (.xmm sR) vS hLkS]; rfl
                have hBound : (Val.encodeLE .w128 (.v128 (rb.readXmm sR))).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; decide
                have hStep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff 16)
                    (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo eff .full (Val.encodeLE .w128 (.v128 (rb.readXmm sR)))) := by
                  rw [show (16 : Nat) = (Val.encodeLE .w128 (.v128 (rb.readXmm sR))).length by simp [Val.encodeLE, AsmCore.leBytes128]]
                  exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec fun s hRun hRipS hRb hCan => by
                    have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                    subst hRb
                    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.readXmmRm128, X86.writeMem128, hEff, beq_iff_eq.mp hAlign, show s.mem.canWrite eff 16 = true by simpa [Val.encodeLE, AsmCore.leBytes128] using hCan, show (true && (0#64 != 0#64)) = false from rfl, X86.mem_write128_eq_writeBytes, Val.encodeLE, Val.as128, X86.EvalResult.pure, hRipS, hRun, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readXmm, X86.CpuState.readXmm])
                    refine ⟨?_, ?_, ?_, fun a => X86.mem_writeBytes_perm s.mem _ _ a, fun a => X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => X86.mem_writeBytes_in s.mem _ _ hBound i hi, fun a ho => X86.mem_writeBytes_cells_out s.mem _ _ hBound ho, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl)
                rw [SymLocs.toMap_shift, cert_wpOps_store_x86, hAlign, show envGet (.bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) (vS + nA + 4) = .v128 (rb.readXmm sR) by simpa [ys, List.append_assoc] using hVS]
                exact reaches_lift_store hStep (by rw [← hYsLen]; exact x86EnvAgrees_push_list hag ys) rfl
  | sseBitwise op dst src =>
      cases src with
      | mem addr =>
          dsimp only at hStep
          cases hLkD : m.lookup (.xmm dst) with | none => simp [hLkD] at hStep | some vD =>
          cases hAddr : memAddrOps m rspAllocaOff? addr with | none => simp [hLkD, hAddr] at hStep | some pA =>
          rcases pA with ⟨aOps, nA⟩; simp only [hLkD, hAddr, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
          rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw (sseBitRawIdV4 op) [vD + nA + 5, 0]] =
              aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4] ++ [.isaRaw (sseBitRawIdV4 op) [vD + nA + 5, 0]] by simp [List.append_assoc]]
          refine cert_l1_sib_align16_load_xmm ctx (nTail := 1) hext hpos hle15 hdec hAddr fun rb env xsA k memBs eff hSeg hRip hA32 hEffEq hAl0 hag hXsALen hLen16 => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0; let vOut := evalSseBitV4 op (rb.readXmm dst) v128
          refine ⟨vOut, [.v128 vOut], rfl, rfl, fun s hRun hRipS hRb hCan16 hR128 => ?_, ?_⟩
          · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]; exact hEffEq.symm
            have hRm : X86.readXmmRm128 s (.mem addr) bs.length true = .ok v128 := by simp [X86.readXmmRm128, X86.readMem128, hEff, show (eff &&& 0xf#64) = 0#64 from hAl0, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCan16, hR128, v128]
            subst hRb; cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, evalSseBitV4, hRm, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86Regs.writeXmm, X86Regs.readXmm, vOut])
          · have hVD : envGet (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) (vD + nA + 5) = .v128 (rb.readXmm dst) := by
              rw [show (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) = ([Val.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA) ++ env by simp, Nat.add_assoc, ← show ([Val.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA).length = nA + 5 by simp [hXsALen], envGet_append_shift]; simpa [x86LocEnv] using hag (.xmm dst) vD hLkD
            obtain ⟨hTab, hRel⟩ := x86Raw_sseBit ctx.v4Cfg op (rb.readXmm dst) v128
            simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx (sseBitRawIdV4 op) .v128 [vD + nA + 5, 0] (.v128 vOut) [] (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k hTab (by simp only [envGetList, List.map_cons, List.map_nil, hVD, cert_envGet_zero]; exact hRel)
      | xmm sR =>
          have hXorSelf : ∀ (sop : X86.SseBitOp), (sop = .xorps ∨ sop = .xorpd ∨ sop = .pxor) → X86.decode bs = some (.sseBitwise sop dst (.xmm dst), bs.length) →
              X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap ((m.shift 1).set (.xmm dst) 0).toMap [.pure (.const128 0#128) []] := fun sop hSop hDecS =>
            cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hDecS fun rb env k hag =>
              ⟨rb.writeXmm dst 0#128, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => by
                rcases hSop with rfl | rfl | rfl <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, X86.readXmmRm128, BitVec.xor_self, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm]),
               fun rbF hAg => by rw [X86Regs.agreeExcept_zero_iff.mp hAg]; exact ⟨[.v128 0#128] ++ env, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]; exact X86.Entails.rfl, cert_envAgrees_xmm hag (xs := [.v128 0#128]) rfl rfl⟩⟩)
          have hGen : ∀ (sop : X86.SseBitOp) (vD vS : VarId), X86.decode bs = some (.sseBitwise sop dst (.xmm sR), bs.length) → m.lookup (.xmm dst) = some vD → m.lookup (.xmm sR) = some vS →
              X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap ((m.shift 1).set (.xmm dst) 0).toMap [.isaRaw (sseBitRawIdV4 sop) [vD, vS]] := fun sop vD vS hDecS hD hS =>
            cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => by
              obtain ⟨hTab, hRel⟩ := x86Raw_sseBit ctx.v4Cfg sop (rb.readXmm dst) (rb.readXmm sR)
              have hWp := wpOps_isaRaw_ditSafe_det ctx (sseBitRawIdV4 sop) .v128 [vD, vS] (.v128 (evalSseBitV4 sop (rb.readXmm dst) (rb.readXmm sR))) [] env k hTab
                (by simp only [envGetList, List.map_cons, List.map_nil, show envGet env vD = .v128 (rb.readXmm dst) by simpa [x86LocEnv] using hag (.xmm dst) vD hD, show envGet env vS = .v128 (rb.readXmm sR) by simpa [x86LocEnv] using hag (.xmm sR) vS hS]; exact hRel)
              exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simpa [cert_wpOps_nil] using hWp)))) (reaches_lift_det (step_sse_bitwise_reg_v4 hext hpos hle15 hDecS) (cert_envAgrees_xmm hag (xs := [_]) rfl rfl) rfl)
          cases op with
          | xorps | xorpd =>
              dsimp only at hStep
              by_cases hSelf : (dst == sR) = true
              · have hEq : dst = sR := by cases dst <;> cases sR <;> first | rfl | exact absurd hSelf (by decide)
                subst hEq; simp only [hSelf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩; exact hXorSelf _ (by simp) hdec
              · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hStep; split_step; rename_i vD vS hD hS; unpack_step; exact hGen _ vD vS hdec hD hS
          | pxor =>
              dsimp only at hStep
              cases hLkD : m.lookup (.xmm dst) with
              | some vD =>
                  cases hLkS : m.lookup (.xmm sR) with
                  | some vS => simp only [hLkD, hLkS, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩; exact hGen .pxor vD vS hdec hLkD hLkS
                  | none =>
                      simp only [hLkD, hLkS] at hStep
                      by_cases hSelf : (dst == sR) = true
                      · have hEq : dst = sR := by cases dst <;> cases sR <;> first | rfl | exact absurd hSelf (by decide)
                        subst hEq; rw [hLkD] at hLkS; cases hLkS
                      · simp [hSelf] at hStep
              | none =>
                  simp only [hLkD] at hStep; by_cases hSelf : (dst == sR) = true
                  · have hEq : dst = sR := by cases dst <;> cases sR <;> first | rfl | exact absurd hSelf (by decide)
                    subst hEq; simp only [hSelf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩; exact hXorSelf .pxor (by simp) hdec
                  · simp [hSelf] at hStep
          | pand | por | pandn | andps | andpd | orps | orpd | andnps | andnpd =>
              dsimp only at hStep; split at hStep <;> try contradiction
              rename_i vD vS hD hS; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩; exact hGen _ vD vS hdec hD hS
  | movdToXmm dst src =>
      cases src with
      | reg8 _ => simp at hStep
      | reg sR =>
          dsimp only at hStep; split_step; rename_i vS hS; unpack_step
          refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
          have hVS := cert_lookup_gpr hag hS
          let v32 : BitVec 32 := (rb.readReg64 sR).truncate 32; let v64 : BitVec 64 := v32.zeroExtend 64; let v128 : BitVec 128 := v64.zeroExtend 128
          have hWp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.trunc .w64 .w32) [vS], .pure (.zext .w32 .w64) [0], .isaRaw rawZext64ToV128 [0]] env k ⊢ k (.v128 v128 :: .int .w64 v64 :: .int .w32 v32 :: env) := by
            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map_cons, List.map_nil, hVS, cert_envGet_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
            change wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.isaRaw rawZext64ToV128 [0]] (.int .w64 v64 :: .int .w32 v32 :: env) k ⊢ _
            simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0] (.v128 v128) [] (.int .w64 v64 :: .int .w32 v32 :: env) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, cert_envGet_zero]; rfl)
          exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWp)))
            (reaches_lift_det (step_movd_to_xmm_reg_v4 hext hpos hle15 hdec) (cert_envAgrees_xmm hag (xs := [.v128 v128, .int .w64 v64, .int .w32 v32]) rfl rfl) rfl)
      | mem addr =>
          dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
          refine cert_l1_sib_load ctx (mw := .w32) (tail := [.pure (.zext .w32 .w64) [0], .isaRaw rawZext64ToV128 [0]]) hext hpos hle15 hdec hAddr ?_
          intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
          let v32 := AsmCore.word32OfBytesLE memBs 0; let v64 := v32.zeroExtend 64; let v128 := v64.zeroExtend 128
          refine ⟨rb.writeXmm dst v128, .v128 v128 :: .int .w64 v64 :: .int .w32 v32 :: .int .w64 eff :: (xs ++ env), fun s hRun hRipS hRb hCan hRead => by
            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hR32 : s.mem.read32 eff = v32 := cert_read32_of_memBs hLen hRead
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR32, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, v64, v128]), ?_,
            by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 3) (xs := .v128 v128 :: .int .w64 v64 :: .int .w32 v32 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
          simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map_cons, List.map_nil, cert_envGet_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
          change wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.isaRaw rawZext64ToV128 [0]] (.int .w64 v64 :: .int .w32 v32 :: .int .w64 eff :: (xs ++ env)) k ⊢ _
          simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0] (.v128 v128) [] (.int .w64 v64 :: .int .w32 v32 :: .int .w64 eff :: (xs ++ env)) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, cert_envGet_zero]; rfl)
  | movqToXmm dst src =>
      cases src with
      | reg8 _ => simp at hStep
      | reg sR =>
          dsimp only at hStep; split_step; rename_i vS hS; unpack_step
          refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
          have hVS := cert_lookup_gpr hag hS; let v128 : BitVec 128 := (rb.readReg64 sR).zeroExtend 128
          have hWp := wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [vS] (.v128 v128) [] env k rfl (by simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD, hVS]; rfl)
          exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simpa [cert_wpOps_nil] using hWp))))
            (reaches_lift_det (step_movq_to_xmm_reg_v4 hext hpos hle15 hdec) (cert_envAgrees_xmm hag (xs := [.v128 v128]) rfl rfl) rfl)
      | mem addr =>
          dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
          refine cert_l1_sib_load ctx (mw := .w64) (tail := [.isaRaw rawZext64ToV128 [0]]) hext hpos hle15 hdec hAddr ?_
          intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
          let v64 := AsmCore.word64OfBytesLE memBs 0; let v128 := v64.zeroExtend 128
          refine ⟨rb.writeXmm dst v128, .v128 v128 :: .int .w64 v64 :: .int .w64 eff :: (xs ++ env), fun s hRun hRipS hRb hCan hRead => by
            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hR64 : s.mem.read64 eff = v64 := cert_read64_of_memBs hLen hRead
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR64, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, v128]),
            by simpa [Val.decodeLE, cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0] (.v128 v128) [] (.int .w64 v64 :: .int .w64 eff :: (xs ++ env)) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, cert_envGet_zero]; rfl),
            by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 2) (xs := .v128 v128 :: .int .w64 v64 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
  | movqXmm dst src =>
      cases dst with
      | xmm d =>
          cases src with
          | xmm sR =>
              dsimp only at hStep; split_step; rename_i vS hS; unpack_step
              refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
              have hVS : envGet env vS = .v128 (rb.readXmm sR) := by simpa [x86LocEnv] using hag (.xmm sR) vS hS
              let v64 := (rb.readXmm sR).extractLsb' 0 64; let v128 := v64.zeroExtend 128
              have hWp1 := wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS] (.int .w64 v64) [.isaRaw rawZext64ToV128 [0]] env k rfl (by simp only [envGetList, List.map_cons, List.map_nil, hVS]; rfl)
              have hWp2 := wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0] (.v128 v128) [] (.int .w64 v64 :: env) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, cert_envGet_zero]; rfl)
              exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans hWp1 (by simpa [cert_wpOps_nil] using hWp2)))))
                (reaches_lift_det (step_movq_xmm_reg_v4 hext hpos hle15 hdec) (cert_envAgrees_xmm hag (xs := [.v128 v128, .int .w64 v64]) rfl rfl) rfl)
          | mem addr =>
              dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
              refine cert_l1_sib_load ctx (mw := .w64) (tail := [.isaRaw rawZext64ToV128 [0]]) hext hpos hle15 hdec hAddr ?_
              intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
              let v64 := AsmCore.word64OfBytesLE memBs 0; let v128 := v64.zeroExtend 128
              refine ⟨rb.writeXmm d v128, .v128 v128 :: .int .w64 v64 :: .int .w64 eff :: (xs ++ env), fun s hRun hRipS hRb hCan hRead => by
                have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                have hR64 : s.mem.read64 eff = v64 := cert_read64_of_memBs hLen hRead
                (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovqXmm, X86.readXmmRm64, X86.readOpSize, hEff, hCan, hR64, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, v128]),
                by simpa [Val.decodeLE, cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0] (.v128 v128) [] (.int .w64 v64 :: .int .w64 eff :: (xs ++ env)) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, cert_envGet_zero]; rfl),
                by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 2) (xs := .v128 v128 :: .int .w64 v64 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
      | mem addr =>
          cases src with
          | mem _ => simp at hStep
          | xmm sR =>
              dsimp only at hStep; split_step; rename_i vS aOps nA hS hAddr; unpack_step
              intro rb env k hG; refine l1_start fun hag => ?_
              obtain ⟨hSeg, hRip, hA32, xs, hXsLen, hWpA⟩ := wpOps_memAddrOps ctx (rest := [.isaRaw rawTruncV128To64 [vS + nA], .store .w64 1 0]) (k := k) hag hG hAddr
              let eff := addrEff rb addr; let v64 := (rb.readXmm sR).extractLsb' 0 64
              have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .v128 (rb.readXmm sR) := by
                rw [← show (.int .w64 eff :: xs).length = nA by simp [hXsLen], ← List.cons_append, envGet_append_shift]; simpa [x86LocEnv] using hag (.xmm sR) vS hS
              have hWp := wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS + nA] (.int .w64 v64) [.store .w64 1 0] (.int .w64 eff :: (xs ++ env)) k rfl (by simp only [envGetList, List.map_cons, List.map_nil, hVS]; rfl)
              rw [hWpA]; refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWp))) ?_
              rw [cert_wpOps_store_x86, SymLocs.toMap_shift]
              have hBound : (Val.encodeLE .w64 (.int .w64 v64)).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; decide
              have hStepR : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff (MemW.w64).bytes)
                  (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo eff .full (Val.encodeLE .w64 (.int .w64 v64))) := by
                rw [← Val.encodeLE_length .w64 (.int .w64 v64)]
                exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec fun s hRun hRipS hRb hCan => by
                  have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                  have hW64 : X86.writeOpSize s.mem .Q64 eff v64 = some (s.mem.writeBytes eff (Val.encodeLE .w64 (.int .w64 v64))) := by
                    simpa [cert_zeroExtend64_eq, opSizeW, opSizeMemW] using cert_writeOpSize_eq_writeBytes_encodeLE s.mem .Q64 eff v64 (by simpa [Val.encodeLE_length] using hCan)
                  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalMovqXmm, show X86.readXmmRm64 s (.xmm sR) bs.length = .ok v64 by subst hRb; rfl, hEff, hW64, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, hRun, hRipS])
                  exact ⟨trivial, trivial, by subst hRb; rfl, fun a => X86.mem_writeBytes_perm s.mem _ _ a, fun a => X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => X86.mem_writeBytes_in s.mem _ _ hBound i hi, fun a ho => X86.mem_writeBytes_cells_out s.mem _ _ hBound ho, trivial, trivial, trivial, trivial, trivial⟩)
              exact reaches_lift_store hStepR (by rw [← show (Val.int .w64 v64 :: Val.int .w64 eff :: xs).length = nA + 1 by simp [hXsLen]]; exact x86EnvAgrees_push_list hag _) rfl
  | ssePackedInt op dst src =>
      cases src with
      | xmm sR =>
          dsimp only at hStep
          have hPackReg : ∀ (pop : X86.SsePackedIntOp),
              X86.decode bs = some (.ssePackedInt pop dst (.xmm sR), bs.length) →
              (match ssePackedRawIdV4? pop, m.lookup (.xmm dst), m.lookup (.xmm sR) with
               | some rid, some vD, some vS => some ([.isaRaw rid [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
               | _, _, _ => none) = some (expOps, nPush, mNext) →
              X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
                (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := fun pop hDecP hStP => by
            cases hRid : ssePackedRawIdV4? pop with | none => simp [hRid] at hStP | some rid =>
            cases hD : m.lookup (.xmm dst) with | none => simp [hRid, hD] at hStP | some vD =>
            cases hS : m.lookup (.xmm sR) with | none => simp [hRid, hD, hS] at hStP | some vS =>
            simp only [hRid, hD, hS, Option.some.injEq, Prod.mk.injEq] at hStP; rcases hStP with ⟨rfl, _, rfl⟩
            refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
            obtain ⟨hTab, hRel⟩ := x86Raw_ssePacked ctx.v4Cfg pop rid hRid (rb.readXmm dst) (rb.readXmm sR)
            have hWp := wpOps_isaRaw_ditSafe_det ctx rid .v128 [vD, vS] (.v128 (X86.computePackedInt pop (rb.readXmm dst) (rb.readXmm sR))) [] env k hTab
              (by simp only [envGetList, List.map_cons, List.map_nil, show envGet env vD = .v128 (rb.readXmm dst) by simpa [x86LocEnv] using hag (.xmm dst) vD hD,
                  show envGet env vS = .v128 (rb.readXmm sR) by simpa [x86LocEnv] using hag (.xmm sR) vS hS]; exact hRel)
            refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simpa [cert_wpOps_nil] using hWp)))) ?_
            exact reaches_lift_det (step_sse_packedInt_reg_v4 hext hpos hle15 hDecP) (cert_envAgrees_xmm hag (xs := [_]) rfl rfl) rfl
          cases op with
          | pcmpeq sz =>
              by_cases hSelf : (dst == sR) = true
              · have hEq : dst = sR := by cases dst <;> cases sR <;> first | rfl | exact absurd hSelf (by decide)
                subst hEq; simp only [hSelf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                exact cert_stepSim_to_guard (cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag =>
                  ⟨rb.writeXmm dst (~~~0#128), 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => by
                    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt, X86.readXmmRm128, computePackedInt_pcmpeq_self,
                      X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm]),
                   fun rbF hAg => by rw [X86Regs.agreeExcept_zero_iff.mp hAg]
                                     exact ⟨[.v128 (~~~0#128)] ++ env, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]; exact X86.Entails.rfl,
                                       cert_envAgrees_xmm hag (xs := [_]) rfl rfl⟩⟩)
              · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hStep; exact hPackReg _ hdec hStep
          | pcmpgt _ | padd _ | psub _ | pminub | pmaxub | pavgb | punpckl _ | punpckh _ => exact hPackReg _ hdec hStep
      | mem addr =>
          dsimp only at hStep; split_step; rename_i rid vD aOps nA hRid hLkD hAddr; unpack_step
          rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0]] =
              aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4] ++ [.isaRaw rid [vD + nA + 5, 0]] by simp [List.append_assoc]]
          refine cert_l1_sib_align16_load_xmm ctx (nTail := 1) hext hpos hle15 hdec hAddr fun rb env xsA k memBs eff hSeg hRip hA32 hEffEq hAl0 hag hXsALen hLen16 => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0; let vOut := X86.computePackedInt op (rb.readXmm dst) v128
          refine ⟨vOut, [.v128 vOut], rfl, rfl, fun s hRun hRipS hRb hCan16 hR128 => by
            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]; exact hEffEq.symm
            have hRm : X86.readXmmRm128 s (.mem addr) bs.length true = .ok v128 := by
              simp [X86.readXmmRm128, X86.readMem128, hEff, show (eff &&& 0xf#64) = 0#64 from hAl0, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCan16, hR128, v128]
            subst hRb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt, hRm, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86Regs.writeXmm, X86Regs.readXmm, vOut]), ?_⟩
          have hVD : envGet (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) (vD + nA + 5) = .v128 (rb.readXmm dst) := by
            rw [show (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) = ([Val.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA) ++ env by simp,
                Nat.add_assoc, ← show ([Val.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA).length = nA + 5 by simp [hXsALen], envGet_append_shift]
            simpa [x86LocEnv] using hag (.xmm dst) vD hLkD
          obtain ⟨hTab, hRel⟩ := x86Raw_ssePacked ctx.v4Cfg op rid hRid (rb.readXmm dst) v128
          simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rid .v128 [vD + nA + 5, 0] (.v128 vOut) []
            (.v128 v128 :: .bool true :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k hTab
            (by simp only [envGetList, List.map_cons, List.map_nil, hVD, cert_envGet_zero]; exact hRel)
  | sseShuffle op dst src imm =>
      cases src with
      | xmm sR =>
          dsimp only at hStep; split_step; rename_i vS hS; unpack_step
          refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
          obtain ⟨hTab, hRel⟩ := x86Raw_sseShuffle ctx.v4Cfg op (rb.readXmm sR) imm
          have hWp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.const .w8 imm) [], .isaRaw (sseShuffleRawIdV4 op) [vS + 1, 0]] env k ⊢
              k (.v128 (X86.computeSseShuffle op (rb.readXmm sR) imm) :: .int .w8 imm :: env) := by
            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
            simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx (sseShuffleRawIdV4 op) .v128 [vS + 1, 0] _ [] (.int .w8 imm :: env) k hTab
              (by simp only [envGetList, List.map_cons, List.map_nil, envGet_cons_succ, cert_envGet_zero, show envGet env vS = .v128 (rb.readXmm sR) by simpa [x86LocEnv] using hag (.xmm sR) vS hS]; exact hRel)
          exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWp)))
            (reaches_lift_det (step_sse_shuffle_reg_v4 hext hpos hle15 hdec) (cert_envAgrees_xmm hag (xs := [_, _]) rfl rfl) rfl)
      | mem addr =>
          dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
          rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const .w8 imm) [], .isaRaw (sseShuffleRawIdV4 op) [1, 0]] =
              aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4] ++ [.pure (.const .w8 imm) [], .isaRaw (sseShuffleRawIdV4 op) [1, 0]] by simp [List.append_assoc]]
          refine cert_l1_sib_align16_load_xmm ctx (nTail := 2) hext hpos hle15 hdec hAddr fun rb env xsA k memBs eff hSeg hRip hA32 hEffEq hAl0 hag hXsALen hLen16 => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0; let vOut := X86.computeSseShuffle op v128 imm
          refine ⟨vOut, [.v128 vOut, .int .w8 imm], rfl, rfl, fun s hRun hRipS hRb hCan16 hR128 => by
            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]; exact hEffEq.symm
            have hRm : X86.readXmmRm128 s (.mem addr) bs.length true = .ok v128 := by
              simp [X86.readXmmRm128, X86.readMem128, hEff, show (eff &&& 0xf#64) = 0#64 from hAl0, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCan16, hR128, v128]
            subst hRb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hRm, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, vOut]), ?_⟩
          obtain ⟨hTab, hRel⟩ := x86Raw_sseShuffle ctx.v4Cfg op v128 imm
          simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
          simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx (sseShuffleRawIdV4 op) .v128 [1, 0] (.v128 vOut) [] _ k hTab
            (by simp only [envGetList, List.map_cons, List.map_nil, envGet_cons_succ, cert_envGet_zero]; exact hRel)
  | sseShiftImm op dst imm =>
      dsimp only at hStep; split_step; rename_i rid vD hRid hD; unpack_step
      refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
      obtain ⟨hTab, hRel⟩ := x86Raw_sseShift ctx.v4Cfg op rid hRid (rb.readXmm dst) (imm.zeroExtend 64)
      rw [show (imm.zeroExtend 64).toNat = imm.toNat by simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans imm.isLt (by decide : 2 ^ 8 < 2 ^ 64))]] at hRel
      have hWp : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.const .w64 (imm.zeroExtend 64)) [], .isaRaw rid [vD + 1, 0]] env k ⊢
          k (.v128 (X86.computeSseShift op (rb.readXmm dst) imm.toNat) :: .int .w64 (imm.zeroExtend 64) :: env) := by
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
        simpa [cert_wpOps_nil] using wpOps_isaRaw_ditSafe_det ctx rid .v128 [vD + 1, 0] _ [] (.int .w64 (imm.zeroExtend 64) :: env) k hTab
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_cons_succ, cert_envGet_zero, show envGet env vD = .v128 (rb.readXmm dst) by simpa [x86LocEnv] using hag (.xmm dst) vD hD]; exact hRel)
      exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWp)))
        (reaches_lift_det (step_sse_shift_imm_v4 hext hpos hle15 hdec) (cert_envAgrees_xmm hag (xs := [_, _]) rfl rfl) rfl)
  | pmovmskb dst src =>
      dsimp only at hStep; split_step; split_step; rename_i vS hS; unpack_step
      refine cert_stepSim_to_guard fun rb env k _ => l1_start fun hag => ?_
      have hWp := wpOps_isaRaw_ditSafe_det ctx rawSsePmovmskb (.int .w64) [vS] (.int .w64 (X86.computePmovmskbAux (rb.readXmm src) 16 0#64)) [] env k rfl
        (by simp only [envGetList, List.map_cons, List.map_nil, show envGet env vS = .v128 (rb.readXmm src) by simpa [x86LocEnv] using hag (.xmm src) vS hS]; rfl)
      exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simpa [cert_wpOps_nil] using hWp))))
        (reaches_lift_det (step_pmovmskb_v4 hext hpos hle15 hdec) (cert_envAgrees_gpr hag (n := 1) (xs := [_]) rfl rfl) rfl)
  | bswap sz dst =>
      cases sz with
      | D32 => dsimp only at hStep; split_step; split_step; rename_i vD hD; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bswap_reg32 ctx hext hpos hle15 hdec hD)
      | Q64 => dsimp only at hStep; split_step; split_step; rename_i vD hD; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]; exact cert_stepSim_to_guard (l1_rule_bswap_reg64 ctx hext hpos hle15 hdec hD)
      | _ => simp at hStep
  | xchg sz dst src =>
      cases sz with
      | Q64 =>
          cases dst with
          | reg rD =>
              cases src with
              | reg rS =>
                  dsimp only at hStep; split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_set]
                  exact cert_stepSim_to_guard (l1_rule_xchg_reg64_reg64 ctx hext hpos hle15 hdec hD hS)
              | _ => simp at hStep
          | _ => simp at hStep
      | _ => simp at hStep
  | cmpxchg sz dst src =>
      cases dst with
      | reg _ | reg8 _ => simp at hStep
      | mem addr =>
          dsimp only at hStep; split_step; split_step; rename_i sR aOps nA hRmSrc hAddr
          exact stepCmpxchgAddrOps?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hRmSrc (fun rb env k rest hG hag => by
            obtain ⟨hSeg, hRip, hA32, xsA, hXsLen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
            exact ⟨_, xsA, hXsLen, hWpA, fun s _ hRb => by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]⟩) hStep
            (hnoHi32 := by cases sz <;> rfl)
  | lockCmpxchg sz addr src =>
      dsimp only at hStep; split_step; split_step; rename_i sR aOps nA hRmSrc hAddr
      exact stepCmpxchgAddrOps?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hRmSrc (fun rb env k rest hG hag => by
        obtain ⟨hSeg, hRip, hA32, xsA, hXsLen, hWpA⟩ := wpOps_memAddrOps ctx hag hG hAddr
        exact ⟨_, xsA, hXsLen, hWpA, fun s _ hRb => by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]⟩) hStep
  | xchgMem sz addr reg =>
      dsimp only at hStep; split_step; split_step; rename_i rR aOps nA hRmReg hAddr
      cases hNotRsp : regNotRsp rR with
      | false => simp [hNotRsp] at hStep
      | true =>
      simp only [hNotRsp, ↓reduceIte] at hStep
      cases hLkR : m.lookup (.gpr rR) with
      | none => rw [hLkR] at hStep; cases hStep
      | some vR =>
          rw [hLkR] at hStep; dsimp only at hStep
          generalize hD : truncGprSizeOps sz (vR + nA) = dTup at hStep; rcases dTup with ⟨dOps, nD, vD⟩; dsimp only at hStep
          generalize hW : writeGprSizeOps sz (vR + nA + nD + 1) 0 = wTup at hStep; rcases wTup with ⟨wOps, nW, vNew⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
          rw [show aOps ++ dOps ++ [.rmwAtm .xchg (opSizeMemW sz) .seqCst nD vD] ++ wOps = (aOps ++ dOps) ++ (.rmwAtm .xchg (opSizeMemW sz) .seqCst nD vD :: wOps) by simp [List.append_assoc]]
          refine cert_l1_mem_rmw_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec fun rb env k hG hag => ?_
          obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx (rest := dOps ++ (.rmwAtm .xchg (opSizeMemW sz) .seqCst nD vD :: wOps)) (k := k) hag hG hAddr
          let eff := addrEff rb addr; let pfxA : List Val := .int .w64 eff :: xsA
          have hPfxALen : pfxA.length = nA := by simp [pfxA, hXsALen]
          have hGetR : envGet (pfxA ++ env) (vR + nA) = .int .w64 (rb.readReg64 rR) := by rw [← hPfxALen, envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr rR) vR hLkR
          have hTrunc := cert_wpOps_truncGprSizeOps ctx sz (vR + nA) (rb.readReg64 rR) (env := pfxA ++ env) (rest := .rmwAtm .xchg (opSizeMemW sz) .seqCst nD vD :: wOps) (k := k) hGetR
          rw [hD] at hTrunc; dsimp only at hTrunc; obtain ⟨xsD, hXsDLen, hWpD, hGetD⟩ := hTrunc
          let bW := (rb.readReg64 rR).truncate (opSizeW sz).bits
          refine ⟨eff, .int (opSizeW sz) bW, xsD ++ pfxA, by rw [List.append_assoc, hWpA]; simpa [pfxA, eff, List.append_assoc] using hWpD,
            by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nD - xsD.length = 0 by omega]; rfl, by simpa [List.append_assoc] using hGetD, fun memBs hMemLen => ?_⟩
          obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
          let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: (xsD ++ pfxA)
          have hPfx2Len : pfx2.length = nA + nD + 1 := by simp [pfx2, hXsDLen, hPfxALen]; omega
          have hGetROld : envGet (pfx2 ++ env) (vR + nA + nD + 1) = .int .w64 (rb.readReg64 rR) := by
            rw [show vR + nA + nD + 1 = vR + pfx2.length by rw [hPfx2Len]; ac_rfl, envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr rR) vR hLkR
          have hWr := cert_wpOps_writeGprSizeOps ctx sz (vR + nA + nD + 1) 0 (rb.readReg64 rR) aW (env := pfx2 ++ env) (rest := []) (k := k) hGetROld (by simpa [pfx2] using hValDec)
          rw [hW] at hWr; dsimp only at hWr; obtain ⟨xsW, hXsWLen, hWpW, hGetNew⟩ := hWr
          let res64 := certRes64 (rb.readReg64 rR) sz aW
          have hRmwRes : evalRmwVal .xchg (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW) = .int (opSizeW sz) bW := by
            cases sz <;> simp [evalRmwVal, evalRmwBv, opSizeMemW, opSizeW, Val.asInt, Val.as64]
          refine ⟨rb.writeReg64 rR res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCanW hCanR hRead => ?_, fun rbF hAg => ?_⟩
          · have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hRa : X86.readRmOperand s sz (.mem addr) bs.length = .ok (aW.zeroExtend 64) := by simp [X86.readRmOperand, hEff, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead]
            have hReadR : X86.readRmOperand s sz reg bs.length = .ok (bW.zeroExtend 64) := by rw [(cert_rmRegOfSize_spec s (n := bs.length) hRmReg).1, show s.readReg64 rR = rb.readReg64 rR by rw [← hRb]; rfl]
            have hWrtMem : X86.writeOpSize s.mem sz eff (bW.zeroExtend 64) = some (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (evalRmwVal .xchg (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW)))) := by
              rw [hRmwRes]; exact cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff bW (by rw [hRmwRes, Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW; exact hCanW)
            let s1 := s.setMem (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (evalRmwVal .xchg (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW))))
            have hWrtR := (cert_rmRegOfSize_spec s1 (n := bs.length) hRmReg).2 aW
            rw [show s1.readReg64 rR = rb.readReg64 rR by change s.readReg64 rR = rb.readReg64 rR; rw [← hRb]; rfl] at hWrtR
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hRa, hReadR, show X86.writeRmOperand s sz (.mem addr) (bW.zeroExtend 64) bs.length = .ok s1 by simp [s1, X86.writeRmOperand, hEff, hWrtMem]])
            rw [show X86.writeRmOperand (s.setMem _) sz reg (aW.zeroExtend 64) bs.length = .ok (s1.writeReg64 rR res64) from hWrtR]
            simp only [X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setMem, hRun, hRipS, s1]
            exact ⟨trivial, trivial, by subst hRb; simp [X86Regs.ofState, X86Regs.writeReg64, res64], trivial, trivial, trivial, trivial, trivial, trivial⟩
          · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
            refine ⟨xsW ++ pfx2 ++ env, by simpa [pfx2, List.append_assoc, cert_wpOps_nil] using X86.Entails.of_eq hWpW,
              cert_envAgrees_killAll_setMany (ks := []) (updates := [(.gpr rR, vNew)]) hag (by simp [hXsWLen, hPfx2Len]; omega)
                (fun l v hm => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [List.append_assoc, hGetNew]; simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, res64])
                (fun l hNotU _ => by cases l with | gpr r => simp [x86LocEnv, cert_readReg64_writeReg64_ne (r := r) (d := rR) (fun he => by subst he; simp at hNotU)] | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl)⟩
  | _ => simp at hStep


end ProofLib.X86.Lowering
