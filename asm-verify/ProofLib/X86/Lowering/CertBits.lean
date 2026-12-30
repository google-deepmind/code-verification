/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.Lowering.RulesExt
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# Bit-Test 32-Bit, 16-Bit Bit-Scan, & High-8-Bit Lowering Helpers (`ProofLib.X86.Lowering.CertBits`)

- **Layer / Role**: Untrusted x86-64 lowering helper module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Modular L0 → L1 lowering op builders and soundness proofs consumed by
  `ProofLib.X86.Lowering.Cert`:
  1. 32-bit `bt`/`bts`/`btr`/`btc r32, r32/imm` (`bitTestReg32Ops`, `bitTestReg32ImmOps`,
     `l1_rule_bitTest_reg32_reg`, `l1_rule_bitTest_reg32_imm`);
  2. 16-bit `bsr`/`bsf r16, r16` (`bsrReg16Ops`, `bsfReg16Ops`, `l1_rule_bsr_reg16`,
     `l1_rule_bsf_reg16`);
  3. High-8-bit register (`ah`/`bh`/`ch`/`dh`) extraction (`readHigh8Ops`) and generic memory
     store / `movzx` / `mov` step lemmas.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Lowering

open ProofLib.V4 ProofLib.X86.V4 AtomSep
open _root_.X86 (Reg64 Reg8 OpSize BitTestOp X86Regs CpuState)
open scoped X86.SepNotation

private theorem regFile_get_set_eq (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) :
    (rf.set r v).get r' = rf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem envGet_zero (x : Val) (env : List Val) : envGet (x :: env) 0 = x := rfl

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

private theorem wpOps_five_undef_bool {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    (env : List Val) (k : List Val → X86.SepProp) (b1 b2 b3 b4 b5 : Bool) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] env k ⊢
    k (.bool b5 :: .bool b4 :: .bool b3 :: .bool b2 :: .bool b1 :: env) := by
  have h0 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool env
    (fun e1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool, .undef .bool] e1 k) (v := .bool b1) rfl
  exact X86.Entails.trans h0 (wpOps_four_undef_bool ctx (.bool b1 :: env) k b2 b3 b4 b5)

/-! ## 1. 32-Bit Bit Test (`bt`/`bts`/`btr`/`btc r32, r32/imm`) -/

/-- Update-op suffix for `bitTestReg32Ops` after computing `bmask32` at SSA slot `0` and `a32`
    at SSA slot `7`. Produces the zero-extended 64-bit destination register value at slot `0`. -/
@[expose] def bitTest32UpdOps : BitTestOp → List Op
  | .bt  => []
  | .bts => [.pure (.bin .or .w32) [7, 0], .pure (.zext .w32 .w64) [0]]
  | .btr => [.pure (.un .not .w32) [0], .pure (.bin .and .w32) [8, 0], .pure (.zext .w32 .w64) [0]]
  | .btc => [.pure (.bin .xor .w32) [7, 0], .pure (.zext .w32 .w64) [0]]

/-- L1 op sequence for `bt`/`bts`/`btr`/`btc r32, bitVar` (where `vBit` holds the 64-bit index;
    truncating to `w32` lets `evalBinOp .shl`/`.lshr` mask `bit % 32` naturally). -/
@[expose] def bitTestReg32Ops (op : BitTestOp) (vDst vBit : VarId) : List Op :=
  let core : List Op :=
    [ .pure (.trunc .w64 .w32) [vDst]         -- 0: a32
    , .pure (.trunc .w64 .w32) [vBit + 1]     -- 0: b32, 1: a32
    , .pure (.const .w32 1#32) []             -- 0: 1, 1: b32, 2: a32
    , .pure (.const .w32 0#32) []             -- 0: 0, 1: 1, 2: b32, 3: a32
    , .pure (.bin .lshr .w32) [3, 2]          -- 0: a32 >>> (b%32), 1: 0, 2: 1, 3: b32, 4: a32
    , .pure (.bin .and .w32) [0, 2]           -- 0: (...) &&& 1, 1: ..., 2: 0, 3: 1, 4: b32, 5: a32
    , .pure (.cmp .ne .w32) [0, 2]            -- 0: cf, 1: ..., 2: ..., 3: 0, 4: 1, 5: b32, 6: a32
    , .pure (.bin .shl .w32) [4, 5] ]         -- 0: bmask32, 1: cf, ..., 7: a32
  core ++ bitTest32UpdOps op ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]

/-- Number of SSA values pushed by `bitTestReg32Ops op`. -/
@[expose] def bitTestReg32PushCount : BitTestOp → Nat
  | .bt  => 12
  | .bts => 14
  | .btr => 15
  | .btc => 14

/-- Updated `X86LocMap` for `bt`/`bts`/`btr`/`btc r32, r32`. -/
@[expose] def bitTestReg32LocMap (op : BitTestOp) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  let base := shiftLocMap (bitTestReg32PushCount op) locMap
  match op with
  | .bt =>
      setLocsMap base [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
  | .bts | .btc =>
      setLocsMap base [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
  | .btr =>
      setLocsMap base [(.gpr dst, 4), (.flag .cf, 8), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]

/-- L1 op sequence for `bt`/`bts`/`btr`/`btc r32, imm`. -/
@[expose] def bitTestReg32ImmOps (op : BitTestOp) (imm : BitVec 64) (vDst : VarId) : List Op :=
  .pure (.const .w64 imm) [] :: bitTestReg32Ops op (vDst + 1) 0

/-- Updated `X86LocMap` for `bt`/`bts`/`btr`/`btc r32, imm`. -/
@[expose] def bitTestReg32ImmLocMap (op : BitTestOp) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  bitTestReg32LocMap op (shiftLocMap 1 locMap) dst

private theorem bitTest32_bit_eq (a : BitVec 32) (k : Nat) (_hk : k < 32) :
    (((a >>> k) &&& 1#32) != 0#32) = a.getLsbD k := by
  cases h : a.getLsbD k
  · have h0 : ((a >>> k) &&& 1#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
        ]
      by_cases hi0 : i = 0
      · subst hi0; simp [h]
      · have h1 : Nat.testBit 1 i = false := by
          cases i with | zero => exact absurd rfl hi0 | succ m => simp [Nat.testBit_succ]
        simp [h1]
    simp [h0]
  · have h1 : ((a >>> k) &&& 1#32) = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
      by_cases hi0 : i = 0
      · subst hi0; simp [h]
      · have h1 : Nat.testBit 1 i = false := by
          cases i with | zero => exact absurd rfl hi0 | succ m => simp [Nat.testBit_succ]
        simp [h1]
    simp [h1]

private theorem zext32_toNat_mod32 (v : BitVec 64) :
    (v.truncate 32).toNat % 32 = ((v.truncate 32).zeroExtend 64).toNat % 32 := by
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem getLsbD_zext32_lt (a : BitVec 32) {k : Nat} (hk : k < 32) :
    (a.zeroExtend 64).getLsbD k = a.getLsbD k := by
  simp [BitVec.zeroExtend, hk, show k < 64 by omega]

private theorem bv_getLsbD_ge {n : Nat} (a : BitVec n) {i : Nat} (hi : n ≤ i) :
    a.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hi))

private theorem applyBitTest32_eq (op : BitTestOp) (a : BitVec 32) (k : Nat) (hk : k < 32) :
    let res := X86.applyBitTestOp op (a.zeroExtend 64) k
    res.1 = a.getLsbD k ∧
    ((res.2.truncate 32).zeroExtend 64) =
      (match op with
       | .bt  => a
       | .bts => a ||| (1#32 <<< k)
       | .btr => a &&& ~~~(1#32 <<< k)
       | .btc => a ^^^ (1#32 <<< k)).zeroExtend 64 := by
  dsimp only
  have h1 : (X86.applyBitTestOp op (a.zeroExtend 64) k).1 = a.getLsbD k := by
    cases op <;> simp [X86.applyBitTestOp, getLsbD_zext32_lt a hk]
  refine ⟨h1, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32
  · cases op <;>
      (simp only [X86.applyBitTestOp, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, hi, h32, decide_true, Bool.true_and]
       try (by_cases hki : i < k
            · simp [hki]
            · have hsub32 : i - k < 32 := by omega
              have hsub64 : i - k < 64 := by omega
              simp [hki, hsub32, hsub64]))
  · have haF : a.getLsbD i = false := bv_getLsbD_ge a (by omega)
    cases op <;>
      simp [X86.applyBitTestOp, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        h32, haF]

private theorem x86EnvAgrees_bitTest32 {locMap : X86LocMap} {env xsBase : List Val}
    {rb rbMid rbF : X86Regs} {op : BitTestOp} {dst : Reg64} {nPush cfIdx : Nat}
    (hag : x86EnvAgrees locMap env rb)
    (hLen : xsBase.length + 4 = nPush)
    (hOtherGpr : ∀ g, (op ≠ .bt → g ≠ dst) → rbMid.readReg64 g = rb.readReg64 g)
    (hDst : op ≠ .bt → envGet (xsBase ++ env) 0 = .int .w64 (rbMid.readReg64 dst))
    (hXmm : ∀ x, rbMid.readXmm x = rb.readXmm x)
    (hCf : envGet (xsBase ++ env) (cfIdx - 4) = .bool rbMid.rflags.cf)
    (hCfGe : 4 ≤ cfIdx)
    (hZf : rbMid.rflags.zf = rb.rflags.zf)
    (hDf : rbMid.rflags.df = rb.rflags.df)
    (hAg : X86Regs.agreeExcept 0#16 X86.bitTestUndefFlags rbMid rbF)
    (hPushEq : nPush = bitTestReg32PushCount op)
    (hCfIdxEq : cfIdx = match op with | .bt => 5 | .bts | .btc => 7 | .btr => 8)
    (hVecHi : ∀ x, rbMid.readYmmHi x = rb.readYmmHi x := by intro _; rfl) :
    let env' := .bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: (xsBase ++ env)
    x86EnvAgrees (bitTestReg32LocMap op locMap dst) env' rbF := by
  intro env'
  have hTailLen : (.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: xsBase).length = bitTestReg32PushCount op := by
    simp only [List.length_cons]; omega
  have hBase := x86EnvAgrees_push_list hag (.bool rbF.rflags.pf :: .bool rbF.rflags.af ::
    .bool rbF.rflags.sf :: .bool rbF.rflags.of :: xsBase)
  rw [hTailLen] at hBase
  have hEnv' : env' = (.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: xsBase) ++ env := rfl
  have hGprF : ∀ g, rbF.readReg64 g = rbMid.readReg64 g := fun g => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hXmmF : ∀ x, rbF.readXmm x = rbMid.readXmm x := fun x => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x)
      (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hVecHiF : ∀ x, rbF.readYmmHi x = rbMid.readYmmHi x := fun x => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x)
      (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hCfF : rbF.rflags.cf = rbMid.rflags.cf := by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bitTestUndefFlags])
    simpa [x86LocEnv] using this
  have hZfF : rbF.rflags.zf = rbMid.rflags.zf := by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bitTestUndefFlags])
    simpa [x86LocEnv] using this
  have hDfF : rbF.rflags.df = rbMid.rflags.df := by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
    simpa [x86LocEnv] using this
  have hCfAt : envGet env' cfIdx = .bool rbF.rflags.cf := by
    have h4 : cfIdx = (cfIdx - 4) + 4 := by omega
    rw [h4]; simp only [env', envGet_cons_succ, hCf, hCfF]
  cases op with
  | bt =>
      simp only [bitTestReg32LocMap]
      subst hCfIdxEq
      refine x86EnvAgrees_setLocs _ (fun l v hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hCfAt
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]) (fun l v hl hNot => by
        rw [hEnv', x86EnvAgrees_lookup hBase hl]
        cases l with
        | gpr g =>
            simp only [x86LocEnv, hGprF]
            congr 1; exact (hOtherGpr g (fun h => absurd rfl h)).symm
        | xmm x => simp [x86LocEnv, hXmmF, hXmm]
        | ymmHi x => simp [x86LocEnv, hVecHiF, hVecHi]
        | flag fl =>
            cases fl with
            | zf => simp [x86LocEnv, hZfF, hZf]
            | df => simp [x86LocEnv, hDfF, hDf]
            | cf => exact absurd (by simp) (hNot 5)
            | of => exact absurd (by simp) (hNot 3)
            | sf => exact absurd (by simp) (hNot 2)
            | af => exact absurd (by simp) (hNot 1)
            | pf => exact absurd (by simp) (hNot 0))
  | bts | btr | btc =>
      simp only [bitTestReg32LocMap]
      subst hCfIdxEq
      refine x86EnvAgrees_setLocs _ (fun l v hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [env', envGet_cons_succ, x86LocEnv]
          exact (hDst (by decide)).trans (by rw [hGprF])
        · exact hCfAt
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]
        · simp [env', x86LocEnv]) (fun l v hl hNot => by
        rw [hEnv', x86EnvAgrees_lookup hBase hl]
        cases l with
        | gpr g =>
            simp only [x86LocEnv, hGprF]
            congr 1; exact (hOtherGpr g (fun _ heq => by subst heq; exact hNot 4 (by simp))).symm
        | xmm x => simp [x86LocEnv, hXmmF, hXmm]
        | ymmHi x => simp [x86LocEnv, hVecHiF, hVecHi]
        | flag fl =>
            cases fl with
            | zf => simp [x86LocEnv, hZfF, hZf]
            | df => simp [x86LocEnv, hDfF, hDf]
            | cf =>
                first
                | exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (hNot 7)
                | exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (hNot 8)
            | of => exact absurd (by simp) (hNot 3)
            | sf => exact absurd (by simp) (hNot 2)
            | af => exact absurd (by simp) (hNot 1)
            | pf => exact absurd (by simp) (hNot 0))

/-- Core shared soundness proof for 32-bit `bt`/`bts`/`btr`/`btc r32, bit` given a concrete
    `vBit` in `env` holding `bitVal`. -/
private theorem l1_rule_bitTest_reg32_core {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst : Reg64} {bit : X86.Operand}
    {locMap : X86LocMap} {vDst vBit : VarId} {rb : X86Regs} {env : List Val}
    {k : List Val → X86.SepProp} {bitVal : BitVec 64}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .D32 (.reg dst) bit, bs.length))
    (hag : x86EnvAgrees locMap env rb)
    (hDst : locMap (.gpr dst) = some vDst)
    (hBitVal : envGet env vBit = .int .w64 bitVal)
    (hReadBit : ∀ s : X86.State, X86Regs.ofState s = rb →
      X86.readOperand s .D32 bit bs.length = .ok ((bitVal.truncate 32).zeroExtend 64)) :
    X86.Reaches ctx.runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestReg32Ops op vDst vBit) env k)
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb' env',
        ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        x86EnvMatch A ctx.lm (bitTestReg32LocMap op locMap dst) env' rb' ∗ k env') := by
  let a32 := (rb.readReg64 dst).truncate 32
  let b32 := bitVal.truncate 32
  let kIdx := b32.toNat % 32
  have hkLt : kIdx < 32 := Nat.mod_lt _ (by decide)
  let cf := a32.getLsbD kIdx
  let bmask32 : BitVec 32 := 1#32 <<< kIdx
  let coreVs : List Val :=
    [ .int .w32 bmask32, .bool cf, .int .w32 ((a32 >>> kIdx) &&& 1#32)
    , .int .w32 (a32 >>> kIdx), .int .w32 0#32, .int .w32 1#32, .int .w32 b32, .int .w32 a32 ]
  have hCoreWp : ∀ tail,
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        ([ .pure (.trunc .w64 .w32) [vDst]
         , .pure (.trunc .w64 .w32) [vBit + 1]
         , .pure (.const .w32 1#32) []
         , .pure (.const .w32 0#32) []
         , .pure (.bin .lshr .w32) [3, 2]
         , .pure (.bin .and .w32) [0, 2]
         , .pure (.cmp .ne .w32) [0, 2]
         , .pure (.bin .shl .w32) [4, 5] ] ++ tail) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail (coreVs ++ env) k := by
    intro tail
    simp only [List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv,
      envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hDst, hBitVal, evalCorePureOp, evalBinOp, evalCmpPred,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.asInt, ↓reduceDIte, W.bits, bitTest32_bit_eq a32 kIdx hkLt, coreVs, a32, b32, kIdx, cf, bmask32]
  have hModEq : ((bitVal.truncate 32).zeroExtend 64).toNat % 32 = kIdx := by
    exact (zext32_toNat_mod32 bitVal).symm
  have hMod32 : bitVal.toNat % 32 = kIdx := by
    simp only [kIdx, b32, BitVec.truncate, BitVec.toNat_setWidth]
    omega
  have hApp := applyBitTest32_eq op a32 kIdx hkLt
  cases op with
  | bt =>
      rw [bitTestReg32Ops, bitTest32UpdOps]; dsimp only; rw [List.append_nil, hCoreWp]
      let rb' := rb.setRFlags { rb.rflags with cf := cf }
      have hIsBt : (BitTestOp.bt == BitTestOp.bt) = true := rfl
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hR := hReadBit s rfl
          have hCf1 : (X86.applyBitTestOp .bt (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).1 = cf := hApp.1
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hR,
            CpuState.readRegSize, CpuState.readReg32, OpSize.bits, hIsBt, hMod32,
            X86Regs.setRFlags, CpuState.setRFlags, CpuState.setRip,
            X86Regs.ofState, hrun, hrip, rb', BitVec.truncate, BitVec.zeroExtend, hCf1]))
        fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (coreVs ++ env) k _ _ _ _,
          x86EnvAgrees_bitTest32 (cfIdx := 5) (rbMid := rb') hag rfl (fun _ _ => rfl)
            (fun h => absurd rfl h) (fun _ => rfl) rfl (by decide) rfl rfl hAg rfl rfl, rfl⟩
  | bts =>
      let res32 := a32 ||| bmask32
      let res64 := res32.zeroExtend 64
      let xsB : List Val := .int .w64 res64 :: .int .w32 res32 :: coreVs
      rw [bitTestReg32Ops, bitTest32UpdOps]; dsimp only; rw [List.append_assoc, hCoreWp]
      have hUpd : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          ([.pure (.bin .or .w32) [7, 0], .pure (.zext .w32 .w64) [0]] ++
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k := by
        simp only [List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv,
          envGetList, List.map, envGet_cons_succ, envGet_zero, evalCorePureOp, evalBinOp,
          argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Val.asInt, ↓reduceDIte, xsB, coreVs, res32, res64, a32, bmask32]
      rw [hUpd]
      let rb' := (rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := cf }
      have hIsBt : (BitTestOp.bts == BitTestOp.bt) = false := rfl
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hR := hReadBit s rfl
          have hCf1 : (X86.applyBitTestOp .bts (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).1 = cf := hApp.1
          have hVal : BitVec.setWidth 64 (BitVec.setWidth 32 (X86.applyBitTestOp .bts (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).2) = res64 := hApp.2
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hR,
            CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize, CpuState.writeReg32,
            OpSize.bits, hIsBt, hMod32,
            X86Regs.writeReg64, X86Regs.setRFlags,
            CpuState.setRFlags, CpuState.setRip, X86Regs.ofState,
            hrun, hrip, rb', BitVec.truncate, BitVec.zeroExtend, hVal, hCf1]))
        fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
          x86EnvAgrees_bitTest32 (cfIdx := 7) (rbMid := rb') hag rfl
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_ne _ (hg (by decide))])
            (fun _ => by simp [xsB, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_eq])
            (fun _ => rfl) rfl (by decide) rfl rfl hAg rfl rfl, rfl⟩
  | btr =>
      let notM := ~~~bmask32
      let res32 := a32 &&& notM
      let res64 := res32.zeroExtend 64
      let xsB : List Val := .int .w64 res64 :: .int .w32 res32 :: .int .w32 notM :: coreVs
      rw [bitTestReg32Ops, bitTest32UpdOps]; dsimp only; rw [List.append_assoc, hCoreWp]
      have hUpd : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          ([.pure (.un .not .w32) [0], .pure (.bin .and .w32) [8, 0], .pure (.zext .w32 .w64) [0]] ++
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k := by
        simp only [List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv,
          envGetList, List.map, envGet_cons_succ, envGet_zero, evalCorePureOp, evalUnOp, evalBinOp,
          argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Val.asInt, ↓reduceDIte, xsB, coreVs, notM, res32, res64, a32, bmask32]
      rw [hUpd]
      let rb' := (rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := cf }
      have hIsBt : (BitTestOp.btr == BitTestOp.bt) = false := rfl
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hR := hReadBit s rfl
          have hCf1 : (X86.applyBitTestOp .btr (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).1 = cf := hApp.1
          have hVal : BitVec.setWidth 64 (BitVec.setWidth 32 (X86.applyBitTestOp .btr (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).2) = res64 := hApp.2
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hR,
            CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize, CpuState.writeReg32,
            OpSize.bits, hIsBt, hMod32,
            X86Regs.writeReg64, X86Regs.setRFlags,
            CpuState.setRFlags, CpuState.setRip, X86Regs.ofState,
            hrun, hrip, rb', BitVec.truncate, BitVec.zeroExtend, hVal, hCf1]))
        fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
          x86EnvAgrees_bitTest32 (cfIdx := 8) (rbMid := rb') hag rfl
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_ne _ (hg (by decide))])
            (fun _ => by simp [xsB, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_eq])
            (fun _ => rfl) rfl (by decide) rfl rfl hAg rfl rfl, rfl⟩
  | btc =>
      let res32 := a32 ^^^ bmask32
      let res64 := res32.zeroExtend 64
      let xsB : List Val := .int .w64 res64 :: .int .w32 res32 :: coreVs
      rw [bitTestReg32Ops, bitTest32UpdOps]; dsimp only; rw [List.append_assoc, hCoreWp]
      have hUpd : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          ([.pure (.bin .xor .w32) [7, 0], .pure (.zext .w32 .w64) [0]] ++
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k := by
        simp only [List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv,
          envGetList, List.map, envGet_cons_succ, envGet_zero, evalCorePureOp, evalBinOp,
          argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Val.asInt, ↓reduceDIte, xsB, coreVs, res32, res64, a32, bmask32]
      rw [hUpd]
      let rb' := (rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := cf }
      have hIsBt : (BitTestOp.btc == BitTestOp.bt) = false := rfl
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hR := hReadBit s rfl
          have hCf1 : (X86.applyBitTestOp .btc (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).1 = cf := hApp.1
          have hVal : BitVec.setWidth 64 (BitVec.setWidth 32 (X86.applyBitTestOp .btc (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get dst))) kIdx).2) = res64 := hApp.2
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hR,
            CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize, CpuState.writeReg32,
            OpSize.bits, hIsBt, hMod32,
            X86Regs.writeReg64, X86Regs.setRFlags,
            CpuState.setRFlags, CpuState.setRip, X86Regs.ofState,
            hrun, hrip, rb', BitVec.truncate, BitVec.zeroExtend, hVal, hCf1]))
        fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
          x86EnvAgrees_bitTest32 (cfIdx := 7) (rbMid := rb') hag rfl
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_ne _ (hg (by decide))])
            (fun _ => by simp [xsB, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_eq])
            (fun _ => rfl) rfl (by decide) rfl rfl hAg rfl rfl, rfl⟩

/-- L0 → L1 rule for `bt`/`bts`/`btr`/`btc r32, r32`. -/
theorem l1_rule_bitTest_reg32_reg {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst bit : Reg64}
    {locMap : X86LocMap} {vDst vBit : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .D32 (.reg dst) (.reg bit), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hBit : locMap (.gpr bit) = some vBit) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitTestReg32LocMap op locMap dst) (bitTestReg32Ops op vDst vBit) := by
  intro rb env k _; refine l1_start fun hag => ?_
  exact l1_rule_bitTest_reg32_core ctx hext hpos hle15 hdec hag hDst
    (x86EnvAgrees_lookup_gpr hag hBit) fun s hrb => by
      subst hrb; simp [X86.readOperand, CpuState.readRegSize, CpuState.readReg32,
        X86Regs.ofState, X86Regs.readReg64, BitVec.truncate, BitVec.zeroExtend]

/-- L0 → L1 rule for `bt`/`bts`/`btr`/`btc r32, imm`. -/
theorem l1_rule_bitTest_reg32_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst : Reg64}
    {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .D32 (.reg dst) (.imm imm), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitTestReg32ImmLocMap op locMap dst) (bitTestReg32ImmOps op imm vDst) := by
  intro rb env k _; refine l1_start fun hag => ?_
  rw [bitTestReg32ImmOps, wpOps_pure_cons ctx rfl]
  simp only [evalCorePureOp]
  have hag1 : x86EnvAgrees (shiftLocMap 1 locMap) (.int .w64 imm :: env) rb :=
    x86EnvAgrees_push_unused hag (.int .w64 imm)
  have hDst1 : shiftLocMap 1 locMap (.gpr dst) = some (vDst + 1) := by
    simp [shiftLocMap, hDst]
  exact l1_rule_bitTest_reg32_core ctx hext hpos hle15 hdec hag1 hDst1 rfl fun s _ => by
    simp only [X86.readOperand, X86.opSizeMask]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xffffffff#64).getLsbD i = decide (i < 32) := by
      have h1 : (0xffffffff#64).toNat = 2 ^ 32 - 1 := rfl
      rw [BitVec.getLsbD, h1, Nat.testBit_two_pow_sub_one]
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and, hm]
    cases decide (i < 32) <;> simp

/-! ## 2. 16-Bit Bit Scan (`bsr`/`bsf r16, r16`) -/

/-- L1 op sequence for `bsr r16, r16` (`dst := if src16 == 0 then dst else insertBits 0 16 dst (zext(15 - clz16(src16)))`). -/
@[expose] def bsrReg16Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vSrc]
  , .pure (.const .w16 0#16) []
  , .pure (.const .w16 15#16) []
  , .pure (.un .clz .w16) [2]
  , .pure (.bin .sub .w16) [1, 0]
  , .pure (.zext .w16 .w64) [0]
  , .pure (.insertBits .w64 0 16) [vDst + 6, 0]
  , .pure (.cmp .eq .w16) [6, 5]
  , .pure (.select (.int .w64)) [0, vDst + 8, 1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

/-- L1 op sequence for `bsf r16, r16` (`dst := if src16 == 0 then dst else insertBits 0 16 dst (zext(ctz16(src16)))`). -/
@[expose] def bsfReg16Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vSrc]
  , .pure (.const .w16 0#16) []
  , .pure (.un .ctz .w16) [1]
  , .pure (.zext .w16 .w64) [0]
  , .pure (.insertBits .w64 0 16) [vDst + 4, 0]
  , .pure (.cmp .eq .w16) [4, 3]
  , .pure (.select (.int .w64)) [0, vDst + 6, 1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

private theorem zext16_getLsbD_lt (v : BitVec 16) :
    ∀ j, j < 16 → (v.zeroExtend 64).getLsbD j = v.getLsbD j := fun j hj => by
  simp [BitVec.zeroExtend, hj, show j < 64 by omega]

private theorem bvClz_go_eq_highestSetBitAux16 (v : BitVec 16) (v64 : BitVec 64)
    (hbits : ∀ j, j < 16 → v64.getLsbD j = v.getLsbD j) :
    ∀ k, k ≤ 16 →
      match X86.highestSetBitAux v64 k with
      | none     => bvClz.go v k = 16
      | some idx => idx < k ∧ bvClz.go v k = 16 - 1 - idx
  | 0, _ => by simp [X86.highestSetBitAux, bvClz.go]
  | k + 1, hle => by
      simp only [X86.highestSetBitAux, bvClz.go, hbits k (by omega)]
      cases hv : v.getLsbD k
      · have ih := bvClz_go_eq_highestSetBitAux16 v v64 hbits k (by omega)
        cases h2 : X86.highestSetBitAux v64 k with
        | none => simpa [h2] using ih
        | some idx => rw [h2] at ih; exact ⟨by omega, ih.2⟩
      · exact ⟨Nat.lt_succ_self k, rfl⟩

private theorem highestSetBitAux16_zero_iff (v : BitVec 16) (v64 : BitVec 64)
    (hbits : ∀ j, j < 16 → v64.getLsbD j = v.getLsbD j) :
    X86.highestSetBitAux v64 16 = none ↔ v = 0#16 := by
  have hAux : ∀ k, k ≤ 16 →
      (X86.highestSetBitAux v64 k = none ↔ ∀ j, j < k → v.getLsbD j = false) := by
    intro k hk; induction k with
    | zero => simp [X86.highestSetBitAux]
    | succ m ih =>
        simp only [X86.highestSetBitAux, hbits m (by omega)]
        constructor
        · intro h j hj
          cases hm : v.getLsbD m
          · rw [hm] at h
            by_cases hjm : j = m
            · subst hjm; exact hm
            · exact (ih (by omega)).mp h j (by omega)
          · rw [hm] at h; cases h
        · intro hall
          rw [hall m (by omega)]
          exact (ih (by omega)).mpr fun j hj => hall j (by omega)
  rw [hAux 16 (Nat.le_refl _)]
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [h i hi]
  · intro h j hj; subst h; simp

private theorem bvCtz_go_eq_lowestSetBitAux16 (v : BitVec 16) (v64 : BitVec 64)
    (hbits : ∀ j, j < 16 → v64.getLsbD j = v.getLsbD j) :
    ∀ rem, rem ≤ 16 →
      match X86.lowestSetBitAux v64 16 rem with
      | none     => bvCtz.go v (16 - rem) rem = 16
      | some idx => idx < 16 ∧ bvCtz.go v (16 - rem) rem = idx
  | 0, _ => by simp [X86.lowestSetBitAux, bvCtz.go]
  | rem + 1, hle => by
      simp only [X86.lowestSetBitAux, bvCtz.go, hbits (16 - (rem + 1)) (by omega)]
      cases hv : v.getLsbD (16 - (rem + 1))
      · have heq : 16 - (rem + 1) + 1 = 16 - rem := by omega
        rw [heq]
        exact bvCtz_go_eq_lowestSetBitAux16 v v64 hbits rem (by omega)
      · exact ⟨by omega, rfl⟩

private theorem lowestSetBitAux16_zero_iff (v : BitVec 16) (v64 : BitVec 64)
    (hbits : ∀ j, j < 16 → v64.getLsbD j = v.getLsbD j) :
    X86.lowestSetBitAux v64 16 16 = none ↔ v = 0#16 := by
  have hAux : ∀ rem, rem ≤ 16 →
      (X86.lowestSetBitAux v64 16 rem = none ↔ ∀ j, 16 - rem ≤ j → j < 16 → v.getLsbD j = false) := by
    intro rem hle; induction rem with
    | zero => simp [X86.lowestSetBitAux]; omega
    | succ r ih =>
        simp only [X86.lowestSetBitAux, hbits (16 - (r + 1)) (by omega)]
        constructor
        · intro h j hlo hhi
          cases hm : v.getLsbD (16 - (r + 1))
          · rw [hm] at h
            by_cases hjm : j = 16 - (r + 1)
            · subst hjm; exact hm
            · exact (ih (by omega)).mp h j (by omega) hhi
          · rw [hm] at h; cases h
        · intro hall
          rw [hall (16 - (r + 1)) (by omega) (by omega)]
          exact (ih (by omega)).mpr fun j hlo hhi => hall j (by omega) hhi
  rw [hAux 16 (Nat.le_refl _)]
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [h i (Nat.zero_le _) hi]
  · intro h j _ _; subst h; simp

private theorem bvInsertBits_low16_eq_writeReg16 (old : BitVec 64) (v16 : BitVec 16) :
    bvInsertBits 0 16 old (v16.zeroExtend 64) = (old &&& 0xffffffffffff0000#64) ||| v16.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD i = decide (i < 16) := by
    rw [BitVec.getLsbD, BitVec.toNat_ofNat]
    have hlt : 2 ^ 16 - 1 < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]
  have hm2 : (0xffffffffffff0000#64).getLsbD i = decide (16 ≤ i) := by
    have hnot : (0xffffffffffff0000#64) = ~~~(BitVec.ofNat 64 (2 ^ 16 - 1)) := by decide
    rw [hnot, BitVec.getLsbD_not, hm]
    by_cases h16 : i < 16
    · simp [hi, h16, show ¬(16 ≤ i) by omega]
    · simp [hi, h16, show 16 ≤ i by omega]
  simp only [bvInsertBits, BitVec.shiftLeft_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    hm, hm2]
  by_cases h16 : i < 16
  · simp [h16, show ¬(16 ≤ i) by omega]
  · have hvF : v16.getLsbD i = false := bv_getLsbD_ge v16 (by omega)
    simp [h16, show 16 ≤ i by omega]

private theorem x86EnvAgrees_bitScan16 {locMap : X86LocMap} {env xsBase : List Val}
    {rb rbMid rbF : X86Regs} {dst : Reg64} {nPush : Nat}
    (hag : x86EnvAgrees locMap env rb)
    (hLen : xsBase.length + 5 = nPush)
    (hDst : envGet (xsBase ++ env) 0 = .int .w64 (rbMid.readReg64 dst))
    (hOtherGpr : ∀ g, g ≠ dst → rbMid.readReg64 g = rb.readReg64 g)
    (hXmm : ∀ x, rbMid.readXmm x = rb.readXmm x)
    (hZf : envGet (xsBase ++ env) 1 = .bool rbMid.rflags.zf)
    (hDf : rbMid.rflags.df = rb.rflags.df)
    (hAg : X86Regs.agreeExcept 0#16 X86.bsfBsrUndefFlags rbMid rbF)
    (hVecHi : ∀ x, rbMid.readYmmHi x = rb.readYmmHi x := by intro _; rfl) :
    let env' := .bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: .bool rbF.rflags.cf :: (xsBase ++ env)
    x86EnvAgrees (bitScanLocMap nPush locMap dst) env' rbF := by
  intro env'
  have hTailLen : (.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: .bool rbF.rflags.cf :: xsBase).length = nPush := by
    simp only [List.length_cons]; omega
  have hBase := x86EnvAgrees_push_list hag (.bool rbF.rflags.pf :: .bool rbF.rflags.af ::
    .bool rbF.rflags.sf :: .bool rbF.rflags.of :: .bool rbF.rflags.cf :: xsBase)
  rw [hTailLen] at hBase
  have hEnv' : env' = (.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
      .bool rbF.rflags.of :: .bool rbF.rflags.cf :: xsBase) ++ env := rfl
  have hGprF : ∀ g, rbF.readReg64 g = rbMid.readReg64 g := fun g => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hXmmF : ∀ x, rbF.readXmm x = rbMid.readXmm x := fun x => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x)
      (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hVecHiF : ∀ x, rbF.readYmmHi x = rbMid.readYmmHi x := fun x => by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x)
      (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using this
  have hZfF : rbF.rflags.zf = rbMid.rflags.zf := by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bsfBsrUndefFlags])
    simpa [x86LocEnv] using this
  have hDfF : rbF.rflags.df = rbMid.rflags.df := by
    have := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
    simpa [x86LocEnv] using this
  unfold bitScanLocMap
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [env', envGet_cons_succ, hDst, x86LocEnv, hGprF]
    · simp only [env', envGet_cons_succ, hZf, x86LocEnv, hZfF]
    · simp [env', x86LocEnv]
    · simp [env', x86LocEnv]
    · simp [env', x86LocEnv]
    · simp [env', x86LocEnv]
    · simp [env', x86LocEnv]) (fun l v hl hNot => by
    rw [hEnv', x86EnvAgrees_lookup hBase hl]
    cases l with
    | gpr g =>
        have hne : g ≠ dst := fun h => by subst h; exact hNot 5 (by simp)
        simp [x86LocEnv, hGprF, hOtherGpr g hne]
    | xmm x => simp [x86LocEnv, hXmmF, hXmm]
    | ymmHi x => simp [x86LocEnv, hVecHiF, hVecHi]
    | flag fl =>
        cases fl with
        | df => simp [x86LocEnv, hDfF, hDf]
        | zf => exact absurd (by simp) (hNot 6)
        | cf => exact absurd (by simp) (hNot 4)
        | of => exact absurd (by simp) (hNot 3)
        | sf => exact absurd (by simp) (hNot 2)
        | af => exact absurd (by simp) (hNot 1)
        | pf => exact absurd (by simp) (hNot 0))

/-- L0 → L1 rule for `bsr r16, r16`. Gated on `ctx.lm = .erased` (`.nonDit [src]` in `X86.stepEffects`). -/
theorem l1_rule_bsr_reg16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsr .W16 dst (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 14 locMap dst) (bsrReg16Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v16 := (rb.readReg64 src).truncate 16
  let clz16 := BitVec.ofNat 16 (bvClz v16)
  let idx16 := 15#16 - clz16
  let idx64 := idx16.zeroExtend 64
  let merged := bvInsertBits 0 16 (rb.readReg64 dst) idx64
  let isZ := v16 == 0#16
  let dstV := if isZ then rb.readReg64 dst else merged
  let xsBase : List Val :=
    [ .int .w64 dstV, .bool isZ, .int .w64 merged, .int .w64 idx64, .int .w16 idx16
    , .int .w16 clz16, .int .w16 15#16, .int .w16 0#16, .int .w16 v16 ]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsrReg16Ops vDst vSrc) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k := by
    simp only [bsrReg16Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
      envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, evalBinOp, evalCmpPred,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.asInt, Val.asBool, ↓reduceDIte, List.cons_append, xsBase, v16, clz16, idx16, idx64, merged, isZ]
    cases hZ : ((rb.readReg64 src).truncate 16 == 0#16) <;>
      simp [dstV, isZ, v16, clz16, idx16, idx64, merged, hZ, Val.ty]
  rw [hwp]
  have hclz := bvClz_go_eq_highestSetBitAux16 v16 (v16.zeroExtend 64) (zext16_getLsbD_lt v16) 16 (Nat.le_refl _)
  have hzero := highestSetBitAux16_zero_iff v16 (v16.zeroExtend 64) (zext16_getLsbD_lt v16)
  cases hfind : X86.highestSetBitAux (v16.zeroExtend 64) 16 with
  | none =>
      have hv0 : v16 = 0#16 := hzero.mp hfind
      have hisZ : isZ = true := by simp [isZ, hv0]
      have hdstV : dstV = rb.readReg64 dst := by simp [dstV, hisZ]
      let rb' := rb.setRFlags { rb.rflags with zf := true }
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hfind' : X86.highestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 16 (s.regs.get src))) 16 = none := hfind
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand,
            CpuState.readRegSize, CpuState.readReg16, OpSize.bits, hfind',
            rb', BitVec.truncate, BitVec.zeroExtend, hrun, hrip, X86Regs.ofState,
            X86Regs.setRFlags, CpuState.setRFlags, CpuState.setRip]))
        fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
          x86EnvAgrees_bitScan16 (rbMid := rb') hag rfl
            (by simp [xsBase, rb', hdstV, X86Regs.readReg64, X86Regs.setRFlags])
            (fun _ _ => rfl) (fun _ => rfl)
            (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ)
            rfl hAg, rfl⟩
  | some idx =>
      rw [hfind] at hclz
      have hne0 : v16 ≠ 0#16 := fun h => by rw [hzero.mpr h] at hfind; cases hfind
      have hisZ : isZ = false := beq_eq_false_iff_ne.mpr hne0
      have hidxEq : idx16 = (BitVec.ofNat 64 idx).truncate 16 := by
        simp only [idx16, clz16, bvClz, hclz.2]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have hlt := hclz.1; omega
      have hdstV : dstV = ((rb.readReg64 dst &&& 0xffffffffffff0000#64) |||
          ((BitVec.ofNat 64 idx).truncate 16).zeroExtend 64) := by
        simp only [dstV, hisZ, Bool.false_eq_true, ↓reduceIte, merged, idx64, hidxEq]
        exact bvInsertBits_low16_eq_writeReg16 (rb.readReg64 dst) ((BitVec.ofNat 64 idx).truncate 16)
      let rb' := (rb.writeReg64 dst dstV).setRFlags { rb.rflags with zf := false }
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hfind' : X86.highestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 16 (s.regs.get src))) 16 = some idx := hfind
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand,
            CpuState.readRegSize, CpuState.readReg16, CpuState.writeRegSize, CpuState.writeReg16,
            OpSize.bits, hfind', rb', hdstV, BitVec.truncate, BitVec.zeroExtend,
            hrun, hrip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags,
            CpuState.setRFlags, CpuState.setRip]))
        fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
          x86EnvAgrees_bitScan16 (rbMid := rb') hag rfl
            (by simp [xsBase, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hg])
            (fun _ => rfl)
            (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ)
            rfl hAg, rfl⟩

/-- L0 → L1 rule for `bsf r16, r16`. Gated on `ctx.lm = .erased` (`.nonDit [src]` in `X86.stepEffects`). -/
theorem l1_rule_bsf_reg16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsf .W16 dst (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 12 locMap dst) (bsfReg16Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v16 := (rb.readReg64 src).truncate 16
  let ctz16 := BitVec.ofNat 16 (bvCtz v16)
  let idx64 := ctz16.zeroExtend 64
  let merged := bvInsertBits 0 16 (rb.readReg64 dst) idx64
  let isZ := v16 == 0#16
  let dstV := if isZ then rb.readReg64 dst else merged
  let xsBase : List Val :=
    [ .int .w64 dstV, .bool isZ, .int .w64 merged, .int .w64 idx64, .int .w16 ctz16
    , .int .w16 0#16, .int .w16 v16 ]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsfReg16Ops vDst vSrc) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k := by
    simp only [bsfReg16Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
      envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, evalCmpPred,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.asInt, Val.asBool, ↓reduceDIte, List.cons_append, xsBase, v16, ctz16, idx64, merged, isZ]
    cases hZ : ((rb.readReg64 src).truncate 16 == 0#16) <;>
      simp [dstV, isZ, v16, ctz16, idx64, merged, hZ, Val.ty]
  rw [hwp]
  have hctz := bvCtz_go_eq_lowestSetBitAux16 v16 (v16.zeroExtend 64) (zext16_getLsbD_lt v16) 16 (Nat.le_refl _)
  have hzero := lowestSetBitAux16_zero_iff v16 (v16.zeroExtend 64) (zext16_getLsbD_lt v16)
  cases hfind : X86.lowestSetBitAux (v16.zeroExtend 64) 16 16 with
  | none =>
      have hv0 : v16 = 0#16 := hzero.mp hfind
      have hisZ : isZ = true := by simp [isZ, hv0]
      have hdstV : dstV = rb.readReg64 dst := by simp [dstV, hisZ]
      let rb' := rb.setRFlags { rb.rflags with zf := true }
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hfind' : X86.lowestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 16 (s.regs.get src))) 16 16 = none := hfind
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand,
            CpuState.readRegSize, CpuState.readReg16, OpSize.bits, hfind',
            rb', BitVec.truncate, BitVec.zeroExtend, hrun, hrip, X86Regs.ofState,
            X86Regs.setRFlags, CpuState.setRFlags, CpuState.setRip]))
        fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
          x86EnvAgrees_bitScan16 (rbMid := rb') hag rfl
            (by simp [xsBase, rb', hdstV, X86Regs.readReg64, X86Regs.setRFlags])
            (fun _ _ => rfl) (fun _ => rfl)
            (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ)
            rfl hAg, rfl⟩
  | some idx =>
      rw [hfind] at hctz
      have hne0 : v16 ≠ 0#16 := fun h => by rw [hzero.mpr h] at hfind; cases hfind
      have hisZ : isZ = false := beq_eq_false_iff_ne.mpr hne0
      have hidxEq : ctz16 = (BitVec.ofNat 64 idx).truncate 16 := by
        simp only [ctz16, bvCtz, show (16 - 16 : Nat) = 0 from rfl] at *
        rw [hctz.2]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hlt := hctz.1; omega
      have hdstV : dstV = ((rb.readReg64 dst &&& 0xffffffffffff0000#64) |||
          ((BitVec.ofNat 64 idx).truncate 16).zeroExtend 64) := by
        simp only [dstV, hisZ, Bool.false_eq_true, ↓reduceIte, merged, idx64, hidxEq]
        exact bvInsertBits_low16_eq_writeReg16 (rb.readReg64 dst) ((BitVec.ofNat 64 idx).truncate 16)
      let rb' := (rb.writeReg64 dst dstV).setRFlags { rb.rflags with zf := false }
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
        (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
          subst hrb
          have hfind' : X86.lowestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 16 (s.regs.get src))) 16 16 = some idx := hfind
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand,
            CpuState.readRegSize, CpuState.readReg16, CpuState.writeRegSize, CpuState.writeReg16,
            OpSize.bits, hfind', rb', hdstV, BitVec.truncate, BitVec.zeroExtend,
            hrun, hrip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags,
            CpuState.setRFlags, CpuState.setRip]))
        fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
          x86EnvAgrees_bitScan16 (rbMid := rb') hag rfl
            (by simp [xsBase, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hg])
            (fun _ => rfl)
            (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ)
            rfl hAg, rfl⟩

/-! ## 3. High-8-Bit Register (`ah`/`bh`/`ch`/`dh`) Extraction & Store Helpers -/

/-- Pure L1 ops extracting bits `[15:8]` of 64-bit register `vReg` as a `.int .w8` value (3 pushes). -/
@[expose] def readHigh8Ops (vReg : VarId) : List Op :=
  [ .pure (.const .w64 8#64) []
  , .pure (.bin .lshr .w64) [vReg + 1, 0]
  , .pure (.trunc .w64 .w8) [0] ]

theorem extractLsb'_8_eq_lshr_trunc (v : BitVec 64) :
    v.extractLsb' 8 8 = (v >>> 8).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, Nat.add_comm]

theorem readReg8_high_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg8)
    (hHigh : r.isHigh = true) :
    s.readReg8 r = ((s.readReg64 r.toReg64) >>> 8).truncate 8 := by
  simp only [CpuState.readReg8, hHigh, ↓reduceIte, extractLsb'_8_eq_lshr_trunc, CpuState.readReg64]

/-- Generic single-step `X86.Reaches` for storing a high-8-bit register (`ah`/`bh`/`ch`/`dh`) to
    any resolved memory address `addrVal`. -/
theorem step_mov_mem_high8 {cfg : X86.RunCfg} {pc addrVal : BitVec 64} {bs oldBs : List (BitVec 8)}
    {addr : X86.MemAddr} {src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hHigh : src.isHigh = true)
    (hdec : X86.decode bs = some (.mov .B8 (.mem addr) (.reg8 src), bs.length))
    (hAddr : ∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb →
      X86.evalAddr s addr bs.length = addrVal)
    (hlen : oldBs.length = 1) :
    let byteVal : BitVec 8 := ((rb.readReg64 src.toReg64) >>> 8).truncate 8
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addrVal .full oldBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addrVal .full [byteVal]) := by
  intro byteVal
  have h := X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (addr := addrVal)
    (bs := bs) (bsOld := oldBs) (bsNew := [byteVal]) (rb := rb) (rb' := rb)
    (ug := 0#16) (uf := X86.RFlagsMask.none)
    hext hpos hle15 hdec (by simp [hlen]) fun s hrun hrip hrb hcanW _ _ => by
      have hA := hAddr s hrip hrb
      subst hrb
      have hcanW1 : s.mem.canWrite addrVal 1 = true := by rwa [List.length_singleton] at hcanW
      have hsw : BitVec.setWidth 8 (BitVec.setWidth 64 byteVal) = byteVal := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      have hmemEq : s.mem.write8 addrVal byteVal = s.mem.writeBytes addrVal [byteVal] := by
        simp [AsmCore.Mem.writeBytes]
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readOperand, X86.writeRmOperand,
        X86.writeOpSize, hA, readReg8_high_eq s src hHigh, hcanW1, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, X86.EvalResult.pure, CpuState.setMem, CpuState.setRip, X86Regs.ofState,
        hrun, hrip, BitVec.truncate, BitVec.zeroExtend,
        show BitVec.setWidth 8 (CpuState.readReg64 s src.toReg64 >>> 8) = byteVal from rfl,
        hsw, hmemEq])
      exact ⟨trivial, trivial, trivial,
        fun a => X86.mem_writeBytes_perm s.mem addrVal [byteVal] a,
        fun a => X86.mem_writeBytes_anon s.mem addrVal [byteVal] a,
        fun i hi => X86.mem_writeBytes_in s.mem addrVal [byteVal] (by simp) i hi,
        fun a ha => X86.mem_writeBytes_cells_out s.mem addrVal [byteVal] (by simp) ha,
        trivial, trivial, trivial, trivial, trivial⟩
  refine X86.Reaches.mono_post (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _
    (X86.sepExists_elim fun rbF => X86.pure_sepConj_elim_left fun hag => ?_))
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem x86EnvAgrees_writeReg64_local {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees locMap env rb) (r : Reg64) (v : BitVec 64) :
    x86EnvAgrees (setLocMap (shiftLocMap (xs.length + 1) locMap) (.gpr r) 0)
      (.int .w64 v :: (xs ++ env)) (rb.writeReg64 r v) := by
  have hPush : x86EnvAgrees (shiftLocMap (xs.length + 1) locMap) (.int .w64 v :: (xs ++ env)) rb := by
    have := x86EnvAgrees_push_list hag (.int .w64 v :: xs)
    simpa [List.length_cons, List.cons_append] using this
  intro l w hl
  by_cases hlr : l = .gpr r
  · subst hlr
    have hw : w = 0 := (by simpa [setLocMap, x86LocDecEq] using hl : 0 = w).symm
    subst hw
    simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq]
  · have hl' : shiftLocMap (xs.length + 1) locMap l = some w := by
      simpa [setLocMap, x86LocDecEq, hlr] using hl
    rw [hPush l w hl']
    cases l with
    | gpr g =>
        have hne : g ≠ r := fun h => hlr (congrArg X86Loc.gpr h)
        simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ hne]
    | xmm _ | ymmHi _ => rfl
    | flag f => cases f <;> rfl

/-- L0 → L1 rule for `movzx r64/r32, ah/bh/ch/dh`. -/
theorem l1_rule_movzx_high8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dstSz : OpSize} {dst : Reg64} {src : Reg8}
    {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hSz : dstSz = .Q64 ∨ dstSz = .D32) (hHigh : src.isHigh = true)
    (hdec : X86.decode bs = some (.movzx dstSz .B8 dst (.reg8 src), bs.length))
    (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0)
      (readHigh8Ops vSrc ++ [.pure (.zext .w8 .w64) [0]]) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let sh := rb.readReg64 src.toReg64 >>> 8
  let b8 := sh.truncate 8
  let v := b8.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (readHigh8Ops vSrc ++ [.pure (.zext .w8 .w64) [0]]) env k =
      k (.int .w64 v :: ([.int .w8 b8, .int .w64 sh, .int .w64 8#64] ++ env)) by
    simp only [readHigh8Ops, List.cons_append, List.nil_append, wpOps_pure_cons, wpOps_nil_eq,
      CorePureOp.isDiv, envGetList, List.map, envGet_zero, envGet_cons_succ,
      x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp, evalBinOp, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
      W.bits, sh, b8, v]; rfl]
  have hz32 : (v.truncate 32).zeroExtend 64 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 32 by omega]
    · have hbF : b8.getLsbD i = false := bv_getLsbD_ge b8 (by omega)
      simp [hbF]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      rcases hSz with rfl | rfl <;>
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, readReg8_high_eq s src hHigh,
          CpuState.readReg64, CpuState.writeRegSize, CpuState.writeReg64, CpuState.writeReg32, CpuState.setRip,
          X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
          hrun, hrip, sh, b8, v]))
    (x86EnvAgrees_writeReg64_local (xs := [.int .w8 b8, .int .w64 sh, .int .w64 8#64]) hag dst v) rfl

end ProofLib.X86.Lowering

end
