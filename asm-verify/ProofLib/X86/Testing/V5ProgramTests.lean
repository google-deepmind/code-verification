/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.X86.Program.Tiers
import ProofLib.X86.ABI.ConstantTime
import ProofLib.X86.Testing.V4StressCtUpper
import ProofLib.Core.Pure.Bytes

/-!
# End-to-End ProofLib V5 x86-64 Program & ABI Smoke Tests (`ProofLib.X86.Testing.V5ProgramTests`)

- **Layer / Role**: Untrusted verification test suite (`ProofLib.X86.Testing:Proof`, zero `Arm64`
  and zero `Iris` imports).
- **Coverage**:
  1. **Tier 0 (`MidProg` + `prog_enter` / `prog_inline` / `prog_steps`)**: two-function x86-64
     `MidProg` linked via `X86ProgLinked` → `x86_fnSpec_of_midProg` → `ABI.FnSpecAt`, plus
     `FnSpec.frame`, `FnSpec.weaken`, and machine `FnSpecAt.call_rel`;
  2. **Tier 1 (`Mem2Reg` + `BufReaches` + `PureReaches`)**: x86-64 `V4Fn`s with promoted 8-byte
     stack allocas verified via `x86_fnSpec_of_pureReaches`, `x86_fnSpec_of_bufReaches`, and
     `x86_fnSpec_of_mem2reg_noKept` using `buf_steps` / `funcm_steps`;
  3. **Constant-Time (`.traced` + `tls := some ...` + 9-constructor `Effect.branch`)**: real
     4-block `x86CtUpperLoopL2` linked via `X86ProgLinked` with `lm := .traced` and
     `tls := some tlsBase` → `x86_fnSpec_of_midProg` → `ABI.CtFnSpec` (`noninterference`,
     `no_varTime`, `memAccessBytes_le`).
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.V5ProgramTests

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5
open ProofLib.X86.V4 (X86Loc X86CallCfg x86V4Arch x86IpmLogic ccSysv2 mkX86Cc
  x86CtUpperLoopL2 asciiUpperBytes asciiUpperByte x86BranchlessUpper32
  x86BranchlessUpper32_trunc8_eq asciiUpperBytes_length x86CtUpperCtSummary
  x86CtUpperTrace_memAccessBytes x86CtUpperBasePc
  x86CtUpperV4Trace x86CtUpperV4LoopTrace x86LeakToEffects? x86LeakMemBytes
  x86EmitLeakTraced x86EmitLeakTraced_intro_zero x86EmitLeakTraced_intro_credits)
open ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

private abbrev sysv2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]

/-! ## 1. Tier 0 (`MidProg` + `prog_enter` / `prog_inline` / `prog_steps` → `ABI.FnSpecAt`) -/

/-- Leaf x86-64 `V4Fn`: `f(rdi, rsi) = rdi + rsi`. -/
private def addTwoFn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.bin .add .w64) [1, 0]]
        term := .ret [0] } ]

/-- Caller x86-64 `V4Fn`: calls `sym 0` (`addTwoFn`) twice to compute `(rdi + rsi) + rsi`. -/
private def addTwiceFn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.call 0 ccSysv2 [1, 0], .call 0 ccSysv2 [0, 1]]
        term := .ret [0] } ]

private def tier0Prog : MidProg :=
  (MidProg.empty.add 0 { fn := addTwoFn, cc := ccSysv2 }).add 1 { fn := addTwiceFn, cc := ccSysv2 }

private def addTwiceSpec (a b : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args => ⌜args = [.int .w64 a, .int .w64 b]⌝
  post := fun _ rets => ⌜rets = [.int .w64 ((a + b) + b)]⌝

/-- Tier-0 multi-function `MidProg` proof using `wpProgCall_enter_noAllocas`,
    `wpProgOps_call_inline_noAllocas`, and `prog_steps`, discharging directly into
    `ABI.FnSpecAt` via `x86_fnSpec_of_midProg`. -/
theorem test_tier0_midProg_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased tier0Prog env) :
    FnSpecAt runCfg (env.symAddr 1) env.ctx (env.mkFnSpec .erased 1 sysv2Cc (addTwiceSpec a b)) := by
  refine x86_fnSpec_of_midProg hLinked hConv fun args => ?_
  dsimp only [addTwiceSpec]
  refine X86.pure_elim fun hArgs => ?_
  subst hArgs
  refine wpProgCall_enter_noAllocas (A := x86V4Arch)
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_steps
  have hLookup0 : tier0Prog.fns 0 = some { fn := addTwoFn, cc := ccSysv2 } := by
    unfold tier0Prog
    rw [MidProg.lookup_add_ne _ _ (by decide : (0 : SymId) ≠ 1), MidProg.lookup_add_eq]
  refine wpProgOps_call_inline_noAllocas (A := x86V4Arch) hLookup0 rfl rfl fun _ _ => ?_
  prog_steps
  refine wpProgOps_call_inline_noAllocas (A := x86V4Arch) hLookup0 rfl rfl fun _ _ => ?_
  prog_steps
  exact X86.pure_intro rfl

/-- Composition check: `FnSpec.frame`, `FnSpec.weaken`, and machine `FnSpecAt.call_rel`. -/
theorem test_tier0_frame_weaken_callRel
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86.X86Regs} {cap : Nat} {F : X86.SepProp}
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased tier0Prog env)
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (hTarget : pc + BitVec.ofNat 64 bs.length + disp = env.symAddr 1)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : env.stackOf 1 + 8 ≤ cap) :
    let fnSpec := (env.mkFnSpec .erased 1 sysv2Cc (addTwiceSpec a b)).withFrame F
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ env.ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86.X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  have hBase := test_tier0_midProg_fnSpecAt a b hConv hLinked
  have hFramed := FnSpec.frame F hBase
  rw [← hTarget] at hFramed
  exact FnSpecAt.call_rel hext hpos hle15 hdec (by simp [FnSpec.withFrame, X86EnvCtx.mkFnSpec, sysv2Cc, mkX86Cc])
    hAlign hRspGe hDf hCap hFramed

/-! ## 2. Tier 1 (`Mem2Reg` + `BufReaches` + `PureReaches` → `ABI.FnSpecAt`) -/

/-- x86-64 `V4Fn` with an 8-byte stack alloca: stores `rdi + rsi` into `[ab 0]`, loads it back,
    and returns `(rdi + rsi) + 1`. -/
private def stackAdd1Fn : V4Fn where
  cc := ccSysv2
  allocas := [{ size := 8, align := 8 }]
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [ .pure (.allocaAddr 0 0) []
               , .pure (.bin .add .w64) [2, 1]
               , .store .w64 1 0
               , .load .w64 1
               , .pure (.const .w64 1#64) []
               , .pure (.bin .add .w64) [1, 0] ]
        term := .ret [0] } ]

private def stackAdd1Plan : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]
  kept := []
  entryAbs := [[.unknown, .unknown]]

private theorem stackAdd1Plan_valid : checkMem2Reg stackAdd1Fn stackAdd1Plan = true := by
  decide

private def stackAdd1Prog : MidProg :=
  MidProg.empty.add 0 { fn := stackAdd1Fn, cc := ccSysv2 }

private def stackAdd1Spec (a b : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args => ⌜args = [.int .w64 a, .int .w64 b]⌝
  post := fun _ rets => ⌜rets = [.int .w64 ((a + b) + 1#64)]⌝

/-- Tier-1 `PureReaches` test: promotes `stackAdd1Fn`'s stack alloca and discharges via
    `buf_steps` → `x86_fnSpec_of_pureReaches` → `ABI.FnSpecAt`. -/
theorem test_tier1_pureReaches_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased stackAdd1Prog env) :
    FnSpecAt runCfg (env.symAddr 0) env.ctx (env.mkFnSpec .erased 0 sysv2Cc (stackAdd1Spec a b)) := by
  refine x86_fnSpec_of_pureReaches hLinked (MidProg.lookup_add_eq _ _ _) rfl hConv
    stackAdd1Plan_valid rfl fun args ab _ => ?_
  by_cases hEq : args = [.int .w64 a, .int .w64 b]
  · subst hEq
    refine ⟨[.int .w64 ((a + b) + 1#64)], ?_, X86.pure_intro rfl⟩
    buf_steps
    exact ⟨⟨_, rfl⟩, rfl⟩
  · refine ⟨[evalCorePureOp env.symAddr ab env.callCfg.tlsBase (.bin .add .w64)
        [normStoreVal .w64 (evalCorePureOp env.symAddr ab env.callCfg.tlsBase (.bin .add .w64)
          [envGet args.reverse 1, envGet args.reverse 0]), .int .w64 1#64]],
      ?_, X86.pure_elim (fun h => False.elim (hEq h))⟩
    buf_steps
    exact ⟨⟨_, rfl⟩, rfl⟩

/-- x86-64 `V4Fn` with a promoted stack slot performing an in-place byte XOR (`[rdi] ^= sil`). -/
private def xorByteFn : V4Fn where
  cc := ccSysv2
  allocas := [{ size := 8, align := 8 }]
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [ .pure (.allocaAddr 0 0) []
               , .load .w8 2
               , .pure (.trunc .w64 .w8) [2]
               , .pure (.bin .xor .w8) [1, 0]
               , .pure (.zext .w8 .w64) [0]
               , .store .w64 4 0
               , .load .w64 4
               , .pure (.trunc .w64 .w8) [0]
               , .store .w8 8 0 ]
        term := .ret [1] } ]

private def xorBytePlan : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]
  kept := []
  entryAbs := [[.unknown, .unknown]]

private theorem xorBytePlan_valid : checkMem2Reg xorByteFn xorBytePlan = true := by
  decide

private def xorByteProg : MidProg :=
  MidProg.empty.add 0 { fn := xorByteFn, cc := ccSysv2 }

private def xorByteSpec (ptr mask : BitVec 64) (b0 : BitVec 8) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 mask]⌝ ∗ X86.ptsTo ptr .full [b0]
  post := fun _ rets =>
    let outB := b0 ^^^ mask.truncate 8
    ⌜rets = [.int .w64 (outB.zeroExtend 64)]⌝ ∗ X86.ptsTo ptr .full [outB]

/-- Tier-1 `BufReaches` test: verifies in-place buffer transform `xorByteFn` via `buf_steps` +
    `buf_load` + `buf_store` + `x86BufWitness_intro` → `x86_fnSpec_of_bufReaches` → `ABI.FnSpecAt`. -/
theorem test_tier1_bufReaches_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (ptr mask : BitVec 64) (b0 : BitVec 8)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased xorByteProg env) :
    FnSpecAt runCfg (env.symAddr 0) env.ctx
      (env.mkFnSpec .erased 0 sysv2Cc (xorByteSpec ptr mask b0)) := by
  refine x86_fnSpec_of_bufReaches hLinked (MidProg.lookup_add_eq _ _ _) rfl hConv
    xorBytePlan_valid rfl fun args ab _ => ?_
  dsimp only [xorByteSpec]
  refine X86.pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  let outB := b0 ^^^ mask.truncate 8
  have hTruncZext : (outB.zeroExtend 64).truncate 8 = outB := by
    apply BitVec.eq_of_toNat_eq; simp
  refine x86BufWitness_intro
    (m₀ := [.init ptr .full [b0]])
    (m₁ := [.init ptr .full [outB]])
    (F := X86.emp)
    (rets := [.int .w64 (outB.zeroExtend 64)]) ?_ ?_ ?_
  · buf_steps
    buf_load 0
    · exact BufCell.read_init_zero ptr .full [b0] .w8 (by simp) (by simp [MemW.bytes])
    buf_steps
    buf_store 0
    · exact BufCell.write_init_zero ptr [b0] .w8 _ (by simp) (by simp [MemW.bytes])
    buf_steps
    exact ⟨⟨[some (.int .w64 (outB.zeroExtend 64))], by
      simp only [evalCorePureOp, evalBinOp, Val.decodeLE, Val.encodeLE, Val.asInt, normStoreVal,
        argAt, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ↓reduceDIte, AtomSep.Pure.word64OfBytesLE_leBytes64]
      rfl⟩, by
      simp only [evalCorePureOp, evalBinOp, Val.decodeLE, Val.encodeLE,
        Val.asInt, Val.as64, normStoreVal, updateBytes, argAt, List.take, List.drop, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
        AtomSep.Pure.word64OfBytesLE_leBytes64, List.length_cons, List.length_nil,
        List.nil_append, List.cons_append]
      exact congrArg (fun b => [BufCell.init ptr Dfrac.full [b]]) hTruncZext⟩
  · simp [interpBufMem_x86_init, interpBufMem_x86_nil]
    exact X86.Entails.rfl
  · simp [interpBufMem_x86_init, interpBufMem_x86_nil]
    exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl

/-- Tier-1 `Mem2Reg` (`x86WpPromotedBlock`) test on `stackAdd1Fn` via `funcm_steps` →
    `x86_fnSpec_of_mem2reg_noKept` → `ABI.FnSpecAt`. -/
theorem test_tier1_mem2reg_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased stackAdd1Prog env) :
    FnSpecAt runCfg (env.symAddr 0) env.ctx (env.mkFnSpec .erased 0 sysv2Cc (stackAdd1Spec a b)) := by
  refine x86_fnSpec_of_mem2reg_noKept hLinked (MidProg.lookup_add_eq _ _ _) rfl hConv
    stackAdd1Plan_valid rfl fun args ab _ _ => ?_
  dsimp only [stackAdd1Spec, x86WpPromotedBlock]
  refine X86.pure_elim fun hArgs => ?_
  subst hArgs
  funcm_steps
  · exact X86.Entails.trans (X86.pure_intro rfl) (X86.bupd_intro _)
  · exact x86ProgSyscallFrame runCfg stackAdd1Prog env

/-! ## 4. Constant-Time `.traced` (`X86ProgLinked` → `ABI.FnSpecAt` → `CtFnSpec`) -/

private def ctUpperProg : MidProg :=
  MidProg.empty.add 0 { fn := x86CtUpperLoopL2, cc := ccSysv2 }

private def ctUpperV4Spec (bufAddr : BitVec 64) (bs : List (BitVec 8))
    (ct : List X86.Effect) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args =>
    ⌜args = [.int .w64 bufAddr, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
    X86.memCredits (2 * bs.length) ∗ X86.ctTraceOwn ct ∗
    X86.ptsTo bufAddr .full bs
  post := fun _ rets =>
    (∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r]⌝) ∗
    X86.ctTraceOwn (ct ++ x86CtUpperV4Trace bufAddr bs.length) ∗
    X86.ptsTo bufAddr .full (asciiUpperBytes bs)

private theorem step_zero_traced {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {n : Nat} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs) (hZero : x86LeakMemBytes ev = 0)
    (hCont : ((X86.memCredits n ∗ X86.ctTraceOwn (ct ++ effs)) ∗ P) ⊢ k) :
    ((X86.memCredits n ∗ X86.ctTraceOwn ct) ∗ P) ⊢ x86EmitLeakTraced ev k := by
  refine X86.Entails.trans (by sep_perm :
    ((X86.memCredits n ∗ X86.ctTraceOwn ct) ∗ P) ⊢
      (X86.ctTraceOwn ct ∗ (X86.memCredits n ∗ P))) ?_
  refine x86EmitLeakTraced_intro_zero hEff hZero ?_
  exact X86.Entails.trans (by sep_perm) hCont

private theorem load_w8_traced {addr : BitVec 64} {b : BitVec 8}
    {ct : List X86.Effect} {restCred : Nat} {P : X86.SepProp}
    {k : List (BitVec 8) → X86.SepProp} {R : X86.SepProp}
    (hk : ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memRead addr 1])) ∗
      (P ∗ X86.ptsTo addr .full [b])) ⊢ k [b]) :
    ((X86.memCredits (1 + restCred) ∗ X86.ctTraceOwn ct) ∗ (X86.ptsTo addr .full [b] ∗ P)) ⊢
      x86EmitLeakTraced (.memRead addr .w8)
        (X86.sepOr
          (X86.sepExists fun dq : Dfrac => X86.sepExists fun bs : List (BitVec 8) =>
            ⌜bs.length = 1⌝ ∗ X86.ptsTo addr dq bs ∗ (X86.ptsTo addr dq bs -∗ k bs))
          R) := by
  rw [X86.sepConj_assoc]
  refine x86EmitLeakTraced_intro_credits (ev := .memRead addr .w8) (effs := [.memRead addr 1])
    (rest := restCred) rfl ?_
  refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ R)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ .full)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans (by sep_perm)
    (X86.sepConj_mono (X86.Entails.refl _) (X86.sepImp_intro (X86.Entails.trans (by sep_perm) hk)))

private theorem store_w8_traced {addr : BitVec 64} {b b' : BitVec 8}
    {ct : List X86.Effect} {restCred : Nat} {P Q : X86.SepProp}
    (hk : ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memWrite addr 1])) ∗
      (P ∗ X86.ptsTo addr .full [b'])) ⊢ Q) :
    ((X86.memCredits (1 + restCred) ∗ X86.ctTraceOwn ct) ∗ (X86.ptsTo addr .full [b] ∗ P)) ⊢
      x86EmitLeakTraced (.memWrite addr .w8)
        (|==> (wpWritable x86IpmLogic addr 1 ∗ (X86.ptsTo addr .full [b'] -∗ Q))) := by
  rw [X86.sepConj_assoc]
  refine x86EmitLeakTraced_intro_credits (ev := .memWrite addr .w8) (effs := [.memWrite addr 1])
    (rest := restCred) rfl ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  have hWr : X86.ptsTo addr .full [b] ⊢ wpWritable x86IpmLogic addr 1 := by
    refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
    exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  refine X86.Entails.trans (by sep_perm)
    (X86.sepConj_mono hWr (X86.sepImp_intro (X86.Entails.trans (by sep_perm) hk)))

private theorem ctUpper_wpBlockTerm_loop (P : MidProg) (env : X86EnvCtx) (runCfg : X86.RunCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → X86.SepProp) (len64 : BitVec 64) :
    ∀ (rem : List (BitVec 8)) (curAddr idx64 rax : BitVec 64) (ct : List X86.Effect)
      (F : X86.SepProp),
      idx64.toNat + rem.length = len64.toNat →
      (∀ r : BitVec 64,
        (X86.ctTraceOwn (ct ++ x86CtUpperV4LoopTrace curAddr rem.length) ∗
          F ∗ X86.ptsTo curAddr .full (asciiUpperBytes rem)) ⊢ post [.int .w64 r]) →
      ((X86.memCredits (2 * rem.length) ∗ X86.ctTraceOwn ct) ∗
        (F ∗ X86.ptsTo curAddr .full rem)) ⊢
        wpBlockTerm
          (progArch x86V4Arch .traced P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          .traced env.toV4 env.callCfg x86CtUpperLoopL2 ab post tailPost
          (fun o _ => runCfg.onExit o)
          1 [.int .w64 curAddr, .int .w64 len64, .int .w64 idx64, .int .w64 rax] := by
  intro rem
  induction rem with
  | nil =>
      intro curAddr idx64 rax ct F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = true := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_true_eq]; simp at hIdx; omega
      let A := progArch x86V4Arch .traced P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      refine X86.Entails.trans ?_ (wpBlockTerm_unfold A .traced _ _ _ _ _ _ _ 1 _)
      unfold wpBlockStep
      simp only [x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
        wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map, List.getD,
        Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, hUge, ↓reduceIte,
        A, progArch, midArch, x86V4Arch]
      refine step_zero_traced rfl rfl (step_zero_traced rfl rfl ?_)
      refine X86.Entails.trans ?_ (wpBlockTerm_unfold A .traced _ _ _ _ _ _ _ 3 _)
      unfold wpBlockStep
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        wpOps, wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.map, List.getD, Option.getD_some, A, progArch, midArch, x86V4Arch]
      refine step_zero_traced rfl rfl ?_
      simp only [List.length_nil, Nat.mul_zero, X86.memCredits_zero, X86.emp_sepConj,
        List.append_assoc, List.cons_append, List.nil_append]
      simpa [x86CtUpperV4LoopTrace, asciiUpperBytes] using hPost rax
  | cons b rest ih =>
      intro curAddr idx64 rax ct F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = false := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_false_iff_not]; simp at hIdx; omega
      have hLenBound : 1 + rest.length ≤ 2 ^ 64 := by
        have := len64.isLt; simp at hIdx; omega
      have hIdxNext : (idx64 + 1#64).toNat + rest.length = len64.toNat := by
        have hlt := len64.isLt; simp at hIdx; rw [BitVec.toNat_add]; simp; omega
      have hSel :
          (if (evalCmpPred .ult .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x61#32) 0x1A#32) = true
            then Val.int .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x20#32)
            else Val.int .w32 (b.zeroExtend 32)) = Val.int .w32 (x86BranchlessUpper32 b) := by
        simp only [x86BranchlessUpper32, evalCmpPred, evalBinOp]
        by_cases h : (b.zeroExtend 32 - 0x61#32).ult 0x1A#32 = true <;> simp [h]
      let A := progArch x86V4Arch .traced P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      refine X86.Entails.trans ?_ (wpBlockTerm_unfold A .traced _ _ _ _ _ _ _ 1 _)
      unfold wpBlockStep
      simp only [x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
        wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map, List.getD,
        Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, hUge, Bool.false_eq_true, ↓reduceIte,
        A, progArch, midArch, x86V4Arch]
      refine step_zero_traced rfl rfl (step_zero_traced rfl rfl ?_)
      refine X86.Entails.trans ?_ (wpBlockTerm_unfold A .traced _ _ _ _ _ _ _ 2 _)
      unfold wpBlockStep
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map, List.getD,
        Option.getD_some, Val.asInt, Val.as64, Val.asBool, A, progArch, midArch, x86V4Arch]
      refine step_zero_traced rfl rfl ?_
      have hSplit : X86.ptsTo curAddr .full (b :: rest) =
          (X86.ptsTo curAddr .full [b] ∗ X86.ptsTo (curAddr + 1#64) .full rest) :=
        X86.ptsTo_append (bs1 := [b]) (bs2 := rest) hLenBound
      rw [hSplit, show 2 * (b :: rest).length = 1 + (1 + 2 * rest.length) by simp; omega]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm :
        (F ∗ (X86.ptsTo curAddr .full [b] ∗ X86.ptsTo (curAddr + 1#64) .full rest)) ⊢
        (X86.ptsTo curAddr .full [b] ∗ (X86.ptsTo (curAddr + 1#64) .full rest ∗ F)))) ?_
      refine load_w8_traced ?_
      simp only [Val.decodeLE, Val.encodeLE, Val.asInt, Val.ty, W.bits, BinOp.isDiv,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.getD, List.getElem?_cons_zero,
        Option.getD_some, hSel, x86BranchlessUpper32_trunc8_eq]
      rw [X86.sepConj_comm (X86.ptsTo (curAddr + 1#64) .full rest ∗ F)]
      refine store_w8_traced ?_
      simp only [evalBinOp]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm))
        (ih (curAddr + 1#64) (idx64 + 1#64) ((x86BranchlessUpper32 b).zeroExtend 64) _
          (F ∗ X86.ptsTo curAddr .full [asciiUpperByte b]) hIdxNext fun r => ?_)
      have hJoin : X86.ptsTo curAddr .full (asciiUpperBytes (b :: rest)) =
          (X86.ptsTo curAddr .full [asciiUpperByte b] ∗
            X86.ptsTo (curAddr + 1#64) .full (asciiUpperBytes rest)) :=
        X86.ptsTo_append (bs1 := [asciiUpperByte b]) (bs2 := asciiUpperBytes rest)
          (by simpa [asciiUpperBytes_length] using hLenBound)
      rw [hJoin] at hPost
      refine X86.Entails.trans (by sep_perm) ?_
      simpa [x86CtUpperV4LoopTrace, List.append_assoc, List.cons_append, List.nil_append] using hPost r

/-- End-to-end `.traced` constant-time V5 test on real `x86CtUpperLoopL2` (with non-`none` TLS
    `env.tls = some tlsBase` and genuine CPS `x86EmitLeakTraced` trace + credit accounting!):
    proves `ABI.FnSpecAt` via `X86ProgLinked` (`lm := .traced`) + `x86_fnSpec_of_midProg`,
    packages into `ABI.CtFnSpec`, and checks `noninterference`, zero `.varTime`, and
    `memAccessBytes ≤ 2 * len`. -/
theorem test_traced_ct_upper_fnSpecAt_and_ctSpec
    {runCfg : X86.RunCfg} {env : X86EnvCtx} {tlsBase : BitVec 64}
    (ct : List X86.Effect)
    (hTls : env.tls = some tlsBase)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .traced ctUpperProg env) :
    let ctSpec : CtFnSpec (BitVec 64 × Nat) (List (BitVec 8)) :=
      { fnSpec := fun (bufAddr, _) sec =>
          env.mkFnSpec .traced 0 sysv2Cc (ctUpperV4Spec bufAddr sec ct)
        fnSpec_traced := fun _ _ => rfl
        trace :=
          { summary := x86CtUpperCtSummary
            tr := fun pub _ => x86CtUpperCtSummary.ctDelta pub
            tr_eq_ctDelta := fun _ _ => rfl
            memBound := fun (_, len) => 2 * len
            memBound_ok := fun (bufAddr, len) =>
              Nat.le_of_eq (x86CtUpperTrace_memAccessBytes x86CtUpperBasePc bufAddr len) } }
    (∀ (bufAddr : BitVec 64) (bs : List (BitVec 8)), bs.length < 2 ^ 64 →
      FnSpecAt runCfg (env.symAddr 0) env.ctx (ctSpec.fnSpec (bufAddr, bs.length) bs) ∧
      (ctSpec.fnSpec (bufAddr, bs.length) bs).tls = some tlsBase) ∧
    (∀ (bufAddr : BitVec 64) (len : Nat) (bs₁ bs₂ : List (BitVec 8)),
      AsmCore.ctTraceEquiv (ctSpec.trace.tr (bufAddr, len) bs₁)
        (ctSpec.trace.tr (bufAddr, len) bs₂) ∧
      X86.Effect.varTime ∉ ctSpec.trace.tr (bufAddr, len) bs₁ ∧
      X86.memAccessBytes (ctSpec.trace.tr (bufAddr, len) bs₁) ≤ 2 * len) := by
  intro ctSpec
  refine ⟨fun bufAddr bs hLen => ⟨?_, hTls⟩, fun bufAddr len bs₁ bs₂ =>
    ⟨ctSpec.noninterference (bufAddr, len) bs₁ bs₂,
     ctSpec.no_varTime (bufAddr, len) bs₁,
     ctSpec.memAccessBytes_le (bufAddr, len) bs₁⟩⟩
  refine x86_fnSpec_of_midProg hLinked hConv fun args => ?_
  refine wpProgCall_enter_noAllocas (A := x86V4Arch)
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  dsimp only [ctUpperV4Spec]
  refine X86.pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  let A := progArch x86V4Arch .traced ctUpperProg env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
  refine X86.Entails.trans ?_ (wpBlockTerm_unfold A .traced _ _ _ _ _ _ _ 0 _)
  unfold wpBlockStep
  simp only [x86CtUpperLoopL2, List.getElem?_cons_zero, wpOps, wpOp, wpTerm,
    evalCorePureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map, List.getD, Option.getD_some,
    A, progArch, midArch, x86V4Arch]
  refine X86.Entails.trans (by sep_perm :
    (X86.memCredits (2 * bs.length) ∗ X86.ctTraceOwn ct ∗ X86.ptsTo bufAddr .full bs) ⊢
    ((X86.memCredits (2 * bs.length) ∗ X86.ctTraceOwn ct) ∗ X86.ptsTo bufAddr .full bs)) ?_
  refine step_zero_traced rfl rfl (X86.sepForall_intro fun v => X86.sepImp_intro ?_)
  rw [X86.sepConj_comm]
  refine X86.pure_sepConj_elim_left fun hty => ?_
  cases v with
  | int w rax =>
      cases w with
      | w64 =>
          have hIdx : (0#64 : BitVec 64).toNat + bs.length =
              (BitVec.ofNat 64 bs.length).toNat := by
            simp [Nat.mod_eq_of_lt hLen]
          rw [← X86.emp_sepConj (X86.ptsTo bufAddr .full bs)]
          refine ctUpper_wpBlockTerm_loop ctUpperProg env runCfg ab _ _
            (BitVec.ofNat 64 bs.length) bs bufAddr 0#64 rax (ct ++ [.pc 0#64]) X86.emp hIdx fun r => ?_
          rw [X86.emp_sepConj]
          refine X86.Entails.trans
            (X86.pure_sepConj_intro_left (rfl : [Val.int .w64 r] = [Val.int .w64 r]) X86.Entails.rfl) ?_
          refine X86.sepConj_mono
            (X86.sepExists_intro (fun r' => ⌜[Val.int .w64 r] = [Val.int .w64 r']⌝) r) ?_
          simpa [x86CtUpperV4Trace, List.append_assoc, List.cons_append, List.nil_append] using
            X86.Entails.rfl
      | w8 | w16 | w32 => cases hty
  | v128 _ | bool _ => cases hty

/-- 9-constructor `AsmCore.Effect` sanity check confirming `Effect.branch` handling in CT traces. -/
theorem test_effect_branch_ct_properties (taken : Bool) :
    AsmCore.ctEffect? (X86.Effect.branch taken) = some (X86.Effect.branch taken) ∧
    X86.memAccessBytes [X86.Effect.branch taken] = 0 ∧
    X86.syscallTrace [X86.Effect.branch taken] = [] :=
  ⟨ctEffect_branch taken, memAccessBytes_branch taken, syscallTrace_branch taken⟩

end ProofLib.X86.Testing.V5ProgramTests
