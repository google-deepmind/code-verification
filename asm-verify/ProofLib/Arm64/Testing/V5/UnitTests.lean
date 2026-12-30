/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Unit & Cross-Tier Interoperability Tests (`ProofLib.Arm64.Testing.V5.UnitTests`)

Compact regression suite covering both ProofLib V5 tiers, end-to-end cross-tier interop,
and `#guard_msgs` negative diagnostics:
1. **Tier 0 `MidProg`**: multi-fn linking + `prog_steps` + `prog_inline` + `prog_call!` + `prog_reclaim`.
2. **Tier 1 `Mem2Reg` & `BufReaches`**: pure list-recursive `inferEntryAbs`, `liftedCall`, `BufReaches`, `buf_pure 2`.
3. **Cross-Tier Interop**: one `MidProg` calling Tier-1 `Mem2Reg`/`BufReaches` and a raw `AbiCallOk` seam leaf.
4. **Termination & Exports**: `prog_steps` cycle/fuel guards and 1-line `FnSpecAt`/`AbiCallOk` export helpers.
5. **Extended Tactic Coverage & `#guard_msgs` Negative Tests**: `prog_alloca_split`, `prog_ext_call!`,
   `buf_load`/`buf_store`, `funcm_load`/`funcm_store`/`funcm_branch`, invalid `Mem2RegPlan`, and
   tactic error diagnostics.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.UnitTests

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## Shared Fixtures -/

private def cc11 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc21 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private def testConvs : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, cc11), (1, cc21)]

private def fnInc : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
               term := .ret [0] }]

private def fnScratch : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.allocaAddr 0 0) [], .call 1 0 [1], .store .w64 1 0, .load .w64 1, .call 1 0 [0]]
               term := .ret [0] }]

private def fnTop0 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64], ops := [.call 2 0 [0]], term := .ret [0] }]

/-! ## Test 1 — Tier 0 `MidProg`: `prog_steps`, `prog_inline`, `prog_call!`, `prog_reclaim` -/

private def progT0 : MidProg :=
  MidProg.ofList [(1, { fn := fnInc, cc := 0 }), (2, { fn := fnScratch, cc := 0 }), (0, { fn := fnTop0, cc := 0 })]

private theorem test1_fnScratch_wp {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {tp x : BitVec 64} :
    emp ⊢ wpProgCall arm64V4Arch .erased progT0 ext { tlsBase := tp } (fun o _ => onExit o)
      2 0 [.int .w64 x] (fun rets => ⌜rets = [.int .w64 (x + 2#64)]⌝) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := progT0) (sym := 2) (mf := { fn := fnScratch, cc := 0 }) rfl rfl fun ab _ => ?_
  prog_enter; prog_steps
  prog_inline; intro _ _; prog_enter; prog_steps
  conv => lhs; dsimp only [midAllocaRes, midAllocaResAux, fnScratch]
  prog_store; prog_load
  prog_inline; intro _ _; prog_enter; prog_steps
  prog_reclaim
  exact pure_intro rfl

private theorem test1_top0_abiCallOk {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat}
    (hConvs : ext.callConvs = testConvs) (hLinked : Arm64ProgLinked onExit ctx progT0 ext stackOf .sysv) :
    AbiCallOk onExit (ext.symAddr 0) ctx
      { stackNeed := stackOf 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 2#64⌝ } .sysv := by
  refine abiCallOk_of_wpProgCall_gpr (P := progT0) (ccId := 0) (tp := tp) (nArgs := 1) (nRets := 1)
    hLinked (by rw [hConvs]; rfl) (Nat.le_refl _)
    (fun _ => emp) (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 2#64⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun xs hLen => ?_)
  rcases xs with _ | ⟨x, _ | _⟩ <;> try (simp at hLen; done)
  refine Entails.trans (sepConj_elim_right ctx emp) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progT0) (sym := 0) (mf := { fn := fnTop0, cc := 0 }) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_enter
  have hSpec := test1_fnScratch_wp (onExit := onExit) (ext := ext) (tp := tp) (x := x)
  prog_call! hSpec; intro rets
  refine pure_sepConj_elim_left fun hR => ?_; subst hR; prog_steps; exact pure_intro rfl

/-! ## Test 2 — Tier 1 `Mem2Reg`: `inferEntryAbs`, `liftedCall`, `BufReaches`, `buf_pure 2` -/

private def fnMem2Reg : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [
    { params := [.int .w64], ops := [.pure (.allocaAddr 0 0) [], .store .w64 0 1], term := .br 1 [0] },
    { params := [.int .w64]
      ops := [.load .w64 0, .pure (.const .w64 3#64) [], .pure (.bin .add .w64) [1, 0]]
      term := .ret [0] }
  ]

private theorem test2_inferEntryAbs :
    inferEntryAbs fnMem2Reg [] = [[.unknown], [.alloca 0 0#64]] := rfl

private def planMem2Reg : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]; kept := []
  entryAbs := inferEntryAbs fnMem2Reg []; retArities := []

private theorem test2_checkMem2Reg : checkMem2Reg fnMem2Reg planMem2Reg = true := by decide

private theorem test2_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x : BitVec 64) :
    BufReaches (promoteFn fnMem2Reg planMem2Reg) symAddr ab tp
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (x + 3#64)] nrs) ∧ m' = [])
      0 [.int .w64 x] (initRegs planMem2Reg) [] := by
  buf_enter; buf_pure 2; buf_br; buf_enter; buf_pure 2; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩

private def fnOutParam : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.allocaAddr 0 0) [], .call 1 0 [0], .load .w64 1]
               term := .ret [0] }]

private def planOutParam : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]; kept := []
  entryAbs := []; retArities := [(0, 1)]

private theorem test2_checkOutParam : checkMem2Reg fnOutParam planOutParam = true := by decide

private theorem test2_liftedCall_ok {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {tp x : BitVec 64} {ab : AllocaId → BitVec 64}
    (hWriteSpec : ∀ addr : BitVec 64, envCtx.calls 1 0
      { cc := 0, pre := fun args => ⌜args = [.int .w64 addr]⌝ ∗ ptsToUninit addr 8
        post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo addr .full (Val.encodeLE .w64 (.int .w64 42#64)) }) :
    emp ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fnOutParam planOutParam
      (fun rets => ⌜rets = [.int .w64 42#64]⌝) (fun rets => ⌜rets = [.int .w64 42#64]⌝)
      0 [.int .w64 x] (initRegs planOutParam) := by
  dsimp only [arm64WpPromotedBlock]
  funcm_enter
  funcm_pure 1
  refine arm64WpFuncM_liftedCall_1_some _ (hWriteSpec (ab 0)) (by sep_perm : emp ⊢ emp ∗ emp)
    (by rw [emp_sepConj]; exact pure_sepConj_intro_left rfl (by simp only [outCellRes, BitVec.add_zero]; exact Entails.refl _)) fun rets => ?_
  rw [emp_sepConj]; refine pure_sepConj_elim_left fun hRets => ?_; subst hRets
  refine Entails.trans ?_ (sepExists_intro _ (.int .w64 42#64))
  refine pure_sepConj_intro_left rfl (Entails.trans (by rw [sepConj_emp]; exact Entails.refl _)
    (sepConj_mono (by simp only [BitVec.add_zero]; exact Entails.refl _) ?_))
  dsimp only [arm64WpFuncM]
  change emp ⊢ wpFuncM _ _ _ _ _ _ (evalPromotedOps _ _ _ _ _ [some (Val.int .w64 42#64)] _)
  funcm_steps; change emp ⊢ |==> _; exact Entails.trans (pure_intro rfl) (AtomSep.bupd_intro _)

/-! ## Test 3 — Cross-Tier Interop: `MidProg` Calling Tier 1 + Raw `AbiCallOk` Seam -/

private def fnInterop : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{
    params := [.int .w64]
    ops := [
      .pure (.const .w64 10#64) [], -- v1 = 10
      .call 1 0 [0],                -- v2 = fnMem2Reg(10) = 13         [Tier 1]
      .call 3 1 [0, 2]              -- v3 = add_ext(v2, arg0)          [Raw AbiCallOk Seam]
    ]
    term := .ret [0]
  }]

private def progInterop : MidProg :=
  MidProg.ofList [(0, { fn := fnInterop, cc := 0 }), (1, { fn := fnMem2Reg, cc := 0 })]

private theorem test3_cross_tier_interop {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} (hConvs : ext.callConvs = testConvs)
    (hExtAdd : AbiCallOk onExit (ext.symAddr 3) ctx
      { stackNeed := stackOf 3, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝ } .sysv)
    (hExtCalls : ext.calls = fun sym ccId spec =>
      sym = 3 ∧ ccId = 1 ∧ spec = mkV4GprSpec 1 2 1 (fun _ => emp)
        (fun xs rs => match rs with | [r0] => (match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝) | _ => ⌜False⌝))
    (hFnLower : ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      progInterop.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ s cId c sig spec, ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) .sysv mf.abPred mf.fn) :
    AbiCallOk onExit (ext.symAddr 0) ctx
      { stackNeed := stackOf 0
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = 13#64 + rb.x0⌝ } .sysv := by
  have hLinked : Arm64ProgLinked onExit ctx progInterop ext stackOf .sysv := {
    extSound := fun sym ccId cc sig spec _ hCall hL hS => by
      rw [hExtCalls] at hCall; rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [hConvs] at hL; cases Option.some.inj hL
      have hSigEq : sig = CallSig.c 2 1 (stackOf 3) .sysv :=
        Option.some.inj (hS.symm.trans (callConvToCallSig?_aapcs64C 2 1 (stackOf 3) .sysv (by omega) (by omega)))
      subst hSigEq
      exact fnSpecAt_v4CallSpecRet1_seam (ccId := 1) (nArgs := 2) (stackNeed := stackOf 3)
        (pre := fun _ => emp) (post := fun xs r0 => match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hExtAdd
    fnLower := hFnLower
  }
  have hTier1 : emp ⊢ wpProgCall arm64V4Arch .erased progInterop ext { tlsBase := 0#64 } (fun o _ => onExit o)
      1 0 [.int .w64 10#64] (fun rets => ⌜rets = [.int .w64 13#64]⌝) :=
    wpProgCall_of_pureReaches (A := arm64V4Arch) (P := progInterop) (mf := { fn := fnMem2Reg, cc := 0 })
      planMem2Reg rfl rfl test2_checkMem2Reg rfl
      (fun ab _ => by simpa [arm64V4Arch, fnMem2Reg] using test2_bufReaches ext.symAddr ab 0#64 10#64) (pure_intro rfl)
  refine abiCallOk_of_wpProgCall_gpr (P := progInterop) (ccId := 0) (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked (by rw [hConvs]; rfl) (Nat.le_refl _)
    (fun _ => emp)
    (fun xs rs => match xs, rs with | [x], [r] => ⌜r = 13#64 + x⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun xs hLen => ?_)
  rcases xs with _ | ⟨x, _ | _⟩ <;> try (simp at hLen; done)
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progInterop) (sym := 0) (mf := { fn := fnInterop, cc := 0 }) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_steps
  prog_call! hTier1; intro rets1; rw [sepConj_emp]; refine pure_elim fun hR1 => ?_; subst hR1
  refine wpProgOps_call_ext_gpr1
    (preFn := fun _ => emp)
    (postFn := fun xs rs => match rs with | [r0] => (match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝) | _ => ⌜False⌝)
    (xs := [13#64, x])
    rfl (by rw [hExtCalls]; exact ⟨rfl, rfl, rfl⟩) rfl rfl
    (by rw [emp_sepConj]; exact Entails.refl _) fun r0 => ?_
  rw [sepConj_emp]; refine pure_elim fun hr0 => ?_; subst hr0
  prog_steps; exact pure_intro rfl

/-! ## Test 5: `prog_steps` Cycle-Guard & Fuel Termination Regression -/

private def fnSelfLoop : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
               term := .br 0 [0] }]

private theorem test5_prog_steps_cycle_terminates
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (post tailPost : List Val → SepProp) (x : BitVec 64)
    (hLoop : emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 (x + 1#64)]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 x] := by
  prog_steps
  exact hLoop

private theorem test5_prog_steps_fuel_bounded
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (post tailPost : List Val → SepProp) (x : BitVec 64)
    (hLoop : emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 (x + 1#64)]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 x] := by
  prog_steps 4
  exact hLoop

/-! ## Test 6: Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers + `withCall` -/

private def fnCallExt : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.call 1 0 [0]]
               term := .ret [0] }]

private def callSpecId (flavor : AbiFlavor) (sn : Nat) : CallSpec where
  sig := CallSig.c 1 1 sn flavor
  pre xs := match xs with | [.gpr _] => emp | _ => ⌜False⌝
  post xs rs := match xs, rs with | [.gpr x], [.gpr r] => ⌜r = x⌝ | _, _ => ⌜False⌝

private instance sepNoTpidr_callSpecId_pre (flavor : AbiFlavor) (sn : Nat) (xs : List AbiVal) :
    SepNoTpidr ((callSpecId flavor sn).pre xs) := by
  cases xs with
  | nil => exact inferInstanceAs (SepNoTpidr ⌜False⌝)
  | cons a tl => cases a <;> cases tl <;> dsimp [callSpecId] <;> infer_instance

private instance sepNoTpidr_callSpecId_post (flavor : AbiFlavor) (sn : Nat) (xs rs : List AbiVal) :
    SepNoTpidr ((callSpecId flavor sn).post xs rs) := by
  cases xs with
  | nil => exact inferInstanceAs (SepNoTpidr ⌜False⌝)
  | cons a tl => cases a <;> cases tl <;> cases rs <;> dsimp [callSpecId] <;> try infer_instance
                 case gpr.nil.cons b tl' => cases b <;> cases tl' <;> dsimp [callSpecId] <;> infer_instance

private theorem test6_single_fn_exports {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {baseEnv : Arm64EnvCtx} {flavor : AbiFlavor}
    (hConvs : baseEnv.callConvs.lookup 0 = some (aapcs64CallConv 1 1 0 0 false))
    (hEmpty : ∀ s c sp, ¬ baseEnv.calls s c sp)
    (hExtCallee : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 1) (callSpecId flavor 0))
    (hLowerMid : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = baseEnv.symAddr → envCtx.callsInd = baseEnv.callsInd →
      envCtx.callConvs = baseEnv.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        baseEnv.callConvs.lookup cId = some c → callConvToCallSig? c 0 flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (baseEnv.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (baseEnv.symAddr 0) ctx' envCtx (aapcs64CallConv 1 1 0 0 false) 0 flavor fnCallExt)
    (hLowerBuf : Arm64AbiLowerSoundTermTpidr onExit (baseEnv.symAddr 2) ctx baseEnv (aapcs64CallConv 1 1 0 0 false) 0 flavor
      { cc := 0, allocas := [], entry := 0, blocks := [{ params := [.int .w64], ops := [], term := .ret [0] }] }) :
    (ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 0) (callSpecId flavor 0)) ∧
    AbiCallOk onExit (baseEnv.symAddr 0) ctx (callSpecId flavor 0).toAbiSpec flavor ∧
    (ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 2) (callSpecId flavor 0)) := by
  let extSpec := V4CallSpec.ofCallSpecExact 0 1 1 (callSpecId flavor 0)
  let ext := baseEnv.withCall 1 0 extSpec
  have hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c 0 flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp) := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hPrev
    · rw [show ext.callConvs = baseEnv.callConvs from rfl, hConvs] at hLk
      have hC : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj hLk.symm
      subst hC
      have hS : sig = CallSig.c 1 1 0 flavor := (by simpa [callConvToCallSig?_aapcs64C] using hSig : CallSig.c 1 1 0 flavor = sig).symm
      subst hS
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl 0) hExtCallee
    · exact absurd hPrev (hEmpty s cId sp)
  have hBufFn : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 2) (callSpecId flavor 0) := by
    refine fnSpecAt_of_callSpec_funcIR_buf_tpidr (ccId := 0) (plan := {}) rfl rfl rfl (Nat.le_refl 0) hLowerBuf fun tp args ab => ?_
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_elim False.elim
    · cases v0 with
      | int w x =>
          cases w <;> try exact pure_elim False.elim
          exact bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 x])
            (by buf_enter; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩)
            (by simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _)
            (by simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, interpBufMem_arm64_nil, sepConj_emp]; exact pure_intro rfl)
      | v128 _ | bool _ => exact pure_elim False.elim
    · cases v0 with
      | int w _ => cases w <;> exact pure_elim False.elim
      | v128 _ | bool _ => exact pure_elim False.elim
  have hMidAbi : AbiCallOk onExit (baseEnv.symAddr 0) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 1 1 0 0 false) 0 extSpec) flavor := by
    refine abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0)
      hExt hConvs (callConvToCallSig?_aapcs64C 1 1 0 flavor (by omega) (by omega)) hLowerMid fun tp args => ?_
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_elim False.elim
    · cases v0 with
      | int w x =>
          cases w <;> try exact pure_elim False.elim
          refine wpProgCall_enter_noAllocas (A := arm64V4Arch)
            (P := MidProg.add MidProg.empty 0 { fn := fnCallExt, cc := 0 })
            (sym := 0) (mf := { fn := fnCallExt, cc := 0 }) rfl rfl rfl fun ab _ => ?_
          prog_enter; prog_steps
          refine wpProgOps_call_ext_gpr1 (P := MidProg.add MidProg.empty 0 { fn := fnCallExt, cc := 0 })
            (ext := ext) (sym := 1) (cc := 0) (xs := [x]) (F := emp)
            (preFn := fun xs => (callSpecId flavor 0).pre (xs.map AbiVal.gpr))
            (postFn := fun xs rs => (callSpecId flavor 0).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr))
            rfl (Arm64EnvCtx.withCall_self baseEnv 1 0 extSpec) rfl rfl
            (by simp only [callSpecId, List.map_cons, List.map_nil, sepConj_emp]; exact Entails.refl _) fun r0 => ?_
          prog_steps
          simp only [extSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, List.map_cons, List.map_nil, sepConj_emp]
          exact pure_elim fun hr => by subst hr; exact pure_intro rfl
      | v128 _ | bool _ => exact pure_elim False.elim
    · cases v0 with
      | int w _ => cases w <;> exact pure_elim False.elim
      | v128 _ | bool _ => exact pure_elim False.elim
  have hMidFn : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 0) (callSpecId flavor 0) :=
    fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl 0) hMidAbi
  exact ⟨hMidFn, abiCallOk_of_fnSpecAt_exact rfl hMidFn, hBufFn⟩

/-! ## Test 7: Tier 0 `prog_alloca_split` & `prog_ext_call!` -/

private def fnSplitAndExt : V4Fn where
  cc := 0; allocas := [{ size := 16, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.call 9 0 [0]]
               term := .ret [0] }]

private def progSplitExt : MidProg :=
  MidProg.ofList [(0, { fn := fnSplitAndExt, cc := 0 })]

private theorem test7_prog_alloca_split_and_ext_call_bang
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {tp x : BitVec 64} {F : SepProp}
    (hExt : arm64V4Arch.hasCall ext 9 0
      { cc := 0, pre := fun _ => F, post := fun _ rs => ⌜rs = [.int .w64 (x + 1#64)]⌝ ∗ F }) :
    F ⊢ wpProgCall arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o)
      0 0 [.int .w64 x] (fun rets => ⌜rets = [.int .w64 (x + 1#64)]⌝ ∗ F) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := progSplitExt) (sym := 0)
    (mf := { fn := fnSplitAndExt, cc := 0 }) rfl rfl fun ab _ => ?_
  prog_enter
  prog_alloca_split (ab 0) into [8, 8]
  prog_enter
  prog_ext_call! hExt
  intro rets
  dsimp only
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hR => ?_; subst hR
  prog_steps
  prog_reclaim
  sep_perm

/-! ## Test 8: Tier 1 `buf_load`/`buf_store` & `funcm_load`/`funcm_store`/`funcm_branch` -/

private def fnBufReadWrite : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.load .w64 0, .pure (.const .w64 5#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 3 0]
               term := .ret [0] }]

private theorem test8_buf_load_store (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tp base x : BitVec 64) :
    BufReaches (promoteFn fnBufReadWrite {}) symAddr ab tp
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (x + 5#64)] nrs) ∧ m' = [.init base .full (leBytes64 (x + 5#64))])
      0 [.int .w64 base] [] [.init base .full (leBytes64 x)] := by
  buf_enter
  buf_load 0
  · exact BufCell.read_init_zero base .full (leBytes64 x) .w64 (by simp) (by simp [MemW.bytes])
  simp only [Val.decodeLE, List.take_of_length_le (by simp : (leBytes64 x).length ≤ 8),
    word64OfBytesLE_leBytes64]
  buf_pure 2
  buf_store 0
  · exact BufCell.write_init_zero base (leBytes64 x) .w64 (.int .w64 (x + 5#64)) (by simp) (by simp [MemW.bytes])
  buf_steps
  simp [Val.encodeLE, Val.as64, updateBytes]

private def fnFuncmMemBranch : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [
    { params := [.int .w64]
      ops := [.load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 1 [3] 2 [3] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 7#64) [], .store .w64 1 0]
      term := .ret [0] },
    { params := [.int .w64]
      ops := []
      term := .ret [0] }
  ]

private theorem test8_funcm_load_store_branch
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {base x : BitVec 64} :
    arm64V4Arch.logic.ptsTo base .full (leBytes64 x) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit fnFuncmMemBranch {}
        (fun rets => if x = 0#64 then ⌜rets = [.int .w64 7#64]⌝ ∗ ptsTo base .full (leBytes64 7#64)
                     else ⌜rets = [.int .w64 base]⌝ ∗ ptsTo base .full (leBytes64 x))
        (fun _ => ⌜False⌝) 0 [.int .w64 base] [] := by
  dsimp only [arm64WpPromotedBlock]
  funcm_enter
  funcm_load
  simp only [Val.decodeLE, word64OfBytesLE_leBytes64]
  funcm_pure 2
  funcm_branch
  · rename_i hEq
    have hx : x = 0#64 := by simpa using hEq
    subst hx
    funcm_enter; funcm_pure 1; funcm_store; funcm_steps
    simp only [↓reduceIte, Val.encodeLE, Val.as64]
    change emp ∗ ptsTo base .full (leBytes64 7#64) ⊢ |==> (⌜True⌝ ∗ ptsTo base .full (leBytes64 7#64))
    exact Entails.trans (by rw [emp_sepConj]; exact pure_sepConj_intro_left trivial (Entails.refl _)) (AtomSep.bupd_intro _)
  · rename_i hNe
    have hx : x ≠ 0#64 := by simpa using hNe
    funcm_enter; funcm_steps
    simp only [hx, ↓reduceIte]
    change emp ∗ ptsTo base .full (leBytes64 x) ⊢ |==> (⌜True⌝ ∗ ptsTo base .full (leBytes64 x))
    exact Entails.trans (by rw [emp_sepConj]; exact pure_sepConj_intro_left trivial (Entails.refl _)) (AtomSep.bupd_intro _)

/-! ## Test 10: `#guard_msgs` Negative Diagnostics & Invalid `Mem2RegPlan` -/

private def badPlanOob : Mem2RegPlan where
  fields := [{ slot := 0, off := 8, w := .w64 }]
  kept := []
  entryAbs := inferEntryAbs fnMem2Reg []
  retArities := []

private theorem test10_invalid_mem2reg_plan : checkMem2Reg fnMem2Reg badPlanOob = false := by decide

/-- error: prog_ext_call!: goal must be an entailment `P ⊢ Q` -/
#guard_msgs in
private example : True := by
  prog_ext_call! True.intro

/-- error: prog_call!: goal must be an entailment `P ⊢ Q` -/
#guard_msgs in
private example : True := by
  prog_call! True.intro

/-- error: prog_ext_call!: could not automatically pull callee precondition
  { cc := 0, pre := fun x => F, post := fun x x_1 => emp }.pre [Val.int W.w64 x]
from LHS
  emp
(pass explicit `with F` for `hExt` instead) -/
#guard_msgs in
private example (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp x : BitVec 64) (F : SepProp)
    (hExt : arm64V4Arch.hasCall ext 9 0
      { cc := 0, pre := fun _ => F, post := fun _ _ => emp }) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp) := by
  prog_ext_call! hExt

/-- error: buf_load: goal is not `BufFuncMReaches` -/
#guard_msgs in
private example : True := by
  buf_load 0

/-- error: funcm_enter: not entailment -/
#guard_msgs in
private example : True := by
  funcm_enter

/-- error: funcm_load: not an entailment -/
#guard_msgs in
private example : True := by
  funcm_load

/-- Verify `prog_ext_call!` rejects non-`hasCall` witnesses. -/
private theorem test10_fail_if_success_checks
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp x : BitVec 64)
    (hGoal : emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp)) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp) := by
  fail_if_success prog_ext_call! True.intro
  exact hGoal

/-! ## Test 11 — V5 Exported Pure/SL Helpers (`ProofLib.Core.V5.Helpers` & `AtomSep` Aliases) -/

/-- All 12 canonical helpers resolve cleanly without ambiguity under `open AtomSep AtomSep.IPM
    ProofLib.Core.V5 ProofLib.Arm64.V5`, alongside `ProofLib.Core.V5.*` polymorphic forms. -/
private theorem test11_v5_helpers_unambiguous
    (w32 : BitVec 32) (a q1 q0 : BitVec 64) (m n : Nat) (hle : n ≤ m)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (w32.zeroExtend 64).truncate 32 = w32 ∧
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) ∧
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) ∧
    (AsmCore.leBytes64 q0).length = 8 ∧
    (AsmCore.leBytes32 w32).length = 4 ∧
    AsmCore.leBytes128 (q1 ++ q0) = AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1 ∧
    (ptsToU64 addr .full q0 ⊢ |==> ptsToUninit addr 8) ∧
    (ptsToU32 addr .full w32 ⊢ |==> ptsToUninit addr 4) ∧
    ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) ∧
    ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨trunc32_zext64 w32, bv64_add_ofNat a m n, bv64_sub_ofNat hle,
   leBytes64_len q0, leBytes32_len w32, leBytes128_append64 q1 q0,
   ptsToU64_to_uninit addr q0, ptsToU32_to_uninit addr w32,
   bupd_pair h1 h2, bupd_sep_pair h1 h2,
   ptsTo_split_prefix hk hbs, ptsTo_split_at hk hbs⟩

/-- Qualified `AtomSep.{ptsToU64_to_uninit, ptsToU32_to_uninit, ptsTo_split_at}` concrete aliases. -/
private theorem test11_atomsep_concrete_aliases
    (addr : BitVec 64) (q0 : BitVec 64) (w32 : BitVec 32)
    (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    (ptsToU64 addr .full q0 ⊢ |==> ptsToUninit addr 8) ∧
    (ptsToU32 addr .full w32 ⊢ |==> ptsToUninit addr 4) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨AtomSep.ptsToU64_to_uninit addr q0, AtomSep.ptsToU32_to_uninit addr w32,
   AtomSep.ptsTo_split_at hk hbs⟩

/-- Polymorphic `IpmLogic` helpers in `ProofLib.Core.V5` work over any abstract `IpmLogic Prop_`. -/
private theorem test11_v5_helpers_polymorphic {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v64 : BitVec 64) (v32 : BitVec 32)
    (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    {P1 Q1 P2 Q2 : Prop_} (h1 : L.Entails P1 (L.bupd Q1)) (h2 : L.Entails P2 (L.bupd Q2)) :
    L.Entails (ptsToU64G (L := L) addr .full v64) (L.bupd (L.ptsToUninit addr 8)) ∧
    L.Entails (ptsToU32G (L := L) addr .full v32) (L.bupd (L.ptsToUninit addr 4)) ∧
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) ∧
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) ∧
    L.ptsTo addr dq bs = L.sepConj (L.ptsTo addr dq (bs.take k)) (L.ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) ∧
    L.ptsTo addr dq bs = L.sepConj (L.ptsTo addr dq (bs.take k)) (L.ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨ProofLib.Core.V5.ptsToU64_to_uninit addr v64,
   ProofLib.Core.V5.ptsToU32_to_uninit addr v32,
   ProofLib.Core.V5.bupd_pair h1 h2,
   ProofLib.Core.V5.bupd_sep_pair h1 h2,
   ProofLib.Core.V5.ptsTo_split_prefix hk hbs,
   ProofLib.Core.V5.ptsTo_split_at hk hbs⟩

/-- Pure truncation/offset helpers and polymorphic slice/pair/cons/uninit helpers resolve cleanly
    alongside `AtomSep` and `AtomSep.IPM` under `open AtomSep AtomSep.IPM ProofLib.Core.V5
    ProofLib.Arm64.V5`. -/
private theorem test11_v5_helpers_slice_pair_unambiguous
    (p : BitVec 64) (a b : BitVec 64) (dq : Dfrac)
    (b0 : BitVec 8) (bs : List (BitVec 8)) (off len m n : Nat)
    (hCons : bs.length + 1 ≤ 2 ^ 64)
    (hRange : off + len ≤ bs.length) (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hmn : m + n ≤ 2 ^ 64) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n ∧
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) ∧
    p + BitVec.ofNat 64 (m + n) = p + BitVec.ofNat 64 m + BitVec.ofNat 64 n ∧
    ptsTo p dq (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) =
      (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) ∧
    (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) =
      ptsTo p dq (AsmCore.leBytes128 (b ++ a)) ∧
    ptsTo p dq (b0 :: bs) = (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq bs) ∧
    ptsTo p dq bs =
      (ptsTo p dq (bs.take off) ∗
        (ptsTo (p + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
          ptsTo (p + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) ∧
    ptsTo p dq bs =
      (ptsTo p dq (bs.take off) ∗
        (ptsTo (p + BitVec.ofNat 64 off) dq [bs[off]] ∗
          ptsTo (p + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1)))) ∧
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ⟨trunc32_ofNat64 n,
   bv64_add_ofNat_add p m n,
   ProofLib.Core.V5.bv64_add_ofNat_add p m n,
   ProofLib.Core.V5.ptsTo_pair64_split p dq a b,
   ProofLib.Core.V5.ptsTo_u64_pair_eq p dq a b,
   ProofLib.Core.V5.ptsTo_cons_eq p dq b0 bs hCons,
   ProofLib.Core.V5.ptsTo_split3 hRange hbs,
   ProofLib.Core.V5.ptsTo_split_byte hoff hbs,
   ProofLib.Core.V5.ptsToUninit_split_at p m n hmn⟩

/-- Polymorphic `IpmLogic` slice, pair, cons, byte, and uninit split helpers work over any
    abstract `IpmLogic Prop_`. -/
private theorem test11_v5_helpers_slice_pair_polymorphic {Prop_ : Type} [L : IpmLogic Prop_]
    (p : BitVec 64) (a b : BitVec 64) (dq : Dfrac)
    (b0 : BitVec 8) (bs : List (BitVec 8)) (off len m n : Nat)
    (hCons : bs.length + 1 ≤ 2 ^ 64)
    (hRange : off + len ≤ bs.length) (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hmn : m + n ≤ 2 ^ 64) :
    L.ptsTo p dq (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) =
      L.sepConj (ptsToU64G (L := L) p dq a) (ptsToU64G (L := L) (p + 8#64) dq b) ∧
    L.sepConj (ptsToU64G (L := L) p dq a) (ptsToU64G (L := L) (p + 8#64) dq b) =
      L.ptsTo p dq (AsmCore.leBytes128 (b ++ a)) ∧
    L.ptsTo p dq (b0 :: bs) = L.sepConj (L.ptsTo p dq [b0]) (L.ptsTo (p + 1#64) dq bs) ∧
    L.ptsTo p dq bs =
      L.sepConj (L.ptsTo p dq (bs.take off))
        (L.sepConj (L.ptsTo (p + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo (p + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) ∧
    L.ptsTo p dq bs =
      L.sepConj (L.ptsTo p dq (bs.take off))
        (L.sepConj (L.ptsTo (p + BitVec.ofNat 64 off) dq [bs[off]])
          (L.ptsTo (p + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1)))) ∧
    L.ptsToUninit p (m + n) =
      L.sepConj (L.ptsToUninit p m) (L.ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ⟨ProofLib.Core.V5.ptsTo_pair64_split p dq a b,
   ProofLib.Core.V5.ptsTo_u64_pair_eq p dq a b,
   ProofLib.Core.V5.ptsTo_cons_eq p dq b0 bs hCons,
   ProofLib.Core.V5.ptsTo_split3 hRange hbs,
   ProofLib.Core.V5.ptsTo_split_byte hoff hbs,
   ProofLib.Core.V5.ptsToUninit_split_at p m n hmn⟩

/-! ## Test 12 — `FCVTAS`/`FCVTAU`, `CMGE` (`#0` & 3-Register), & `DMB` Steppers -/

private theorem test12_fcvtas_fcvtau_steppers
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64) (vn : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [.isaRaw 0x188 [0], .isaRaw 0x18f [1]] [.v128 vn]
      (fun env => ⌜env = [
        .int .w64 (evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)),
        .int .w64 ((evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64),
        .v128 vn]⌝) := by
  prog_steps
  exact pure_intro rfl

private theorem test12_cmge_zero_and_threeSame_steppers
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64) (vn vm : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [.isaRaw 0x588 [0], .isaRaw 0x5c8 [1], .isaRaw 0x5e8 [2], .isaRaw 0x307 [3, 4], .isaRaw 0x347 [4, 5], .isaRaw 0x367 [5, 6]]
      [.v128 vn, .v128 vm]
      (fun env => ⌜env.length = 8⌝) := by
  prog_steps
  exact pure_intro rfl

private theorem test12_dmb_barrier_noop (crm : BitVec 4) (s : _root_.Arm64.State) :
    _root_.Arm64.execInstPure (.barrier crm 5#3) s = s.advancePC :=
  execInstPure_dmb crm s

/-! ## Test 13 — Legacy Crypto/SIMD `RawId 0..6`, `11` & Non-Deterministic `preserveLow64` (`0x118`) -/

private theorem test13_legacy_crypto_and_simd_steppers
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64)
    (vd vn vm : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [ .isaRaw 0  [0, 1],    -- aese(vd, vn)
        .isaRaw 1  [1, 2],    -- aesd(vd, vn)
        .isaRaw 2  [3],       -- aesmc(vn)
        .isaRaw 3  [4],       -- aesimc(vn)
        .isaRaw 4  [5, 6],    -- pmull64(vn, vm)
        .isaRaw 5  [5, 6, 7], -- sha256h(vd, vn, vm)
        .isaRaw 6  [7],       -- cnt.16b(vn)
        .isaRaw 11 [8, 9, 7] ] -- sqadd.16b(vn, vm, vd)
      [.v128 vd, .v128 vn, .v128 vm]
      (fun env => ⌜env = [
        .v128 (zipSimdLanes true 8 vn vm (fun a b =>
          aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false)),
        .v128 (mapSimdLanes true 8 vn (fun a =>
          BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))),
        .v128 (sha256Hash vd vn vm true),
        .v128 (evalPmull false true vn vm),
        .v128 (evalAesOp .AESIMC 0#128 vn),
        .v128 (evalAesOp .AESMC 0#128 vn),
        .v128 (evalAesOp .AESD vd vn),
        .v128 (evalAesOp .AESE vd vn),
        .v128 vd, .v128 vn, .v128 vm]⌝) := by
  prog_steps
  exact pure_intro rfl

private theorem test13_legacy_crypto_progArch
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (vd vn vm : BitVec 128) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [ .isaRaw 0 [0, 1],
        .isaRaw 2 [0],
        .isaRaw 4 [0, 4],
        .isaRaw 5 [0, 4, 5],
        .isaRaw 6 [0],
        .isaRaw 11 [0, 6, 5] ]
      [.v128 vd, .v128 vn, .v128 vm]
      (fun env => ⌜env.length = 9⌝) := by
  prog_isa_raw
  prog_isa_raw
  prog_steps
  exact pure_intro rfl

/-- Non-deterministic `preserveLow64` (`0x118`) steps seamlessly inside `prog_steps` and
    `prog_isa_raw`, preserving low 64 bits across consecutive callee-saved `d8..d15` ops. -/
private theorem test13_preserveLow64_auto_prog_steps
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (v8 v9 : BitVec 128) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [ .isaRaw 0x118 [0],   -- preserveLow64(v8) -> v8'
        .isaRaw 0x118 [2],   -- preserveLow64(v9) -> v9'
        .isaRaw 0x118 [1],   -- preserveLow64(v8') -> v8''
        .isaRaw 0x107 [0],   -- v128ToScalar_w64(v8'')
        .isaRaw 0x111 [2] ]  -- fmovXFromD(v9')
      [.v128 v8, .v128 v9]
      (fun env => ⌜envGet env 0 = .int .w64 (v9.truncate 64) ∧
                    envGet env 1 = .int .w64 (v8.truncate 64)⌝) := by
  prog_isa_raw
  prog_steps
  exact pure_intro (by simp_all [envGet])

/-- Explicit `wpOps_isaRaw_preserveLow64_extractLsb'` exposes low-64 equality via `extractLsb' 0 64`. -/
private theorem test13_preserveLow64_extractLsb'
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64) (v : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [.isaRaw 0x118 [0]] [.v128 v]
      (fun env => ⌜∃ v' : BitVec 128, env = [.v128 v', .v128 v] ∧
                    v'.extractLsb' 0 64 = v.extractLsb' 0 64⌝) := by
  refine wpOps_isaRaw_preserveLow64_extractLsb' rfl fun v' hLo => ?_
  prog_steps
  exact pure_intro ⟨v', rfl, hLo⟩

/-- `v5_vcgen` steps directly through consecutive `preserveLow64` (`0x118`) ops and closes
    low-64 preservation VCs using the newly introduced local hypotheses. -/
private theorem test13_preserveLow64_v5_vcgen
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (v8 : BitVec 128) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [ .isaRaw 0x118 [0],
        .isaRaw 0x118 [0],
        .isaRaw 0x107 [0] ]
      [.v128 v8]
      (fun env => ⌜envGet env 0 = .int .w64 (v8.truncate 64)⌝) := by
  v5_vcgen

/-! ## 14. `prog_ext_call!` Ergonomics (Abstract `MidProg`, `ext_none`, & Bare `·` Parsing) -/

private def extVoidSpec : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => match args with | [] => emp | _ => ⌜False⌝
    post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }

private def extGuardedSpec (x : BitVec 64) : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => match args with | [] => ⌜x = 0#64⌝ | _ => ⌜False⌝
    post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }

/-- On abstract `{P : MidProg}` with `hExtNone : P.fns 9 = none` in context,
    `prog_ext_call! => _` auto-closes `ext_none` and unpacks the 0-ret continuation. -/
private theorem test14_prog_ext_call_abstract_prog_none
    (onExit : ProcessOutcome → Prop) (P : MidProg) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (hExtNone : P.fns 9 = none) :
    let ext := baseExt.withCall 9 1 extVoidSpec
    emp ⊢ wpOps (progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [.call 9 1 []] [] (fun env => ⌜env = []⌝) := by
  intro ext
  prog_ext_call! => _
  prog_steps
  exact pure_intro rfl

/-- On abstract `{P : MidProg}` when `P.fns 9 = none` cannot be auto-closed directly,
    `prog_ext_call! => _` exposes `ext_none` cleanly as a solvable goal rather than dropping it
    as an unassigned metavariable. -/
private theorem test14_prog_ext_call_abstract_prog_exposed_ext_none
    (onExit : ProcessOutcome → Prop) (P : MidProg) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (hWrap : ∃ _ : Unit, P.fns 9 = none) :
    let ext := baseExt.withCall 9 1 extVoidSpec
    emp ⊢ wpOps (progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [.call 9 1 []] [] (fun env => ⌜env = []⌝) := by
  intro ext
  prog_ext_call! => _
  · obtain ⟨_, h⟩ := hWrap; exact h
  · prog_steps
    exact pure_intro rfl

/-- Bare `prog_ext_call!` followed immediately by `·` parses cleanly (`·` is not eaten as `hExt`). -/
private theorem test14_prog_ext_call_bare_followed_by_cdot
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) (hx : ∃ _ : Unit, x = 0#64) :
    let ext := baseExt.withCall 9 1 (extGuardedSpec x)
    emp ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [.call 9 1 []] [] (fun _ => emp) := by
  intro ext
  prog_ext_call!
  · obtain ⟨_, h⟩ := hx; exact h
  · intro rets
    cases rets with
    | nil =>
        dsimp only [extGuardedSpec]
        prog_steps
        sep_perm
    | cons _ _ =>
        dsimp only [extGuardedSpec]
        exact pure_sepConj_elim_left False.elim

/-! ## 15. `prog_load` / `prog_steps` `.w32` Sub-Word Load from `ptsToU64` -/

/-- `prog_load` steps `.w32` load at offset 0 of `ptsToU64 p .full v` to `v.truncate 32`,
    preserving `ptsToU64 p .full v` intact. -/
private theorem test15_prog_load_w32_from_ptsToU64_lo
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp p v : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w32 0] [.int .w64 p]
        (fun env => ptsToU64 p .full v ∗ ⌜envGet env 0 = .int .w32 (v.truncate 32)⌝) := by
  prog_load
  prog_steps
  rw [sepConj_comm]; exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- `prog_load` steps `.w32` load at offset 4 (`p + 4#64`) of `ptsToU64 p .full v` to
    `v.extractLsb' 32 32`, preserving `ptsToU64 p .full v` intact. -/
private theorem test15_prog_load_w32_from_ptsToU64_hi
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp p v : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w32 0] [.int .w64 (p + 4#64)]
        (fun env => ptsToU64 p .full v ∗ ⌜envGet env 0 = .int .w32 (v.extractLsb' 32 32)⌝) := by
  prog_load
  prog_steps
  rw [sepConj_comm]; exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- `prog_steps` auto-steps `.w32` high-half load at `ab 0 + 12#64` from `ptsToU64 (ab 0 + 8#64)`. -/
private theorem test15_prog_steps_w32_from_ptsToU64_shifted
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp v : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ptsToU64 (ab 0 + 8#64) .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w32 0] [.int .w64 (ab 0 + 12#64)]
        (fun env => ptsToU64 (ab 0 + 8#64) .full v ∗ ⌜envGet env 0 = .int .w32 (v.extractLsb' 32 32)⌝) := by
  prog_steps
  rw [sepConj_comm]; exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- `prog_steps` falls through to shifted-base matching when `pBase` has explicit `+ 0#64` and `addr` is `b + 4#64`. -/
private theorem test15_prog_steps_w32_from_ptsToU64_zero_shifted
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp v : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ptsToU64 (ab 0 + 0#64) .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w32 0] [.int .w64 (ab 0 + 4#64)]
        (fun env => ptsToU64 (ab 0 + 0#64) .full v ∗ ⌜envGet env 0 = .int .w32 (v.extractLsb' 32 32)⌝) := by
  prog_steps
  rw [sepConj_comm]; exact pure_sepConj_intro_left rfl (Entails.refl _)

/-! ## 16. `prog_steps_block` Called From `wpOps` Stops at Merge Block -/

private def fnTwoBlockMerge : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [.pure (.const .w64 1) [], .pure (.bin .add .w64) [1, 0]]
          term := .br 1 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

/-- Invoking `prog_steps_block` when already inside `wpOps` finishes the current block and stops
    at the target `wpBlockTerm` of `Term.br` without stepping into the merge block. -/
private theorem test16_prog_steps_block_from_wpOps_stops_at_br
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp x : BitVec 64)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hMerge : emp ⊢ wpBlockTerm
      (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } fnTwoBlockMerge ab post tailPost (fun o _ => onExit o)
      1 [.int .w64 (x + 1#64)]) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
      [.pure (.const .w64 1) [], .pure (.bin .add .w64) [1, 0]]
      [.int .w64 x]
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0
        (wpBlockTerm
          (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
          .erased ext { tlsBase := tp } fnTwoBlockMerge ab post tailPost (fun o _ => onExit o))
        post tailPost (.br 1 [0]) env') := by
  prog_steps_block
  exact hMerge

/-! ## 17. Tier-1 Export, `matchGprList` Re-Export, & `Arm64ProgLinked.add` Dot Notation -/

/-- `matchGprList` is re-exported directly from `ProofLib.Arm64.V5`. -/
example : Nat → List Val → (List (BitVec 64) → SepProp) → SepProp :=
  ProofLib.Arm64.V5.matchGprList

/-- `Arm64ProgLinked.add` supports dot notation matching `COOKBOOK.md`. -/
private theorem test17_arm64ProgLinked_dot_add
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor)
    (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc)
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty sym mf) ext stackOf flavor :=
  (arm64ProgLinked_empty hExt).add hCc hLower

private def demoRecCc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [.int .w64],
  retTys := [.int .w64],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- `abiCallOk_of_funcIR_buf_noTpidr_gpr_cc` infers `(nArgs, nRets)` directly from a generated
    record-literal `*_cc` definition with zero explicit `(nArgs := ...)` / `(nRets := ...)` arguments. -/
private theorem test17_abiCallOk_of_funcIR_buf_noTpidr_gpr_cc
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (entry : BitVec 64) (envCtx : Arm64EnvCtx) (flavor : AbiFlavor)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx demoRecCc 0 flavor fnTwoBlockMerge) :
    AbiCallOk onExit entry ctx
      { pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝
        stackNeed := 0 } flavor := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = x0 + 1#64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 (x0 + 1#64)])
      (by dsimp only [List.map]; buf_enter; buf_steps; exact ⟨⟨[], rfl⟩, rfl⟩)
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-! ## 18. `prog_ext_call!` on `Term.tailCall` with Unreduced `(List.map (Val.int .w64) ...).reverse` -/

private def extMemcmp3Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [p1, p2, n] => ptsTo p1 .full [1#8] ∗ ptsTo p2 .full [1#8] ∗ ⌜n = 1#64⌝
      | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)

private theorem test18_prog_ext_call_tailCall_map_reverse
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp p1 p2 n : BitVec 64)
    (hn : n = 1#64) (jump : BlockId → List Val → SepProp)
    (post : List Val → SepProp) :
    let ext := baseExt.withCall 9 1 extMemcmp3Spec
    (ptsTo p1 .full [1#8] ∗ ptsTo p2 .full [1#8]) ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
        (.tailCall 9 1 [2, 1, 0])
        ((List.map (Val.int .w64) [p1, p2, n]).reverse) := by
  intro ext
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_perm

private theorem test18_prog_ext_call_tailCall_abstract_xs
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (xs : List (BitVec 64)) (hLen : xs.length = 3)
    (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) :
    let ext := baseExt.withCall 9 1 (mkV4GprSpec 1 3 1 preFn postFn)
    preFn xs ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => matchGprList 1 rets (postFn xs))
        (.tailCall 9 1 [2, 1, 0])
        ((xs.map (Val.int .w64)).reverse) := by
  intro ext
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_perm

private def fnTailBcmp : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64]
          ops := []
          term := .tailCall 9 1 [2, 1, 0] } ] }

private theorem test18_prog_ext_call_tailCall_from_wpFnTerm_map
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp p1 p2 n : BitVec 64)
    (ab : AllocaId → BitVec 64) (hn : n = 1#64) :
    let ext := baseExt.withCall 9 1 extMemcmp3Spec
    (ptsTo p1 .full [1#8] ∗ ptsTo p2 .full [1#8]) ⊢
      wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } fnTailBcmp ab
        (fun rets => matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
        (fun rets => matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
        (fun o _ => onExit o)
        (List.map (Val.int .w64) [p1, p2, n]) := by
  intro ext
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_perm

private theorem test18_prog_ext_call_tailCall_aapcs_map_reverse
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (rb : MachineRegs) (hn : rb.x2 = 1#64) (jump : BlockId → List Val → SepProp)
    (post : List Val → SepProp) :
    let ext := baseExt.withCall 9 1 extMemcmp3Spec
    (ptsTo rb.x0 .full [1#8] ∗ ptsTo rb.x1 .full [1#8]) ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
        (.tailCall 9 1 [2, 1, 0])
        ((List.map (Val.int .w64) (aapcs64GprVals 3 rb)).reverse) := by
  intro ext
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_perm

/-- Bare `prog_ext_call!` closes a `bcmp`-style tail-call on abstract `(xs.map (Val.int .w64)).reverse`
    directly without falling back to `wpProgTerm_tailCall_ext_gpr1`. -/
private theorem test18_prog_ext_call_tailCall_abstract_xs_bare
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (xs : List (BitVec 64)) (hLen : xs.length = 3)
    (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) :
    let ext := baseExt.withCall 9 1 (mkV4GprSpec 1 3 1 preFn postFn)
    preFn xs ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => matchGprList 1 rets (postFn xs))
        (.tailCall 9 1 [2, 1, 0])
        ((xs.map (Val.int .w64)).reverse) := by
  intro ext
  prog_ext_call!
  intro rets
  sep_perm

/-! ## 19. `buf_load_auto` & `v5_vcgen` Unwrapping `.w64`/`.w32`/`.w16` Loads for `CorePureEval` -/

private def fnWord64HasZero : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .load .w64 0,
              .pure (.const .w64 0x0101010101010101) [],
              .pure (.bin .sub .w64) [1, 0],
              .pure (.un .not .w64) [2],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0x8080808080808080) [],
              .pure (.bin .and .w64) [1, 0] ]
          term := .ret [0] } ] }

/-- `buf_load_auto` / `v5_vcgen` unwraps `.w64` loads via `BufCell.read_init_w64` so `CorePureEval`
    reduces word-at-a-time arithmetic (`sub`/`not`/`and`) cleanly without `Val.decodeLE`. -/
private theorem test19_buf_load_auto_w64_v5_vcgen
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 8 ≤ bs.length) :
    let w := AsmCore.word64OfBytesLE bs off
    let expected := ((w - 0x0101010101010101#64) &&& (~~~w)) &&& 0x8080808080808080#64
    BufReaches (promoteFn fnWord64HasZero Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => out = .ret [.int .w64 expected] [] ∧ m' = [.init base dq bs])
      0 [.int .w64 (base + BitVec.ofNat 64 off)] (initRegs Mem2RegPlan.empty) [.init base dq bs] := by
  intro w expected
  v5_vcgen

private def fnWord32And16 : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .load .w32 0,
              .pure (.const .w32 1) [],
              .pure (.bin .add .w32) [1, 0],
              .load .w16 3,
              .pure (.const .w16 2) [],
              .pure (.bin .xor .w16) [1, 0] ]
          term := .ret [3, 0] } ] }

/-- `buf_load_auto` / `v5_vcgen` unwraps `.w32` and `.w16` loads via `BufCell.read_init_w{32,16}`
    so downstream `CorePureEval` ops reduce cleanly. -/
private theorem test19_buf_load_auto_w32_w16_v5_vcgen
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 4 ≤ bs.length) :
    BufReaches (promoteFn fnWord32And16 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        out = .ret [.int .w32 (AsmCore.word32OfBytesLE bs off + 1#32),
                    .int .w16 (AsmCore.word16OfBytesLE bs off ^^^ 2#16)] [] ∧
        m' = [.init base dq bs])
      0 [.int .w64 (base + BitVec.ofNat 64 off)] (initRegs Mem2RegPlan.empty) [.init base dq bs] := by
  v5_vcgen

/-! ## 20. Void `prog_ext_call!` Clean `env` & `wpProgTerm_tailCall_ext` With `spec.pre = emp` -/

/-- Void `prog_ext_call! => _` reduces `[].reverse ++ env` directly to `env` with no lingering
    `List.reverse` / `HAppend.hAppend` wrapper before downstream ops execute. -/
private theorem test20_prog_ext_call_void_clean_env
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (p q : BitVec 64) (bs0 bs1 : List (BitVec 8))
    (k : List Val → SepProp) :
    let voidSpec : V4CallSpec SepProp :=
      { cc := 1
        pre := fun args => matchGprList 2 args fun _ => ptsTo p .full bs0
        post := fun _ rets => ⌜rets = []⌝ ∗ ptsTo p .full bs1 }
    let ext := baseExt.withCall 7 1 voidSpec
    (ptsTo p .full bs0 ∗ ptsTo q .full bs0) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.call 7 1 [1, 0], .pure (.bin .add .w64) [1, 0]]
        [.int .w64 q, .int .w64 p]
        (fun env' =>
          match env' with
          | [.int .w64 s, .int .w64 _, .int .w64 _] =>
              ⌜s = p + q⌝ ∗ ptsTo p .full bs1 ∗ ptsTo q .full bs0
          | _ => k env') := by
  intro voidSpec ext
  prog_ext_call! => _
  run_tac do
    let tgt ← Lean.Elab.Tactic.getMainTarget
    if (tgt.find? fun e => e.isConstOf ``List.reverse || e.isConstOf ``HAppend.hAppend).isSome then
      throwError "expected clean env without List.reverse / HAppend.hAppend, got:\n{tgt}"
  prog_steps
  exact pure_sepConj_intro_left rfl (by sep_perm)

/-- `wpProgTerm_tailCall_ext_empPre` closes a `Term.tailCall` with `spec.pre = fun _ => emp`
    and non-empty caller state without needing an explicit `(F := ...)` annotation. -/
private theorem test20_wpProgTerm_tailCall_ext_empPre
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (dst : BitVec 64) (bs : List (BitVec 8)) (a b : BitVec 64)
    (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) :
    let empSpec : V4CallSpec SepProp :=
      { cc := 1
        pre := fun _ => emp
        post := fun args rets =>
          match args with
          | [.int .w64 x, .int .w64 y] => ⌜rets = [.int .w64 (x ^^^ y)]⌝
          | _ => ⌜False⌝ }
    let ext := baseExt.withCall 8 1 empSpec
    ptsTo dst .full bs ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => ⌜rets = [.int .w64 (a ^^^ b)]⌝ ∗ ptsTo dst .full bs)
        (.tailCall 8 1 [1, 0])
        [.int .w64 b, .int .w64 a] := by
  intro empSpec ext
  exact arm64WpProgTerm_tailCall_ext_empPre rfl (Or.inl ⟨rfl, rfl, rfl⟩) fun rets => by
    dsimp only [empSpec, envGetList, envGet]
    exact Entails.refl _

/-- `wpProgTerm_tailCall_ext_noFrame` closes a frame-free `Term.tailCall` when both `Pre` and
    `spec.pre` are `emp` without synthesizing an implicit `F`. -/
private theorem test20_wpProgTerm_tailCall_ext_noFrame_emp
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (a b : BitVec 64)
    (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) :
    let empSpec : V4CallSpec SepProp :=
      { cc := 1
        pre := fun _ => emp
        post := fun _ rets => ⌜rets = [.int .w64 (a ^^^ b)]⌝ }
    let ext := baseExt.withCall 8 1 empSpec
    emp ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => ⌜rets = [.int .w64 (a ^^^ b)]⌝)
        (.tailCall 8 1 [1, 0])
        [.int .w64 b, .int .w64 a] := by
  intro empSpec ext
  exact wpProgTerm_tailCall_ext_noFrame (A := arm64V4Arch) (lm := .erased)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) (Entails.refl _) fun rets => Entails.refl _

/-- `prog_ext_call!` also closes a `Term.tailCall` when `spec.pre = fun _ => emp`. -/
private theorem test20_prog_ext_call_tailCall_empPre
    (onExit : ProcessOutcome → Prop) (baseExt : Arm64EnvCtx) (tp : BitVec 64)
    (dst : BitVec 64) (bs : List (BitVec 8)) (a b : BitVec 64)
    (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) :
    let empSpec : V4CallSpec SepProp :=
      { cc := 1
        pre := fun _ => emp
        post := fun _ rets => ⌜rets = [.int .w64 (a ^^^ b)]⌝ }
    let ext := baseExt.withCall 8 1 empSpec
    ptsTo dst .full bs ⊢
      wpTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 0 jump post
        (fun rets => ⌜rets = [.int .w64 (a ^^^ b)]⌝ ∗ ptsTo dst .full bs)
        (.tailCall 8 1 [1, 0])
        [.int .w64 b, .int .w64 a] := by
  intro empSpec ext
  prog_ext_call!
  intro rets
  exact Entails.refl _

/-! ## 21. `prog_load` & `prog_steps_block` With `ptsTo base dq (a ++ b)` in LHS -/

private def fnLoadAfterAppendPtsTo : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [.load .w64 0]
          term := .br 1 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

/-- `prog_load` and `prog_steps_block` succeed when `ptsTo base dq (a ++ b)` is present in the
    LHS (`fastInferByteLen?` uses `mkAppOptM ``List.length_append #[none, some a, some b]`). -/
private theorem test21_prog_load_with_append_ptsTo_in_lhs
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp base p v1 v2 v : BitVec 64)
    (dq : Dfrac) (ab : AllocaId → BitVec 64) :
    ptsTo base dq (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) ∗ ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w64 0] [.int .w64 p]
        (fun env =>
          ptsTo base dq (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) ∗
          ptsToU64 p .full v ∗
          ⌜envGet env 0 = .int .w64 v⌝) := by
  prog_load
  prog_steps
  exact sepConj_mono_right _ (by rw [sepConj_comm]; exact pure_sepConj_intro_left rfl (Entails.refl _))

/-- `prog_steps_block` does not abort when `ptsTo base dq (a ++ b)` (including abstract byte
    lists with local length hypotheses exercising `inferByteListLen?`) is in the LHS. -/
private theorem test21_prog_steps_block_with_abstract_append_ptsTo
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp base p v : BitVec 64)
    (dq : Dfrac) (a b : List (BitVec 8)) (_ha : a.length = 8) (_hb : b.length = 8)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hMerge : ptsTo base dq (a ++ b) ∗ ptsToU64 p .full v ⊢ wpBlockTerm
      (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } fnLoadAfterAppendPtsTo ab post tailPost (fun o _ => onExit o)
      1 [.int .w64 v]) :
    ptsTo base dq (a ++ b) ∗ ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
        [.load .w64 0] [.int .w64 p, .int .w64 base]
        (fun env' => wpTerm
          (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
          .erased ext 0
          (wpBlockTerm
            (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
            .erased ext { tlsBase := tp } fnLoadAfterAppendPtsTo ab post tailPost (fun o _ => onExit o))
          post tailPost (.br 1 [0]) env') := by
  prog_steps_block
  exact hMerge

/-- `prog_reclaim` reclaims `ptsTo (ab 0) .full (a ++ b)` into `ptsToUninit (ab 0) 16` via
    `fastInferByteLen?` (`mkAppOptM ``List.length_append #[none, some a, some b]`). -/
private theorem test21_prog_reclaim_with_append_ptsTo
    (v1 v2 : BitVec 64) (ab : AllocaId → BitVec 64) :
    ptsTo (ab 0) .full (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) ⊢
      |==> (ptsToUninit (ab 0) 16) := by
  prog_reclaim

/-! ## 22. Join-Block May-Defined `Option` Payload Diamond & Call-Fallthrough `Op.undef` -/

section JoinMayDefinedTests

open ProofLib.V4.L1

private def test22_wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def test22_diamondCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0, Arm64Loc.x1]
    retLocs := [Arm64Loc.x0]
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64, .int .w64]
    retTys := [.int .w64]
    stackAlign := 16
    callerReturnSlot := false }

private def test22_diamondCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some test22_diamondCc else none }

private def test22_diamondAtom : CodeAtom :=
  { id := ⟨"widget_option_diamond", 0⟩
    bytes := test22_wordsToBytes
      [ 0xb4000080#32, 0xd280054d#32, 0xd2800c6e#32, 0x14000003#32,
        0xd2800000#32, 0x14000001#32, 0xb4000080#32, 0xf900002d#32,
        0x8b0e01a0#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32 ]
    align := 4
    relocs := [] }

private def test22_diamondHints : Arm64AtomHints :=
  let allInReg := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp test22_diamondCc
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0x0, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false },
        { off := 0x4, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false },
        { off := 0x10, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false, undefLocs := [Arm64Loc.x13, Arm64Loc.x14] },
        { off := 0x18, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x13, Arm64Loc.x14], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false },
        { off := 0x1c, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x13, Arm64Loc.x14], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false },
        { off := 0x28, insnsLen := 2, entryLocs := [], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [], dead := false } ] }

private def test22_diamondL1 : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [2, 0]]
          term := Term.condBr 0 2 [2] 1 [3, 2] },
        { params := [.int .w64, .int .w64]
          ops := [Op.pure (.const .w64 42#64) [], Op.pure (.const .w64 99#64) []]
          term := Term.br 3 [3, 2, 1, 0] },
        { params := [.int .w64]
          ops := [Op.undef (.int .w64), Op.undef (.int .w64), Op.pure (.const .w64 0#64) []]
          term := Term.br 3 [0, 3, 2, 1] },
        { params := [.int .w64, .int .w64, .int .w64, .int .w64]
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [4, 0]]
          term := Term.condBr 0 5 [] 4 [4, 3, 2] },
        { params := [.int .w64, .int .w64, .int .w64]
          ops := [Op.store .w64 2 1, Op.pure (.bin .add .w64) [1, 0]]
          term := Term.ret [0] },
        { params := []
          ops := [Op.pure (.const .w64 0#64) []]
          term := Term.ret [0] } ] }

/-- Kernel-checked `checkArm64Atom` certificate for the 2-predecessor `Option::Some`/`Option::None`
    diamond where `B_none` seeds `undefLocs := [x13, x14]` and `B_join`/`B_use` keep `x13, x14`
    in `entryLocs` with zero post-join `Op.undef`. -/
private theorem test22_optionPayloadDiamond_atom_ok :
    checkArm64Atom test22_diamondAtom test22_diamondCcTable test22_diamondHints test22_diamondL1 = true := by
  decide +kernel

/-- On the `Some` path (`tag ≠ 0#64`), the lifted diamond preserves the `x13 = 42, x14 = 99`
    payload registers across `B_join` into `B_use`, storing `42#64` to `[outPtr]` and returning
    `141#64` (`42 + 99`). -/
private theorem test22_optionPayloadDiamond_some_preserves_payload
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp tag outPtr oldVal : BitVec 64)
    (hSome : tag ≠ 0#64) (ab : AllocaId → BitVec 64) :
    ptsToU64 outPtr .full oldVal ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } test22_diamondL1 ab
        (fun rets => ptsToU64 outPtr .full 42#64 ∗ ⌜rets = [.int .w64 141#64]⌝)
        (fun _ => ⌜False⌝) (fun o _ => onExit o)
        0 [.int .w64 tag, .int .w64 outPtr] := by
  prog_steps
  simp only [beq_iff_eq, hSome, ↓reduceIte]
  prog_steps
  simp only [beq_iff_eq, hSome, ↓reduceIte]
  prog_steps
  rw [sepConj_emp]
  exact pure_sepConj_intro_right rfl (Entails.refl _)

/-- On the `None` path (`tag = 0#64`), `B_none`'s `Op.undef` edge args are ignored after the
    join tag check and the function returns `0#64` without modifying `[outPtr]`. -/
private theorem test22_optionPayloadDiamond_none_returns_zero
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp outPtr oldVal : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ptsToU64 outPtr .full oldVal ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } test22_diamondL1 ab
        (fun rets => ptsToU64 outPtr .full oldVal ∗ ⌜rets = [.int .w64 0#64]⌝)
        (fun _ => ⌜False⌝) (fun o _ => onExit o)
        0 [.int .w64 0#64, .int .w64 outPtr] := by
  prog_steps
  exact pure_sepConj_intro_right rfl (Entails.refl _)

private def test22_callFallCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0]
    retLocs := [Arm64Loc.x0]
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64]
    retTys := [.int .w64]
    stackAlign := 16
    callerReturnSlot := false }

private def test22_callFallCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 || id == 1 then some test22_callFallCc else none }

private def test22_callFallAtom : CodeAtom :=
  { id := ⟨"widget_option_call_fallthrough", 0⟩
    bytes := test22_wordsToBytes
      [ 0xa9bf7bfd#32, 0xb50000e0#32, 0xd2800000#32, 0x94000000#32,
        0xb40000c0#32, 0xaa0d03e0#32, 0xa8c17bfd#32, 0xd65f03c0#32,
        0xd280054d#32, 0x17fffffb#32, 0xd2800000#32, 0xa8c17bfd#32,
        0xd65f03c0#32 ]
    align := 4
    relocs := [{ offset := 0xc, kind := .call26, target := .sym "helper" false, addend := 0 }] }

private def test22_callFallHints : Arm64AtomHints :=
  let allInReg := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp test22_callFallCc
  let savedSpilled : PreservedMap Arm64Loc :=
    [ (Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg),
      (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg),
      (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg),
      (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64),
      (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg),
      (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg),
      (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg) ]
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .saved]
    spills := []
    callees := [{ sym := 0, target := .sym "helper" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }]
    blocks :=
      [ { off := 0x0, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := 0, saved := allInReg, retState := .inReg, freeSlots := [-16, -8], dead := false },
        { off := 0x8, insnsLen := 2, entryLocs := [], spOff := -16, saved := savedSpilled, retState := .spilled (-8) .w64, freeSlots := [], dead := false },
        { off := 0x10, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x13], spOff := -16, saved := savedSpilled, retState := .spilled (-8) .w64, freeSlots := [], dead := false },
        { off := 0x14, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x13], spOff := -16, saved := savedSpilled, retState := .spilled (-8) .w64, freeSlots := [], dead := false },
        { off := 0x20, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := -16, saved := savedSpilled, retState := .spilled (-8) .w64, freeSlots := [], dead := false },
        { off := 0x28, insnsLen := 3, entryLocs := [], spOff := -16, saved := savedSpilled, retState := .spilled (-8) .w64, freeSlots := [], dead := false } ] }

private def test22_callFallL1 : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.cmp .ne .w64) [1, 0]]
          term := Term.condBr 0 4 [2] 1 [] },
        { params := []
          ops := [Op.pure (.const .w64 0#64) [], Op.call 0 1 [0], Op.undef (.int .w64)]
          term := Term.br 2 [1, 0] },
        { params := [.int .w64, .int .w64]
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [2, 0]]
          term := Term.condBr 0 5 [] 3 [2] },
        { params := [.int .w64]
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 1]]
          term := Term.ret [0] },
        { params := [.int .w64]
          ops := [Op.pure (.const .w64 42#64) []]
          term := Term.br 2 [1, 0] },
        { params := []
          ops := [Op.pure (.const .w64 0#64) []]
          term := Term.ret [0] } ] }

/-- Kernel-checked `checkArm64Atom` certificate when a predecessor ends in `bl helper` (clobbering
    `x13`) and falls through directly to a partial-def join block via trailing `Op.undef` edge args
    (`checkFallthroughUndefLocMap`). -/
private theorem test22_optionPayloadCallFallthrough_atom_ok :
    checkArm64Atom test22_callFallAtom test22_callFallCcTable test22_callFallHints test22_callFallL1 = true := by
  decide +kernel

end JoinMayDefinedTests

end ProofLib.Arm64.Testing.V5.UnitTests
