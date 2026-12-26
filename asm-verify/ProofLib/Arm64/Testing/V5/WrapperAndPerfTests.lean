/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5

/-!
# ProofLib V5 Wrapper Combinator, `BufReaches` 32-Store, & Load-Exact Regression Tests

Covers all 5 0-TCB ProofLib V5 ergonomics & performance additions:
1. One-shot single-function wrapper linking combinator (`abiCallOk_of_midFn_ext`,
   `Arm64ExtCallee.ofAbiCallOk`, `FnSpecAt.ofAbiCallOk[_sret|_sret_first]`) and unified
   `env.withCall` dot-notation (zero V4/V5 shadowing).
2. `v5_vcgen` / `BufReaches` 32-store sequential `.w8` zeroize (both abstract `bs` with
   `bs.length = 32` and concrete 32-byte list reduced in place to `List.replicate 32 0#8`).
3. `prog_ext_call!` with `AtomSep.sepExists` callee preconditions (both `Type` existentials
   with distracting pure hypotheses in context and `Prop` existentials), `ElimBupd` on
   `wpBlockTerm` (`ipm update` on an opaque `V4Fn`), and `@[simp]` `LinkPlacement.resolveTarget`.
4. `runProgLoadExact` fast path across 20 sequential `.w64` stack loads (`ab 0 + 0..152`) plus
   `.w32` and `.w128` scalar `ptsToU*` loads under default 200k heartbeats.
5. Concrete `SepProp` `ProofLib.Arm64.V5.bupd_pair` (using `∗`, zero `IpmLogic.sepConj` leakage)
   composing directly with `sep_apply`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.WrapperAndPerfTests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

private def gpr1Cc : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def gpr2VoidCc : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0 false

private def testCcTable : CallConvTable Arm64Loc where
  lookup
    | 0 => some gpr1Cc
    | 1 => some gpr1Cc
    | 2 => some gpr2VoidCc
    | _ => none

/-! ## 1. One-Shot 2-Callee Wrapper (`abiCallOk_of_midFn_ext`, ~10 LOC) & `withCall` Dot-Notation -/

/-- Simple 2-callee wrapper: `y := callee0(x0); z := callee1(y); return z`. -/
private def fnTwoCalleeWrap : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks := [
    { params := [.int .w64]
      ops := [
        .call 0 1 [0],  -- env[0] = r0
        .call 1 1 [0]   -- env[0] = r1
      ]
      term := .ret [0] }
  ]

private def addConstAbiSpec (k : BitVec 64) (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + k⌝

/-- 2-callee wrapper proved end-to-end with `abiCallOk_of_midFn_ext` in ~10 LOC (zero `*SymAddr`,
    `*StackOf`, `*V4Spec`, `*Ext`, `*Prog`, `Arm64ExtSound`, or `Arm64ProgLinked` boilerplate). -/
theorem test_1_abiCallOk_of_midFn_ext_two_callees {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {entry addr0 addr1 : BitVec 64}
    (h0 : AbiCallOk onExit addr0 ctx (addConstAbiSpec 1#64 16) .sysv)
    (h1 : AbiCallOk onExit addr1 ctx (addConstAbiSpec 2#64 24) .sysv)
    (hLower : ∀ (symAddr : SymId → BitVec 64) (stackNeed : SymId → Nat) (envCtx : Arm64EnvCtx),
      envCtx.symAddr = symAddr → envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = testCcTable →
      (∀ s cId c sig sp, testCcTable.lookup cId = some c →
        callConvToCallSig? c (stackNeed s) .sysv = some sig → envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx gpr1Cc 40 .sysv (fun _ => True) fnTwoCalleeWrap) :
    AbiCallOk onExit entry ctx (addConstAbiSpec 3#64 40) .sysv :=
  abiCallOk_of_midFn_ext (ccTable := testCcTable) 2 0 1 1 fnTwoCalleeWrap
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 addr0 (fun _ => emp)
        (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 1#64⌝ | _, _ => ⌜False⌝)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) h0,
      Arm64ExtCallee.ofAbiCallOk 1 1 1 1 addr1 (fun _ => emp)
        (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 2#64⌝ | _, _ => ⌜False⌝)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) h1 ]
    40 (fun _ => emp)
    (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 3#64⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx hS hI hC hCalls => hLower _ _ envCtx hS hI hC hCalls)
    (fun xs hLen => by
      match xs, hLen with
      | [x], _ =>
          prog_inline; intro _ _; prog_steps
          prog_ext_call! => r0
          refine pure_sepConj_elim_left fun hr0 => ?_
          prog_ext_call! => r1
          refine pure_sepConj_elim_left fun hr1 => ?_
          prog_steps
          exact Entails.trans (sepConj_elim_right _ _) (pure_intro (by rw [hr1, hr0]; bv_omega)))

/-- Verify dot-notation `env.withCall` resolves to the canonical definition matching
    `arm64ExtSound_withCall` with zero V4/V5 shadowing, and verify `FnSpecAt.ofAbiCallOk*`. -/
theorem test_1b_withCall_dot_notation_and_fnSpecAt_ofAbiCallOk
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {addr : BitVec 64} (hOk : AbiCallOk onExit addr ctx (addConstAbiSpec 1#64 16) .sysv) :
    Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty (fun _ => addr) testCcTable).withCall 0 1
        (mkV4GprSpec 1 1 1 (fun _ => emp)
          (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 1#64⌝ | _, _ => ⌜False⌝)))
      (fun _ => 16) .sysv :=
  arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) rfl
    (callConvToCallSig?_aapcs64C 1 1 16 .sysv (by omega) (by omega))
    (FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk)

example := @FnSpecAt.ofAbiCallOk_sret
example := @FnSpecAt.ofAbiCallOk_sret_first

/-! ## 2. `v5_vcgen` on 32 Sequential `.w8` Stores in `BufReaches` -/

/-- Build a 32-byte zeroize `V4Fn` performing 32 sequential `.store .w8` ops at `base + 0..31`. -/
private def zeroize32Ops : List Op :=
  (.pure (.const .w64 0#64) []) ::
  (.pure (.trunc .w64 .w8) [0]) ::
  ((List.range 32).flatMap fun i =>
    let baseIdx := 2 + 2 * i
    let zeroIdx := 2 * i
    [ .pure (.const .w64 (BitVec.ofNat 64 i)) [],
      .pure (.bin .add .w64) [baseIdx + 1, 0],
      .store .w8 0 (zeroIdx + 2) ])

private def fnZeroize32 : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks := [
    { params := [.int .w64]
      ops := zeroize32Ops
      term := .ret [] }
  ]

/-- 32 sequential `.w8` stores on an abstract 32-byte buffer (`bs.length = 32`) close cleanly
    via `v5_vcgen` without stalling after store #9. -/
theorem test_2a_bufReaches_32_w8_stores_abstract (base : BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 32) :
    BufReaches (promoteFn fnZeroize32 Mem2RegPlan.empty) (fun _ => 0#64) (fun _ => 0#64) 0#64
      (fun out m' =>
        out = .ret [] [] ∧
        ∃ bs', m' = [.init base .full bs'] ∧ bs'.length = 32)
      0 [.int .w64 base] [] [.init base .full bs] := by
  v5_vcgen
  exact ⟨rfl, _, rfl, by simp [hLen]⟩

/-- 32 sequential `.w8` stores on a concrete 32-byte buffer simplify every ground-index `List.set`
    in place and close `m' = [.init base .full (List.replicate 32 0#8)]` in 1 line (`v5_vcgen`). -/
theorem test_2b_bufReaches_32_w8_stores_concrete (base : BitVec 64) :
    BufReaches (promoteFn fnZeroize32 Mem2RegPlan.empty) (fun _ => 0#64) (fun _ => 0#64) 0#64
      (fun out m' => out = .ret [] [] ∧ m' = [.init base .full (List.replicate 32 0#8)])
      0 [.int .w64 base] []
      [.init base .full
        [1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8,
         9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8, 16#8,
         17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8,
         25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8, 32#8]] := by
  v5_vcgen

/-! ## 3. `prog_ext_call!` `sepExists` + `ElimBupd` on `wpBlockTerm` + `resolveTarget` Simp -/

private def extSepExistsSpec : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun xs => match xs with
      | [out, _] => AtomSep.sepExists fun bs : List (BitVec 8) => ⌜bs.length = 32⌝ ∗ ptsTo out .full bs
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [out, _] => ptsTo out .full (List.replicate 32 0#8)
      | _ => ⌜False⌝)

private def extSepExistsPropSpec : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun xs => match xs with
      | [out, _] => AtomSep.sepExists fun _ : out ≠ 0#64 => ptsTo out .full (List.replicate 32 0#8)
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [out, _] => ptsTo out .full (List.replicate 32 1#8)
      | _ => ⌜False⌝)

private def extSepExistsEnv : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (fun _ => 0#64) testCcTable).withCall 0 2 extSepExistsSpec).withCall 1 2 extSepExistsPropSpec

/-- `prog_ext_call!` instantiates `AtomSep.sepExists` (`Type` AND `Prop`) callee preconditions
    even with a distracting `hKey : key.length = 32` in the local context. -/
theorem test_3a_prog_ext_call_sepExists (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (out inp : BitVec 64)
    (key oldOut : List (BitVec 8)) (hKey : key.length = 32) (hOld : oldOut.length = 32)
    (hNe : out ≠ 0#64) (F : SepProp) :
    (ptsTo out .full oldOut ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty extSepExistsEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased extSepExistsEnv { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 0 2 [1, 0], .call 1 2 [1, 0]] [.int .w64 inp, .int .w64 out]
        (fun _ => ptsTo out .full (List.replicate 32 1#8) ∗ F) := by
  have _ := hKey
  prog_ext_call! => _
  prog_ext_call! => _
  prog_steps
  exact Entails.refl _

/-- Opaque `V4Fn` whose block 0 enters with a `.pure` op followed by a `.call` (absorbing `|==>`). -/
private def fnBupdBlock : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks := [
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 0#64) [], .call 0 2 [2, 1]]
      term := .ret [] }
  ]

/-- `ipm update` eliminates `|==>` directly on an opaque `wpBlockTerm` goal with zero manual
    `arm64WpProgOps_call_ext_bupd` or `Fact` boilerplate. -/
theorem test_3b_elimBupd_on_wpBlockTerm (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (out inp : BitVec 64)
    (oldOut : List (BitVec 8)) (hOld : oldOut.length = 32) (F : SepProp) :
    ((|==> ptsTo out .full oldOut) ∗ F) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased MidProg.empty extSepExistsEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased extSepExistsEnv { tlsBase := 0#64 } fnBupdBlock ab
        (fun _ => ptsTo out .full (List.replicate 32 0#8) ∗ F)
        (fun _ => ptsTo out .full (List.replicate 32 0#8) ∗ F)
        (fun o _ => onExit o) 0 [.int .w64 out, .int .w64 inp] := by
  ipm enter as [hOut, hF]
  ipm update hOut from hyp hOut
  ipm exit
  prog_steps
  prog_ext_call! => _
  prog_steps
  sep_perm

/-- `@[simp]` simplifies `pl.resolveTarget (.atom id 0) 0` and `pl.resolveTarget (.sym name w) 0`. -/
theorem test_3c_resolveTarget_simp (pl : LinkPlacement) (id : AtomId) (name : String) (w : Bool) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id ∧
    pl.resolveTarget (.sym name w) 0 = pl.symAddr name := by
  simp

/-! ## 4. `runProgLoadExact` Fast Path on 20 Sequential Stack Loads (<200k Heartbeats) -/

/-- 20 sequential `.load .w64` ops from `ab 0 + 8*i` (`i = 0..19`). -/
private def stack20LoadOps : List Op :=
  (List.range 20).flatMap fun i =>
    [ .pure (.allocaAddr 0 0) [],
      .pure (.const .w64 (BitVec.ofNat 64 (8 * i))) [],
      .pure (.bin .add .w64) [1, 0],
      .load .w64 0 ]

private def stack20Pts (ab : AllocaId → BitVec 64) (v : Nat → BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 0#64) .full (v 0) ∗
  ptsToU64 (ab 0 + 8#64) .full (v 1) ∗
  ptsToU64 (ab 0 + 16#64) .full (v 2) ∗
  ptsToU64 (ab 0 + 24#64) .full (v 3) ∗
  ptsToU64 (ab 0 + 32#64) .full (v 4) ∗
  ptsToU64 (ab 0 + 40#64) .full (v 5) ∗
  ptsToU64 (ab 0 + 48#64) .full (v 6) ∗
  ptsToU64 (ab 0 + 56#64) .full (v 7) ∗
  ptsToU64 (ab 0 + 64#64) .full (v 8) ∗
  ptsToU64 (ab 0 + 72#64) .full (v 9) ∗
  ptsToU64 (ab 0 + 80#64) .full (v 10) ∗
  ptsToU64 (ab 0 + 88#64) .full (v 11) ∗
  ptsToU64 (ab 0 + 96#64) .full (v 12) ∗
  ptsToU64 (ab 0 + 104#64) .full (v 13) ∗
  ptsToU64 (ab 0 + 112#64) .full (v 14) ∗
  ptsToU64 (ab 0 + 120#64) .full (v 15) ∗
  ptsToU64 (ab 0 + 128#64) .full (v 16) ∗
  ptsToU64 (ab 0 + 136#64) .full (v 17) ∗
  ptsToU64 (ab 0 + 144#64) .full (v 18) ∗
  ptsToU64 (ab 0 + 152#64) .full (v 19)

/-- 20 sequential `.w64` stack loads step cleanly under default 200k heartbeats via `runProgLoadExact`. -/
theorem test_4a_runProgLoadExact_20_stack_loads (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (v : Nat → BitVec 64) :
    stack20Pts ab v ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty (Arm64EnvCtx.empty (fun _ => 0#64) testCcTable) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (Arm64EnvCtx.empty (fun _ => 0#64) testCcTable) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        stack20LoadOps []
        (fun env' => ⌜envGet env' 0 = .int .w64 (v 19)⌝ ∗ stack20Pts ab v) := by
  dsimp only [stack20Pts, stack20LoadOps, List.range, List.range.loop, List.flatMap, List.append]
  prog_steps
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- `runProgLoadExact` also handles `.w32` (`ptsToU32`) and `.w128` (`ptsToU128`) exact loads. -/
theorem test_4b_runProgLoadExact_w32_and_w128 (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (p32 p128 : BitVec 64) (v32 : BitVec 32) (v128 : BitVec 128) :
    (ptsToU32 p32 .full v32 ∗ ptsToU128 p128 .full v128) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty (Arm64EnvCtx.empty (fun _ => 0#64) testCcTable) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (Arm64EnvCtx.empty (fun _ => 0#64) testCcTable) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.load .w32 1, .load .w128 1] [.int .w64 p128, .int .w64 p32]
        (fun env' =>
          ⌜envGet env' 0 = .v128 v128 ∧ envGet env' 1 = .int .w32 v32⌝ ∗
          ptsToU32 p32 .full v32 ∗ ptsToU128 p128 .full v128) := by
  prog_steps
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-! ## 5. Concrete `ProofLib.Arm64.V5.bupd_pair` (Zero `IpmLogic.sepConj` Leakage) -/

theorem test_5_bupd_pair_concrete_sepConj (p1 p2 : BitVec 64) (v1 v2 : BitVec 64) (F : SepProp) :
    (ptsToU64 p1 .full v1 ∗ ptsToU64 p2 .full v2 ∗ F) ⊢
      |==> (ptsToUninit p1 8 ∗ ptsToUninit p2 8 ∗ F) := by
  sep_apply (ProofLib.Arm64.V5.bupd_pair
    (ProofLib.Arm64.V5.ptsToU64_to_uninit p1 v1)
    (ProofLib.Arm64.V5.ptsToU64_to_uninit p2 v2))
  exact bupd_intro _

end ProofLib.Arm64.Testing.V5.WrapperAndPerfTests
