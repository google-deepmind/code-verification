/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Auto

/-!
# Positive & Negative Regression Tests for `ProofLibCoreAuto` & `ProofLibArm64Auto`

Exercises `AllocaId`-safe relevance pruning, bit-level and `ByteArray` solvers, `regsOfVals_gprs*`
(5–8 args), `matchGprList_{3,4}_elim`, `MidSpecOk` / `wpProgCallN` internal calls, `Op.assert`,
`v5_auto` branching/closing, `sl_frame` partial residuals, `sl_apply`/`sl_have`/`sl_pack`, and
`#guard_msgs` failure diagnostics.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Auto.Regression

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5

/-! ## 1. `AllocaId`-Safe Pure Pruning, Bit-Ops, & `ByteArray` Solvers -/

/-- `bv_nat` / `auto_pure_fast` keeps `AllocaId` (`ab 0`) hypotheses intact even in the presence
    of heavy spatial/WP hypotheses. -/
example {ext : Arm64EnvCtx} (ab : AllocaId → BitVec 64)
    (P : SepProp) (hSp : P ⊢ ptsTo (ab 0) .full [0#8])
    (_hExt : ext.calls 1 1 (V4CallSpec.ofCallSpec 1 (.fn0 (pre := emp) (post := fun _ => emp))))
    (hBound : (ab 0).toNat + 64 ≤ 2 ^ 48) :
    (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 48 := by
  have _ := hSp
  auto_pure_fast

/-- `v5_bv_solve` normalizes `bvClz (bvRbit v) = bvCtz v`, `bvRbit (bvRbit v)`, and `bvBswap`. -/
example (v : BitVec 64) : bvClz (bvRbit v) = bvCtz v := by
  v5_bv_solve

example (v : BitVec 64) : bvRbit (bvRbit v) = v := by
  v5_bv_solve

example (v : BitVec 32) : bvBswap .w32 (bvBswap .w32 v) = v := by
  v5_bv_solve

example : bvClz (BitVec.ofNat 64 0) = 64 ∧ bvCtz (BitVec.ofNat 32 0) = 32 := by
  v5_bv_solve

/-- `byte_slice_solve` handles `ByteArray` equality, `empty`, `push`, and `append`. -/
example (a : ByteArray) (b : UInt8) :
    (ByteArray.empty ++ a).push b = a ++ ByteArray.mk #[b] := by
  byte_slice_solve

/-- `cond_bv_solve` splits `ite` guards and discharges both branches. -/
example (x : BitVec 64) (h : x.toNat < 100) :
    (if x.ult 50#64 = true then x.toNat else x.toNat - 50) < 50 := by
  cond_bv_solve

/-! ## 2. Diaframe SL: `sl_frame`, `sl_apply`, `sl_have`, `sl_pack`, & Scoped Hints -/

@[local sl_unfold]
private def PairCell (p : BitVec 64) (a b : BitVec 64) : SepProp :=
  ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b

/-- `sl_have` forward-applies an entailment in IPM context; `sl_pack` folds a struct;
    `sl_apply` closes a continuation. -/
example (p a b : BitVec 64) (R : SepProp)
    (hStep : ptsToU64 p .full a ⊢ ptsToU64 p .full (a + 1#64))
    (hCont : (PairCell p (a + 1#64) b ∗ R) ⊢ R) :
    (PairCell p a b ∗ R) ⊢ R := by
  sl_unpack
  sl_have hInc := hStep
  sl_pack hPacked := PairCell p (a + 1#64) b
  sl_apply hCont

/-- `sl_frame` leaves unmatched spatial residuals cleanly without rolling back matched frames. -/
example (p q a b : BitVec 64)
    (hMissing : ptsToU64 p .full a ⊢ ptsToU64 q .full b) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢
      (ptsToU64 (p + 8#64) .full b ∗ ptsToU64 q .full b) := by
  sl_frame
  sl_apply hMissing

/-! ## 3. AArch64 `regsOfVals_gprs{5..8}` & `matchGprList_{3,4}_elim` -/

@[local sl_call_unfold]
private def sixArgAbiSpec (a0 a1 a2 a3 a4 a5 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = a2 ∧ rb.x3 = a3 ∧ rb.x4 = a4 ∧ rb.x5 = a5⌝ ∗
    ptsToUninit a0 8
  post := fun _ rb' =>
    ⌜rb'.x0 = a5⌝ ∗ ptsToU64 a0 .full a4

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (a0 a1 a2 a3 a4 a5 : BitVec 64)
    (hP : P.fns 10 = none)
    (hCall : ext.calls 10 1 (V4CallSpec.ofCallSpecExact 1 6 1
      (CallSpec.ofAbiSpec (.c 6 1 0 .sysv) (sixArgAbiSpec a0 a1 a2 a3 a4 a5)))) :
    ptsToU64 a0 .full 0#64 ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 10 1 [0, 1, 2, 3, 4, 5]]
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5]
        (fun env' => ⌜(envGet env' 0).as64 = a5⌝ ∗ ptsToU64 a0 .full a4) := by
  v5_call! hCall => r
  v5_steps
  sl_auto!

/-- 3-GPR return unpacking via `matchGprList_3_elim` and tuple binder `=> (r0, r1, r2)`. -/
private def ret3Spec (p : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 3
    (fun xs => ⌜xs = [p]⌝ ∗ ptsToU64 p .full 1#64)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = p ∧ rs.getD 1 0#64 = 2#64 ∧ rs.getD 2 0#64 = 3#64⌝ ∗
      ptsToU64 p .full 9#64)

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64)
    (hP : P.fns 11 = none)
    (hCall : ext.calls 11 1 (ret3Spec p)) :
    ptsToU64 p .full 1#64 ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 11 1 [0]] [.int .w64 p]
        (fun env' =>
          ⌜(envGet env' 0).as64 = 3#64 ∧ (envGet env' 1).as64 = 2#64 ∧ (envGet env' 2).as64 = p⌝ ∗
          ptsToU64 p .full 9#64) := by
  v5_call! hCall => (r0, r1, r2)
  v5_steps
  sl_auto!

/-! ## 4. `MidSpecOk`, Depth-Indexed `progArchN` Internal Calls, `Op.assert`, & `v5_auto` -/

/-- Direct `MidSpecOk` matching inside `v5_call!` (no manual unfolding to `wpProgCall`). -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p v : BitVec 64)
    (S : MidSpec SepProp)
    (hS : S = {
      pre := fun args => ⌜args = [.int .w64 p]⌝ ∗ ptsToU64 p .full v
      post := fun _ rets => ⌜rets = [.int .w64 (v + 1#64)]⌝ ∗ ptsToU64 p .full (v + 1#64)
    })
    (hMid : MidSpecOk arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) 20 1 S) :
    ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 20 1 [0]] [.int .w64 p]
        (fun env' => ⌜(envGet env' 0).as64 = v + 1#64⌝ ∗ ptsToU64 p .full (v + 1#64)) := by
  subst hS
  v5_call! hMid => r
  v5_steps
  sl_auto!

/-- Depth-indexed `progArchN` internal `wpProgCallN` lemma matching in `v5_call!`. -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {d : Nat} (p v : BitVec 64)
    (hDepth : ptsToU64 p .full v ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d 21 1
        [.int .w64 p] (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 p .full 5#64)) :
    ptsToU64 p .full v ⊢
      wpOps (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 21 1 [0]] [.int .w64 p]
        (fun env' => ⌜(envGet env' 0).as64 = 0#64⌝ ∗ ptsToU64 p .full 5#64) := by
  v5_call! hDepth => r
  v5_steps
  sl_auto!

/-- Native-IPM `Op.assert` stepping inside `v5_steps`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (x : BitVec 64) (hx : x.toNat < 10) :
    emp ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.assert 0] [.bool (x.ult 20#64)]
        (fun _ => emp) := by
  v5_steps
  sl_auto!

/-- `v5_auto` splits an undecided `ite` branch and closes both return goals automatically. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (p : BitVec 64) (flag : Bool) :
    ptsToU64 p .full 0#64 ⊢
      if flag = true then
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
          [.store .w64 0 1] [.int .w64 p, .int .w64 1#64]
          (fun _ => ∃ₛ v : BitVec 64, ⌜flag = true → v = 1#64⌝ ∗ ptsToU64 p .full v)
      else
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
          [.store .w64 0 1] [.int .w64 p, .int .w64 2#64]
          (fun _ => ∃ₛ v : BitVec 64, ⌜flag = true → v = 1#64⌝ ∗ ptsToU64 p .full v) := by
  v5_auto

/-! ## 5. Pre-Freeze Regression Tests (L2, Branching, `sret`/`withTailAlloca`, `|==>`, Bugs) -/

/-- `bv_nat` lowers `BitVec.msb` and `~~~x`. -/
example (x : BitVec 64) (h : x.msb = true) : 2 ^ 63 ≤ x.toNat := by
  bv_nat

example (x : BitVec 64) : ~~~x = -x - 1#64 := by
  bv_nat

/-- `tryFastAssumption` matches `MachineRegs` / `CalleeSavedPreserved` hypotheses directly. -/
example (rb : MachineRegs) (p : BitVec 64) (h : rb.x0 = p) : rb.x0 = p := by
  auto_pure_fast

/-- `v5_branch_split` splits unconditionally (even when the guard is trivially `true`). -/
example (p : BitVec 64) :
    ptsToU64 p .full 1#64 ⊢
      if (true : Bool) = true then ptsToU64 p .full 1#64 else ptsToU64 p .full 2#64 := by
  v5_branch_split as h
  · sl_auto!
  · cases h

/-- `v5_steps until [1]` stops before entering block 1; `L2.raiseFn` block entry uses cached O(1)
    single-block lookup; `v5_steps_block` started mid-block at `wpOps` stops before block 1. -/
private def tinyL1 : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64], ops := [], term := .br 1 [0] },
    { params := [.int .w64], ops := [], term := .ret [0] }
  ]

private def tinyL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased tinyL1 ProofLib.V4.L2.L2Hints.default

example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (x : BitVec 64) (post tailPost : List Val → SepProp)
    (hBlk1 : emp ⊢ wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } tinyL2 ab
      post tailPost (fun o _ => onExit o) 1 [.int .w64 x]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } tinyL2 ab
      post tailPost (fun o _ => onExit o) 0 [.int .w64 x] := by
  v5_steps until [1]
  v5_jump! hBlk1

example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (x : BitVec 64) (post tailPost : List Val → SepProp)
    (hBlk1 : emp ⊢ wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } tinyL2 ab
      post tailPost (fun o _ => onExit o) 1 [.int .w64 x]) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [] [.int .w64 x] (fun env' =>
        wpTerm arm64V4Arch .erased ext 0
          (wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } tinyL2 ab
            post tailPost (fun o _ => onExit o))
          post tailPost (.br 1 [0]) env') := by
  v5_steps_block
  v5_jump! hBlk1

/-- `v5_steps_block [hCall]` honors supplied call specs. -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64)
    (hP : P.fns 30 = none)
    (hCall : ext.calls 30 1 (V4CallSpec.ofCallSpecExact 1 1 0
      (.fn1_void (pre := fun a => ⌜a = p⌝ ∗ ptsToU64 p .full 1#64)
                 (post := fun _ => ptsToU64 p .full 2#64)))) :
    ptsToU64 p .full 1#64 ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 30 1 [0]] [.int .w64 p] (fun _ => ptsToU64 p .full 2#64) := by
  v5_steps_block [hCall]
  sl_auto!

/-- `CallSpec.sret1` via `V4CallSpec.ofCallSpecSret` (`[x0, x8]` rotation with `List.reverse`). -/
private def sret1WidgetSpec (sretPtr x : BitVec 64) : CallSpec :=
  CallSpec.sret1
    (pre := fun sp a0 => ⌜sp = sretPtr ∧ a0 = x⌝ ∗ ptsToUninit sp 8)
    (post := fun sp a0 => ptsToU64 sp .full a0)

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (sretPtr x : BitVec 64)
    (hP : P.fns 31 = none)
    (hCall : ext.calls 31 2 (V4CallSpec.ofCallSpecSret 2 1 (sret1WidgetSpec sretPtr x))) :
    ptsToU64 sretPtr .full 0#64 ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 31 2 [0, 1]] [.int .w64 x, .int .w64 sretPtr]
        (fun _ => ptsToU64 sretPtr .full x) := by
  v5_call! hCall => _
  v5_steps
  sl_auto!

/-- `V4CallSpec.withTailAlloca` + `let`-bound callee + `v5_tailcall! ... => r with [...]` on raw
    `arm64V4Arch` (reclaiming `ptsToU64` into `|==> allocaRes` without stripping `|==>` early). -/
example {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (p : BitVec 64) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp)
    (hReclaim : ptsToU64 (ab 0) .full 7#64 ⊢ |==> allocaRes [{ size := 8, align := 8 }] ab) :
    let callee : V4CallSpec SepProp :=
      V4CallSpec.ofCallSpecExact 1 1 1
        (.fn1 (pre := fun a => ⌜a = p⌝ ∗ ptsToU64 p .full 1#64)
              (post := fun _ r => ⌜r = 42#64⌝ ∗ ptsToU64 p .full 2#64))
    ext.calls 32 1 (V4CallSpec.withTailAlloca [{ size := 8, align := 8 }] ab callee) →
    (ptsToU64 (ab 0) .full 7#64 ∗ ptsToU64 p .full 1#64) ⊢
      wpTerm arm64V4Arch .erased ext 0 jump post
        (fun rets => ⌜rets = [.int .w64 42#64]⌝ ∗ ptsToU64 p .full 2#64)
        (.tailCall 32 1 [0]) [.int .w64 p] := by
  intro callee hCall
  v5_tailcall! hCall => r with [hReclaim]
  sl_auto!

/-- 5-GPR and 8-GPR return unpacking via `matchGprList_{5,8}_elim`. -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64)
    (hP : P.fns 33 = none)
    (hCall : ext.calls 33 1 (mkV4GprSpec 1 0 5
      (fun _ => emp)
      (fun _ rs => ⌜rs.getD 4 0#64 = p⌝))) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 33 1 []] [] (fun env' => ⌜(envGet env' 0).as64 = p⌝) := by
  v5_call! hCall => (r0, r1, r2, r3, r4)
  v5_steps
  sl_auto!

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64)
    (hP : P.fns 34 = none)
    (hCall : ext.calls 34 1 (mkV4GprSpec 1 0 8
      (fun _ => emp)
      (fun _ rs => ⌜rs.getD 7 0#64 = p⌝))) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 34 1 []] [] (fun env' => ⌜(envGet env' 0).as64 = p⌝) := by
  v5_call! hCall => (_, _, _, _, _, _, _, r7)
  v5_steps
  sl_auto!

/-- `sl_auto!` does not prematurely strip `|==>` inside `∗` before matching `h : |==> P`, and
    recognizes `abbrev`s wrapping `|==>`. -/
private abbrev BupdAlias (P : SepProp) : SepProp := |==> P

example (P Q : SepProp) : ((|==> P) ∗ Q) ⊢ ((|==> P) ∗ Q) := by
  sl_auto!

example (p q : BitVec 64) :
    (ptsToU64 p .full 1#64 ∗ ptsToU64 q .full 2#64) ⊢
      ((|==> ptsToUninit p 8) ∗ ptsToU64 q .full 2#64) := by
  sl_auto!

example (p : BitVec 64) : ptsToU64 p .full 1#64 ⊢ BupdAlias (ptsToUninit p 8) := by
  sl_auto!

/-- `v5_steps` canonicalizes `EnvsEntails`'s `IpmLogic` instance so `sl_have` with a view-shift
    lemma works on `progArchN` `.call` right after a load. -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {d : Nat} (p q : BitVec 64)
    (hP : P.fns 35 = none)
    (hCall : ext.calls 35 1 (V4CallSpec.ofCallSpecExact 1 0 0
      (.fn0_void (pre := ptsToUninit q 8) (post := emp))))
    (hVs : ptsToU64 q .full 0#64 ⊢ |==> ptsToUninit q 8) :
    (ptsToU64 p .full 5#64 ∗ ptsToU64 q .full 0#64) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.load .w64 0, .call 35 1 []] [.int .w64 p]
        (fun _ => ptsToU64 p .full 5#64) := by
  v5_steps
  sl_have _ := hVs
  v5_call! hCall => _
  v5_steps
  sl_auto!

/-- `v5_call!` auto-discovers `Arm64EnvCtx.callsInd` hypotheses in `LCtx`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (fnPtr p : BitVec 64)
    (hInd : ext.callsInd fnPtr 1 (V4CallSpec.ofCallSpecExact 1 1 0
      (.fn1_void (pre := fun a => ⌜a = p⌝ ∗ ptsToU64 p .full 1#64)
                 (post := fun _ => ptsToU64 p .full 3#64)))) :
    ptsToU64 p .full 1#64 ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.callInd 0 1 [1]] [.int .w64 fnPtr, .int .w64 p]
        (fun _ => ptsToU64 p .full 3#64) := by
  have _ := hInd
  v5_call!
  v5_steps
  sl_auto!

/-- Duplicate `Env.leaf` names (e.g. two `"H"` leaves) are deduplicated without kernel mismatch. -/
example (p q : BitVec 64) :
    EnvsEntails .empty
      (.node (.leaf "H" (ptsToU64 p .full 1#64)) (.leaf "H" (ptsToU64 q .full 2#64)))
      (ptsToU64 q .full 2#64 ∗ ptsToU64 p .full 1#64) := by
  sl_auto!

/-- Symbolic-offset `Op.load` reduces `MemW.bytes` without extra `auto_pure_simp` hints. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (base : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    ptsTo base .full bs ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.load .w8 0] [.int .w64 (base + BitVec.ofNat 64 i)]
        (fun env' => ⌜envGet env' 0 = .int .w8 bs[i]⌝ ∗ ptsTo base .full bs) := by
  v5_steps
  sl_auto!

/-- `Op.undef` introduces inaccessible binder names and never shadows a user variable `v`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v : Nat) (hv : v = 7) :
    emp ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.undef (.int .w64)] [] (fun _ => ⌜v = 7⌝) := by
  v5_steps
  have _ : v = 7 := hv
  sl_auto!

/-- Native-IPM `Op.load` from `ptsToUninit` (exact and prefix) normalizes `Val.decodeLE`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (p : BitVec 64) :
    ptsToUninit p 8 ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.load .w32 0] [.int .w64 p]
        (fun _ => |==> ptsToUninit p 8) := by
  v5_steps
  sl_auto!

/-- `sl_unpack` / `sl_auto!` reduce `Option.casesOn` / `Except.casesOn` / `dite` and preserve
    `?_` holes in `sl_apply`. -/
@[local sl_unfold]
private def OptCell (p : BitVec 64) (o : Except Nat (BitVec 64)) : SepProp :=
  ⌜p ≠ 0#64⌝ ∗ match o with
    | .ok w => ptsToU64 p .full w
    | .error _ => ptsToUninit p 8

example (p w : BitVec 64) : OptCell p (.ok w) ⊢ ⌜p ≠ 0#64⌝ ∗ ptsToU64 p .full w := by
  sl_auto!

example (p : BitVec 64) (Q : SepProp) (h : ∀ n : Nat, n = 3 → ptsToU64 p .full 1#64 ⊢ Q) :
    ptsToU64 p .full 1#64 ⊢ Q := by
  sl_apply (h 3 ?_)

/-! ## 6. Negative `#guard_msgs` Regression Tests -/

/--
error: sl_auto!: 1 goal(s) remain:
p q : BitVec 64
⊢ IPM
    ────────────────────────
    H : ptsToU64 p Dfrac.full 1#64
    ⊢ ptsToU64 q Dfrac.full 1#64
-/
#guard_msgs in
example (p q : BitVec 64) :
    ptsToU64 p .full 1#64 ⊢ ptsToU64 q .full 1#64 := by
  sl_auto!

/-- error: v5_call!: goal is not an `Op.call`, `Op.callInd`, `Term.tailCall`, or `Term.tailCallInd` -/
#guard_msgs in
example (p : BitVec 64) :
    ptsToU64 p .full 1#64 ⊢ ptsToU64 p .full 1#64 := by
  v5_call!

/-- error: v5_branch: goal is not an `if ... then ... else ...` -/
#guard_msgs in
example (p : BitVec 64) :
    ptsToU64 p .full 1#64 ⊢ ptsToU64 p .full 1#64 := by
  v5_branch

/-- error: v5_call!: no matching callee spec for sym `99`, cc `1` -/
#guard_msgs in
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 99 1 [0]] [.int .w64 p]
        (fun _ => emp) := by
  v5_call!

/-- Structural `List` congruence inside `ptsTo` (`take`/`drop` index commutativity without `grind`). -/
example (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (w : BitVec 32) :
    ptsTo p .full (bs.take (4 * n + 3) ++ leBytes32 w ++ bs.drop (4 * n + 3 + 4)) ⊢
      ptsTo p .full (bs.take (3 + 4 * n) ++ leBytes32 w ++ bs.drop (3 + 4 * n + 4)) := by
  sl_auto!

/-- User `abbrev` spatial predicates inside a `∗`-conjunction of `V4CallSpec.pre` remain aligned
    with spatial context leaves during `v5_call!`. -/
private def WidgetBase (tag : Nat) (p : BitVec 64) : SepProp := ptsToU64 p .full (BitVec.ofNat 64 tag)
private abbrev WidgetAlias (p : BitVec 64) : SepProp := WidgetBase 7 p

example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (p : BitVec 64)
    (hCall : ext.calls 0 1
      { cc := 1
        pre := fun _ => ⌜True⌝ ∗ WidgetAlias p
        post := fun _ _ => ⌜True⌝ ∗ WidgetAlias p }) :
    WidgetAlias p ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 0 1 []] [] (fun _ => WidgetAlias p) := by
  v5_call! hCall
  v5_steps
  sl_auto!

/-- `sl_have` places conclusion-only implicit (`natural`) data MVars after the continuation goal so
    subsequent tactics can unify them directly. -/
example (p : BitVec 64) (R : Nat → SepProp)
    (h : ∀ {k : Nat}, ptsToU64 p .full 1#64 ⊢ R k) :
    ptsToU64 p .full 1#64 ⊢ R 42 := by
  sl_have _ := h
  sl_auto!

/-! ## 7. Post-Freeze P1 Regression Tests -/

/-- P1-1a: Partial-overlap `ptsTo .full` + `ptsToUninit` coalescing preserves untouched live prefix
    bytes `[128..137)` instead of reclaiming the entire 16-byte initialized chunk. -/
example (p : BitVec 64) (bs16 : List (BitVec 8)) (hLen : bs16.length = 16) :
    (ptsTo (p + 128#64) .full bs16 ∗ ptsToUninit (p + 144#64) 9) ⊢
      |==> (ptsToUninit (p + 137#64) 16 ∗ ptsTo (p + 128#64) .full (bs16.take 9)) := by
  sl_auto!

/-- P1-1b: Symmetric partial-overlap `ptsToUninit` + `ptsTo .full` coalescing preserves untouched
    trailing live suffix bytes `[16..23)` of the final initialized chunk. -/
example (p : BitVec 64) (bs16 : List (BitVec 8)) (hLen : bs16.length = 16) :
    (ptsToUninit p 7 ∗ ptsTo (p + 7#64) .full bs16) ⊢
      |==> (ptsToUninit p 16 ∗ ptsTo (p + 16#64) .full (bs16.drop 9)) := by
  sl_auto!

/-- P1-1c: End-to-end overlapping `Op.store .w128` at `+137` over `ptsTo (p + 128) [16B]` +
    `ptsToUninit (p + 144) 9` preserves `ptsTo (p + 128) .full (bs16.take 9)`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (p : BitVec 64) (bs16 : List (BitVec 8)) (v128 : BitVec 128) (hLen : bs16.length = 16) :
    (ptsTo (p + 128#64) .full bs16 ∗ ptsToUninit (p + 144#64) 9) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.store .w128 0 1] [.int .w64 (p + 137#64), .v128 v128]
        (fun _ =>
          ptsTo (p + 128#64) .full (bs16.take 9) ∗
          ptsTo (p + 137#64) .full (AsmCore.leBytes128 v128)) := by
  v5_steps
  sl_auto!

private def loadFirstFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [.load .w64 0]
      term := .ret [0] }
  ]

/-- P1-2a: `blockAbsorbsBupdAuto` recognizes `.load`-initial blocks on `progArch` `wpBlockTerm`. -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64) (v : BitVec 64) (Q : SepProp)
    (hShift : ptsToU64 p .full v ⊢ |==> ptsToU64 p .full (v + 1#64))
    (hCont : ptsToU64 p .full (v + 1#64) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } loadFirstFn ab (fun _ => Q) (fun _ => Q)
        (fun o _ => onExit o) 0 [.int .w64 p]) :
    ptsToU64 p .full v ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } loadFirstFn ab (fun _ => Q) (fun _ => Q)
        (fun o _ => onExit o) 0 [.int .w64 p] := by
  sl_have hShifted := hShift
  sl_apply hCont

/-- P1-2b: `blockAbsorbsBupdAuto` recognizes `.load`-initial blocks on raw `arm64V4Arch` `wpBlockTerm`. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p : BitVec 64) (v : BitVec 64) (Q : SepProp)
    (hShift : ptsToU64 p .full v ⊢ |==> ptsToU64 p .full (v + 1#64))
    (hCont : ptsToU64 p .full (v + 1#64) ⊢
      wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } loadFirstFn ab
        (fun _ => Q) (fun _ => Q) (fun o _ => onExit o) 0 [.int .w64 p]) :
    ptsToU64 p .full v ⊢
      wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } loadFirstFn ab
        (fun _ => Q) (fun _ => Q) (fun o _ => onExit o) 0 [.int .w64 p] := by
  sl_have hShifted := hShift
  sl_apply hCont

/-- P1-3: `MidBlockCtx.wpBlk` over `L2.raiseFn` enters and steps cleanly without manual
    `dsimp only [MidBlockCtx.wpBlk]`. -/
private def l2RaisedFn : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased loadFirstFn ProofLib.V4.L2.L2Hints.default

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p v : BitVec 64) :
    let ctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := P, ext := ext, cfg := { tlsBase := 0#64 },
        onExit := fun o _ => onExit o, fn := l2RaisedFn, ab := ab,
        post := fun rets => ⌜rets = [.int .w64 v]⌝ ∗ ptsToU64 p .full v }
    ptsToU64 p .full v ⊢ ctx.wpBlk 0 [.int .w64 p] := by
  intro ctx
  v5_steps_block
  dsimp only [ctx]
  sl_auto!

/-- P1-4: Multiple consecutive in-place stores (`.w64`, `.w8`, `.w32`) followed by a `.load` into a
    single initialized `ptsTo` buffer stay linear (`writeSlice`) and propagate length automatically. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (base : BitVec 64) (raw : List (BitVec 8)) (hRaw : raw.length = 64)
    (v64 : BitVec 64) (v8 : BitVec 8) (v32 : BitVec 32) :
    ptsTo base .full raw ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [ .store .w64 0 3,
          .store .w8  1 4,
          .store .w32 2 5,
          .load  .w32 2 ]
        [ .int .w64 (base + 8#64),
          .int .w64 (base + 20#64),
          .int .w64 (base + 24#64),
          .int .w64 v64,
          .int .w8  v8,
          .int .w32 v32 ]
        (fun env' =>
          ⌜(envGet env' 0).asInt .w32 = v32⌝ ∗
          ptsTo base .full
            (AtomSep.Pure.writeSlice
              ((AtomSep.Pure.writeSlice raw 8 (AsmCore.leBytes64 v64)).set 20 v8)
              24 (AsmCore.leBytes32 v32))) := by
  v5_steps
  sl_auto!

private def twoBlkFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64], ops := [], term := .ret [0] },
    { params := [.int .w64], ops := [], term := .ret [0] },
    { params := [.int .w64], ops := [], term := .ret [0] }
  ]

/-- P1-5a: `v5_steps until [2]` starting at an `ite` goal stops cleanly at block `2` without
    overshooting into block `2`'s body. -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (x : BitVec 64) (Q : List Val → SepProp)
    (hBlk2 : emp ⊢
      wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } twoBlkFn ab Q Q
        (fun o _ => onExit o) 2 [.int .w64 x]) :
    emp ⊢
      if (true = true) then
        wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } twoBlkFn ab Q Q
          (fun o _ => onExit o) 2 [.int .w64 x]
      else
        wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 } twoBlkFn ab Q Q
          (fun o _ => onExit o) 1 [.int .w64 x] := by
  v5_steps until [2]
  sl_apply hBlk2

/-- P1-5b: `byte_slice_solve` handles 128-bit `leBytes128 (word128OfBytesLE ...)` reassembly. -/
example (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  byte_slice_solve

/-- P1-5c: `v5_call!` (without explicit `hExt`) auto-resolves callees from `Arm64ExtCallee.envCtxOf`
    constructed with `Arm64ExtCallee.ofCallSpec`. -/
example {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {flavor : AbiFlavor} {P : MidProg}
    {ab : AllocaId → BitVec 64} (p v : BitVec 64)
    (calleeAddr entryAddr : BitVec 64)
    (hP : P.fns 5 = none)
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false))
    (cs : CallSpec)
    (hCs : cs = CallSpec.fn1 (flavor := flavor) (stackNeed := 0)
      (pre := fun a0 => ptsToU64 a0 .full v)
      (post := fun a0 r0 => ⌜r0 = v + 1#64⌝ ∗ ptsToU64 a0 .full (v + 1#64)))
    (hFn : ctx ⊢ FnSpecAt onExit calleeAddr cs) :
    let callees : List (Arm64ExtCallee onExit ctx ccTable flavor) :=
      [Arm64ExtCallee.ofCallSpec 5 1 1 1 0 calleeAddr cs (by rw [hCs]; rfl) hFn hCc]
    let ext := Arm64ExtCallee.envCtxOf 0 entryAddr callees
    ptsToU64 p .full v ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 5 1 [0]] [.int .w64 p]
        (fun env' => ⌜(envGet env' 0).as64 = v + 1#64⌝ ∗ ptsToU64 p .full (v + 1#64)) := by
  subst hCs
  intro callees ext
  v5_call! => r
  v5_steps
  sl_auto!

end ProofLib.Arm64.Testing.Auto.Regression
