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
# ProofLib V5 Regression Tests: Tier-1 `FuncM.isaRaw` (`BufFuncMReaches`/`BufReaches`) & SIMD Normalization

Focused unit and regression suite covering:
1. Ground raw-ID decode arithmetic normalization in `runProgIsaRaw` and `runBufIsaRaw` on
   unspecialized `SimdRawKey` opcodes (`ADD 8H` `0x330`, `SUB 4S` `0x3d0`), verifying that no
   unreduced `(id - 512) / ...` arithmetic or inner `if` survives to interfere with `prog_branch` /
   `buf_branch` (`split`).
2. New common 16B NEON `@[prog_isa_raw]` and `@[buf_isa_raw]` steppers: `ADD 16B` (`0x310`),
   `SUB 16B` (`0x390`), `CMHI 16B` (`0x386`), `CMHS 16B` (`0x387`), `BIC 16B` (`0x323`),
   `BSL 16B` (`0x3a3`), `BIT 16B` (`0x3c3`), `BIF 16B` (`0x3e3`), `UZP1`/`UZP2`/`ZIP1`/`ZIP2`,
   `SHL 16B`, `UMAXV 16B`, `USHLL`/`USHLL2 8H`, and `BIC 8H` (`LSL #0` / `LSL #8`).
3. Tier-1 `BufFuncMReaches` / `BufReaches` with `arm64BufRawSem` (`buf_isa_raw`, `buf_steps`,
   `v5_vcgen`), legacy crypto (`aese`, `pmull64`, `smulh`), non-deterministic `preserveLow64`
   (`0x118`), and bridging into `wpFnTerm` / `BufWitness` / `wpProgCall` (plus backward
   compatibility of default `BufRawSem.empty` derivations with `bufWitness_intro`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.Tier1IsaRawSimdTests

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

private def emptyEnv : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

private def dummyProg : MidProg := MidProg.empty

/-! ## 1. Ground Raw-ID Decode Normalization & `prog_branch` / `buf_branch` Safety -/

/-- Unspecialized `ADD 8H` (`0x330`) + `SUB 4S` (`0x3d0`) stepped via the universal
    `wpOps_isaRaw_arm64_simd_eval` fallback, followed immediately by `Term.condBr` + `prog_branch`.
    Verifies both exact normalized lane expressions and that no stuck inner `if` causes `split`
    to branch on decode arithmetic instead of the `condBr` condition. -/
theorem test_prog_isa_raw_fallback_norm_and_branch (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (vn vm : BitVec 128) (flag : Bool) :
    let fn : V4Fn :=
      { entry := 0
        cc := 0
        allocas := []
        blocks :=
          [ { params := [.v128, .v128, .bool]
              ops :=
                [ .isaRaw 0x330 [2, 1],   -- ADD 8H (fallback)
                  .isaRaw 0x3d0 [0, 2] ]  -- SUB 4S (fallback)
              term := .condBr 2 1 [0] 2 [1] },
            { params := [.v128], ops := [], term := .ret [0] },
            { params := [.v128], ops := [], term := .ret [0] } ] }
    emp ⊢ wpBlockTerm (progArch arm64V4Arch .erased dummyProg emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased emptyEnv { tlsBase := 0#64 } fn ab
      (fun rets =>
        ⌜rets = [if flag then
          .v128 (zipSimdLanes true 32 (zipSimdLanes true 16 vn vm (fun a b => a + b)) vm (fun a b => a - b))
        else
          .v128 (zipSimdLanes true 16 vn vm (fun a b => a + b))]⌝)
      (fun _ => ⌜False⌝) (fun o _ => onExit o) 0 [.v128 vn, .v128 vm, .bool flag] := by
  intro fn
  prog_enter
  prog_steps
  prog_branch
  · prog_steps; exact pure_intro (by simp [*])
  · prog_steps; exact pure_intro (by simp [*])

/-- Same unspecialized `ADD 8H` (`0x330`) + `SUB 4S` (`0x3d0`) fallback + `Term.condBr` in Tier-1
    `BufReaches` (`arm64BufRawSem`), stepped via `buf_steps` and `buf_branch`. -/
theorem test_buf_isa_raw_fallback_norm_and_branch
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (vn vm : BitVec 128) (flag : Bool) :
    let fn : V4Fn :=
      { entry := 0
        cc := 0
        allocas := []
        blocks :=
          [ { params := [.v128, .v128, .bool]
              ops :=
                [ .isaRaw 0x330 [2, 1],   -- ADD 8H (fallback)
                  .isaRaw 0x3d0 [0, 2] ]  -- SUB 4S (fallback)
              term := .condBr 2 1 [0] 2 [1] },
            { params := [.v128], ops := [], term := .ret [0] },
            { params := [.v128], ops := [], term := .ret [0] } ] }
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [if flag then
          .v128 (zipSimdLanes true 32 (zipSimdLanes true 16 vn vm (fun a b => a + b)) vm (fun a b => a - b))
        else
          .v128 (zipSimdLanes true 16 vn vm (fun a b => a + b))] nrs) ∧ m' = [])
      0 [.v128 vn, .v128 vm, .bool flag] [] [] arm64BufRawSem := by
  intro fn
  buf_enter
  buf_steps
  buf_branch
  · buf_enter; buf_steps; exact ⟨⟨[], by simp [*]⟩, rfl⟩
  · buf_enter; buf_steps; exact ⟨⟨[], by simp [*]⟩, rfl⟩

/-! ## 2. New Common 16B NEON `@[prog_isa_raw]` Rules (Tier 0 `MidProg`) -/

/-- Exercise all new common 16B NEON `@[prog_isa_raw]` steppers in one straight-line Tier-0
    pipeline (`ADD 16B`, `SUB 16B`, `CMHI 16B`, `CMHS 16B`, `BIC 16B`, `BSL 16B`, `BIT 16B`,
    `BIF 16B`, `UZP1`/`UZP2`/`ZIP1`/`ZIP2`, `SHL 16B`, `UMAXV 16B`, `USHLL`/`USHLL2 8H`,
    `BIC 8H` `LSL #0` & `LSL #8`). -/
theorem test_prog_isa_raw_neon16b_rules (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (vd vn vm : BitVec 128) :
    let vAdd := zipSimdLanes true 8 vn vm (fun a b => a + b)
    let vSub := zipSimdLanes true 8 vAdd vm (fun a b => a - b)
    let vCmhi := zipSimdLanes true 8 vSub vn (fun a b => if BitVec.ult b a then 0xff#128 else 0#128)
    let vCmhs := zipSimdLanes true 8 vCmhi vm (fun a b => if BitVec.ule b a then 0xff#128 else 0#128)
    let vBic := vCmhs &&& ~~~vm
    let vBsl := ((vAdd ^^^ vBic) &&& vd) ^^^ vBic
    let vBit := vBsl ^^^ ((vBsl ^^^ vn) &&& vm)
    let vBif := vBit ^^^ ((vBit ^^^ vAdd) &&& ~~~vBic)
    let vUzp1 := AtomSep.evalSimdPermuteVal true 0#2 0b001#3 vBif vm
    let vUzp2 := AtomSep.evalSimdPermuteVal true 0#2 0b101#3 vUzp1 vn
    let vZip1 := AtomSep.evalSimdPermuteVal true 0#2 0b011#3 vUzp2 vBif
    let vZip2 := AtomSep.evalSimdPermuteVal true 0#2 0b111#3 vZip1 vUzp1
    let vShl := mapSimdLanes true 8 vZip2 (fun lane => lane <<< 4)
    let vUmax := (List.range 16).foldl (fun cur i =>
      let lane := (vShl >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then lane else cur) 0#128
    let vUshll := ushll8hVal false 4 vUmax
    let vUshll2 := ushll8hVal true 0 vUshll
    let vBic8h0 := vUshll2 &&& bic8hMask false 0x0f#8
    let vBic8h8 := vBic8h0 &&& bic8hMask true 0x0f#8
    emp ⊢ wpOps (progArch arm64V4Arch .erased dummyProg emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased emptyEnv { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [ .isaRaw 0x310 [1, 0],     -- 0: ADD 16B vn vm
        .isaRaw 0x390 [0, 1],     -- 1: SUB 16B vAdd vm
        .isaRaw 0x386 [0, 3],     -- 2: CMHI 16B vSub vn
        .isaRaw 0x387 [0, 3],     -- 3: CMHS 16B vCmhi vm
        .isaRaw 0x323 [0, 4],     -- 4: BIC 16B vCmhs vm
        .isaRaw 0x3a3 [7, 4, 0],  -- 5: BSL 16B vd vAdd vBic
        .isaRaw 0x3c3 [0, 7, 6],  -- 6: BIT 16B vBsl vn vm
        .isaRaw 0x3e3 [0, 6, 2],  -- 7: BIF 16B vBit vAdd vBic
        .isaRaw 0x821 [0, 8],     -- 8: UZP1 16B vBif vm
        .isaRaw 0x825 [0, 10],    -- 9: UZP2 16B vUzp1 vn
        .isaRaw 0x823 [0, 2],     -- 10: ZIP1 16B vUzp2 vBif
        .isaRaw 0x827 [0, 2],     -- 11: ZIP2 16B vZip1 vUzp1
        .isaRaw 0x618a [0],       -- 12: SHL 16B #4 vZip2
        .isaRaw 0x78a [0],        -- 13: UMAXV 16B vShl
        .isaRaw 0x5194 [0],       -- 14: USHLL 8H #4 vUmax
        .isaRaw 0x7114 [0],       -- 15: USHLL2 8H #0 vUshll
        .isaRaw 0xb90f [0],       -- 16: BIC 8H #0x0f LSL #0
        .isaRaw 0xbb0f [0] ]      -- 17: BIC 8H #0x0f LSL #8
      [.v128 vm, .v128 vn, .v128 vd]
      (fun env' => ⌜envGet env' 0 = .v128 vBic8h8⌝) := by
  intro vAdd vSub vCmhi vCmhs vBic vBsl vBit vBif vUzp1 vUzp2 vZip1 vZip2 vShl vUmax vUshll vUshll2 vBic8h0 vBic8h8
  prog_steps
  exact pure_intro rfl

/-! ## 3. Tier-1 `BufReaches` + `v5_vcgen` + `buf_isa_raw` + Bridges (`wpFnTerm` / `BufWitness` / `wpProgCall`) -/

/-- Pure 16B NEON buffer-transforming leaf function: loads a 128-bit vector from `src`, runs
    `ADD 16B` → `CMHI 16B` → `BIF 16B` → `UZP1 16B` → `SHL 16B #4` → `UMAXV 16B` → `USHLL 8H #4`
    → `BIC 8H #0x0f`, stores the 16-byte result into `dst`, and returns the low 64 bits. -/
private def fnNeonBufLeaf : V4Fn :=
  { entry := 0
    cc := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .v128]  -- env: [vMask, dst, src]
          ops :=
            [ .load .w128 2,           -- vSrc
              .isaRaw 0x310 [0, 1],    -- v1 = ADD 16B vSrc vMask
              .isaRaw 0x386 [0, 1],    -- v2 = CMHI 16B v1 vSrc
              .isaRaw 0x3e3 [3, 1, 0], -- v3 = BIF 16B vMask v1 v2
              .isaRaw 0x821 [0, 4],    -- v4 = UZP1 16B v3 vMask
              .isaRaw 0x618a [0],      -- v5 = SHL 16B #4 v4
              .isaRaw 0x78a [0],       -- v6 = UMAXV 16B v5
              .isaRaw 0x5194 [0],      -- v7 = USHLL 8H #4 v6
              .isaRaw 0xb90f [0],      -- v8 = BIC 8H #0x0f v7
              .store .w128 10 0,       -- store v8 to dst (index 10 = dst)
              .isaRaw 0x111 [0] ]      -- fmovXFromD v8
          term := .ret [0] } ] }

private def neonLeafSpec (vSrc vMask : BitVec 128) : BitVec 128 :=
  let v1 := zipSimdLanes true 8 vSrc vMask (fun a b => a + b)
  let v2 := zipSimdLanes true 8 v1 vSrc (fun a b => if BitVec.ult b a then 0xff#128 else 0#128)
  let v3 := vMask ^^^ ((vMask ^^^ v1) &&& ~~~v2)
  let v4 := AtomSep.evalSimdPermuteVal true 0#2 0b001#3 v3 vMask
  let v5 := mapSimdLanes true 8 v4 (fun lane => lane <<< 4)
  let v6 := (List.range 16).foldl (fun cur i =>
    let lane := (v5 >>> (i * 8)) &&& 0xff#128
    if BitVec.ult cur lane then lane else cur) 0#128
  let v7 := ushll8hVal false 4 v6
  v7 &&& bic8hMask false 0x0f#8

/-- Tier-1 `BufReaches` proof of `fnNeonBufLeaf` closed automatically via `v5_vcgen`! -/
theorem test_tier1_neon_leaf_vcgen
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (srcPtr dstPtr : BitVec 64) (srcBytes dstBytes : List (BitVec 8)) (vMask : BitVec 128)
    (hSrcLen : srcBytes.length = 16) (hDstLen : dstBytes.length = 16) :
    let vSrc := (Val.decodeLE .w128 srcBytes).as128
    let vOut := neonLeafSpec vSrc vMask
    let m₀ : BufMem := [.init srcPtr .full srcBytes, .init dstPtr .full dstBytes]
    let m₁ : BufMem := [.init srcPtr .full srcBytes, .init dstPtr .full (Val.encodeLE .w128 (.v128 vOut))]
    BufReaches (promoteFn fnNeonBufLeaf Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (vOut.truncate 64)] nrs) ∧ m' = m₁)
      0 [.int .w64 srcPtr, .int .w64 dstPtr, .v128 vMask] [] m₀ arm64BufRawSem := by
  intro vSrc vOut m₀ m₁
  have hTake : srcBytes.take 16 = srcBytes := List.take_of_length_le (by omega)
  v5_vcgen
  · refine ⟨⟨[], ?_⟩, ?_⟩
    · dsimp only [vOut, vSrc, neonLeafSpec, Val.decodeLE, Val.as128]
      rw [hTake]
    · dsimp only [m₁, vOut, vSrc, neonLeafSpec, Val.decodeLE, Val.as128]
      rw [hTake]
      simp only [updateBytes, List.take_zero, List.nil_append, Nat.zero_add]
      rw [Val.encodeLE_length, List.drop_of_length_le (by simp [hDstLen]), List.append_nil]

/-- Tier-1 `BufReaches` with `arm64BufRawSem` plugs cleanly into BOTH `BufWitness` (`bufWitness_intro`)
    and `MidProg` (`wpProgCall_of_bufReaches_noKept`), with zero SL inside the leaf proof! -/
theorem test_tier1_neon_leaf_bridges (onExit : ProcessOutcome → Prop)
    (srcPtr dstPtr : BitVec 64)
    (srcBytes dstBytes : List (BitVec 8)) (vMask : BitVec 128)
    (hSrcLen : srcBytes.length = 16) (hDstLen : dstBytes.length = 16) :
    let vSrc := (Val.decodeLE .w128 srcBytes).as128
    let vOut := neonLeafSpec vSrc vMask
    let prog : MidProg := MidProg.ofList [(0, { fn := fnNeonBufLeaf, cc := 0 })]
    (ptsTo srcPtr .full srcBytes ∗ ptsTo dstPtr .full dstBytes) ⊢
      wpProgCall arm64V4Arch .erased prog emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 srcPtr, .int .w64 dstPtr, .v128 vMask]
        (fun rets =>
          ⌜rets = [.int .w64 (vOut.truncate 64)]⌝ ∗
            ptsTo srcPtr .full srcBytes ∗ ptsTo dstPtr .full (Val.encodeLE .w128 (.v128 vOut))) := by
  intro vSrc vOut prog
  let m₀ : BufMem := [.init srcPtr .full srcBytes, .init dstPtr .full dstBytes]
  let m₁ : BufMem := [.init srcPtr .full srcBytes, .init dstPtr .full (Val.encodeLE .w128 (.v128 vOut))]
  have hPre : (ptsTo srcPtr .full srcBytes ∗ ptsTo dstPtr .full dstBytes) ⊢
      (interpBufMem arm64V4Arch.logic m₀ ∗ emp) := by
    simp only [m₀, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  refine Entails.trans hPre ?_
  refine wpProgCall_of_bufReaches_noKept (A := arm64V4Arch) (P := prog)
    (mf := { fn := fnNeonBufLeaf, cc := 0 }) (m₀ := m₀) (m₁ := m₁) (F := emp)
    Mem2RegPlan.empty rfl rfl (checkMem2Reg_empty _) rfl
    (fun ab' _ => test_tier1_neon_leaf_vcgen emptyEnv.symAddr ab' srcPtr dstPtr srcBytes dstBytes vMask hSrcLen hDstLen) ?_
  simp only [m₁, interpBufMem_arm64_init, interpBufMem_arm64_nil]
  change ((ptsTo srcPtr .full srcBytes ∗ ptsTo dstPtr .full (Val.encodeLE .w128 (.v128 vOut)) ∗ emp) ∗ emp) ⊢ _
  exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _))

/-- Tier-1 `BufFuncMReaches` handles legacy crypto (`aese` `0`, `pmull64` `4`, `smulh` `9`) and
    non-deterministic `preserveLow64` (`0x118`) via `buf_isa_raw` / `buf_steps`. -/
theorem test_tier1_crypto_and_preserveLow64
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (vd vn vm : BitVec 128) (x y : BitVec 64) :
    let ops : List PromotedOp :=
      [ .orig (.isaRaw 0 [4, 3]),      -- aese vd vn
        .orig (.isaRaw 4 [0, 3]),      -- pmull64 aeseOut vm
        .orig (.isaRaw 0x118 [0]),     -- preserveLow64 (non-det)
        .orig (.isaRaw 9 [4, 3]) ]     -- smulh x y
    BufFuncMReaches []
      (evalPromotedOps symAddr ab 0#64 ops [.int .w64 y, .int .w64 x, .v128 vm, .v128 vn, .v128 vd] []
        (fun e r => evalPromotedTerm (.ret [0, 1]) e r))
      (fun out m' =>
        ∃ v' nrs,
          v'.truncate 64 = (evalPmull false true (evalAesOp .AESE vd vn) vm).truncate 64 ∧
          out = .ret [.int .w64 (((x.signExtend 128 * y.signExtend 128) >>> 64).truncate 64), .v128 v'] nrs ∧
          m' = [])
      arm64BufRawSem := by
  intro ops
  buf_isa_raw
  buf_isa_raw
  buf_isa_raw
  rename_i v' hLo
  buf_steps
  exact ⟨v', [], hLo, rfl, rfl⟩

/-- Backward compatibility: a default (`BufRawSem.empty`) `BufReaches` derivation lifts cleanly
    into `BufWitness` (which uses `arm64BufRawSem`) via `bufWitness_intro`. -/
theorem test_bufWitness_backward_compat
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    let fn : V4Fn :=
      { entry := 0, cc := 0, allocas := [], blocks := [{ params := [.int .w64], ops := [], term := .ret [0] }] }
    emp ⊢ BufWitness (promoteFn fn Mem2RegPlan.empty) symAddr ab 0#64 0 [.int .w64 x] []
      (fun rets => ⌜rets = [.int .w64 x]⌝) := by
  intro fn
  have hEmpty : BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 x] nrs) ∧ m' = []) 0 [.int .w64 x] [] [] := by
    buf_enter; buf_steps; exact ⟨⟨[], rfl⟩, rfl⟩
  refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) hEmpty
    (by simp only [interpBufMem_arm64_nil]; sep_perm)
    (by simp only [interpBufMem_arm64_nil]; exact pure_intro trivial)

end ProofLib.Arm64.Testing.V5.Tier1IsaRawSimdTests

section UnopenedCoreV5BufWitnessTest

open AtomSep ProofLib.V4 ProofLib.Arm64.V5

/-- Regression check: `bufWitness_intro` default `hLe` tactic resolves `instBufRawLeEmpty` and
    `instBufRawLeRefl` without `open ProofLib.Core.V5`. -/
private theorem test_bufWitness_intro_without_open_core_v5
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    let fn : V4Fn :=
      { entry := 0, cc := 0, allocas := [], blocks := [{ params := [.int .w64], ops := [], term := .ret [0] }] }
    emp ⊢ BufWitness (ProofLib.Core.V5.promoteFn fn ProofLib.Core.V5.Mem2RegPlan.empty) symAddr ab 0#64 0
      [.int .w64 x] [] (fun rets => ⌜rets = [.int .w64 x]⌝) := by
  intro fn
  have hEmpty : ProofLib.Core.V5.BufReaches
      (ProofLib.Core.V5.promoteFn fn ProofLib.Core.V5.Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 x] nrs) ∧ m' = []) 0 [.int .w64 x] [] [] := by
    buf_enter; buf_steps; exact ⟨⟨[], rfl⟩, rfl⟩
  refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) hEmpty
    (by simp only [interpBufMem_arm64_nil]; sep_perm)
    (by simp only [interpBufMem_arm64_nil]; exact pure_intro trivial)

end UnopenedCoreV5BufWitnessTest
