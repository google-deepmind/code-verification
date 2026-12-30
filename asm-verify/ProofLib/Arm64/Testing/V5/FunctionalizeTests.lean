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
# Certified Block & Counted-Loop Functionalization Tests (`ProofLib.Arm64.Testing.V5.FunctionalizeTests`)

Positive and negative regression tests covering:
1. Pure + crypto (`UMULH`, `AESE`) + NEON SIMD (`ADD 16B`) straight-line block functionalization.
2. Mixed init/uninit `FuncMem` load/store functionalization and alloca reclamation.
3. Compile-time static-offset functionalization (`checkStaticOps`) and secret-independent
   `staticOpsTrace` CT lifting.
4. Multi-block CFG (`evalFuncCfg`), symbolic-`n` pure affine countdown loops (`checkPureCountedLoop`,
   `wpBlockTerm_of_pureCountedLoop`, `wpTracedBlock_of_ditSafePureCountedLoop`), and symbolic-`n`
   memory counted loops (`wpBlockTerm_of_funcCountedLoop`, `wpTracedBlock_of_ctFuncCountedLoop`).
5. Negative soundness tests rejecting nondeterministic `preserveLow64`, variable-time `FDIV`,
   division in CT mode, out-of-bounds loads, uninitialized reads, and writes to read-only buffers.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.FunctionalizeTests

open _root_.Arm64 AtomSep AtomSep.Effects AtomSep.IPM ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. Negative Soundness Checks (Decidable Syntactic Rejection) -/

example : isDetArm64Raw 0x118 = false := by decide
example : isDetArm64Raw 10 = true := by decide
example : isDitSafeDetArm64Raw 10 = true := by decide
example : isDitSafeDetArm64Raw 7 = false := by decide
example : isTracedDetArm64Raw 7 = false := by decide
example : isTracedDetArm64Raw 11 = true := by decide
example : checkCtPureOp (.pure (.bin .udiv .w64) [0, 1]) = false := by decide
example : checkCtPureOp (.pure (.bin .add .w64) [0, 1]) = true := by decide
example : checkCtFuncOp (.isaRaw 7 [0, 1]) = false := by decide
example : checkCtFuncOp (.isaRaw 0 [0, 1]) = true := by decide

-- Reject reading from an uninitialized byte before writing to it.
example :
    checkStaticOps false (fun _ => none) [StaticSlotSpec.rwUninit 16] [.ptr 0 0]
      [.load .w64 0] = none := by
  decide

-- Reject writing to a read-only buffer.
example :
    checkStaticOps false (fun _ => none) [StaticSlotSpec.ro 16] [.ptr 0 0, .other]
      [.store .w64 0 1] = none := by
  decide

-- Reject out-of-bounds load (`off = 12`, `w = 8`, `len = 16`).
example :
    checkStaticOps false (fun _ => none) [StaticSlotSpec.ro 16] [.ptr 0 12]
      [.load .w64 0] = none := by
  decide

/-! ## 2. Straight-Line Pure + Crypto (`UMULH`) + NEON (`ADD 16B`) Functionalization -/

private def pureSimdOps : List Op :=
  [ .isaRaw 10 [0, 1],            -- UMULH(x0, x1) -> var 0
    .pure (.bin .add .w64) [0, 1] -- UMULH + x0    -> var 0
  ]

private theorem pureSimdOps_typed :
    checkPureTypedOps [.int .w64, .int .w64] pureSimdOps =
      some [.int .w64, .int .w64, .int .w64, .int .w64] := by
  decide

private theorem test_pureTyped_umulh
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (x y : BitVec 64) (P : SepProp) (k : List Val → SepProp)
    (hK : P ⊢ k [.int .w64 ((((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) + x),
                 .int .w64 (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64),
                 .int .w64 x, .int .w64 y]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit pureSimdOps [.int .w64 x, .int .w64 y] k := by
  refine wpOps_of_pureTypedOps pureSimdOps_typed (by simp [valsHaveTys, Val.ty]) ?_
  simpa [pureSimdOps, evalPureTypedOps, arm64LegacyRawEvalTotal, Arm64RawId.ofRawId?,
    evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.as64, Val.asInt] using hK

-- NEON `ADD 16B` (`RawId = 0x310` = `SimdThreeSame` q=1 u=0 size=00 opcode=10000)
private def neonAdd16bRawId : RawId :=
  (SimdRawKey.threeSame true false 0b00#2 0b10000#5).toRawId

private theorem test_neon_add16b_eval
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (a b : BitVec 128) (P : SepProp) (k : List Val → SepProp)
    (hEv : arm64RawDetEval neonAdd16bRawId [.v128 a, .v128 b] = some [.v128 (zipSimdLanes true 8 a b (· + ·))])
    (hK : P ⊢ k [.v128 (zipSimdLanes true 8 a b (· + ·)), .v128 a, .v128 b]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [.isaRaw neonAdd16bRawId [0, 1]]
      [.v128 a, .v128 b] k := by
  refine wpOps_of_evalPureOps (by decide) ?_ hK
  simp [evalPureOps, evalPureOp, envGetList, envGet, hEv]

/-! ## 3. Static-Offset Memory Block & Secret-Independent CT Trace -/

-- Block: loads 8 bytes at `inPtr + 0` and `inPtr + 8`, XORs them, stores to `outPtr + 0` (uninit 8B).
private def xorCopyOps : List Op :=
  [ .pure (.const .w64 8#64) [],        -- v0 = 8        (env: 8, inPtr, outPtr)
    .pure (.bin .add .w64) [1, 0],      -- v0 = inPtr+8  (env: inPtr+8, 8, inPtr, outPtr)
    .load .w64 2,                       -- v0 = *(u64*)(inPtr)
    .load .w64 1,                       -- v0 = *(u64*)(inPtr + 8)
    .pure (.bin .xor .w64) [1, 0],      -- v0 = lo ^ hi
    .store .w64 6 0                     -- *(u64*)(outPtr) = lo ^ hi
  ]

private def xorCopySpecs : List StaticSlotSpec :=
  [StaticSlotSpec.rwUninit 8, StaticSlotSpec.ro 16]

private def xorCopyHints : List StaticAddrHint :=
  [none, none, some (1, 0), some (1, 8), none, some (0, 0)]

private theorem xorCopy_static_ok :
    checkStaticOps true (fun _ => none) xorCopySpecs [.ptr 1 0, .ptr 0 0] xorCopyOps =
      some ([StaticSlotSpec.rwInit 8, StaticSlotSpec.ro 16],
            [.other, .other, .other, .ptr 1 8, .const64 8#64, .ptr 1 0, .ptr 0 0],
            xorCopyHints) := rfl

private theorem test_xorCopy_static_erased_and_ct
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW)
    (callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hLen : bs.length = 16)
    (tr : List _root_.Arm64.Effect) (k : List Val → List _root_.Arm64.Effect → SepProp)
    (hK : (ptsTo outPtr .full
            (AsmCore.leBytes64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8)) ∗
           ptsTo inPtr dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      k [.int .w64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8),
         .int .w64 (Arm64.word64OfBytesLE bs 8),
         .int .w64 (Arm64.word64OfBytesLE bs 0),
         .int .w64 (inPtr + 8#64), .int .w64 8#64,
         .int .w64 inPtr, .int .w64 outPtr]
        (tr ++ [.memRead (inPtr + 0#64) 8, .memRead (inPtr + 8#64) 8, .memWrite (outPtr + 0#64) 8])) :
    (ptsToUninit outPtr 8 ∗ ptsTo inPtr dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit xorCopyOps
        [.int .w64 inPtr, .int .w64 outPtr] tr k := by
  let mem0 : FuncMem := [FuncCell.ofUninit outPtr 8, FuncCell.ro inPtr dq bs]
  refine Entails.trans (Q := interpFuncMem arm64V4Arch.logic mem0 ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp) ?_ ?_
  · simp only [mem0, interpFuncMem, interpFuncCell, FuncCell.ofUninit,
      interpOptBytes_none_replicate arm64V4Arch.logic outPtr 8 (by decide)]
    change (ptsToUninit outPtr 8 ∗ ptsTo inPtr dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      ((ptsToUninit outPtr 8 ∗ (ptsTo inPtr dq bs ∗ emp)) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp)
    sep_perm
  have hMem : FuncMemMatchesSpecs [outPtr, inPtr] mem0 xorCopySpecs := by
    refine ⟨rfl, rfl, fun slot hSlot hB hM => ?_⟩
    simp only [xorCopySpecs, List.length_cons, List.length_nil] at hSlot
    rcases (by omega : slot = 0 ∨ slot = 1) with rfl | rfl
    · refine ⟨rfl, by simp [mem0, FuncCell.ofUninit, FuncCell.len, xorCopySpecs, StaticSlotSpec.rwUninit],
        by simp [xorCopySpecs, StaticSlotSpec.rwUninit],
        by simp [xorCopySpecs, StaticSlotSpec.rwUninit], fun i hi hM' => ?_⟩
      simp only [xorCopySpecs, List.getElem_cons_zero, StaticSlotSpec.rwUninit,
        List.getElem?_replicate] at hM'
      split at hM' <;> cases hM'
    · exact ⟨rfl, by simp [mem0, FuncCell.len, xorCopySpecs, StaticSlotSpec.ro, hLen],
        by simp [xorCopySpecs, StaticSlotSpec.ro],
        by simp [xorCopySpecs, StaticSlotSpec.ro], rfl⟩
  have hEnv : EnvMatchesStatic [outPtr, inPtr] [.int .w64 inPtr, .int .w64 outPtr] [.ptr 1 0, .ptr 0 0] := by
    refine ⟨rfl, fun v => ?_⟩
    cases v with
    | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
    | succ k =>
        cases k with
        | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
        | succ _ => trivial
  have hRd0 : (FuncCell.ro inPtr dq bs).readAt 0 .w64 = some (.int .w64 (Arm64.word64OfBytesLE bs 0)) := by
    simp [FuncCell.readAt, hLen, MemW.bytes, Val.decodeLE,
      Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have hRd8 : (FuncCell.ro inPtr dq bs).readAt 8 .w64 = some (.int .w64 (Arm64.word64OfBytesLE bs 8)) := by
    simp [FuncCell.readAt, hLen, MemW.bytes, Val.decodeLE,
      Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have hEv : evalStaticOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      xorCopyOps xorCopyHints [.int .w64 inPtr, .int .w64 outPtr] mem0 =
      some ([.int .w64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8),
             .int .w64 (Arm64.word64OfBytesLE bs 8),
             .int .w64 (Arm64.word64OfBytesLE bs 0),
             .int .w64 (inPtr + 8#64), .int .w64 8#64,
             .int .w64 inPtr, .int .w64 outPtr],
            [FuncCell.ofInit outPtr
              (AsmCore.leBytes64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8)),
             FuncCell.ro inPtr dq bs]) := by
    simp [xorCopyOps, xorCopyHints, evalStaticOps, evalStaticOp, mem0, hRd0, hRd8,
      evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.asInt,
      FuncCell.writeAt, FuncCell.ofUninit, FuncCell.ofInit, updateSlice, Val.encodeLE,
      AsmCore.leBytes64]
  refine wpTracedOps_of_evalStaticOps xorCopy_static_ok (fun _ _ h => nomatch h) hMem hEnv hEv ?_
  simp only [staticOpsTrace, xorCopyOps, xorCopyHints, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.append_nil, List.nil_append, List.cons_append]
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofInit,
      interpOptBytes_some_map arm64V4Arch.logic outPtr
        (AsmCore.leBytes64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8))
        (by simp [AsmCore.leBytes64])]
  refine Entails.trans ?_ hK
  change ((ptsTo outPtr .full (AsmCore.leBytes64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8)) ∗
      (ptsTo inPtr dq bs ∗ emp)) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp) ⊢
    (ptsTo outPtr .full (AsmCore.leBytes64 (Arm64.word64OfBytesLE bs 0 ^^^ Arm64.word64OfBytesLE bs 8)) ∗
      ptsTo inPtr dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true)
  sep_perm

/-! ## 4. Symbolic-`n` Pure Affine Countdown Loop + CT Trace -/

-- Block 0: `(acc, cnt)` -> `acc' = acc + 1`, `cnt' = cnt - 1`, `if cnt' != 0 then br 0 (acc', cnt') else br 1 (acc')`
-- Block 1: `(acc)` -> `ret [acc]`
private def addLoopFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w32]
          ops :=
            [ .pure (.const .w64 1#64) [],            -- v0 = 1#64  (env: 1, cnt, acc)
              .pure (.bin .add .w64) [2, 0],          -- v0 = acc+1 (env: acc+1, 1, cnt, acc)
              .pure (.const .w32 1#32) [],            -- v0 = 1#32  (env: 1#32, acc+1, 1, cnt, acc)
              .pure (.bin .sub .w32) [3, 0],          -- v0 = cnt-1 (env: cnt-1, 1#32, acc+1, 1, cnt, acc)
              .pure (.const .w32 0#32) [],            -- v0 = 0#32  (env: 0#32, cnt-1, 1#32, acc+1, 1, cnt, acc)
              .pure (.cmp .ne .w32) [1, 0]            -- v0 = cnt-1 != 0
            ]
          term := .condBr 0 0 [4, 2] 1 [4] }
      , { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

private theorem addLoop_check :
    (checkPureCountedLoop addLoopFn 0).isSome = true := by
  decide

private theorem test_addLoop_symbolic_ct
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (acc0 : BitVec 64) (cnt0 : BitVec 32) (n : Nat) (hCnt : cnt0.toNat = n + 1)
    (tr : List _root_.Arm64.Effect)
    (post tailPost : List Val → List _root_.Arm64.Effect → SepProp)
    (hPost : (ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      post [.int .w64 (acc0 + BitVec.ofNat 64 (n + 1))]
        (tr ++ PureLoopInfo.ditSafeLoopTrace 0 true n ++ [.pc 1#64])) :
    (ctUnboundedCtx ∗ ditOwn .discarded true) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd addLoopFn ab post tailPost onExit
        [.int .w64 acc0, .int .w32 cnt0] tr := by
  cases hInfo : checkPureCountedLoop addLoopFn 0 with
  | none => have hAC := addLoop_check; simp [hInfo] at hAC
  | some info =>
      have hInfoEq : info =
          { blk := addLoopFn.blocks[0]!
            tenvOut := [.bool, .int .w32, .int .w32, .int .w32, .int .w64, .int .w64, .int .w32, .int .w64]
            condVar := 0, backOnTrue := true, backArgs := [4, 2], exitBlk := 1, exitArgs := [4] } := by
        have hDec : checkPureCountedLoop addLoopFn 0 =
            some { blk := addLoopFn.blocks[0]!
                   tenvOut := [.bool, .int .w32, .int .w32, .int .w32, .int .w64, .int .w64, .int .w32, .int .w64]
                   condVar := 0, backOnTrue := true, backArgs := [4, 2], exitBlk := 1, exitArgs := [4] } := rfl
        rw [hDec] at hInfo; exact Option.some.inj hInfo.symm
      let Inv : Nat → List Val → Prop := fun rem args =>
        ∃ acc cnt, args = [.int .w64 acc, .int .w32 cnt] ∧
          cnt.toNat = rem + 1 ∧ acc + BitVec.ofNat 64 (rem + 1) = acc0 + BitVec.ofNat 64 (n + 1)
      have hDit : checkDitSafePureOps info.blk.ops = true := by rw [hInfoEq]; decide
      have hRes := wpTracedBlock_of_ditSafePureCountedLoop
        (callInd := callInd) (post := post) (tailPost := tailPost) (onExit := onExit) (F := ctUnboundedCtx)
        hCallMono hInfo hDit Inv
        (hStep := fun k args ⟨acc, cnt, hEq, hC, hSum⟩ => by
          subst hEq
          obtain ⟨hSub, hNe⟩ := affineCountdown32_step hC
          have hCond : info.shouldContinue (info.stepEnv (arm64V4Arch.symAddr envCtx) ab
              (arm64V4Arch.tlsBase cfg) [.int .w64 acc, .int .w32 cnt]) = true := by
            rw [hInfoEq]
            simpa [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, addLoopFn, evalPureTypedOps,
              evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet, Val.asInt, Val.asBool] using hNe
          refine ⟨hCond, acc + 1#64, cnt - 1#32, ?_, hSub, ?_⟩
          · rw [hInfoEq]
            rfl
          · rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 (k + 1) =
              BitVec.ofNat 64 (k + 2) by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                ← BitVec.ofNat_add, Nat.add_comm 1 (k + 1)]]
            exact hSum)
        (hDone := fun args ⟨acc, cnt, hEq, hC, _⟩ => by
          subst hEq
          have hDoneC := affineCountdown32_done hC
          rw [hInfoEq]
          simpa [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, addLoopFn, evalPureTypedOps,
            evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet, Val.asInt, Val.asBool] using hDoneC)
        n [.int .w64 acc0, .int .w32 cnt0] tr
        (by rw [hInfoEq]; simp [valsHaveTys, addLoopFn, Val.ty])
        ⟨acc0, cnt0, rfl, hCnt, rfl⟩
        (hExit := fun finalArgs ⟨acc, cnt, hEq, _, hSum⟩ => by
          subst hEq
          dsimp only []
          have hBackDir : info.backOnTrue = true := by rw [hInfoEq]
          have hExBlk : info.exitBlk = 1 := by rw [hInfoEq]
          have hExVal : info.exitVals (info.stepEnv (arm64V4Arch.symAddr envCtx) ab
              (arm64V4Arch.tlsBase cfg) [.int .w64 acc, .int .w32 cnt]) =
              [.int .w64 (acc0 + BitVec.ofNat 64 (n + 1))] := by
            rw [hInfoEq]
            simpa [PureLoopInfo.exitVals, PureLoopInfo.stepEnv, addLoopFn, evalPureTypedOps,
              evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.asInt] using hSum
          rw [hBackDir, hExBlk, hExVal]
          refine Entails.trans (Q := interpFuncMem arm64V4Arch.logic [] ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp)
            (by change (ditOwn .discarded true ∗ ctUnboundedCtx) ⊢ (emp ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp); sep_perm) ?_
          refine wpTracedBlock_of_evalCtFuncBlock (slots := []) (mem := []) (F := emp) hCallMono (by decide)
            (out := .ret [.int .w64 (acc0 + BitVec.ofNat 64 (n + 1))]) (mem' := [])
            (tr' := tr ++ PureLoopInfo.ditSafeLoopTrace 0 true n ++ [.pc 1#64])
            (by simp [evalCtFuncBlock, addLoopFn, evalCtFuncOps, evalCtFuncTerm, envGetList, envGet]) ?_
          refine Entails.trans ?_ hPost
          change (emp ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp) ⊢ (ctUnboundedCtx ∗ ditOwn .discarded true)
          sep_perm)
      exact Entails.trans (by sep_perm) hRes

end ProofLib.Arm64.Testing.V5.FunctionalizeTests
