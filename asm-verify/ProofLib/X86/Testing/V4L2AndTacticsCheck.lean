/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Testing.V4StressCtUpper
public import ProofLib.X86.Testing.V4StressMemDivSys
public import ProofLib.Core.V4.L2
public import ProofLib.Core.V4.Shallow.CallSite
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.Shallow.FlatFallback
public import ProofLib.Core.V4.Shallow.CtCallSite
import ProofLib.Core.V4.Tactics

/-!
# ProofLib V4 x86-64 `L2` Raising & Shallow/CT Tactics Verification (`ProofLib.X86.V4.L2AndTacticsCheck`)

- **Layer / Role**: Untrusted x86-64 V4 `L2` & Track C tactic integration suite (`prooflib-x86`,
  `Role::Proof`, zero `Arm64` and zero `prooflib-arm64` imports).
- **Coverage**:
  1. X86 raw island table consistency (`x86RawEntries_consistent`) and certified composed `L2`
     raising (`checkRaise` + `checkRaise_sound`) across `x86_shape2_movAlBl_lo`,
     `x86CtUpperLoopL1`, and `x86_shape3_flagTriState` in both `.erased` and `.traced` modes;
  2. CT-safe `.erased` vs `.traced` DCE matrix over `x86RawEntries`, plus `StoreCoalesce` +
     `.rodata` constant inlining (`raise_sound_rodata`, `runL2Pass_traced_storeCoalesce`) on
     `x86V4Arch`;
  3. Track C `v4_call_with`, `v4_frame`, `v4_origin_rw`, `ShallowState`, and `FlatFallback` over
     `x86IpmLogic` across `x86CtUpperSummary`, `x86MemRmwRepSummary`, and `wpOps x86V4Arch`;
  4. Track C `v4_ct_call` over `x86CtUpperCtSummary` and `x86V4Arch` (`seq`, `loop`, `cond`,
     `CtCallStep`, `PublicLayout`, `emitLeak`, and fail-closed `.varTime` rejection).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Shallow

/-! ## 1. Composed `L2` Raising on X86 V4 Functions -/

/-- Certified `checkRaise` certificate for Shape 2 (`mov al, bl`) in both `.erased` and `.traced`. -/
theorem x86_shape2_checkRaise (lm : LeakModel) :
    checkRaise lm x86_shape2_movAlBl_lo L2Hints.default x86_shape2_movAlBl_hi = true := by
  cases lm <;> decide +kernel

theorem x86_shape2_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86_shape2_movAlBl_hi x86_shape2_movAlBl_lo :=
  checkRaise_sound x86V4Arch lm ctx hPers _ _ L2Hints.default
    (rodataCtxOk_nil _ _) (rawTableConsistent_empty _) (x86_shape2_checkRaise lm)

/-- Certified `checkRaise` certificate for Stress #1 (`x86CtUpperLoopL1 → x86CtUpperLoopL2`)
    combining `ExplodedFlagCmpFusion` and `PartialRegInsertFold` in both `.erased` and `.traced`. -/
theorem x86CtUpperLoop_checkRaise (lm : LeakModel) :
    checkRaise lm x86CtUpperLoopL1 L2Hints.default x86CtUpperLoopL2 = true := by
  cases lm <;> decide +kernel

theorem x86CtUpperLoop_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86CtUpperLoopL2 x86CtUpperLoopL1 :=
  checkRaise_sound x86V4Arch lm ctx hPers _ _ L2Hints.default
    (rodataCtxOk_nil _ _) (rawTableConsistent_empty _) (x86CtUpperLoop_checkRaise lm)

/-- `L2`-raised Shape 3 (`flagTriState`): DCE drops the 4 dead `inc` ops while preserving the
    live `undef .bool` and `select .bool` in both `.erased` and `.traced` modes. -/
@[expose] def x86_shape3_flagTriState_l2 : V4Fn where
  cc := ccFlagTriState
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .bool]
        ops :=
          [ .pure (.const .w64 0#64) [],
            .undef .bool,
            .pure (.cmp .eq .w64) [3, 1],
            .pure (.bin .shl .w64) [5, 4],
            .pure (.cmp .slt .w64) [0, 3],
            .pure (.select .bool) [2, 5, 0] ]
        term := .ret [6, 4, 0] } ]

theorem x86_shape3_flagTriState_l2_wf : x86FnWf x86_shape3_flagTriState_l2 = true := by decide

theorem x86_shape3_flagTriState_checkRaise (lm : LeakModel) :
    checkRaise lm x86_shape3_flagTriState L2Hints.default x86_shape3_flagTriState_l2 = true := by
  cases lm <;> decide +kernel

theorem x86_shape3_flagTriState_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86_shape3_flagTriState_l2 x86_shape3_flagTriState :=
  checkRaise_sound x86V4Arch lm ctx hPers _ _ L2Hints.default
    (rodataCtxOk_nil _ _) (rawTableConsistent_empty _) (x86_shape3_flagTriState_checkRaise lm)

/-! ## 2. CT-Safe `.erased` vs `.traced` DCE, `StoreCoalesce`, & `.rodata` Matrix on `x86V4Arch` -/

/-- DCE matrix exercising all leakage classes over `x86RawEntries`:
    - dead `add` / `undef .bool` / `rawPxor` (`.ditSafe`) → dropped in BOTH modes;
    - dead `bin .udiv` / `rawBsf64` (`.leakInputs`, 7 rets) / `rawAddsd` (`.varTime`) → dropped in
      `.erased`, strictly preserved in `.traced`;
    - `load .w64` and `assert` → preserved in BOTH modes. -/
@[expose] def x86FnDceMatrix : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.bin .add .w64) [1, 0],
            .undef .bool,
            .isaRaw rawPxor [3, 2],
            .pure (.bin .udiv .w64) [4, 3],
            .isaRaw rawBsf64 [5, 4],
            .isaRaw rawAddsd [12, 11],
            .load .w64 13,
            .pure (.constBool true) [],
            .assert 0 ]
        term := .ret [15] } ]

@[expose] def x86DceHints : L2Hints :=
  { passes := [.deadCodeElim], rawTable := x86RawEntries }

@[expose] def x86FnDceMatrixErased : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.load .w64 1, .pure (.constBool true) [], .assert 0]
        term := .ret [3] } ]

@[expose] def x86FnDceMatrixTraced : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.bin .udiv .w64) [1, 0],
            .isaRaw rawBsf64 [2, 1],
            .isaRaw rawAddsd [9, 8],
            .load .w64 10,
            .pure (.constBool true) [],
            .assert 0 ]
        term := .ret [12] } ]

theorem x86_dce_matrix_checkRaise_erased :
    checkRaise .erased x86FnDceMatrix x86DceHints x86FnDceMatrixErased = true := by
  decide +kernel

theorem x86_dce_matrix_checkRaise_traced :
    checkRaise .traced x86FnDceMatrix x86DceHints x86FnDceMatrixTraced = true := by
  decide +kernel

theorem x86_dce_matrix_refines_erased :
    FnRefines x86V4Arch .erased X86.emp X86.sepPersistent_emp
      x86FnDceMatrixErased x86FnDceMatrix :=
  checkRaise_sound x86V4Arch .erased X86.emp X86.sepPersistent_emp _ _ x86DceHints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent x86_dce_matrix_checkRaise_erased

theorem x86_dce_matrix_refines_traced :
    FnRefines x86V4Arch .traced X86.emp X86.sepPersistent_emp
      x86FnDceMatrixTraced x86FnDceMatrix :=
  checkRaise_sound x86V4Arch .traced X86.emp X86.sepPersistent_emp _ _ x86DceHints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent x86_dce_matrix_checkRaise_traced

/-- 8-byte `.rodata` table at `(sym := 10, addend := 0)` for `x86V4Arch` constant inlining. -/
@[expose] def x86SampleRodata : RodataTable :=
  [{ sym := 10, addend := 0, bytes := [0x11#8, 0x22#8, 0x33#8, 0x44#8, 0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8] }]

@[expose] def x86RodataHints : L2Hints :=
  { L2Hints.default with rodata := x86SampleRodata }

/-- Combines adjacent `.w64` constant stores (`+0`, `+8` on `alloca 0`) with two `.rodata`
    sub-slice `.w32` loads: coalesced + inlined in `.erased`, strictly preserved in `.traced`. -/
@[expose] def x86FnStoreAndRodata : V4Fn where
  cc := ccSysv2
  entry := 0
  allocas := [{ size := 16, align := 16 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.symAddr 10 0) [],
            .load .w32 0,
            .pure (.const .w64 4#64) [],
            .pure (.bin .add .w64) [2, 0],
            .load .w32 0,
            .pure (.bin .xor .w32) [3, 0],
            .pure (.zext .w32 .w64) [0],
            .pure (.bin .add .w64) [8, 0],
            .pure (.allocaAddr 0 0) [],
            .pure (.allocaAddr 0 8) [],
            .pure (.const .w64 0x0123456789abcdef#64) [],
            .pure (.const .w64 0xfedcba9876543210#64) [],
            .store .w64 3 1,
            .store .w64 2 0 ]
        term := .ret [4] } ]

@[expose] def x86FnStoreAndRodataErased : V4Fn where
  cc := ccSysv2
  entry := 0
  allocas := [{ size := 16, align := 16 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 0x99ff99bb#64) [],
            .pure (.bin .add .w64) [2, 0],
            .pure (.allocaAddr 0 0) [],
            .pure (.const128 ((0xfedcba9876543210#64) ++ (0x0123456789abcdef#64))) [],
            .store .w128 1 0 ]
        term := .ret [2] } ]

theorem x86_store_rodata_erased_eq :
    raise .erased x86FnStoreAndRodata x86RodataHints = some x86FnStoreAndRodataErased := rfl

theorem x86_store_rodata_erased_refines :
    FnRefines x86V4Arch .erased (rodataCtx x86V4Arch x86SampleRodata)
      (rodataCtx_persistent x86V4Arch x86SampleRodata)
      x86FnStoreAndRodataErased x86FnStoreAndRodata :=
  raise_sound_rodata x86V4Arch .erased x86FnStoreAndRodata x86FnStoreAndRodataErased x86RodataHints
    (rawTableConsistent_empty _) x86_store_rodata_erased_eq

theorem x86_store_rodata_traced_preserved :
    runL2Pass .traced x86RodataHints .storeCoalesce x86FnStoreAndRodata = x86FnStoreAndRodata ∧
    runL2Pass .traced x86RodataHints .rodataConstFold x86FnStoreAndRodata = x86FnStoreAndRodata ∧
    raise .traced x86FnStoreAndRodata x86RodataHints = some x86FnStoreAndRodata :=
  ⟨runL2Pass_traced_storeCoalesce x86RodataHints x86FnStoreAndRodata,
   runL2Pass_traced_rodata x86RodataHints x86FnStoreAndRodata,
   rfl⟩

/-! ## 3. Track C `v4_call_with` / `v4_frame` / `v4_origin_rw` / `ShallowState` / `FlatFallback` -/

/-- `x86CtUpperSummary`: `InstOk` via `v4_call_with`, untouched framing (`readOrigin`, `Writable`,
    `Resolves`, `WellSized`) via `v4_frame`, and post-call readback via `v4_origin_rw`. -/
theorem x86_ctUpper_tactics_instOk_frame_and_rw
    (st : MemState) (bufAddr addrOther : BitVec 64) (len nOther : Nat)
    (sBuf sOther : Slice) (oNew : Origin) (bNew : Bytes)
    (hwBuf : Writable st.origins sBuf) (hwOther : Writable st.origins sOther)
    (hresOther : Resolves st.origins addrOther nOther sOther)
    (hws : st.WellSized) (hlt : 1 < st.origins.length) (hLen0 : (st.bytes 0).length = len)
    (hNewLen : bNew.length = oNew.ext.len)
    (hEq : asciiUpperBytes (st.readSlice (Slice.fullOrigin 0 len)) = st.readOrigin 0) :
    let st1 := st.applyCall [true] [Slice.fullOrigin 0 len]
      [asciiUpperBytes (st.readSlice (Slice.fullOrigin 0 len))] [] []
    InstOk st (x86CtUpperSummary bufAddr len) [sBuf] ∧
    st1.readOrigin 1 = st.readOrigin 1 ∧
    Writable st1.origins sOther ∧
    Resolves st1.origins addrOther nOther sOther ∧
    ((st.alloc oNew bNew).1.free 0).WellSized ∧
    st1.readOrigin 0 = st.readOrigin 0 := by
  intro st1
  have hlt0 : 0 < st.origins.length := by omega
  refine ⟨by v4_call_with, by v4_frame, by v4_frame, by v4_frame, by v4_frame, ?_⟩
  dsimp only [st1]
  v4_origin_rw [hEq]

/-- `[false, true, true]`-ordered twin of `x86MemRmwRepSummary` (`[immut src, mut dst, mut 4B cnt]`)
    matching `v4_call_with`'s 3-slice `interp` framing pattern over `x86IpmLogic`. -/
@[expose] def x86MemRmwRepRoFirstSummary : CallSummary X86.X86DivW where
  params := [false, true, true]
  pre := fun _ ext _ => match ext with
    | [eSrc, eDst, eCnt] => eDst.len = eSrc.len ∧ 16 ≤ eDst.len ∧ eCnt.len = 4 | _ => False
  post := fun _ _ ins _ outs fresh => match ins, outs with
    | [bsSrc, _, bsCnt], [_, outDst, outCnt] =>
        outDst.length = bsSrc.length ∧
        outCnt = AsmCore.leBytes32 (AsmCore.word32OfBytesLE bsCnt 0 + 16#32) ∧ fresh = []
    | _, _ => False
  consumed := []
  ctDelta := some [.pc 0x401000#64]

/-- `x86MemRmwRepSummary` (`[true, false, true]`): `v4_frame` (`readOrigin`, `Writable`, `Resolves`,
    `WellSized`) + `v4_origin_rw`, plus `v4_call_with` `InstOk` & 3-slice `x86IpmLogic.Entails`
    framing on `x86MemRmwRepRoFirstSummary`. -/
theorem x86_memRmwRep_tactics_frame_rw_and_3slice_interp
    (st : MemState) (addrSrc addrDst addrCnt addrOther : BitVec 64) (n nOther : Nat)
    (sSrc sDst sCnt sOther : Slice) (oSrc : Origin) (newDst newCnt : Bytes)
    (hoSrc : st.origins[sSrc.origin]? = some (some oSrc))
    (hresSrc : Resolves st.origins addrSrc n sSrc)
    (hwDst : Writable st.origins sDst) (hresDst : Resolves st.origins addrDst n sDst)
    (hwCnt : Writable st.origins sCnt) (hresCnt : Resolves st.origins addrCnt 4 sCnt)
    (hwOther : Writable st.origins sOther) (hresOther : Resolves st.origins addrOther nOther sOther)
    (hws : st.WellSized)
    (hneSrcDst : sSrc.origin ≠ sDst.origin) (hneSrcCnt : sSrc.origin ≠ sCnt.origin)
    (hneDstCnt : sDst.origin ≠ sCnt.origin)
    (hLen0 : (st.bytes 0).length = n) (hLen2 : (st.bytes 2).length = 4)
    (hlt3 : 3 < st.origins.length) (hOut0 : newDst.length = n) (hOut2 : newCnt.length = 4)
    (ho0 : ∀ o, st.origins[0]? = some (some o) → n ≤ o.ext.len)
    (ho2 : ∀ o, st.origins[2]? = some (some o) → 4 ≤ o.ext.len) :
    let st3 := st.applyCall x86MemRmwRepSummary.params
      [Slice.fullOrigin 0 n, ⟨1, 0, n⟩, Slice.fullOrigin 2 4] [newDst, [], newCnt] [] []
    let stRo := st.applyCall x86MemRmwRepRoFirstSummary.params
      [⟨1, 0, n⟩, Slice.fullOrigin 0 n, Slice.fullOrigin 2 4] [[], newDst, newCnt] [] []
    st3.readOrigin 3 = st.readOrigin 3 ∧
    Writable st3.origins sOther ∧
    Resolves st3.origins addrOther nOther sOther ∧
    st3.WellSized ∧
    st3.readOrigin 0 = newDst ∧
    st3.readOrigin 2 = newCnt ∧
    stRo.readOrigin 0 = newDst ∧
    stRo.readOrigin 2 = newCnt ∧
    InstOk st x86MemRmwRepRoFirstSummary [sSrc, sDst, sCnt] ∧
    x86IpmLogic.Entails (interp (L := x86IpmLogic) st)
      (x86IpmLogic.sepConj (x86IpmLogic.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
        (x86IpmLogic.sepConj (x86IpmLogic.ptsTo addrDst .full (st.readSlice sDst))
          (x86IpmLogic.sepConj (x86IpmLogic.ptsTo addrCnt .full (st.readSlice sCnt))
            (x86IpmLogic.sepForallT fun outDst : Bytes =>
              x86IpmLogic.sepForallT fun outCnt : Bytes =>
                x86IpmLogic.sepImp (x86IpmLogic.pure (outDst.length = n ∧ outCnt.length = 4))
                  (x86IpmLogic.sepImp (x86IpmLogic.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
                    (x86IpmLogic.sepImp (x86IpmLogic.ptsTo addrDst .full outDst)
                      (x86IpmLogic.sepImp (x86IpmLogic.ptsTo addrCnt .full outCnt)
                        (interp (L := x86IpmLogic) (st.applyCall [false, true, true] [sSrc, sDst, sCnt]
                          [[], outDst, outCnt] [] []))))))))) := by
  intro st3 stRo
  have hlt0 : 0 < st.origins.length := by omega
  have hlt2 : 2 < st.origins.length := by omega
  have hne02 : (0 : OriginId) ≠ 2 := by decide
  have hDisj01 : sSrc.disjoint sDst := Or.inl hneSrcDst
  have hDisj02 : sSrc.disjoint sCnt := Or.inl hneSrcCnt
  have hDisj12 : sDst.disjoint sCnt := Or.inl hneDstCnt
  refine ⟨by v4_frame, by v4_frame, by v4_frame, ?_, ?_, ?_, ?_, ?_, by v4_call_with, by v4_call_with⟩
  · dsimp only [st3, x86MemRmwRepSummary]
    v4_call_with hws
    intro k s out hp hσ hout
    rcases k with _ | _ | _ | _ <;> simp at hp
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hout
      subst hσ; subst hout; exact ⟨hOut0, fun o ho => by simpa [Slice.fullOrigin] using ho0 o ho⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hσ hout
      subst hσ; subst hout; exact ⟨hOut2, fun o ho => by simpa [Slice.fullOrigin] using ho2 o ho⟩
  · dsimp only [st3, x86MemRmwRepSummary, MemState.applyCall, MemState.applyWrites,
      MemState.applyConsumed, MemState.applyFresh]
    v4_origin_rw
  · have hLen2' : ((st.writeSlice (Slice.fullOrigin 0 n) newDst).bytes 2).length = 4 := by
      simpa [MemState.writeSlice, MemState.writeOrigin] using hLen2
    dsimp only [st3, x86MemRmwRepSummary, MemState.applyCall, MemState.applyWrites,
      MemState.applyConsumed, MemState.applyFresh]
    v4_origin_rw
  · dsimp only [stRo, x86MemRmwRepRoFirstSummary]; v4_origin_rw
  · dsimp only [stRo, x86MemRmwRepRoFirstSummary]; v4_origin_rw

/-- Direct `.call` and indirect `.callInd` over `wpOps x86V4Arch` in both `.erased` and `.traced`
    modes discharged via `v4_call_with hCall with F`. -/
theorem x86_wpOps_call_and_callInd_via_v4_call_with
    (lm : LeakModel) (envCtx : X86EnvCtx) (cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (spec : V4CallSpec X86.SepProp) (F : X86.SepProp) (tgt x : BitVec 64) (rest : List Op)
    (k : List Val → X86.SepProp)
    (hCall : x86V4Arch.hasCall envCtx 7 ccSysv2 spec)
    (hCallInd : x86V4Arch.hasCallInd envCtx tgt ccSysv2 spec)
    (hAfterDir : ∀ rets : List Val,
      x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps x86V4Arch lm envCtx cfg ab onExit rest (rets.reverse ++ [.int .w64 x]) k))
    (hAfterIndE : ∀ rets : List Val,
      x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps x86V4Arch .erased envCtx cfg ab onExit rest
          (rets.reverse ++ [.int .w64 tgt, .int .w64 x]) k))
    (hAfterIndT : ∀ rets : List Val,
      x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps x86V4Arch .traced envCtx cfg ab onExit rest
          (rets.reverse ++ [.int .w64 tgt, .int .w64 x]) k)) :
    x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.pre [.int .w64 x]) F)
      (wpOps x86V4Arch lm envCtx cfg ab onExit (.call 7 ccSysv2 [0] :: rest) [.int .w64 x] k) ∧
    x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.pre [.int .w64 x]) F)
      (wpOps x86V4Arch .erased envCtx cfg ab onExit (.callInd 0 ccSysv2 [1] :: rest)
        [.int .w64 tgt, .int .w64 x] k) ∧
    x86IpmLogic.Entails
      (x86V4Arch.emitLeakTraced (.indTarget tgt)
        (x86IpmLogic.sepConj (spec.pre [.int .w64 x]) F))
      (wpOps x86V4Arch .traced envCtx cfg ab onExit (.callInd 0 ccSysv2 [1] :: rest)
        [.int .w64 tgt, .int .w64 x] k) := by
  refine ⟨?_, ?_, ?_⟩
  · v4_call_with hCall with F
    case pre => exact x86IpmLogic.entails_refl _
    case cont => exact hAfterDir
  · v4_call_with hCallInd with F
    case pre => exact x86IpmLogic.entails_refl _
    case cont => exact hAfterIndE
  · exact ProofLib.V4.Tactics.wpOps_callInd_rule x86V4Arch .traced envCtx cfg ab onExit hCallInd
      (x86IpmLogic.entails_refl _) hAfterIndT

/-- `ShallowState` (`interpWorld` + `FdTable`) via `v4_frame` and `FlatFallback`
    (`interp_malloc_carve` / `interp_origin_to_flat`) instantiated directly over `x86IpmLogic`. -/
theorem x86_shallowState_and_flatFallback
    (specFd : ShallowState FdTable X86.SepProp) (w : WorldState FdTable)
    (m' : MemState) (u' : FdTable) (fs : FdStream) (data : Bytes) (count newPos : Nat)
    (s : FlatSlab) (off n : Nat) (hCarve : off + n ≤ s.len)
    (oid : OriginId) (o : Origin) (s' : FlatSlab)
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnwO : o.ext.base.toNat + (w.mem.bytes oid).length ≤ 2 ^ 64)
    (hBase : s'.base = o.ext.base) (hLen : s'.len = o.ext.len)
    (hm : x86IpmLogic.Entails (interp (L := x86IpmLogic) w.mem) (interp (L := x86IpmLogic) m'))
    (hu : x86IpmLogic.Entails (specFd.interpState w.user) (specFd.interpState u'))
    (hUpd : x86IpmLogic.Entails
      ((FlatSlab.ofBytes o.ext.base (w.mem.bytes oid) hnwO).interp (L := x86IpmLogic))
      (s'.interp (L := x86IpmLogic))) :
    x86IpmLogic.Entails (interpWorld (L := x86IpmLogic) specFd w)
      (interpWorld (L := x86IpmLogic) specFd (w.withMem m')) ∧
    x86IpmLogic.Entails (interpWorld (L := x86IpmLogic) specFd w)
      (interpWorld (L := x86IpmLogic) specFd (w.withUser u')) ∧
    ((((((w.user.openFd 3#32 fs).writeFd 3#32 data).1.seekFd 3#32 newPos).readFd 3#32 count).1.closeFd 3#32) 1#32) =
      w.user 1#32 ∧
    let c := s.carve off n hCarve
    let oNew : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    x86IpmLogic.Entails (x86IpmLogic.sepConj (interp (L := x86IpmLogic) w.mem) (s.interp (L := x86IpmLogic)))
      (x86IpmLogic.sepConj (interp (L := x86IpmLogic) (w.mem.alloc oNew c.2.1.toBytes).1)
        (x86IpmLogic.sepConj (c.1.interp (L := x86IpmLogic)) (c.2.2.interp (L := x86IpmLogic)))) ∧
    x86IpmLogic.Entails (interp (L := x86IpmLogic) w.mem)
      (interp (L := x86IpmLogic) (w.mem.writeOrigin oid s'.toBytes)) := by
  refine ⟨by v4_frame [hm], by v4_frame [hu], by v4_frame,
    interp_malloc_carve (L := x86IpmLogic) w.mem s off n hCarve,
    x86IpmLogic.entails_trans (interp_origin_to_flat (L := x86IpmLogic) ho hmut hnwO)
      (x86IpmLogic.entails_trans (x86IpmLogic.sepConj_mono hUpd (x86IpmLogic.entails_refl _))
        (interp_flat_to_origin_wand (L := x86IpmLogic) s' hBase hLen))⟩

/-! ## 4. Track C `v4_ct_call` Over `x86CtUpperCtSummary` & `x86V4Arch` -/

/-- `CtCallSummary` composition (`seq`, `loop`, `cond`) over `x86CtUpperCtSummary`, plus sequential
    `++` trace noninterference, all discharged by `v4_ct_call`. -/
theorem x86_ctUpper_v4_ct_call_combinators
    (pub : BitVec 64 × Nat) (sec₁ sec₂ : List (BitVec 8))
    (c : (BitVec 64 × Nat) → Bool) (iters : (BitVec 64 × Nat) → Nat)
    (tr₁ tr₂ : List X86.Effect)
    (h₁ : (((x86CtUpperCtSummary.seq x86CtUpperCtSummary).summary pub sec₁)).ctDelta = some tr₁)
    (h₂ : (((x86CtUpperCtSummary.seq x86CtUpperCtSummary).summary pub sec₂)).ctDelta = some tr₂) :
    (∀ p, ∃ δ : List X86.Effect, AsmCore.ctTraceEquiv δ δ ∧
      ∀ s, ((x86CtUpperCtSummary.seq x86CtUpperCtSummary).summary p s).ctDelta = some δ) ∧
    (∀ p, ∃ δ : List X86.Effect, AsmCore.ctTraceEquiv δ δ ∧
      ∀ s, ((CtCallSummary.loop iters (fun _ => x86CtUpperCtSummary)).summary p s).ctDelta = some δ) ∧
    (∀ p, ∃ δ : List X86.Effect, AsmCore.ctTraceEquiv δ δ ∧
      ∀ s, ((CtCallSummary.cond c x86CtUpperCtSummary x86CtUpperCtSummary).summary p s).ctDelta = some δ) ∧
    AsmCore.ctTraceEquiv tr₁ tr₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> v4_ct_call

/-- `CtCallStep`, stacked `PublicLayout`, and public-address `x86V4Arch.emitLeak` equalities
    discharged via `v4_ct_call` + `v4_call_with`. -/
theorem x86_ctUpper_callStep_publicLayout_and_emitLeak
    (lm : LeakModel) (pub : BitVec 64 × Nat) (sec₁ sec₂ : List (BitVec 8))
    (tr₁ tr₂ pref₁ pref₂ : List X86.Effect)
    (st₁ st₂ : MemState) (o₁ o₂ : Origin) (b₁ b₂ f₁ f₂ : Bytes)
    (sBuf : Slice) (addr₁ addr₂ : BitVec 64)
    (hlay : PublicLayout st₁.origins st₂.origins) (hlen : st₁.origins.length = st₂.origins.length)
    (hext : o₁.ext = o₂.ext) (hpref : AsmCore.ctTraceEquiv pref₁ pref₂)
    (hw₁ : Writable st₁.origins sBuf) (hw₂ : Writable st₂.origins sBuf)
    (hres₁ : Resolves st₁.origins addr₁ MemW.w64.bytes sBuf)
    (hres₂ : Resolves st₂.origins addr₂ MemW.w64.bytes sBuf)
    (h₁ : (x86CtUpperCtSummary.summary pub sec₁).ctDelta = some tr₁)
    (h₂ : (x86CtUpperCtSummary.summary pub sec₂).ctDelta = some tr₂) :
    let st₁' := (((st₁.writeOrigin 0 b₁).alloc o₁ f₁).1.free 0).applyCall [true] [sBuf] [b₁] [] []
    let st₂' := (((st₂.writeOrigin 0 b₂).alloc o₂ f₂).1.free 0).applyCall [true] [sBuf] [b₂] [] []
    CtCallStep (st₁.applyCall [true] [sBuf] [b₁] [] []) (st₂.applyCall [true] [sBuf] [b₂] [] [])
      pref₁ pref₂ tr₁ tr₂ ∧
    PublicLayout st₁'.origins st₂'.origins ∧
    addr₁ = addr₂ ∧
    AsmCore.ctEffectEquiv (DivW := X86.X86DivW) (.memRead addr₁ 8) (.memRead addr₂ 8) ∧
    x86V4Arch.emitLeak lm (.memRead addr₁ .w64) = x86V4Arch.emitLeak lm (.memRead addr₂ .w64) ∧
    x86V4Arch.emitLeak lm (.memWrite addr₁ .w64) = x86V4Arch.emitLeak lm (.memWrite addr₂ .w64) := by
  intro st₁' st₂'
  refine ⟨ct_call_site_step x86CtUpperCtSummary pub sec₁ sec₂ hlay hlen [sBuf]
      (by v4_call_with) (by v4_call_with) [b₁] [b₂] [] [] rfl hpref h₁ h₂,
    ?_, by v4_ct_call, by v4_ct_call, by v4_ct_call, by v4_ct_call⟩
  dsimp only [st₁', st₂']
  v4_ct_call
  simp [MemState.free, MemState.alloc, MemState.writeOrigin, hlen]

/-- Fail-closed CT theorem + tactic check: `.varTime` is rejected by `AsmCore.ctTraceEquiv` and
    `v4_ct_call` fails closed on a `.varTime` goal. -/
theorem x86_ct_varTime_rejected :
    ¬ AsmCore.ctTraceEquiv ([(AsmCore.Effect.varTime : X86.Effect)])
        ([(AsmCore.Effect.varTime : X86.Effect)]) := by
  have _ : False → AsmCore.ctTraceEquiv ([(AsmCore.Effect.varTime : X86.Effect)])
      ([(AsmCore.Effect.varTime : X86.Effect)]) := by
    intro hF
    fail_if_success v4_ct_call
    exact hF.elim
  intro ⟨t, ht₁, _⟩
  simp [AsmCore.ctTrace?, AsmCore.ctEffect?] at ht₁

end ProofLib.X86.V4
