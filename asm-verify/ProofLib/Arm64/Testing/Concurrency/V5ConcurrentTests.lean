/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSemantics
public import ProofLib.Arm64.V5.Arm64Concurrent

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.MemEval
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Arm64.IPM.Concurrent

/-!
# End-to-End ProofLib V5 + Blocking Futex Concurrency Tests (`ProofLib.Arm64.Testing.Concurrency.V5ConcurrentTests`)

Kernel-verified end-to-end tests exercising:
1. Real AArch64 `CodeAtom` → Cert 1 (`checkArm64Atom` by `decide`) → ProofLib V5 Tier 1
   (`checkMem2Reg` + `BufWitness`) → `fnSpecAt_of_callSpec_funcIR_buf_tpidr` /
   `concFnSpecAt_of_callSpec_funcIR_buf_tpidr`.
2. Two OS threads spawned by `SYS_clone` (handling `-EAGAIN`/`-ENOMEM`) contending on the
   verified 3-state blocking futex mutex (`futexMutex_acquire` / `futexMutex_release` using
   `CASAL` + `SWPAL` + blocking `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE`), each invoking the
   ProofLib V5-verified leaf function via real AArch64 `BL` (`mtWp_bl_fnSpecAt`) inside the
   critical section.
3. Go-style blocking `notetsleep` / `notewakeup` (`LDAR` + `CBNZ` + blocking `FUTEX_WAIT_PRIVATE`
   and `STLR` + `FUTEX_WAKE_PRIVATE`) transferring ghost completion ownership from child to
   parent before the parent reads the final counter (`42`) and exits via `SYS_exit_group`.
4. Adequacy closing down to trusted `Arm64.Process.ProcessPartialRunsTo` with zero `sorry` and
   standard axioms only.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Concurrency.V5ConcurrentTests

open _root_.Arm64 _root_.Arm64.Process
open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. Concrete Memory Layout & Encodings -/

private def mainAddr    : BitVec 64 := 0x1000#64
private def childAddr   : BitVec 64 := 0x1100#64
private def oomAddr     : BitVec 64 := 0x1200#64
public def incCellAddr  : BitVec 64 := 0x1300#64

private def lockAddr : BitVec 64 := 0x2000#64
private def cellAddr : BitVec 64 := 0x2008#64
private def doneAddr : BitVec 64 := 0x2010#64

private def mainSp  : BitVec 64 := 0x3f00#64
private def childSp : BitVec 64 := 0x4f00#64

-- Machine encodings used in the test harness (decoded by `decide` below).
private def wCbzX0Child  : BitVec 32 := 0xb40007e0#32 -- CBZ X0, #+252 (0x1004 -> 0x1100)
private def wTbnzX0Oom   : BitVec 32 := 0xb7f80fc0#32 -- TBNZ X0, #63, #+504 (0x1008 -> 0x1200)
private def wAddX0X19    : BitVec 32 := 0x91000260#32 -- ADD X0, X19, #0
private def wAddX0X20    : BitVec 32 := 0x91000280#32 -- ADD X0, X20, #0
private def wAddX0X21    : BitVec 32 := 0x910002a0#32 -- ADD X0, X21, #0
private def wBlParentInc : BitVec 32 := 0x940000ad#32 -- BL #+692 (0x104c -> 0x1300)
private def wBlChildInc  : BitVec 32 := 0x94000070#32 -- BL #+448 (0x1140 -> 0x1300)
private def wLdarW1X21   : BitVec 32 := 0x88dffea1#32 -- LDAR W1, [X21]
private def wCbnzW1P32   : BitVec 32 := 0x35000101#32 -- CBNZ W1, #+32 (0x1078 -> 0x1098)
private def wStlrW2X21   : BitVec 32 := 0x889ffea2#32 -- STLR W2, [X21]
private def wLdrX0X20    : BitVec 32 := 0xf9400280#32 -- LDR X0, [X20]
private def wMovzX0Zero  : BitVec 32 := 0xd2800000#32 -- MOVZ X0, #0
private def wMovzX8Exit  : BitVec 32 := 0xd2800ba8#32 -- MOVZ X8, #93 (SYS_exit)
private def wMovzX8ExitG : BitVec 32 := 0xd2800bc8#32 -- MOVZ X8, #94 (SYS_exit_group)

-- `incCell` leaf words at `incCellAddr = 0x1300#64`
private def wIncLdrX1X0  : BitVec 32 := 0xf9400001#32 -- LDR X1, [X0]
private def wIncAddX1One : BitVec 32 := 0x91000421#32 -- ADD X1, X1, #1
private def wIncStrX1X0  : BitVec 32 := 0xf9000001#32 -- STR X1, [X0]
private def wIncRet      : BitVec 32 := 0xd65f03c0#32 -- RET

private theorem dec_cbzX0Child : Arm64.decode wCbzX0Child = some (.cbz .W64 false .x0 252#64) := by decide
private theorem dec_tbnzX0Oom : Arm64.decode wTbnzX0Oom = some (.tbz .W64 true .x0 63 504#64) := by decide
private theorem dec_addX0X19 : Arm64.decode wAddX0X19 = some (.addSubImm .W64 .ADD .x0 .x19 0#12 false) := by decide
private theorem dec_addX0X20 : Arm64.decode wAddX0X20 = some (.addSubImm .W64 .ADD .x0 .x20 0#12 false) := by decide
private theorem dec_addX0X21 : Arm64.decode wAddX0X21 = some (.addSubImm .W64 .ADD .x0 .x21 0#12 false) := by decide
private theorem dec_blParentInc : Arm64.decode wBlParentInc = some (.bl 692#64) := by decide
private theorem dec_blChildInc : Arm64.decode wBlChildInc = some (.bl 448#64) := by decide
private theorem dec_ldarW1X21 : Arm64.decode wLdarW1X21 = some (.ldarStlr .W32 true .x21 .x1) := by decide
private theorem dec_cbnzW1P32 : Arm64.decode wCbnzW1P32 = some (.cbz .W32 true .x1 32#64) := by decide
private theorem dec_stlrW2X21 : Arm64.decode wStlrW2X21 = some (.ldarStlr .W32 false .x21 .x2) := by decide
private theorem dec_ldrX0X20 : Arm64.decode wLdrX0X20 = some (.ldr .W64 .X64 false .x0 (.Offset .x20 0#64)) := by decide
private theorem dec_movzX0Zero : Arm64.decode wMovzX0Zero = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by decide
private theorem dec_movzX8Exit : Arm64.decode wMovzX8Exit = some (.moveWide .W64 .MOVZ .x8 93#16 0) := by decide
private theorem dec_movzX8ExitG : Arm64.decode wMovzX8ExitG = some (.moveWide .W64 .MOVZ .x8 94#16 0) := by decide
private theorem dec_movzX8Futex : Arm64.decode fmMovzX8FutexWord = some (.moveWide .W64 .MOVZ .x8 98#16 0) := by decide
private theorem dec_movzW1Wait : Arm64.decode fmMovzW1WaitWord = some (.moveWide .W32 .MOVZ .x1 128#16 0) := by decide
private theorem dec_movzW1Wake : Arm64.decode fmMovzW1WakeWord = some (.moveWide .W32 .MOVZ .x1 129#16 0) := by decide
private theorem dec_movzW2One : Arm64.decode fmMovzW2OneWord = some (.moveWide .W32 .MOVZ .x2 1#16 0) := by decide
private theorem dec_movzW2Zero : Arm64.decode fmMovzW2ZeroWord = some (.moveWide .W32 .MOVZ .x2 0#16 0) := by decide
private theorem dec_movzX3Zero : Arm64.decode fmMovzX3ZeroWord = some (.moveWide .W64 .MOVZ .x3 0#16 0) := by decide
private theorem dec_bM32 : Arm64.decode fmBM32Word = some (.b (-32#64)) := by decide

public def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private theorem length_wordsToBytes (ws : List (BitVec 32)) :
    (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hw : (leBytes32 w).length = 4 := by simp [leBytes32]
    omega

private def acqWords : List (BitVec 32) :=
  [ fmAddX4X0Word, fmMovzW1ZeroWord, fmMovzW2OneWord, fmCasalW1W2X4Word, fmCbzW1P40Word
  , fmMovzW2TwoWord, fmSwpalW2W1X4Word, fmCbzW1P28Word, fmAddX0X4Word, fmMovzX8FutexWord
  , fmMovzW1WaitWord, fmMovzX3ZeroWord, fmSvc0Word, fmBM32Word ]

private def relWords : List (BitVec 32) :=
  [ fmMovzW2ZeroWord, fmSwpalW2W1X0Word, fmSubW1OneWord, fmCbzW1P20Word
  , fmMovzX8FutexWord, fmMovzW1WakeWord, fmMovzW2OneWord, fmSvc0Word ]

private def noteSleepWords : List (BitVec 32) :=
  [ wLdarW1X21, wCbnzW1P32, wAddX0X21, fmMovzX8FutexWord
  , fmMovzW1WaitWord, fmMovzW2ZeroWord, fmMovzX3ZeroWord, fmSvc0Word, fmBM32Word ]

private def noteWakeWords : List (BitVec 32) :=
  [ fmMovzW2OneWord, wStlrW2X21, wAddX0X21, fmMovzX8FutexWord, fmMovzW1WakeWord, fmSvc0Word ]

private def mainWords : List (BitVec 32) :=
  [ fmSvc0Word, wCbzX0Child, wTbnzX0Oom, wAddX0X19 ] ++
  acqWords ++
  [ wAddX0X20, wBlParentInc, wAddX0X19 ] ++
  relWords ++
  noteSleepWords ++
  [ wAddX0X19 ] ++
  acqWords ++
  [ wLdrX0X20, wMovzX8ExitG, fmSvc0Word ]

private def childWords : List (BitVec 32) :=
  [ wAddX0X19 ] ++
  acqWords ++
  [ wAddX0X20, wBlChildInc, wAddX0X19 ] ++
  relWords ++
  noteWakeWords ++
  [ wMovzX8Exit, fmSvc0Word ]

private def oomWords : List (BitVec 32) :=
  [ wMovzX0Zero, wMovzX8ExitG, fmSvc0Word ]

public def incCellWords : List (BitVec 32) :=
  [ wIncLdrX1X0, wIncAddX1One, wIncStrX1X0, wIncRet ]

/-! ## 2. ProofLib V5 Tier-1 Verified Leaf Function (`incCell`) -/

private def incCellAtomId : AtomId := { unit := "v5_conc", idx := 0 }

private def incCellAtom : CodeAtom where
  id := incCellAtomId
  debugName := "inc_cell"
  align := 4
  bytes := wordsToBytes incCellWords
  relocs := []

private def incCellCc : CallConv Arm64Loc := aapcs64CallConv 1 0 0 0 false
private def incCellCcTable : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, incCellCc)]

private def incCellFn : V4Fn where
  cc := 0
  entry := 0
  allocas := []
  blocks :=
    [ { params := [.int .w64]
      , ops :=
          [ .load .w64 0
          , .pure (.const .w64 1#64) []
          , .pure (.bin .add .w64) [1, 0]
          , .store .w64 3 0 ]
      , term := .ret [] } ]

private def incCellHints : Arm64AtomHints where
  frameSize := 0
  maxCalleeStack := 0
  chunks := []
  spills := []
  callees := []
  blocks :=
    [ { off := 0
      , insnsLen := 4
      , entryLocs := [(.x0, 0)]
      , spOff := 0
      , saved := (incCellCc.preservedLocs.filter (· != .sp)).map (·, .inReg)
      , retState := .inReg
      , freeSlots := [] } ]

private theorem incCell_cert1 :
    checkArm64Atom incCellAtom incCellCcTable incCellHints incCellFn = true := by decide +kernel

private def incCellPlan : Mem2RegPlan where
  fields := []
  kept := []
  retArities := []
  entryAbs := inferEntryAbs incCellFn []

private theorem incCell_plan_ok : checkMem2Reg incCellFn incCellPlan = true := by decide

private def incCellEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => incCellAddr
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := incCellCcTable

private def incCellPl : LinkPlacement :=
  { atomAddr := fun _ => incCellAddr }

public def incCellCallSpec (v : BitVec 64) : CallSpec where
  sig := CallSig.c 1 0 0 .sysv
  pre := fun args =>
    match args with
    | [.gpr ptr] => ptsTo ptr .full (leBytes64 v)
    | _ => ⌜False⌝
  post := fun args _ =>
    match args with
    | [.gpr ptr] => ptsTo ptr .full (leBytes64 (v + 1#64))
    | _ => ⌜False⌝

private instance (v : BitVec 64) (xs : List AbiVal) : SepNoTpidr ((incCellCallSpec v).pre xs) := by
  dsimp only [incCellCallSpec]
  cases xs with
  | nil => infer_instance
  | cons a rest => cases rest <;> cases a <;> infer_instance

private instance (v : BitVec 64) (xs rs : List AbiVal) : SepNoTpidr ((incCellCallSpec v).post xs rs) := by
  dsimp only [incCellCallSpec]
  cases xs with
  | nil => infer_instance
  | cons a rest => cases rest <;> cases a <;> infer_instance

private theorem incCell_lowerSound {onExit : ProcessOutcome → Prop} :
    Arm64AbiLowerSoundTermTpidr onExit incCellAddr
      (codeAt incCellAddr (wordsToBytes incCellWords))
      incCellEnvCtx incCellCc 0 .sysv incCellFn := by
  have hcode : codeAt incCellAddr (wordsToBytes incCellWords) ⊢ CodeAtomLoaded incCellAtom incCellPl := by
    unfold CodeAtomLoaded
    refine Entails.trans ?_ (sepExists_intro _ (wordsToBytes incCellWords))
    exact pure_sepConj_intro_left (by decide : codeAtomRealizesSlice incCellAtom incCellPl (wordsToBytes incCellWords) = true)
      (Entails.refl _)
  have hven : codeAt incCellAddr (wordsToBytes incCellWords) ⊢ AtomVeneersLoaded incCellAtom incCellPl :=
    (sepConj_emp _ ▸ sepConj_elim_right (codeAt incCellAddr (wordsToBytes incCellWords)) emp).trans
      atomVeneersLoaded_of_noCallRelocs
  have h := arm64AtomBridge_abiLowerSoundTermTpidr_syms onExit incCellAtom incCellPl
    (codeAt incCellAddr (wordsToBytes incCellWords)) incCellCcTable incCellCc incCellHints
    incCellFn incCellEnvCtx (by decide) (by intro l hl; exact hl)
    hcode hven incCell_cert1
    (by intro _ _ _ _ hmem; cases hmem)
    (by intro _ hmem; cases hmem)
  exact h

private theorem incCell_bufWitness (v : BitVec 64) (tp : BitVec 64) (args : List Val)
    (ab : AllocaId → BitVec 64) :
    (V4CallSpec.ofCallSpecExact 0 1 0 (incCellCallSpec v)).pre args ⊢
      BufWitness (promoteFn incCellFn incCellPlan) incCellEnvCtx.symAddr ab tp incCellFn.entry
        args (initRegs incCellPlan)
        ((V4CallSpec.ofCallSpecExact 0 1 0 (incCellCallSpec v)).post args) := by
  cases args with
  | nil =>
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList]
    exact pure_elim False.elim
  | cons a rest =>
    cases a with
    | int w ptr =>
      cases w with
      | w64 =>
        cases rest with
        | cons _ _ =>
          simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList]
          exact pure_elim False.elim
        | nil =>
          simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList, incCellCallSpec, List.map]
          have hlenV : (leBytes64 v).length = 8 := by simp [leBytes64]
          have hReach :
              BufReaches (promoteFn incCellFn incCellPlan) incCellEnvCtx.symAddr ab tp
                (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full (leBytes64 (v + 1#64))])
                0 [.int .w64 ptr] (initRegs incCellPlan) [.init ptr .full (leBytes64 v)] := by
            buf_enter
            buf_load 0
            · exact BufCell.read_init_zero ptr .full (leBytes64 v) .w64 (by omega) (by simp [MemW.bytes, hlenV])
            buf_pure 2
            buf_store 0
            · exact BufCell.write_init_zero ptr (leBytes64 v) .w64 _ (by omega) (by simp [MemW.bytes, hlenV])
            buf_ret
            refine ⟨⟨_, rfl⟩, ?_⟩
            have hdec' : Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
              Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl
            rw [List.take_of_length_le (by omega : (leBytes64 v).length ≤ 8), hdec']
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, Val.as64, Val.encodeLE,
              updateBytes, leBytes64, List.take, List.length_cons, List.length_nil, Nat.zero_add,
              List.drop, List.nil_append, List.append_nil]
          refine bufWitness_intro hReach (F := emp) ?_ ?_
          · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
            exact Entails.refl _
          · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
            exact Entails.refl _
      | _ =>
        simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList]
        exact pure_elim False.elim
    | _ =>
      simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList]
      exact pure_elim False.elim

/-- ProofLib V5 Tier-1 verified `FnSpecAt` for `incCell` at `incCellAddr`. -/
private theorem incCell_fnSpecAt {onExit : ProcessOutcome → Prop} (v : BitVec 64) :
    codeAt incCellAddr (wordsToBytes incCellWords) ⊢
      FnSpecAt onExit incCellAddr (incCellCallSpec v) :=
  fnSpecAt_of_callSpec_funcIR_buf_tpidr (envCtx := incCellEnvCtx) (ccId := 0)
    incCell_plan_ok rfl rfl (Nat.le_refl 0) incCell_lowerSound (incCell_bufWitness v)

/-- ProofLib V5 Tier-1 verified `ConcFnSpecAt` for `incCell` at `incCellAddr`. -/
public theorem incCell_concFnSpecAt {onExit : ProcessOutcome → Prop} (v : BitVec 64) :
    codeAt incCellAddr (wordsToBytes incCellWords) ⊢
      ConcFnSpecAt onExit incCellAddr (incCellCallSpec v) :=
  concFnSpecAt_of_callSpec_funcIR_buf_tpidr (envCtx := incCellEnvCtx) (ccId := 0)
    incCell_plan_ok rfl rfl (Nat.le_refl 0) incCell_lowerSound (incCell_bufWitness v)

/-! ## 3. Small AArch64 Step Helpers (`CBZ`, `CBNZ`, `TBNZ`, `LDAR`, `STLR`, `LDR`) -/

private theorem wpOneStep_cbz_x64 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rt : Reg} {off : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cbz .W64 false rt off))
    (hnext : (if rb.readReg .W64 rt == 0#64 then pc + off else pc + 4#64) = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnext])

private theorem wpOneStep_cbnz_w32 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rt : Reg} {off : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cbz .W32 true rt off))
    (hnext : (if (rb.readReg .W32 rt == 0#64) != true then pc + off else pc + 4#64) = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    simp only [↓reduceIte]
    rw [hnext])

private theorem wpOneStep_tbnz_x64 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {word : BitVec 32} {rt : Reg} {bitPos : Nat} {off : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.tbz .W64 true rt bitPos off))
    (hnext : (if (rb.readReg64 rt).getLsbD bitPos == true then pc + off else pc + 4#64) = nextPc) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb) :=
  wpOneStep_of_evalPure halign hdec (by
    dsimp only [evalPureInstr?]
    rw [hnext])

private theorem read32_of_leBytes32 {m : Memory} {addr : BitVec 64} {v : BitVec 32}
    (hb : ∀ (i : Nat) (hi : i < (leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have h0 : m.read8 (addr + 0#64) = v.extractLsb' 0 8 := by simpa [leBytes32] using hb 0 (by simp [leBytes32])
  have h1 : m.read8 (addr + 1#64) = v.extractLsb' 8 8 := by simpa [leBytes32] using hb 1 (by simp [leBytes32])
  have h2 : m.read8 (addr + 2#64) = v.extractLsb' 16 8 := by simpa [leBytes32] using hb 2 (by simp [leBytes32])
  have h3 : m.read8 (addr + 3#64) = v.extractLsb' 24 8 := by simpa [leBytes32] using hb 3 (by simp [leBytes32])
  simp only [Mem.read32, h0, h1, h2, h3]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp only [h8, ↓reduceDIte, show i - 8 < 8 by omega, BitVec.getLsbD_eq_getElem, show 8 + (i - 8) < 32 by omega]
      congr 1; omega
    · by_cases h24 : i < 24
      · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          BitVec.getLsbD_eq_getElem, show 16 + (i - 8 - 8) < 32 by omega]
        congr 1; omega
      · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          BitVec.getLsbD_eq_getElem, show 24 + (i - 8 - 8 - 8) < 32 by omega]
        congr 1; omega

private theorem read64_of_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (hb : ∀ (i : Nat) (hi : i < (leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 : m.read8 addr = v.extractLsb' 0 8 := by simpa [leBytes64] using hb 0 (by simp [leBytes64])
  have h1 : m.read8 (addr + 1#64) = v.extractLsb' 8 8 := by simpa [leBytes64] using hb 1 (by simp [leBytes64])
  have h2 : m.read8 (addr + 2#64) = v.extractLsb' 16 8 := by simpa [leBytes64] using hb 2 (by simp [leBytes64])
  have h3 : m.read8 (addr + 3#64) = v.extractLsb' 24 8 := by simpa [leBytes64] using hb 3 (by simp [leBytes64])
  have h4 : m.read8 (addr + 4#64) = v.extractLsb' 32 8 := by simpa [leBytes64] using hb 4 (by simp [leBytes64])
  have h5 : m.read8 (addr + 5#64) = v.extractLsb' 40 8 := by simpa [leBytes64] using hb 5 (by simp [leBytes64])
  have h6 : m.read8 (addr + 6#64) = v.extractLsb' 48 8 := by simpa [leBytes64] using hb 6 (by simp [leBytes64])
  have h7 : m.read8 (addr + 7#64) = v.extractLsb' 56 8 := by simpa [leBytes64] using hb 7 (by simp [leBytes64])
  simp only [Mem.read64, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases ha : i < 8
  · simp [ha]; exact BitVec.getLsbD_eq_getElem (by omega)
  · by_cases hb' : i < 16
    · simp only [ha, ↓reduceDIte, show i - 8 < 8 by omega, BitVec.getLsbD_eq_getElem, show 8 + (i - 8) < 64 by omega]
      congr 1; omega
    · by_cases hc : i < 24
      · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          BitVec.getLsbD_eq_getElem, show 16 + (i - 8 - 8) < 64 by omega]
        congr 1; omega
      · by_cases hd : i < 32
        · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, BitVec.getLsbD_eq_getElem, show 24 + (i - 8 - 8 - 8) < 64 by omega]
          congr 1; omega
        · by_cases he : i < 40
          · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              BitVec.getLsbD_eq_getElem, show 32 + (i - 8 - 8 - 8 - 8) < 64 by omega]
            congr 1; omega
          · by_cases hf : i < 48
            · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                BitVec.getLsbD_eq_getElem, show 40 + (i - 8 - 8 - 8 - 8 - 8) < 64 by omega]
              congr 1; omega
            · by_cases hg : i < 56
              · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  BitVec.getLsbD_eq_getElem, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) < 64 by omega]
                congr 1; omega
              · simp only [ha, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  BitVec.getLsbD_eq_getElem, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) < 64 by omega]
                congr 1; omega

private theorem step_ldar_w1_x21 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} {v : BitVec 32}
    (hpc : pc.toNat % 4 = 0) (hx21 : rb.x21 = doneAddr) :
    (codeAt pc (leBytes32 wLdarW1X21) ∗ regsOwn rb ∗ ptsTo doneAddr .full (leBytes32 v)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := v.zeroExtend 64 } ∗
        ptsTo doneAddr .full (leBytes32 v)) := by
  refine WpOneStep.step_mem_read hpc dec_ldarW1X21 fun s hrun hpcEq hrb hcr _ hb => ?_
  have hcr4 : s.mem.canRead doneAddr 4 = true := by simpa [leBytes32] using hcr
  have hea : s.readReg64 .x21 = doneAddr := by
    rw [← MachineRegs.readReg64_ofState, hrb]; simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx21
  have hal : MemWidth.isAligned .W32 doneAddr = true := by decide
  have hval : s.mem.readSized .W32 false doneAddr = v.zeroExtend 64 := by
    simp [Mem.readSized, read32_of_leBytes32 hb]
  have hsp : checkRegSPAligned s .x21 = true := rfl
  have hut : s.untagDataAddr doneAddr = doneAddr := by
    unfold CpuState.untagDataAddr; cases s.tbi0 <;> decide
  simp only [execInstPure, hea, hut, hsp, hal, hcr4, hval, MemWidth.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simpa [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64] using hrun,
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpcEq], ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hof : MachineRegs.ofState (s.writeReg .W32 .x1 (v.zeroExtend 64)).advancePC =
      (MachineRegs.ofState s).writeReg64 .x1 (((v.zeroExtend 64).truncate 32).zeroExtend 64) :=
    MachineRegs.ofState_writeReg64 s .x1 _
  rw [hof, hrb]
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = { rb with x1 := v.zeroExtend 64 }
  congr 1; bv_omega

private theorem step_stlr_w2_x21 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs : List (BitVec 8)}
    (hpc : pc.toNat % 4 = 0) (hx21 : rb.x21 = doneAddr) (hx2 : rb.x2 = 1#64) (hlen : oldBs.length = 4) :
    (codeAt pc (leBytes32 wStlrW2X21) ∗ regsOwn rb ∗ ptsTo doneAddr .full oldBs) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo doneAddr .full (leBytes32 1#32)) := by
  refine WpOneStep.step_mem_write_ptsTo hpc dec_stlrW2X21 (by simp [leBytes32, hlen])
    fun s hrun hpcEq hrb hcw => ?_
  have hcw4 : s.mem.canWrite doneAddr 4 = true := by simpa [leBytes32] using hcw
  have hea : s.readReg64 .x21 = doneAddr := by
    rw [← MachineRegs.readReg64_ofState, hrb]; simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx21
  have hval : s.readReg64 .x2 = 1#64 := by
    rw [← MachineRegs.readReg64_ofState, hrb]; simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx2
  have hal : MemWidth.isAligned .W32 doneAddr = true := by decide
  have hw : s.mem.writeSized .W32 doneAddr 1#64 = s.mem.writeBytes doneAddr (leBytes32 1#32) := by
    have h := mem_writeSized_eq_writeBytes s.mem doneAddr .W32 1#64
    simpa [encodeMemSizedPure, leBytes32] using h
  have hsp : checkRegSPAligned s .x21 = true := rfl
  have hut : s.untagDataAddr doneAddr = doneAddr := by
    unfold CpuState.untagDataAddr; cases s.tbi0 <;> decide
  simp only [execInstPure, hea, hut, hval, hsp, hal, hcw4, hw, MemWidth.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by simpa [CpuState.advancePC, CpuState.storeMem] using hrun,
    by simp [CpuState.advancePC, CpuState.storeMem, hpcEq], hrb,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_ldr_x0_x20 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} {v : BitVec 64}
    (hpc : pc.toNat % 4 = 0) (hx20 : rb.x20 = cellAddr) :
    (codeAt pc (leBytes32 wLdrX0X20) ∗ regsOwn rb ∗ ptsTo cellAddr .full (leBytes64 v)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x0 := v } ∗
        ptsTo cellAddr .full (leBytes64 v)) := by
  refine WpOneStep.step_mem_read hpc dec_ldrX0X20 fun s hrun hpcEq hrb hcr _ hb => ?_
  have hcr8 : s.mem.canRead cellAddr 8 = true := by simpa [leBytes64] using hcr
  have hea : s.readReg64 .x20 = cellAddr := by
    rw [← MachineRegs.readReg64_ofState, hrb]; simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx20
  have hval : s.mem.readSized .X64 false cellAddr = v := by
    simp [Mem.readSized, read64_of_leBytes64 hb]
  have hsp : checkAddrSPAligned s (.Offset .x20 0#64) = true := rfl
  have hut : s.untagDataAddr cellAddr = cellAddr := by
    unfold CpuState.untagDataAddr; cases s.tbi0 <;> decide
  have hstep : execInstPure (.ldr .W64 .X64 false .x0 (.Offset .x20 0#64)) s =
      (s.writeReg .W64 .x0 v).advancePC := by
    simp only [execInstPure, execLdr, evalAddrMode, hea, hsp, BitVec.add_zero, hut, hcr8, hval, MemWidth.bytes,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  refine ⟨by simpa [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64] using hrun,
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpcEq], ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hof : MachineRegs.ofState (s.writeReg .W64 .x0 v).advancePC =
      (MachineRegs.ofState s).writeReg64 .x0 v :=
    MachineRegs.ofState_writeReg64 s .x0 v
  rw [hof, hrb]
  rfl

/-! ## 4. Go-Style One-Shot Blocking Futex Notification (`noteInv`, `notetsleep`, `notewakeup`) -/

/-- One-shot Go-style futex notification invariant at `doneAddr`:
    - `0#32`: not yet signaled.
    - `1#32`: signaled, holding either payload `R` (not yet claimed by waiter) or
      the waiter's exclusive claim token `ghostExclNat γClaim 0`. -/
private def noteInv (γClaim : GName) (R : SepProp) : SepProp :=
  ∃ₛ v : BitVec 32, ptsTo doneAddr .full (leBytes32 v) ∗
    (if v == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0))

private instance (γClaim : GName) (R : SepProp) [Objective R] : Objective (noteInv γClaim R) := by
  unfold noteInv
  refine @objective_sepExists (BitVec 32) _ fun v => ?_
  cases v == 0#32 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> infer_instance

private instance (γClaim : GName) (R : SepProp) [SepTimeless R] : SepTimeless (noteInv γClaim R) := by
  unfold noteInv
  refine @sepTimeless_sepExists (BitVec 32) _ fun v => ?_
  cases v == 0#32 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> infer_instance

private def noteSleepCode (pc : BitVec 64) : SepProp :=
  codeAt pc (leBytes32 wLdarW1X21) ∗
  codeAt (pc + 4#64) (leBytes32 wCbnzW1P32) ∗
  codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗
  codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗
  codeAt (pc + 16#64) (leBytes32 fmMovzW1WaitWord) ∗
  codeAt (pc + 20#64) (leBytes32 fmMovzW2ZeroWord) ∗
  codeAt (pc + 24#64) (leBytes32 fmMovzX3ZeroWord) ∗
  codeAt (pc + 28#64) (leBytes32 fmSvc0Word) ∗
  codeAt (pc + 32#64) (leBytes32 fmBM32Word)

private instance (pc : BitVec 64) : SepPersistent (noteSleepCode pc) := by
  unfold noteSleepCode; infer_instance

private def noteWakeCode (pc : BitVec 64) : SepProp :=
  codeAt pc (leBytes32 fmMovzW2OneWord) ∗
  codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗
  codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗
  codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗
  codeAt (pc + 16#64) (leBytes32 fmMovzW1WakeWord) ∗
  codeAt (pc + 20#64) (leBytes32 fmSvc0Word)

private instance (pc : BitVec 64) : SepPersistent (noteWakeCode pc) := by
  unfold noteWakeCode; infer_instance

/-- Verified Go-style blocking `notetsleep` (`LDAR` + `CBNZ` + blocking `FUTEX_WAIT_PRIVATE` loop):
    blocks until `doneAddr ≠ 0`, atomically claims `R` by trading `ghostExclNat γClaim 0`, and
    exits at `pc + 36#64`. -/
private theorem notetsleep_spec {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc : BitVec 64} {γClaim : GName} {R F : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E) (hpc : pc.toNat % 4 = 0) (hx21 : rb.x21 = doneAddr)
    (hcont : ∀ x0' x1' x2' x3' x8' : BitVec 64,
      (inv N (noteInv γClaim R) ∗ noteSleepCode pc ∗
       regsOwn { rb with x0 := x0', x1 := x1', x2 := x2', x3 := x3', x8 := x8' } ∗ R ∗ F) ⊢
      MtWp onExit E (pc + 36#64)) :
    (inv N (noteInv γClaim R) ∗ noteSleepCode pc ∗ regsOwn rb ∗ ghostExclNat γClaim 0 ∗ F) ⊢
      MtWp onExit E pc := by
  let ctx : SepProp := inv N (noteInv γClaim R) ∗ noteSleepCode pc
  haveI : SepPersistent ctx := by unfold ctx; infer_instance
  have hdup : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.refl _
  have h_inv : ctx ⊢ inv N (noteInv γClaim R) := sepConj_elim_left _ _
  have h_c0  : ctx ⊢ codeAt pc           (leBytes32 wLdarW1X21)       := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c4  : ctx ⊢ codeAt (pc + 4#64)  (leBytes32 wCbnzW1P32)       := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c8  : ctx ⊢ codeAt (pc + 8#64)  (leBytes32 wAddX0X21)        := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c12 : ctx ⊢ codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c16 : ctx ⊢ codeAt (pc + 16#64) (leBytes32 fmMovzW1WaitWord)  := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c20 : ctx ⊢ codeAt (pc + 20#64) (leBytes32 fmMovzW2ZeroWord)  := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c24 : ctx ⊢ codeAt (pc + 24#64) (leBytes32 fmMovzX3ZeroWord)  := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c28 : ctx ⊢ codeAt (pc + 28#64) (leBytes32 fmSvc0Word)        := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have h_c32 : ctx ⊢ codeAt (pc + 32#64) (leBytes32 fmBM32Word)        := (sepConj_elim_right _ _).trans (by unfold noteSleepCode; sep_cancel)
  have hal : ∀ k : Nat, (pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := fun k => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let st (x0v x1v x2v x3v x8v : BitVec 64) : SepProp :=
    regsOwn { rb with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x8 := x8v } ∗ ghostExclNat γClaim 0 ∗ F
  let loopP : SepProp := ctx ∗ ∃ₛ x0v x1v x2v x3v x8v : BitVec 64, st x0v x1v x2v x3v x8v
  have hL : loopP ⊢ MtWp onExit E pc :=
    MtWp.loeb_at (onExit := onExit) (E := E) (pc := pc) (P := loopP) (sepImp_intro ?_)
  · have hpack : (inv N (noteInv γClaim R) ∗ noteSleepCode pc ∗ regsOwn rb ∗ ghostExclNat γClaim 0 ∗ F) ⊢ loopP := by
      dsimp only [loopP]
      have hre : (inv N (noteInv γClaim R) ∗ noteSleepCode pc ∗ regsOwn rb ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          (ctx ∗ st rb.x0 rb.x1 rb.x2 rb.x3 rb.x8) := by dsimp only [ctx, st]; sep_perm
      refine hre.trans (sepConj_mono_right ctx ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb.x0)
      refine Entails.trans ?_ (sepExists_intro _ rb.x1)
      refine Entails.trans ?_ (sepExists_intro _ rb.x2)
      refine Entails.trans ?_ (sepExists_intro _ rb.x3)
      exact sepExists_intro _ rb.x8
    exact hpack.trans hL
  · let ihP : SepProp := loopP -∗ MtWp onExit E pc
    have hreL : ((▷ ihP) ∗ loopP) ⊢
        ((▷ ihP) ∗ ctx ∗ ∃ₛ x0v x1v x2v x3v x8v : BitVec 64, st x0v x1v x2v x3v x8v) := by
      dsimp only [loopP]; sep_perm
    refine hreL.trans ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x0v => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x1v => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x2v => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x3v => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun x8v => ?_
    let rb0 : MachineRegs := { rb with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x8 := x8v }
    -- Step +0: `LDAR W1, [X21]` opening `noteInv` (also strips `▷` off `ihP`).
    have h0_step :
        (inv N (noteInv γClaim R) ∗ codeAt pc (leBytes32 wLdarW1X21) ∗ regsOwn rb0 ∗ ghostExclNat γClaim 0) ⊢
          WpOneStep onExit E pc (fun opc =>
            ⌜opc = some (pc + 4#64)⌝ ∗
            ∃ₛ v : BitVec 32,
              regsOwn { rb0 with x1 := v.zeroExtend 64 } ∗
              (if v == 0#32 then ghostExclNat γClaim 0 else R)) := by
      refine (sepConj_mono_right _ (sepImp_intro ?_)).trans (WpOneStep.inv_open_timeless hsub)
      have hopen :
          ((codeAt pc (leBytes32 wLdarW1X21) ∗ regsOwn rb0 ∗ ghostExclNat γClaim 0) ∗ noteInv γClaim R) ⊢
            ∃ₛ v : BitVec 32,
              (codeAt pc (leBytes32 wLdarW1X21) ∗ regsOwn rb0 ∗ ptsTo doneAddr .full (leBytes32 v)) ∗
              ghostExclNat γClaim 0 ∗ (if v == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0)) := by
        unfold noteInv
        rw [sepExists_sepConj_right]
        refine sepExists_mono fun v => ?_
        sep_perm
      refine hopen.trans (sepExists_elim fun v => ?_)
      have hld := step_ldar_w1_x21 (onExit := onExit) (E := Mask.diff E N) (rb := rb0) (v := v) hpc hx21
      refine ((sepConj_mono_left _ hld).trans (WpOneStep.frame_r _)).trans (WpOneStep.mono fun opc => ?_)
      cases hv : (v == 0#32) with
      | true =>
        simp only [↓reduceIte, sepConj_emp]
        have hclose : ptsTo doneAddr .full (leBytes32 v) ⊢ noteInv γClaim R := by
          unfold noteInv
          refine Entails.trans ?_
            (sepExists_intro (fun u : BitVec 32 => ptsTo doneAddr .full (leBytes32 u) ∗
              if u == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0)) v)
          simp only [hv, ↓reduceIte, sepConj_emp]
          exact Entails.refl _
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ v)))
        refine Entails.trans ?_ (sepConj_mono_left _ hclose)
        simp only [hv, ↓reduceIte]
        sep_perm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have htrade :
            (ghostExclNat γClaim 0 ∗ (R ∨ₛ ghostExclNat γClaim 0)) ⊢
              (ghostExclNat γClaim 0 ∗ R) := by
          rw [sepOr_sepConj_right]
          refine sepOr_elim ?_ ?_
          · exact Entails.refl _
          · exact (ghostExclNat_disjoint γClaim 0 0).trans (pure_elim False.elim)
        have hclose : (ptsTo doneAddr .full (leBytes32 v) ∗ ghostExclNat γClaim 0) ⊢ noteInv γClaim R := by
          unfold noteInv
          refine Entails.trans ?_
            (sepExists_intro (fun u : BitVec 32 => ptsTo doneAddr .full (leBytes32 u) ∗
              if u == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0)) v)
          simp only [hv, Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_right _ (sepOr_intro_right _ _)
        have hre1 :
            ((⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb0 with x1 := v.zeroExtend 64 } ∗
              ptsTo doneAddr .full (leBytes32 v)) ∗
             ghostExclNat γClaim 0 ∗ (R ∨ₛ ghostExclNat γClaim 0)) ⊢
            (⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb0 with x1 := v.zeroExtend 64 } ∗
             ptsTo doneAddr .full (leBytes32 v) ∗
             (ghostExclNat γClaim 0 ∗ (R ∨ₛ ghostExclNat γClaim 0))) := by sep_perm
        refine hre1.trans ?_
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htrade))).trans ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ v)))
        refine Entails.trans ?_ (sepConj_mono_left _ hclose)
        simp only [hv, Bool.false_eq_true, ↓reduceIte]
        sep_perm
    have hpre0 : ((▷ ihP) ∗ ctx ∗ st x0v x1v x2v x3v x8v) ⊢
        ((inv N (noteInv γClaim R) ∗ codeAt pc (leBytes32 wLdarW1X21) ∗ regsOwn rb0 ∗ ghostExclNat γClaim 0) ∗
         (▷ ihP) ∗ (ctx ∗ F)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _
        (hdup.trans (sepConj_mono h_inv h_c0)))))).trans ?_
      dsimp only [st, rb0]; sep_perm
    refine hpre0.trans (wpOneStep_later_bind_some_mtWp h0_step ?_)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun v => ?_
    let rb4 : MachineRegs := { rb0 with x1 := v.zeroExtend 64 }
    cases hv : (v == 0#32) with
    | false =>
      have hvne : v ≠ 0#32 := fun h => by rw [h] at hv; cases hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h4_done : (codeAt (pc + 4#64) (leBytes32 wCbnzW1P32) ∗ regsOwn rb4) ⊢
          WpOneStep onExit E (pc + 4#64) (fun opc => ⌜opc = some (pc + 36#64)⌝ ∗ regsOwn rb4) :=
        wpOneStep_cbnz_w32 (hal 1) dec_cbnzW1P32 (by
          have hcond : (rb4.readReg .W32 .x1 == 0#64) = false := by
            change (((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = false
            exact beq_false_of_ne (fun h0 => hvne (by bv_omega))
          rw [hcond, show (false != true) = true by decide]; simp only [↓reduceIte]; bv_omega)
      have hpre4 : ((regsOwn rb4 ∗ R) ∗ ihP ∗ ctx ∗ F) ⊢
          ((codeAt (pc + 4#64) (leBytes32 wCbnzW1P32) ∗ regsOwn rb4) ∗ (ctx ∗ R ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c4))))).trans ?_
        refine (sepConj_mono_right _ (sepConj_elim_right ihP _)).trans ?_
        sep_perm
      refine hpre4.trans (wpOneStep_bind_some_mtWp h4_done ?_)
      have hfin : (regsOwn rb4 ∗ ctx ∗ R ∗ F) ⊢
          (inv N (noteInv γClaim R) ∗ noteSleepCode pc ∗
           regsOwn { rb with x0 := x0v, x1 := v.zeroExtend 64, x2 := x2v, x3 := x3v, x8 := x8v } ∗ R ∗ F) := by
        dsimp only [ctx, rb4, rb0]; sep_perm
      exact hfin.trans (hcont x0v (v.zeroExtend 64) x2v x3v x8v)
    | true =>
      have hv0 : v = 0#32 := beq_iff_eq.mp hv
      simp only [↓reduceIte]
      have h4_wait : (codeAt (pc + 4#64) (leBytes32 wCbnzW1P32) ∗ regsOwn rb4) ⊢
          WpOneStep onExit E (pc + 4#64) (fun opc => ⌜opc = some (pc + 8#64)⌝ ∗ regsOwn rb4) :=
        wpOneStep_cbnz_w32 (hal 1) dec_cbnzW1P32 (by
          have hcond : (rb4.readReg .W32 .x1 == 0#64) = true := by
            change (((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) = true
            rw [hv0]; decide
          rw [hcond, show (true != true) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega)
      have hpre4 : ((regsOwn rb4 ∗ ghostExclNat γClaim 0) ∗ ihP ∗ ctx ∗ F) ⊢
          ((codeAt (pc + 4#64) (leBytes32 wCbnzW1P32) ∗ regsOwn rb4) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c4))))).trans ?_
        sep_perm
      refine hpre4.trans (wpOneStep_bind_some_mtWp h4_wait ?_)
      let rb12 : MachineRegs := { rb4 with x0 := doneAddr }
      let rb16 : MachineRegs := { rb12 with x8 := SYS_FUTEX }
      let rb20 : MachineRegs := { rb16 with x1 := 128#64 }
      let rb24 : MachineRegs := { rb20 with x2 := 0#64 }
      let rb28 : MachineRegs := { rb24 with x3 := 0#64 }
      have h8 : (codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗ regsOwn rb4) ⊢
          WpOneStep onExit E (pc + 8#64) (fun opc => ⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb12) :=
        wpOneStep_add_x64_zero (hal 2) dec_addX0X21 (by bv_omega) (by
          change { rb4 with x0 := rb4.x21 } = rb12; dsimp only [rb12, rb4, rb0]; congr 1)
      have hpre8 : (regsOwn rb4 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          ((codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗ regsOwn rb4) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c8))))).trans ?_
        sep_perm
      refine hpre8.trans (wpOneStep_bind_some_mtWp h8 ?_)
      have h12 : (codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ⊢
          WpOneStep onExit E (pc + 12#64) (fun opc => ⌜opc = some (pc + 16#64)⌝ ∗ regsOwn rb16) :=
        wpOneStep_movz (hal 3) dec_movzX8Futex (by bv_omega) (by rfl)
      have hpre12 : (regsOwn rb12 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          ((codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c12))))).trans ?_
        sep_perm
      refine hpre12.trans (wpOneStep_bind_some_mtWp h12 ?_)
      have h16 : (codeAt (pc + 16#64) (leBytes32 fmMovzW1WaitWord) ∗ regsOwn rb16) ⊢
          WpOneStep onExit E (pc + 16#64) (fun opc => ⌜opc = some (pc + 20#64)⌝ ∗ regsOwn rb20) :=
        wpOneStep_movz (hal 4) dec_movzW1Wait (by bv_omega) (by rfl)
      have hpre16 : (regsOwn rb16 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          ((codeAt (pc + 16#64) (leBytes32 fmMovzW1WaitWord) ∗ regsOwn rb16) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c16))))).trans ?_
        sep_perm
      refine hpre16.trans (wpOneStep_bind_some_mtWp h16 ?_)
      have h20 : (codeAt (pc + 20#64) (leBytes32 fmMovzW2ZeroWord) ∗ regsOwn rb20) ⊢
          WpOneStep onExit E (pc + 20#64) (fun opc => ⌜opc = some (pc + 24#64)⌝ ∗ regsOwn rb24) :=
        wpOneStep_movz (hal 5) dec_movzW2Zero (by bv_omega) (by rfl)
      have hpre20 : (regsOwn rb20 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          ((codeAt (pc + 20#64) (leBytes32 fmMovzW2ZeroWord) ∗ regsOwn rb20) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c20))))).trans ?_
        sep_perm
      refine hpre20.trans (wpOneStep_bind_some_mtWp h20 ?_)
      have h24 : (codeAt (pc + 24#64) (leBytes32 fmMovzX3ZeroWord) ∗ regsOwn rb24) ⊢
          WpOneStep onExit E (pc + 24#64) (fun opc => ⌜opc = some (pc + 28#64)⌝ ∗ regsOwn rb28) :=
        wpOneStep_movz (hal 6) dec_movzX3Zero (by bv_omega) (by rfl)
      have hpre24 : (regsOwn rb24 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          ((codeAt (pc + 24#64) (leBytes32 fmMovzX3ZeroWord) ∗ regsOwn rb24) ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c24))))).trans ?_
        sep_perm
      refine hpre24.trans (wpOneStep_bind_some_mtWp h24 ?_)
      have hreadInv : noteInv γClaim R ⊢
          ∃ₛ u : BitVec 32, ptsTo doneAddr .full (leBytes32 u) ∗
            (ptsTo doneAddr .full (leBytes32 u) -∗ noteInv γClaim R) := by
        unfold noteInv
        refine sepExists_mono fun u => ?_
        refine sepConj_mono_right _ (sepImp_intro ?_)
        refine Entails.trans ?_ (sepExists_intro _ u)
        sep_perm
      have h32_loop : ∀ retX0 : BitVec 64,
          (regsOwn { rb28 with x0 := retX0 } ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) ⊢
            MtWp onExit E (pc + 28#64 + 4#64) := by
        intro retX0
        have hpc32 : pc + 28#64 + 4#64 = pc + 32#64 := by bv_omega
        rw [hpc32]
        have h32 : (codeAt (pc + 32#64) (leBytes32 fmBM32Word) ∗ regsOwn { rb28 with x0 := retX0 }) ⊢
            WpOneStep onExit E (pc + 32#64) (fun opc =>
              ⌜opc = some pc⌝ ∗ regsOwn { rb28 with x0 := retX0 }) :=
          wpOneStep_b (hal 8) dec_bM32 (by bv_omega)
        have hpre32 : (regsOwn { rb28 with x0 := retX0 } ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
            ((codeAt (pc + 32#64) (leBytes32 fmBM32Word) ∗ regsOwn { rb28 with x0 := retX0 }) ∗
             (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
          refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c32))))).trans ?_
          sep_perm
        refine hpre32.trans (wpOneStep_bind_some_mtWp h32 ?_)
        have happly : (regsOwn { rb28 with x0 := retX0 } ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢ (ihP ∗ loopP) := by
          dsimp only [loopP]
          have hpackL : (regsOwn { rb28 with x0 := retX0 } ∗ ghostExclNat γClaim 0 ∗ F) ⊢
              (∃ₛ a b c d e : BitVec 64, st a b c d e) := by
            refine Entails.trans ?_ (sepExists_intro _ retX0)
            refine Entails.trans ?_ (sepExists_intro _ 128#64)
            refine Entails.trans ?_ (sepExists_intro _ 0#64)
            refine Entails.trans ?_ (sepExists_intro _ 0#64)
            refine Entails.trans ?_ (sepExists_intro _ SYS_FUTEX)
            dsimp only [st, rb28, rb24, rb20, rb16, rb12, rb4, rb0]
            exact Entails.refl _
          have hre1 : (regsOwn { rb28 with x0 := retX0 } ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
              (ihP ∗ ctx ∗ (regsOwn { rb28 with x0 := retX0 } ∗ ghostExclNat γClaim 0 ∗ F)) := by sep_perm
          exact hre1.trans (sepConj_mono_right ihP (sepConj_mono_right ctx hpackL))
        exact happly.trans (sepImp_elim (Entails.refl _))
      have hpre28 : (regsOwn rb28 ∗ ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F) ⊢
          (inv N (noteInv γClaim R) ∗ codeAt (pc + 28#64) (leBytes32 svc0InstrWord) ∗
           regsOwn rb28 ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F)) := by
        refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans
          (sepConj_mono_left _ (hdup.trans (sepConj_mono h_inv h_c28))))))).trans ?_
        change _ ⊢ (inv N (noteInv γClaim R) ∗ codeAt (pc + 28#64) (leBytes32 fmSvc0Word) ∗
           regsOwn rb28 ∗ (ihP ∗ ctx ∗ ghostExclNat γClaim 0 ∗ F))
        sep_perm
      refine hpre28.trans ?_
      exact MtWp.step_futex_wait_inv_simple hsub (hal 7) (by rfl)
        (by dsimp only [rb28, rb24, rb20]; decide) (by rfl)
        (by dsimp only [rb28, rb24, rb20, rb16, rb12]; decide)
        (by dsimp only [rb28, rb24, rb20, rb16, rb12]; decide)
        hreadInv (fun _ _ => h32_loop (-Arm64.EAGAIN)) (h32_loop 0#64)
        (hprivOrRw := Or.inr (by intro h; cases h))

/-- Verified Go-style `notewakeup` (`MOVZ W2, #1; STLR W2, [X21]; FUTEX_WAKE_PRIVATE(doneAddr, 1)`):
    publishes `R` into `noteInv γClaim R`, wakes up to 1 sleeping waiter, and exits at `pc + 24#64`. -/
private theorem notewakeup_spec {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc : BitVec 64} {γClaim : GName} {R F : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E) (hpc : pc.toNat % 4 = 0) (hx21 : rb.x21 = doneAddr)
    (hcont : ∀ x0' x1' x2' x8' : BitVec 64,
      (inv N (noteInv γClaim R) ∗ noteWakeCode pc ∗
       regsOwn { rb with x0 := x0', x1 := x1', x2 := x2', x8 := x8' } ∗ F) ⊢
      MtWp onExit E (pc + 24#64)) :
    (inv N (noteInv γClaim R) ∗ noteWakeCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
      MtWp onExit E pc := by
  let ctx : SepProp := inv N (noteInv γClaim R) ∗ noteWakeCode pc
  haveI : SepPersistent ctx := by unfold ctx; infer_instance
  have hdup : ctx ⊢ (ctx ∗ ctx) := by rw [← pers_dup ctx]; exact Entails.refl _
  have h_inv : ctx ⊢ inv N (noteInv γClaim R) := sepConj_elim_left _ _
  have h_c0  : ctx ⊢ codeAt pc           (leBytes32 fmMovzW2OneWord)   := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have h_c4  : ctx ⊢ codeAt (pc + 4#64)  (leBytes32 wStlrW2X21)        := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have h_c8  : ctx ⊢ codeAt (pc + 8#64)  (leBytes32 wAddX0X21)         := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have h_c12 : ctx ⊢ codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have h_c16 : ctx ⊢ codeAt (pc + 16#64) (leBytes32 fmMovzW1WakeWord)  := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have h_c20 : ctx ⊢ codeAt (pc + 20#64) (leBytes32 fmSvc0Word)        := (sepConj_elim_right _ _).trans (by unfold noteWakeCode; sep_cancel)
  have hal : ∀ k : Nat, (pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := fun k => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let rb4 : MachineRegs := { rb with x2 := 1#64 }
  have h0 : (codeAt pc (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb4) :=
    wpOneStep_movz hpc dec_movzW2One (by rfl) (by rfl)
  have hpre0 : (inv N (noteInv γClaim R) ∗ noteWakeCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
      ((codeAt pc (leBytes32 fmMovzW2OneWord) ∗ regsOwn rb) ∗ (ctx ∗ R ∗ F)) := by
    have hpack : (inv N (noteInv γClaim R) ∗ noteWakeCode pc ∗ regsOwn rb ∗ R ∗ F) ⊢
        (ctx ∗ regsOwn rb ∗ R ∗ F) := by dsimp only [ctx]; sep_perm
    refine hpack.trans ?_
    refine (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c0))).trans ?_
    sep_perm
  refine hpre0.trans (wpOneStep_bind_some_mtWp h0 ?_)
  have h4_step :
      (inv N (noteInv γClaim R) ∗ codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗ R) ⊢
        WpOneStep onExit E (pc + 4#64) (fun opc => ⌜opc = some (pc + 8#64)⌝ ∗ regsOwn rb4) := by
    refine (sepConj_mono_right _ (sepImp_intro ?_)).trans (WpOneStep.inv_open_timeless hsub)
    have hopen :
        ((codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗ R) ∗ noteInv γClaim R) ⊢
          ∃ₛ oldV : BitVec 32,
            (codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗
             ptsTo doneAddr .full (leBytes32 oldV)) ∗ R := by
      unfold noteInv
      rw [sepExists_sepConj_right]
      refine sepExists_mono fun oldV => ?_
      have hre : ((codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗ R) ∗
          ptsTo doneAddr .full (leBytes32 oldV) ∗ (if oldV == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0))) ⊢
          (((codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗
            ptsTo doneAddr .full (leBytes32 oldV)) ∗ R) ∗
           (if oldV == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0))) := by sep_perm
      exact hre.trans (sepConj_elim_left _ _)
    refine hopen.trans (sepExists_elim fun oldV => ?_)
    have hst := step_stlr_w2_x21 (onExit := onExit) (E := Mask.diff E N) (pc := pc + 4#64)
      (rb := rb4) (oldBs := leBytes32 oldV) (hal 1) hx21 rfl (by simp [leBytes32])
    have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
    rw [hpc8] at hst
    refine ((sepConj_mono_left _ hst).trans (WpOneStep.frame_r _)).trans (WpOneStep.mono fun opc => ?_)
    have hclose : (ptsTo doneAddr .full (leBytes32 1#32) ∗ R) ⊢ noteInv γClaim R := by
      unfold noteInv
      refine Entails.trans ?_
        (sepExists_intro (fun u : BitVec 32 => ptsTo doneAddr .full (leBytes32 u) ∗
          if u == 0#32 then emp else (R ∨ₛ ghostExclNat γClaim 0)) 1#32)
      simp only [show (1#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact sepConj_mono_right _ (sepOr_intro_left _ _)
    refine Entails.trans ?_ (sepConj_mono_left _ hclose)
    sep_perm
  have hpre4 : (regsOwn rb4 ∗ ctx ∗ R ∗ F) ⊢
      ((inv N (noteInv γClaim R) ∗ codeAt (pc + 4#64) (leBytes32 wStlrW2X21) ∗ regsOwn rb4 ∗ R) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans
      (sepConj_mono_left _ (hdup.trans (sepConj_mono h_inv h_c4)))))).trans ?_
    sep_perm
  refine hpre4.trans (wpOneStep_bind_some_mtWp h4_step ?_)
  let rb12 : MachineRegs := { rb4 with x0 := doneAddr }
  let rb16 : MachineRegs := { rb12 with x8 := SYS_FUTEX }
  let rb20 : MachineRegs := { rb16 with x1 := 129#64 }
  have h8 : (codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗ regsOwn rb4) ⊢
      WpOneStep onExit E (pc + 8#64) (fun opc => ⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb12) :=
    wpOneStep_add_x64_zero (hal 2) dec_addX0X21 (by bv_omega) (by
      change { rb4 with x0 := rb4.x21 } = rb12; dsimp only [rb12, rb4]; congr 1)
  have hpre8 : (regsOwn rb4 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 8#64) (leBytes32 wAddX0X21) ∗ regsOwn rb4) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c8)))).trans ?_
    sep_perm
  refine hpre8.trans (wpOneStep_bind_some_mtWp h8 ?_)
  have h12 : (codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ⊢
      WpOneStep onExit E (pc + 12#64) (fun opc => ⌜opc = some (pc + 16#64)⌝ ∗ regsOwn rb16) :=
    wpOneStep_movz (hal 3) dec_movzX8Futex (by bv_omega) (by rfl)
  have hpre12 : (regsOwn rb12 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 12#64) (leBytes32 fmMovzX8FutexWord) ∗ regsOwn rb12) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c12)))).trans ?_
    sep_perm
  refine hpre12.trans (wpOneStep_bind_some_mtWp h12 ?_)
  have h16 : (codeAt (pc + 16#64) (leBytes32 fmMovzW1WakeWord) ∗ regsOwn rb16) ⊢
      WpOneStep onExit E (pc + 16#64) (fun opc => ⌜opc = some (pc + 20#64)⌝ ∗ regsOwn rb20) :=
    wpOneStep_movz (hal 4) dec_movzW1Wake (by bv_omega) (by rfl)
  have hpre16 : (regsOwn rb16 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 16#64) (leBytes32 fmMovzW1WakeWord) ∗ regsOwn rb16) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c16)))).trans ?_
    sep_perm
  refine hpre16.trans (wpOneStep_bind_some_mtWp h16 ?_)
  have h20 : (codeAt (pc + 20#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb20) ⊢
      WpOneStep onExit E (pc + 20#64) (fun opc =>
        ⌜opc = some (pc + 24#64)⌝ ∗
        ∃ₛ woke : Nat, ⌜woke ≤ 1⌝ ∗ regsOwn { rb20 with x0 := BitVec.ofNat 64 woke }) := by
    have h1 := WpOneStep.step_futex_wake (onExit := onExit) (E := E) (pc := pc + 20#64) (rb := rb20)
      (hal 5) (by rfl) (by dsimp only [rb20]; decide) (by dsimp only [rb20]; decide)
      (by dsimp only [rb20, rb16, rb12]; decide) (by dsimp only [rb20, rb16, rb12]; decide)
    have hpc24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_omega
    have hx2_1 : (rb20.x2.truncate 32).toNat = 1 := by dsimp only [rb20, rb16, rb12, rb4]; decide
    simpa only [hpc24, hx2_1, Nat.max_self] using h1
  have hpre20 : (regsOwn rb20 ∗ ctx ∗ F) ⊢
      ((codeAt (pc + 20#64) (leBytes32 svc0InstrWord) ∗ regsOwn rb20) ∗ (ctx ∗ F)) := by
    refine (sepConj_mono_right _ (sepConj_mono_left _ (hdup.trans (sepConj_mono_left _ h_c20)))).trans ?_
    change _ ⊢ ((codeAt (pc + 20#64) (leBytes32 fmSvc0Word) ∗ regsOwn rb20) ∗ (ctx ∗ F))
    sep_perm
  refine hpre20.trans (wpOneStep_bind_some_mtWp h20 ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun woke => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  have hfin : (regsOwn { rb20 with x0 := BitVec.ofNat 64 woke } ∗ ctx ∗ F) ⊢
      (inv N (noteInv γClaim R) ∗ noteWakeCode pc ∗
       regsOwn { rb with x0 := BitVec.ofNat 64 woke, x1 := 129#64, x2 := 1#64, x8 := SYS_FUTEX } ∗ F) := by
    dsimp only [ctx, rb20, rb16, rb12, rb4]; sep_perm
  exact hfin.trans (hcont (BitVec.ofNat 64 woke) 129#64 1#64 SYS_FUTEX)

/-! ## 5. Initial State & End-to-End Multi-Threaded Proof -/

private def setBytesPerm (m : Memory) (base : BitVec 64) (p : Perm) (bs : List (BitVec 8)) : Memory :=
  { cells := fun a =>
      let off := (a - base).toNat
      if off < bs.length then some (some (p, default), bs[off]!) else m.cells a }

private def futexDemoMem : Memory :=
  let m0 : Memory := { cells := fun _ => none }
  let m1 := setBytesPerm m0 mainAddr    .rx (wordsToBytes mainWords)
  let m2 := setBytesPerm m1 childAddr   .rx (wordsToBytes childWords)
  let m3 := setBytesPerm m2 oomAddr     .rx (wordsToBytes oomWords)
  let m4 := setBytesPerm m3 incCellAddr .rx (wordsToBytes incCellWords)
  let m5 := setBytesPerm m4 lockAddr    .rw (leBytes32 0#32)
  let m6 := setBytesPerm m5 cellAddr    .rw (leBytes64 40#64)
  setBytesPerm m6 doneAddr .rw (leBytes32 0#32)

public def futexDemoInitState : Arm64.State :=
  let s0 : Arm64.State := default
  let rb0 : MachineRegs :=
    { (MachineRegs.ofState s0) with
      x0 := CLONE_THREAD_REQUIRED
      x1 := childSp
      x8 := SYS_CLONE
      x19 := lockAddr
      x20 := cellAddr
      x21 := doneAddr
      sp := mainSp }
  { (rb0.applyToState s0) with
    pc := mainAddr
    mem := futexDemoMem
    cpu := .armv8_1
    status := .Running
    os := { s0.os with fs := AsmCore.Process.initFsState {} } }

public def futexDemoPost (o : ProcessOutcome) : Prop :=
  o.exitCode = 42#64 ∨ o.exitCode = 0#64

private theorem len_mainBytes : (wordsToBytes mainWords).length = 224 := by
  rw [length_wordsToBytes]; decide
private theorem len_childBytes : (wordsToBytes childWords).length = 136 := by
  rw [length_wordsToBytes]; decide
private theorem len_oomBytes : (wordsToBytes oomWords).length = 12 := by
  rw [length_wordsToBytes]; decide
private theorem len_incCellBytes : (wordsToBytes incCellWords).length = 16 := by
  rw [length_wordsToBytes]; decide

private theorem futexDemo_userVa : UserVaMappedMem futexDemoInitState.mem := by
  intro a ha
  dsimp only [futexDemoInitState, futexDemoMem, setBytesPerm, Mem.perm] at ha
  rw [len_mainBytes, len_childBytes, len_oomBytes, len_incCellBytes,
    show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide] at ha
  by_cases h1 : (a - doneAddr).toNat < 4
  · dsimp only [doneAddr, USER_VA_LIMIT] at *; bv_omega
  · simp only [h1, ↓reduceIte] at ha
    by_cases h2 : (a - cellAddr).toNat < 8
    · dsimp only [cellAddr, USER_VA_LIMIT] at *; bv_omega
    · simp only [h2, ↓reduceIte] at ha
      by_cases h3 : (a - lockAddr).toNat < 4
      · dsimp only [lockAddr, USER_VA_LIMIT] at *; bv_omega
      · simp only [h3, ↓reduceIte] at ha
        by_cases h4 : (a - incCellAddr).toNat < 16
        · dsimp only [incCellAddr, USER_VA_LIMIT] at *; bv_omega
        · simp only [h4, ↓reduceIte] at ha
          by_cases h5 : (a - oomAddr).toNat < 12
          · dsimp only [oomAddr, USER_VA_LIMIT] at *; bv_omega
          · simp only [h5, ↓reduceIte] at ha
            by_cases h6 : (a - childAddr).toNat < 136
            · dsimp only [childAddr, USER_VA_LIMIT] at *; bv_omega
            · simp only [h6, ↓reduceIte] at ha
              by_cases h7 : (a - mainAddr).toNat < 224
              · dsimp only [mainAddr, USER_VA_LIMIT] at *; bv_omega
              · simp only [h7, ↓reduceIte] at ha
                cases ha

private theorem codeAt_word_at (base : BitVec 64) (ws : List (BitVec 32)) (hlen : (wordsToBytes ws).length ≤ 2 ^ 64)
    (idx : Nat) (hi : idx < ws.length) :
    codeAt base (wordsToBytes ws) ⊢ codeAt (base + BitVec.ofNat 64 (4 * idx)) (leBytes32 (ws[idx]'hi)) := by
  induction ws generalizing base idx with
  | nil => cases hi
  | cons w rest ih =>
    have hcons : wordsToBytes (w :: rest) = leBytes32 w ++ wordsToBytes rest := rfl
    rw [hcons] at hlen ⊢
    rw [List.length_append] at hlen
    rw [codeAt_append hlen]
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact sepConj_elim_left _ _
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hw : (leBytes32 w).length = 4 := by simp [leBytes32]
      have haddr : base + BitVec.ofNat 64 (leBytes32 w).length + BitVec.ofNat 64 (4 * k) =
          base + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [hw]; bv_omega
      refine (sepConj_elim_right _ _).trans ?_
      simpa only [haddr, List.getElem_cons_succ] using
        ih (base + BitVec.ofNat 64 (leBytes32 w).length) (by omega) k hk

private theorem codeAt_acqWords (base : BitVec 64) (ws : List (BitVec 32)) (hlen : (wordsToBytes ws).length ≤ 2 ^ 64)
    (off : Nat) (hmatch : ∀ k (hk : k < 14), ∃ hlt : off + k < ws.length, ws[off + k]'hlt = acqWords[k]'hk) :
    codeAt base (wordsToBytes ws) ⊢ futexMutexAcquireCode (base + BitVec.ofNat 64 (4 * off)) := by
  have h1 : ∀ k (hk : k < 14),
      codeAt base (wordsToBytes ws) ⊢
        codeAt ((base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k)) (leBytes32 (acqWords[k]'hk)) := by
    intro k hk
    obtain ⟨hlt, heq⟩ := hmatch k hk
    have haddr : base + BitVec.ofNat 64 (4 * (off + k)) =
        (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k) := by bv_omega
    simpa only [haddr, heq] using codeAt_word_at base ws hlen (off + k) hlt
  have hd : codeAt base (wordsToBytes ws) ⊢ (codeAt base (wordsToBytes ws) ∗ codeAt base (wordsToBytes ws)) := by
    rw [← pers_dup (codeAt base (wordsToBytes ws))]; exact Entails.refl _
  unfold futexMutexAcquireCode
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 0 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 1 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 2 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 3 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 4 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 5 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 6 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 7 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 8 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 9 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 10 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 11 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [acqWords] using h1 12 (by decide)) ?_)
  simpa [acqWords] using h1 13 (by decide)

private theorem codeAt_relWords (base : BitVec 64) (ws : List (BitVec 32)) (hlen : (wordsToBytes ws).length ≤ 2 ^ 64)
    (off : Nat) (hmatch : ∀ k (hk : k < 8), ∃ hlt : off + k < ws.length, ws[off + k]'hlt = relWords[k]'hk) :
    codeAt base (wordsToBytes ws) ⊢ futexMutexReleaseCode (base + BitVec.ofNat 64 (4 * off)) := by
  have h1 : ∀ k (hk : k < 8),
      codeAt base (wordsToBytes ws) ⊢
        codeAt ((base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k)) (leBytes32 (relWords[k]'hk)) := by
    intro k hk
    obtain ⟨hlt, heq⟩ := hmatch k hk
    have haddr : base + BitVec.ofNat 64 (4 * (off + k)) =
        (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k) := by bv_omega
    simpa only [haddr, heq] using codeAt_word_at base ws hlen (off + k) hlt
  have hd : codeAt base (wordsToBytes ws) ⊢ (codeAt base (wordsToBytes ws) ∗ codeAt base (wordsToBytes ws)) := by
    rw [← pers_dup (codeAt base (wordsToBytes ws))]; exact Entails.refl _
  unfold futexMutexReleaseCode
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 0 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 1 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 2 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 3 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 4 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 5 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [relWords] using h1 6 (by decide)) ?_)
  simpa [relWords] using h1 7 (by decide)

private theorem codeAt_noteSleepWords (base : BitVec 64) (ws : List (BitVec 32)) (hlen : (wordsToBytes ws).length ≤ 2 ^ 64)
    (off : Nat) (hmatch : ∀ k (hk : k < 9), ∃ hlt : off + k < ws.length, ws[off + k]'hlt = noteSleepWords[k]'hk) :
    codeAt base (wordsToBytes ws) ⊢ noteSleepCode (base + BitVec.ofNat 64 (4 * off)) := by
  have h1 : ∀ k (hk : k < 9),
      codeAt base (wordsToBytes ws) ⊢
        codeAt ((base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k)) (leBytes32 (noteSleepWords[k]'hk)) := by
    intro k hk
    obtain ⟨hlt, heq⟩ := hmatch k hk
    have haddr : base + BitVec.ofNat 64 (4 * (off + k)) =
        (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k) := by bv_omega
    simpa only [haddr, heq] using codeAt_word_at base ws hlen (off + k) hlt
  have hd : codeAt base (wordsToBytes ws) ⊢ (codeAt base (wordsToBytes ws) ∗ codeAt base (wordsToBytes ws)) := by
    rw [← pers_dup (codeAt base (wordsToBytes ws))]; exact Entails.refl _
  unfold noteSleepCode
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 0 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 1 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 2 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 3 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 4 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 5 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 6 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteSleepWords] using h1 7 (by decide)) ?_)
  simpa [noteSleepWords] using h1 8 (by decide)

private theorem codeAt_noteWakeWords (base : BitVec 64) (ws : List (BitVec 32)) (hlen : (wordsToBytes ws).length ≤ 2 ^ 64)
    (off : Nat) (hmatch : ∀ k (hk : k < 6), ∃ hlt : off + k < ws.length, ws[off + k]'hlt = noteWakeWords[k]'hk) :
    codeAt base (wordsToBytes ws) ⊢ noteWakeCode (base + BitVec.ofNat 64 (4 * off)) := by
  have h1 : ∀ k (hk : k < 6),
      codeAt base (wordsToBytes ws) ⊢
        codeAt ((base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k)) (leBytes32 (noteWakeWords[k]'hk)) := by
    intro k hk
    obtain ⟨hlt, heq⟩ := hmatch k hk
    have haddr : base + BitVec.ofNat 64 (4 * (off + k)) =
        (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * k) := by bv_omega
    simpa only [haddr, heq] using codeAt_word_at base ws hlen (off + k) hlt
  have hd : codeAt base (wordsToBytes ws) ⊢ (codeAt base (wordsToBytes ws) ∗ codeAt base (wordsToBytes ws)) := by
    rw [← pers_dup (codeAt base (wordsToBytes ws))]; exact Entails.refl _
  unfold noteWakeCode
  refine hd.trans (sepConj_mono (by simpa [noteWakeWords] using h1 0 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteWakeWords] using h1 1 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteWakeWords] using h1 2 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteWakeWords] using h1 3 (by decide)) ?_)
  refine hd.trans (sepConj_mono (by simpa [noteWakeWords] using h1 4 (by decide)) ?_)
  simpa [noteWakeWords] using h1 5 (by decide)

private def cellRes (γP γC : GName) : SepProp :=
  ∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
    ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
    ghostExclAuthNat γP p ∗ ghostExclAuthNat γC c

private instance (γP γC : GName) : Objective (cellRes γP γC) := by
  unfold cellRes; infer_instance

private instance (γP γC : GName) : SepTimeless (cellRes γP γC) := by
  unfold cellRes; infer_instance

private def demoCodeCtx : SepProp :=
  codeAt mainAddr (wordsToBytes mainWords) ∗
  codeAt childAddr (wordsToBytes childWords) ∗
  codeAt oomAddr (wordsToBytes oomWords) ∗
  codeAt incCellAddr (wordsToBytes incCellWords)

private instance : SepPersistent demoCodeCtx := by
  unfold demoCodeCtx; infer_instance

private theorem futexDemo_carve_mem :
    memPool futexDemoMem (fun _ => true) ⊢
      (demoCodeCtx ∗
       ptsTo lockAddr .full (leBytes32 0#32) ∗
       ptsTo cellAddr .full (leBytes64 40#64) ∗
       ptsTo doneAddr .full (leBytes32 0#32)) := by
  -- Carve disjoint RX and RW domains cleanly.
  let rxDom : BitVec 64 → Bool := fun a =>
    addrRangeDom mainAddr (wordsToBytes mainWords).length a ||
    addrRangeDom childAddr (wordsToBytes childWords).length a ||
    addrRangeDom oomAddr (wordsToBytes oomWords).length a ||
    addrRangeDom incCellAddr (wordsToBytes incCellWords).length a
  let rwDom : BitVec 64 → Bool := fun a =>
    addrRangeDom lockAddr 4 a || addrRangeDom cellAddr 8 a || addrRangeDom doneAddr 4 a
  rw [memPool_carve futexDemoMem (sub := rxDom) (fun _ _ => rfl)]
  have hrx_dup : memPool futexDemoMem rxDom = (memPool futexDemoMem rxDom ∗ memPool futexDemoMem rxDom) := by
    refine memPool_frozen_dup futexDemoMem fun a ha => ?_
    dsimp only [rxDom, addrRangeDom, futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree] at ha ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
    rw [len_mainBytes, len_childBytes, len_oomBytes, len_incCellBytes] at ha ⊢
    rw [show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
    dsimp only [mainAddr, childAddr, oomAddr, incCellAddr, lockAddr, cellAddr, doneAddr] at ha ⊢
    have hnot_rw :
        ¬((a - 0x2010#64).toNat < 4) ∧ ¬((a - 0x2008#64).toNat < 8) ∧ ¬((a - 0x2000#64).toNat < 4) := by
      rcases ha with ((h | h) | h) | h <;> refine ⟨by bv_omega, by bv_omega, by bv_omega⟩
    simp only [hnot_rw.1, hnot_rw.2.1, hnot_rw.2.2, ↓reduceIte]
    rcases ha with ((h | h) | h) | h
    · have h4 : ¬((a - 0x1300#64).toNat < 16) := by bv_omega
      have h5 : ¬((a - 0x1200#64).toNat < 12) := by bv_omega
      have h6 : ¬((a - 0x1100#64).toNat < 136) := by bv_omega
      simp only [h4, h5, h6, h, ↓reduceIte]; exact ⟨Or.inl trivial, rfl⟩
    · have h4 : ¬((a - 0x1300#64).toNat < 16) := by bv_omega
      have h5 : ¬((a - 0x1200#64).toNat < 12) := by bv_omega
      simp only [h4, h5, h, ↓reduceIte]; exact ⟨Or.inl trivial, rfl⟩
    · have h4 : ¬((a - 0x1300#64).toNat < 16) := by bv_omega
      simp only [h4, h, ↓reduceIte]; exact ⟨Or.inl trivial, rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨Or.inl trivial, rfl⟩
  have hrx_code : memPool futexDemoMem rxDom ⊢ demoCodeCtx := by
    have hsub1 : memPool futexDemoMem rxDom ⊢ codeAt mainAddr (wordsToBytes mainWords) := by
      have hs := memPool_sub futexDemoMem (dom := rxDom) (sub := addrRangeDom mainAddr (wordsToBytes mainWords).length)
        (fun a ha => by simp [rxDom, ha])
      have heq := memPool_range_rx futexDemoMem mainAddr (wordsToBytes mainWords) (by rw [len_mainBytes]; omega)
        (fun i hi => by
          have hi' : i < 224 := len_mainBytes ▸ hi
          dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
          rw [len_mainBytes, len_childBytes, len_oomBytes, len_incCellBytes,
            show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
          have h1 : ¬((mainAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
            dsimp only [mainAddr, doneAddr]; bv_omega
          have h2 : ¬((mainAddr + BitVec.ofNat 64 i - cellAddr).toNat < 8) := by
            dsimp only [mainAddr, cellAddr]; bv_omega
          have h3 : ¬((mainAddr + BitVec.ofNat 64 i - lockAddr).toNat < 4) := by
            dsimp only [mainAddr, lockAddr]; bv_omega
          have h4 : ¬((mainAddr + BitVec.ofNat 64 i - incCellAddr).toNat < 16) := by
            dsimp only [mainAddr, incCellAddr]; bv_omega
          have h5 : ¬((mainAddr + BitVec.ofNat 64 i - oomAddr).toNat < 12) := by
            dsimp only [mainAddr, oomAddr]; bv_omega
          have h6 : ¬((mainAddr + BitVec.ofNat 64 i - childAddr).toNat < 136) := by
            dsimp only [mainAddr, childAddr]; bv_omega
          have h7 : (mainAddr + BitVec.ofNat 64 i - mainAddr).toNat = i := by bv_omega
          simp only [h1, h2, h3, h4, h5, h6, h7, hi', ↓reduceIte, getElem!_pos (wordsToBytes mainWords) i hi]
          exact ⟨trivial, rfl, trivial⟩)
      rw [heq] at hs; exact hs.trans (sepConj_elim_left _ _)
    have hsub2 : memPool futexDemoMem rxDom ⊢ codeAt childAddr (wordsToBytes childWords) := by
      have hs := memPool_sub futexDemoMem (dom := rxDom) (sub := addrRangeDom childAddr (wordsToBytes childWords).length)
        (fun a ha => by simp [rxDom, ha])
      have heq := memPool_range_rx futexDemoMem childAddr (wordsToBytes childWords) (by rw [len_childBytes]; omega)
        (fun i hi => by
          have hi' : i < 136 := len_childBytes ▸ hi
          dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
          rw [len_childBytes, len_oomBytes, len_incCellBytes,
            show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
          have h1 : ¬((childAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
            dsimp only [childAddr, doneAddr]; bv_omega
          have h2 : ¬((childAddr + BitVec.ofNat 64 i - cellAddr).toNat < 8) := by
            dsimp only [childAddr, cellAddr]; bv_omega
          have h3 : ¬((childAddr + BitVec.ofNat 64 i - lockAddr).toNat < 4) := by
            dsimp only [childAddr, lockAddr]; bv_omega
          have h4 : ¬((childAddr + BitVec.ofNat 64 i - incCellAddr).toNat < 16) := by
            dsimp only [childAddr, incCellAddr]; bv_omega
          have h5 : ¬((childAddr + BitVec.ofNat 64 i - oomAddr).toNat < 12) := by
            dsimp only [childAddr, oomAddr]; bv_omega
          have h6 : (childAddr + BitVec.ofNat 64 i - childAddr).toNat = i := by bv_omega
          simp only [h1, h2, h3, h4, h5, h6, hi', ↓reduceIte, getElem!_pos (wordsToBytes childWords) i hi]
          exact ⟨trivial, rfl, trivial⟩)
      rw [heq] at hs; exact hs.trans (sepConj_elim_left _ _)
    have hsub3 : memPool futexDemoMem rxDom ⊢ codeAt oomAddr (wordsToBytes oomWords) := by
      have hs := memPool_sub futexDemoMem (dom := rxDom) (sub := addrRangeDom oomAddr (wordsToBytes oomWords).length)
        (fun a ha => by simp [rxDom, ha])
      have heq := memPool_range_rx futexDemoMem oomAddr (wordsToBytes oomWords) (by rw [len_oomBytes]; omega)
        (fun i hi => by
          have hi' : i < 12 := len_oomBytes ▸ hi
          dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
          rw [len_oomBytes, len_incCellBytes,
            show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
          have h1 : ¬((oomAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
            dsimp only [oomAddr, doneAddr]; bv_omega
          have h2 : ¬((oomAddr + BitVec.ofNat 64 i - cellAddr).toNat < 8) := by
            dsimp only [oomAddr, cellAddr]; bv_omega
          have h3 : ¬((oomAddr + BitVec.ofNat 64 i - lockAddr).toNat < 4) := by
            dsimp only [oomAddr, lockAddr]; bv_omega
          have h4 : ¬((oomAddr + BitVec.ofNat 64 i - incCellAddr).toNat < 16) := by
            dsimp only [oomAddr, incCellAddr]; bv_omega
          have h5 : (oomAddr + BitVec.ofNat 64 i - oomAddr).toNat = i := by bv_omega
          simp only [h1, h2, h3, h4, h5, hi', ↓reduceIte, getElem!_pos (wordsToBytes oomWords) i hi]
          exact ⟨trivial, rfl, trivial⟩)
      rw [heq] at hs; exact hs.trans (sepConj_elim_left _ _)
    have hsub4 : memPool futexDemoMem rxDom ⊢ codeAt incCellAddr (wordsToBytes incCellWords) := by
      have hs := memPool_sub futexDemoMem (dom := rxDom) (sub := addrRangeDom incCellAddr (wordsToBytes incCellWords).length)
        (fun a ha => by simp [rxDom, ha])
      have heq := memPool_range_rx futexDemoMem incCellAddr (wordsToBytes incCellWords) (by rw [len_incCellBytes]; omega)
        (fun i hi => by
          have hi' : i < 16 := len_incCellBytes ▸ hi
          dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
          rw [len_incCellBytes,
            show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
          have h1 : ¬((incCellAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
            dsimp only [incCellAddr, doneAddr]; bv_omega
          have h2 : ¬((incCellAddr + BitVec.ofNat 64 i - cellAddr).toNat < 8) := by
            dsimp only [incCellAddr, cellAddr]; bv_omega
          have h3 : ¬((incCellAddr + BitVec.ofNat 64 i - lockAddr).toNat < 4) := by
            dsimp only [incCellAddr, lockAddr]; bv_omega
          have h4 : (incCellAddr + BitVec.ofNat 64 i - incCellAddr).toNat = i := by bv_omega
          simp only [h1, h2, h3, h4, hi', ↓reduceIte, getElem!_pos (wordsToBytes incCellWords) i hi]
          exact ⟨trivial, rfl, trivial⟩)
      rw [heq] at hs; exact hs.trans (sepConj_elim_left _ _)
    unfold demoCodeCtx
    rw [hrx_dup]
    refine sepConj_mono hsub1 ?_
    rw [hrx_dup]
    refine sepConj_mono hsub2 ?_
    rw [hrx_dup]
    exact sepConj_mono hsub3 hsub4
  have hrw_carve :
      memPool futexDemoMem (fun a => true && !rxDom a) ⊢
        (ptsTo lockAddr .full (leBytes32 0#32) ∗
         ptsTo cellAddr .full (leBytes64 40#64) ∗
         ptsTo doneAddr .full (leBytes32 0#32)) := by
    have hsub : memPool futexDemoMem (fun a => true && !rxDom a) ⊢ memPool futexDemoMem rwDom := by
      refine memPool_sub futexDemoMem fun a ha => ?_
      simp only [Bool.true_and, Bool.not_eq_true']
      dsimp only [rwDom, rxDom, addrRangeDom] at ha ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
      rw [len_mainBytes, len_childBytes, len_oomBytes, len_incCellBytes]
      dsimp only [mainAddr, childAddr, oomAddr, incCellAddr, lockAddr, cellAddr, doneAddr] at ha ⊢
      have hdisj : ¬((a - 0x1000#64).toNat < 224) ∧ ¬((a - 0x1100#64).toNat < 136) ∧
          ¬((a - 0x1200#64).toNat < 12) ∧ ¬((a - 0x1300#64).toNat < 16) := by
        rcases ha with (h | h) | h <;> refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
      simp only [hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2, decide_false, Bool.or_false]
    refine hsub.trans ?_
    have hd1 : memPool futexDemoMem rwDom =
        (memPool futexDemoMem (fun a => addrRangeDom lockAddr 4 a || addrRangeDom cellAddr 8 a) ∗
         memPool futexDemoMem (addrRangeDom doneAddr 4)) :=
      memPool_disjoint futexDemoMem (fun a => by
        dsimp only [addrRangeDom, lockAddr, cellAddr, doneAddr]
        by_cases h : (a - 0x2010#64).toNat < 4
        · have h1 : ¬((a - 0x2000#64).toNat < 4) := by bv_omega
          have h2 : ¬((a - 0x2008#64).toNat < 8) := by bv_omega
          simp only [h, h1, h2, decide_true, decide_false, Bool.or_false, Bool.false_and]
          rfl
        · simp only [h, decide_false, Bool.and_false]
          rfl)
    have hd2 : memPool futexDemoMem (fun a => addrRangeDom lockAddr 4 a || addrRangeDom cellAddr 8 a) =
        (memPool futexDemoMem (addrRangeDom lockAddr 4) ∗
         memPool futexDemoMem (addrRangeDom cellAddr 8)) :=
      memPool_disjoint futexDemoMem (fun a => by
        dsimp only [addrRangeDom, lockAddr, cellAddr]
        by_cases h : (a - 0x2008#64).toNat < 8
        · have h1 : ¬((a - 0x2000#64).toNat < 4) := by bv_omega
          simp only [h, h1, decide_true, decide_false, Bool.false_and]
          rfl
        · simp only [h, decide_false, Bool.and_false]
          rfl)
    rw [hd1, hd2]
    have hlock : memPool futexDemoMem (addrRangeDom lockAddr 4) = ptsTo lockAddr .full (leBytes32 0#32) := by
      simpa using memPool_range_rw futexDemoMem lockAddr (leBytes32 0#32) (by decide) (fun i hi => by
        have hi' : i < 4 := hi
        dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
        rw [show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
        have h1 : ¬((lockAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
          dsimp only [lockAddr, doneAddr]; bv_omega
        have h2 : ¬((lockAddr + BitVec.ofNat 64 i - cellAddr).toNat < 8) := by
          dsimp only [lockAddr, cellAddr]; bv_omega
        have h3 : (lockAddr + BitVec.ofNat 64 i - lockAddr).toNat = i := by bv_omega
        simp only [h1, h2, h3, hi', ↓reduceIte, getElem!_pos (leBytes32 0#32) i hi]
        exact ⟨trivial, rfl, trivial⟩)
    have hcell : memPool futexDemoMem (addrRangeDom cellAddr 8) = ptsTo cellAddr .full (leBytes64 40#64) := by
      simpa using memPool_range_rw futexDemoMem cellAddr (leBytes64 40#64) (by decide) (fun i hi => by
        have hi' : i < 8 := hi
        dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
        rw [show (leBytes32 0#32).length = 4 by decide, show (leBytes64 40#64).length = 8 by decide]
        have h1 : ¬((cellAddr + BitVec.ofNat 64 i - doneAddr).toNat < 4) := by
          dsimp only [cellAddr, doneAddr]; bv_omega
        have h2 : (cellAddr + BitVec.ofNat 64 i - cellAddr).toNat = i := by bv_omega
        simp only [h1, h2, hi', ↓reduceIte, getElem!_pos (leBytes64 40#64) i hi]
        exact ⟨trivial, rfl, trivial⟩)
    have hdone : memPool futexDemoMem (addrRangeDom doneAddr 4) = ptsTo doneAddr .full (leBytes32 0#32) := by
      simpa using memPool_range_rw futexDemoMem doneAddr (leBytes32 0#32) (by decide) (fun i hi => by
        have hi' : i < 4 := hi
        dsimp only [futexDemoMem, setBytesPerm, Mem.perm, Mem.isLazyFree, Mem.read8]
        rw [show (leBytes32 0#32).length = 4 by decide]
        have h1 : (doneAddr + BitVec.ofNat 64 i - doneAddr).toNat = i := by bv_omega
        simp only [h1, hi', ↓reduceIte, getElem!_pos (leBytes32 0#32) i hi]
        exact ⟨trivial, rfl, trivial⟩)
    rw [hlock, hcell, hdone]
    sep_perm
  exact sepConj_mono hrx_code hrw_carve

/-- End-to-end multi-threaded adequacy theorem for the 2-thread Go-style 3-state blocking futex
    mutex + ProofLib V5 Tier-1 leaf call (`incCell`) + blocking `notetsleep`/`notewakeup` join. -/
public theorem mt_futex_mutex_v5_call_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle futexDemoInitState) futexDemoPost oom := by
  refine mt_adequacy_stateBase_cpu rfl futexDemo_userVa ⟨rfl, rfl, rfl⟩ ?_ rfl
    ⟨AtomSep.stdioOutFdEntry, rfl, rfl, rfl⟩ ⟨AtomSep.stdioOutFdEntry, rfl, rfl, rfl⟩
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (cpuLse_of_profile (c := futexDemoInitState.cpu) rfl))))) ?_
  rw [stateBaseWorldConc_eq]
  simp only [sepConj_assoc]
  -- Carve code + lock + cell + done from `memPool`, allocate ghost tokens & Iris invariants.
  have hsetup :
      (concMode ∗ singleThread .full ∗ isMainThread ∗
       regsOwn (MachineRegs.ofState futexDemoInitState) ∗
       tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
       brkOwn futexDemoInitState.brkStart futexDemoInitState.brk ∗
       physMem futexDemoInitState.physMemAvail ∗
       fdCredit (countFreeDynamicFds futexDemoInitState.fs) ∗
       vaSlots (countFreeVaSlots futexDemoInitState.mem) ∗
       sigActionsOwn futexDemoInitState.sigActions ∗
       sigAltStackOwn futexDemoInitState.sigAltStack ∗
       sigMaskOwn futexDemoInitState.sigMask ∗
       sigPendingOwn futexDemoInitState.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
       fsEntries .full futexDemoInitState.fs.entries ∗
       memPool futexDemoInitState.mem (fun _ => true) ∗
       cpuLse) ⊢
      |={Mask.top,Mask.top}=>
        ∃ₛ (γP γC γClaim : GName),
          concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗
          inv Namespace.root.left.mask (futexMutexInv lockAddr (cellRes γP γC)) ∗
          inv Namespace.root.right.mask (noteInv γClaim (ghostExclFragNat γC 1)) ∗
          regsOwn (MachineRegs.ofState futexDemoInitState) ∗
          tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
          sigAltStackOwn futexDemoInitState.sigAltStack ∗
          sigMaskOwn futexDemoInitState.sigMask ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
          fsEntries .full futexDemoInitState.fs.entries ∗
          ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0 := by
    have hcarve := futexDemo_carve_mem
    have h1 :
        (concMode ∗ singleThread .full ∗ isMainThread ∗
         regsOwn (MachineRegs.ofState futexDemoInitState) ∗
         tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         brkOwn futexDemoInitState.brkStart futexDemoInitState.brk ∗
         physMem futexDemoInitState.physMemAvail ∗
         fdCredit (countFreeDynamicFds futexDemoInitState.fs) ∗
         vaSlots (countFreeVaSlots futexDemoInitState.mem) ∗
         sigActionsOwn futexDemoInitState.sigActions ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗
         sigMaskOwn futexDemoInitState.sigMask ∗
         sigPendingOwn futexDemoInitState.sigPending ∗
         stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
         stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
         fsEntries .full futexDemoInitState.fs.entries ∗
         memPool futexDemoInitState.mem (fun _ => true) ∗
         cpuLse) ⊢
        (concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗
         ptsTo lockAddr .full (leBytes32 0#32) ∗
         ptsTo cellAddr .full (leBytes64 40#64) ∗
         ptsTo doneAddr .full (leBytes32 0#32) ∗
         regsOwn (MachineRegs.ofState futexDemoInitState) ∗
         tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗
         sigMaskOwn futexDemoInitState.sigMask ∗
         stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
         stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
         fsEntries .full futexDemoInitState.fs.entries) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ hcarve))))))))))))))))).trans ?_
      sep_cancel
    refine h1.trans ?_
    -- Allocate γP, γC, γClaim via bupd -> fupd, then allocate the two invariants.
    have hallocG :
        emp ⊢ |==> ∃ₛ γP γC γClaim : GName,
          (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
          (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗
          ghostExclNat γClaim 0 := by
      refine (ghostExclAuthNat_alloc 0).trans (Entails.trans (AtomSep.bupd_mono (sepExists_elim fun γP => ?_)) (by rw [AtomSep.bupd_trans]; exact Entails.refl _))
      have h2 := ghostExclAuthNat_alloc 0
      have h3 := ghostExclNat_alloc 0
      have hstep1 : (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ⊢
          |==> (∃ₛ γC : GName, (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
            (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0)) := by
        refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
        refine (sepConj_mono_right _ h2).trans ((AtomSep.bupd_frame_l _ _).trans (AtomSep.bupd_mono ?_))
        rw [sepExists_sepConj_right]; exact sepExists_mono fun _ => Entails.refl _
      refine hstep1.trans (Entails.trans (AtomSep.bupd_mono (sepExists_elim fun γC => ?_)) (by rw [AtomSep.bupd_trans]; exact Entails.refl _))
      have hstep2 : ((ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
            (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0)) ⊢
          |==> (∃ₛ γClaim : GName,
            (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
            (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗ ghostExclNat γClaim 0) := by
        refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
        refine (sepConj_mono_right _ h3).trans ((AtomSep.bupd_frame_l _ _).trans (AtomSep.bupd_mono ?_))
        rw [sepExists_sepConj_right]; exact sepExists_mono fun _ => by sep_perm
      refine hstep2.trans (AtomSep.bupd_mono (sepExists_elim fun γClaim => ?_))
      refine Entails.trans ?_ (sepExists_intro _ γP)
      refine Entails.trans ?_ (sepExists_intro _ γC)
      exact sepExists_intro (fun γClaim =>
        (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
        (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗ ghostExclNat γClaim 0) γClaim
    refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
    refine (sepConj_mono_right _ (hallocG.trans (bupd_fupd Mask.top _))).trans ?_
    refine (fupd_frame_l Mask.top Mask.top _ _).trans ((fupd_mono ?_).trans (fupd_trans _))
    rw [sepExists_sepConj_right]; refine sepExists_elim fun γP => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun γC => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun γClaim => ?_
    -- Allocate mutex invariant
    have hcellR : (ptsTo cellAddr .full (leBytes64 40#64) ∗ ghostExclAuthNat γP 0 ∗ ghostExclAuthNat γC 0) ⊢
        cellRes γP γC := by
      unfold cellRes
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 0)
      exact pure_sepConj_intro_left ⟨Nat.zero_le 1, Nat.zero_le 1⟩ (Entails.refl _)
    have hmutAlloc :
        (ptsTo lockAddr .full (leBytes32 0#32) ∗ ptsTo cellAddr .full (leBytes64 40#64) ∗
         ghostExclAuthNat γP 0 ∗ ghostExclAuthNat γC 0) ⊢
        |={Mask.top,Mask.top}=> inv Namespace.root.left.mask (futexMutexInv lockAddr (cellRes γP γC)) :=
      (sepConj_mono_right _ hcellR).trans (futexMutex_alloc Namespace.root.left Mask.top lockAddr (cellRes γP γC))
    have hnoteAlloc :
        ptsTo doneAddr .full (leBytes32 0#32) ⊢
        |={Mask.top,Mask.top}=> inv Namespace.root.right.mask (noteInv γClaim (ghostExclFragNat γC 1)) := by
      have h0 : ptsTo doneAddr .full (leBytes32 0#32) ⊢ noteInv γClaim (ghostExclFragNat γC 1) := by
        unfold noteInv
        refine Entails.trans ?_
          (sepExists_intro (fun u : BitVec 32 => ptsTo doneAddr .full (leBytes32 u) ∗
            if u == 0#32 then emp else (ghostExclFragNat γC 1 ∨ₛ ghostExclNat γClaim 0)) 0#32)
        simp only [show (0#32 == 0#32) = true by decide, ↓reduceIte, sepConj_emp]
        exact Entails.refl _
      exact h0.trans (inv_alloc_now Namespace.root.right Mask.top _)
    have hre1 :
        ((concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗
          ptsTo lockAddr .full (leBytes32 0#32) ∗
          ptsTo cellAddr .full (leBytes64 40#64) ∗
          ptsTo doneAddr .full (leBytes32 0#32) ∗
          regsOwn (MachineRegs.ofState futexDemoInitState) ∗
          tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
          sigAltStackOwn futexDemoInitState.sigAltStack ∗
          sigMaskOwn futexDemoInitState.sigMask ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
          fsEntries .full futexDemoInitState.fs.entries) ∗
         (ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
         (ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗
         ghostExclNat γClaim 0) ⊢
        ((ptsTo lockAddr .full (leBytes32 0#32) ∗ ptsTo cellAddr .full (leBytes64 40#64) ∗
          ghostExclAuthNat γP 0 ∗ ghostExclAuthNat γC 0) ∗
         ptsTo doneAddr .full (leBytes32 0#32) ∗
         concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗
         regsOwn (MachineRegs.ofState futexDemoInitState) ∗
         tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗
         sigMaskOwn futexDemoInitState.sigMask ∗
         stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
         stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
         fsEntries .full futexDemoInitState.fs.entries ∗
         ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0) := by sep_perm
    refine hre1.trans ?_
    refine (sepConj_mono_left _ hmutAlloc).trans ((fupd_frame_r Mask.top Mask.top _ _).trans ((fupd_mono ?_).trans (fupd_trans _)))
    refine (sepConj_mono_right _ (sepConj_mono_left _ hnoteAlloc)).trans ?_
    refine ((sepConj_mono_right _ (fupd_frame_r Mask.top Mask.top _ _)).trans
      (fupd_frame_l Mask.top Mask.top _ _)).trans (fupd_mono ?_)
    refine Entails.trans ?_ (sepExists_intro _ γP)
    refine Entails.trans ?_ (sepExists_intro _ γC)
    refine Entails.trans ?_ (sepExists_intro _ γClaim)
    sep_perm
  refine hsetup.trans ((fupd_mono ?_).trans (fupd_trans _))
  refine sepExists_elim fun γP => sepExists_elim fun γC => sepExists_elim fun γClaim => ?_
  refine Entails.trans ?_ (fupd_intro Mask.top _)
  let Nm : Mask := Namespace.root.left.mask
  let Nn : Mask := Namespace.root.right.mask
  let mutI : SepProp := inv Nm (futexMutexInv lockAddr (cellRes γP γC))
  let noteI : SepProp := inv Nn (noteInv γClaim (ghostExclFragNat γC 1))
  let pers : SepProp := concMode ∗ cpuLse ∗ demoCodeCtx ∗ mutI ∗ noteI
  haveI : SepPersistent pers := by unfold pers mutI noteI; infer_instance
  haveI : Objective pers := by unfold pers demoCodeCtx mutI noteI; infer_instance
  have hdupP : pers ⊢ (pers ∗ pers) := by rw [← pers_dup pers]; exact Entails.refl _
  have h_conc : pers ⊢ concMode := sepConj_elim_left _ _
  have h_cpuLse : pers ⊢ cpuLse := by unfold pers; sep_cancel
  have h_mainC : pers ⊢ codeAt mainAddr (wordsToBytes mainWords) := by unfold pers demoCodeCtx; sep_cancel
  have h_childC : pers ⊢ codeAt childAddr (wordsToBytes childWords) := by unfold pers demoCodeCtx; sep_cancel
  have h_oomC : pers ⊢ codeAt oomAddr (wordsToBytes oomWords) := by unfold pers demoCodeCtx; sep_cancel
  have h_incC : pers ⊢ codeAt incCellAddr (wordsToBytes incCellWords) := by unfold pers demoCodeCtx; sep_cancel
  have h_mutI : pers ⊢ mutI := by unfold pers; sep_cancel
  have h_noteI : pers ⊢ noteI := by unfold pers; sep_cancel
  have hsubNm : Mask.sub Nm Mask.top := Mask.sub_top Nm
  have hsubNn : Mask.sub Nn Mask.top := Mask.sub_top Nn
  -- Helper: given `pers`, extract a single word from `mainWords` / `childWords` / `oomWords`.
  have h_mainW : ∀ idx (hi : idx < mainWords.length),
      pers ⊢ codeAt (mainAddr + BitVec.ofNat 64 (4 * idx)) (leBytes32 (mainWords[idx]'hi)) := fun idx hi =>
    h_mainC.trans (codeAt_word_at mainAddr mainWords (by rw [len_mainBytes]; omega) idx hi)
  have h_childW : ∀ idx (hi : idx < childWords.length),
      pers ⊢ codeAt (childAddr + BitVec.ofNat 64 (4 * idx)) (leBytes32 (childWords[idx]'hi)) := fun idx hi =>
    h_childC.trans (codeAt_word_at childAddr childWords (by rw [len_childBytes]; omega) idx hi)
  have h_oomW : ∀ idx (hi : idx < oomWords.length),
      pers ⊢ codeAt (oomAddr + BitVec.ofNat 64 (4 * idx)) (leBytes32 (oomWords[idx]'hi)) := fun idx hi =>
    h_oomC.trans (codeAt_word_at oomAddr oomWords (by rw [len_oomBytes]; omega) idx hi)
  have h_mainAt : ∀ idx (hi : idx < mainWords.length) (a : BitVec 64) (w : BitVec 32),
      mainAddr + BitVec.ofNat 64 (4 * idx) = a → mainWords[idx] = w →
      pers ⊢ codeAt a (leBytes32 w) := by
    intro idx hi a w ha hw; rw [← ha, ← hw]; exact h_mainW idx hi
  have h_childAt : ∀ idx (hi : idx < childWords.length) (a : BitVec 64) (w : BitVec 32),
      childAddr + BitVec.ofNat 64 (4 * idx) = a → childWords[idx] = w →
      pers ⊢ codeAt a (leBytes32 w) := by
    intro idx hi a w ha hw; rw [← ha, ← hw]; exact h_childW idx hi
  have h_oomAt : ∀ idx (hi : idx < oomWords.length) (a : BitVec 64) (w : BitVec 32),
      oomAddr + BitVec.ofNat 64 (4 * idx) = a → oomWords[idx] = w →
      pers ⊢ codeAt a (leBytes32 w) := by
    intro idx hi a w ha hw; rw [← ha, ← hw]; exact h_oomW idx hi
  -- Helper: extract `futexMutexAcquireCode` / `futexMutexReleaseCode` / `noteSleepCode` / `noteWakeCode` slices.
  have h_pAcq1 : pers ⊢ futexMutexAcquireCode (mainAddr + 16#64) :=
    h_mainC.trans (by simpa using codeAt_acqWords mainAddr mainWords (by rw [len_mainBytes]; omega) 4 (fun k hk =>
      ⟨by simp [mainWords, acqWords, relWords, noteSleepWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl⟩))
  have h_pRel : pers ⊢ futexMutexReleaseCode (mainAddr + 84#64) :=
    h_mainC.trans (by simpa using codeAt_relWords mainAddr mainWords (by rw [len_mainBytes]; omega) 21 (fun k hk =>
      ⟨by simp [mainWords, acqWords, relWords, noteSleepWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl⟩))
  have h_pSleep : pers ⊢ noteSleepCode (mainAddr + 116#64) :=
    h_mainC.trans (by simpa using codeAt_noteSleepWords mainAddr mainWords (by rw [len_mainBytes]; omega) 29 (fun k hk =>
      ⟨by simp [mainWords, acqWords, relWords, noteSleepWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl⟩))
  have h_pAcq2 : pers ⊢ futexMutexAcquireCode (mainAddr + 156#64) :=
    h_mainC.trans (by simpa using codeAt_acqWords mainAddr mainWords (by rw [len_mainBytes]; omega) 39 (fun k hk =>
      ⟨by simp [mainWords, acqWords, relWords, noteSleepWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl⟩))
  have h_cAcq : pers ⊢ futexMutexAcquireCode (childAddr + 4#64) :=
    h_childC.trans (by simpa using codeAt_acqWords childAddr childWords (by rw [len_childBytes]; omega) 1 (fun k hk =>
      ⟨by simp [childWords, acqWords, relWords, noteWakeWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl⟩))
  have h_cRel : pers ⊢ futexMutexReleaseCode (childAddr + 72#64) :=
    h_childC.trans (by simpa using codeAt_relWords childAddr childWords (by rw [len_childBytes]; omega) 18 (fun k hk =>
      ⟨by simp [childWords, acqWords, relWords, noteWakeWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl⟩))
  have h_cWake : pers ⊢ noteWakeCode (childAddr + 104#64) :=
    h_childC.trans (by simpa using codeAt_noteWakeWords childAddr childWords (by rw [len_childBytes]; omega) 26 (fun k hk =>
      ⟨by simp [childWords, acqWords, relWords, noteWakeWords] at *; omega, by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl⟩))
  -- 1. Child thread proof starting at `mainAddr + 4#64` with `x0 = 0`, `sp = childSp`.
  let rb0 := MachineRegs.ofState futexDemoInitState
  have hrb0_x19 : rb0.x19 = lockAddr := rfl
  have hrb0_x20 : rb0.x20 = cellAddr := rfl
  have hrb0_x21 : rb0.x21 = doneAddr := rfl
  have hrb0_sp : rb0.sp = mainSp := rfl
  have hchild_wp :
      ∀ (rbC : MachineRegs),
        rbC.x0 = 0#64 → rbC.x19 = lockAddr → rbC.x20 = cellAddr → rbC.x21 = doneAddr → rbC.sp = childSp →
        (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ regsOwn rbC ∗ ghostExclFragNat γC 0) ⊢
          MtWp futexDemoPost Mask.top (mainAddr + 4#64) := by
    intro rbC hcx0 hcx19 hcx20 hcx21 hcsp
    -- Step `mainAddr + 4`: `CBZ X0, #+252` -> `childAddr`.
    have hcbz : (codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbC) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 4#64) (fun opc => ⌜opc = some childAddr⌝ ∗ regsOwn rbC) :=
      wpOneStep_cbz_x64 (by decide) dec_cbzX0Child (by
        have hcond : (rbC.readReg .W64 .x0 == 0#64) = true := by
          change (rbC.x0 == 0#64) = true; rw [hcx0]; decide
        rw [hcond]; decide)
    have hpre_cbz : (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ regsOwn rbC ∗ ghostExclFragNat γC 0) ⊢
        ((codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbC) ∗
         (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0)) := by
      refine (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 1 (by decide))))).trans ?_
      sep_perm
    refine hpre_cbz.trans (wpOneStep_bind_some_mtWp hcbz ?_)
    -- `childAddr + 0`: `ADD X0, X19, #0` -> `x0 := lockAddr`
    let rbC1 : MachineRegs := { rbC with x0 := lockAddr }
    have hc0 : (codeAt childAddr (leBytes32 wAddX0X19) ∗ regsOwn rbC) ⊢
        WpOneStep futexDemoPost Mask.top childAddr (fun opc => ⌜opc = some (childAddr + 4#64)⌝ ∗ regsOwn rbC1) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X19 rfl (by
        change { rbC with x0 := rbC.x19 } = rbC1; dsimp only [rbC1]; rw [hcx19])
    have hpre_c0 : (regsOwn rbC ∗ pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0) ⊢
        ((codeAt childAddr (leBytes32 wAddX0X19) ∗ regsOwn rbC) ∗
         (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_childW 0 (by decide)))))).trans ?_
      sep_perm
    refine hpre_c0.trans (wpOneStep_bind_some_mtWp hc0 ?_)
    -- `childAddr + 4 .. +56`: 3-state blocking futex mutex acquire!
    have hpre_cacq : (regsOwn rbC1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0) ⊢
        (cpuLse ∗ mutI ∗ futexMutexAcquireCode (childAddr + 4#64) ∗ regsOwn rbC1 ∗
         (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_cpuLse (hdupP.trans (sepConj_mono h_mutI h_cAcq)))))))).trans ?_
      sep_perm
    refine hpre_cacq.trans (futexMutex_acquire hsubNm (by decide) (by decide) (by decide) rfl fun x0' x1' x2' x3' x8' => ?_)
    have hpc60 : childAddr + 4#64 + 56#64 = childAddr + 60#64 := by decide
    rw [hpc60]
    let rbC2 : MachineRegs := { rbC1 with x0 := x0', x1 := x1', x2 := x2', x3 := x3', x4 := lockAddr, x8 := x8' }
    -- Unpack `cellRes γP γC`, agree `c = 0`, call V5-verified `incCell` via `BL`!
    have hre_cr : (cpuLse ∗ mutI ∗ futexMutexAcquireCode (childAddr + 4#64) ∗ regsOwn rbC2 ∗ cellRes γP γC ∗
        (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0)) ⊢
        (∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
          (ghostExclAuthNat γC c ∗ ghostExclFragNat γC 0) ∗
          ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
          ghostExclAuthNat γP p ∗ regsOwn rbC2 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) := by
      unfold cellRes
      have hdrop : (cpuLse ∗ mutI ∗ futexMutexAcquireCode (childAddr + 4#64) ∗ regsOwn rbC2 ∗
          (∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
            ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
            ghostExclAuthNat γP p ∗ ghostExclAuthNat γC c) ∗
          (pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0)) ⊢
          ((∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
            ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
            ghostExclAuthNat γP p ∗ ghostExclAuthNat γC c) ∗
           regsOwn rbC2 ∗ pers ∗ (isMainThread -∗ ⌜False⌝) ∗ ghostExclFragNat γC 0) := by sep_cancel
      refine hdrop.trans ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun p => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun c => ?_
      sep_perm
    refine hre_cr.trans (sepExists_elim fun p => sepExists_elim fun c => pure_sepConj_elim_left fun hpc_le => ?_)
    have hagree : (ghostExclAuthNat γC c ∗ ghostExclFragNat γC 0) ⊢
        (⌜c = 0⌝ ∗ ghostExclAuthNat γC c ∗ ghostExclFragNat γC 0) :=
      assert_pure_left (ghostExclAuthNat_agree γC c 0)
    refine (sepConj_mono_left _ hagree).trans ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hc0_eq => ?_
    subst hc0_eq
    -- `childAddr + 60`: `ADD X0, X20, #0` -> `x0 := cellAddr`
    let rbC3 : MachineRegs := { rbC2 with x0 := cellAddr }
    have hc60 : (codeAt (childAddr + 60#64) (leBytes32 wAddX0X20) ∗ regsOwn rbC2) ⊢
        WpOneStep futexDemoPost Mask.top (childAddr + 60#64) (fun opc => ⌜opc = some (childAddr + 64#64)⌝ ∗ regsOwn rbC3) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X20 (by decide) (by
        change { rbC2 with x0 := rbC2.x20 } = rbC3; dsimp only [rbC3, rbC2, rbC1]; rw [hcx20])
    have hpre_c60 :
        ((ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0))) ∗
         ghostExclAuthNat γP p ∗ regsOwn rbC2 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) ⊢
        ((codeAt (childAddr + 60#64) (leBytes32 wAddX0X20) ∗ regsOwn rbC2) ∗
         (pers ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0))) ∗
          ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝))) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_childW 15 (by decide))))))))).trans ?_
      sep_perm
    refine hpre_c60.trans (wpOneStep_bind_some_mtWp hc60 ?_)
    -- `childAddr + 64`: real AArch64 `BL incCellAddr` invoking our ProofLib V5 Tier-1 verified `incCell`!
    have hspC3 : rbC3.sp.toNat % 16 = 0 := by
      change rbC.sp.toNat % 16 = 0; rw [hcsp]; decide
    have hfnSpec := incCell_fnSpecAt (onExit := futexDemoPost) (BitVec.ofNat 64 (40 + p + 0))
    have hpre_c64 :
        (regsOwn rbC3 ∗ pers ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0))) ∗
         ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝)) ⊢
        (concMode ∗ codeAt (childAddr + 64#64) (leBytes32 wBlChildInc) ∗
         FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))) ∗
         regsOwn rbC3 ∗ StackBelow rbC3.sp 0 ∗
         (incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))).pre
           ((incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))).sig.readArgs { rbC3 with x30 := childAddr + 64#64 + 4#64 }) ∗
         (pers ∗ ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝))) := by
      have hpers3 : pers ⊢ (concMode ∗ codeAt (childAddr + 64#64) (leBytes32 wBlChildInc) ∗
          FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))) ∗ pers) := by
        refine hdupP.trans (sepConj_mono h_conc ?_)
        refine hdupP.trans (sepConj_mono (h_childAt 16 (by decide) _ _ (by decide) (by decide)) ?_)
        exact hdupP.trans (sepConj_mono (h_incC.trans hfnSpec) (Entails.refl _))
      have hst0 : emp ⊢ StackBelow rbC3.sp 0 := by simp [StackBelow]; exact Entails.refl _
      refine (sepConj_mono_right _ (sepConj_mono_left _ hpers3)).trans ?_
      refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
      refine (sepConj_mono_right _ hst0).trans ?_
      change _ ⊢ (concMode ∗ codeAt (childAddr + 64#64) (leBytes32 wBlChildInc) ∗
         FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))) ∗
         regsOwn rbC3 ∗ StackBelow rbC3.sp 0 ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0))) ∗
         (pers ∗ ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝)))
      sep_perm
    refine hpre_c64.trans (mtWp_bl_fnSpecAt rbC3 0 _ (by decide) dec_blChildInc (by decide) hspC3 (Nat.le_refl 0) ?_)
    have hpc68 : childAddr + 64#64 + 4#64 = childAddr + 68#64 := by decide
    rw [hpc68]
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rbC4 => ?_
    rw [← sepConj_assoc, sepConj_comm concMode, sepConj_assoc]
    refine pure_sepConj_elim_left fun hpresC => ?_
    have hc4_x19 : rbC4.x19 = lockAddr := hpresC.x19_eq.trans hcx19
    have hc4_x21 : rbC4.x21 = doneAddr := hpresC.x21_eq.trans hcx21
    -- Update ghost token `γC : 0 -> 1` via `bupd` before releasing mutex!
    have hupdC :
        (concMode ∗ regsOwn rbC4 ∗ StackBelow rbC3.sp 0 ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0) + 1#64)) ∗
         (pers ∗ ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝))) ⊢
        |==> (regsOwn rbC4 ∗ cellRes γP γC ∗ ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) := by
      have hre :
          (concMode ∗ regsOwn rbC4 ∗ StackBelow rbC3.sp 0 ∗
           ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0) + 1#64)) ∗
           (pers ∗ ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0 ∗ (isMainThread -∗ ⌜False⌝))) ⊢
          ((ghostExclAuthNat γC 0 ∗ ghostExclFragNat γC 0) ∗
           (regsOwn rbC4 ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 1))) ∗
            ghostExclAuthNat γP p ∗ pers ∗ (isMainThread -∗ ⌜False⌝))) := by
        have hv : BitVec.ofNat 64 (40 + p + 0) + 1#64 = BitVec.ofNat 64 (40 + p + 1) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hv]; sep_cancel
      refine hre.trans ((sepConj_mono_left _ (ghostExclAuthNat_update γC 0 0 1)).trans ((AtomSep.bupd_frame_r _ _).trans (AtomSep.bupd_mono ?_)))
      have hpackR : (ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 1))) ∗
          ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 1) ⊢ cellRes γP γC := by
        unfold cellRes
        refine Entails.trans ?_ (sepExists_intro _ p)
        refine Entails.trans ?_ (sepExists_intro _ 1)
        exact pure_sepConj_intro_left ⟨hpc_le.1, Nat.le_refl 1⟩ (Entails.refl _)
      have hre2 : ((ghostExclAuthNat γC 1 ∗ ghostExclFragNat γC 1) ∗
          regsOwn rbC4 ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 1))) ∗
          ghostExclAuthNat γP p ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) ⊢
          (regsOwn rbC4 ∗ (ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 1))) ∗
           ghostExclAuthNat γP p ∗ ghostExclAuthNat γC 1) ∗
           ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) := by sep_perm
      exact hre2.trans (sepConj_mono_right _ (sepConj_mono_left _ hpackR))
    have hnormPost :
        (incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))).post
          ((incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))).sig.readArgs { rbC3 with x30 := childAddr + 68#64 })
          ((incCellCallSpec (BitVec.ofNat 64 (40 + p + 0))).sig.readRets rbC4) =
        ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + 0) + 1#64)) := rfl
    rw [hnormPost]
    refine (hupdC.trans (AtomSep.bupd_mono ?_)).trans MtWp.bupd_left
    -- `childAddr + 68`: `ADD X0, X19, #0` -> `x0 := lockAddr`
    let rbC5 : MachineRegs := { rbC4 with x0 := lockAddr }
    have hc68 : (codeAt (childAddr + 68#64) (leBytes32 wAddX0X19) ∗ regsOwn rbC4) ⊢
        WpOneStep futexDemoPost Mask.top (childAddr + 68#64) (fun opc => ⌜opc = some (childAddr + 72#64)⌝ ∗ regsOwn rbC5) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X19 (by decide) (by
        change { rbC4 with x0 := rbC4.x19 } = rbC5; dsimp only [rbC5]; rw [hc4_x19])
    have hpre_c68 : (regsOwn rbC4 ∗ cellRes γP γC ∗ ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) ⊢
        ((codeAt (childAddr + 68#64) (leBytes32 wAddX0X19) ∗ regsOwn rbC4) ∗
         (cellRes γP γC ∗ ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝))) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_childAt 17 (by decide) (childAddr + 68#64) wAddX0X19 (by decide) (by decide)))))))).trans ?_
      sep_perm
    refine hpre_c68.trans (wpOneStep_bind_some_mtWp hc68 ?_)
    -- `childAddr + 72 .. +100`: 3-state blocking futex mutex release!
    have hpre_crel : (regsOwn rbC5 ∗ cellRes γP γC ∗ ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) ⊢
        (cpuLse ∗ mutI ∗ futexMutexReleaseCode (childAddr + 72#64) ∗ regsOwn rbC5 ∗ cellRes γP γC ∗
         (ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝))) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_cpuLse (hdupP.trans (sepConj_mono h_mutI h_cRel)))))))))).trans ?_
      sep_perm
    refine hpre_crel.trans (futexMutex_release hsubNm (by decide) (by decide) (by decide) rfl fun x0' x1' x2' x8' => ?_)
    have hpc104 : childAddr + 72#64 + 32#64 = childAddr + 104#64 := by decide
    rw [hpc104]
    let rbC6 : MachineRegs := { rbC5 with x0 := x0', x1 := x1', x2 := x2', x8 := x8' }
    -- `childAddr + 104 .. +124`: Go-style `notewakeup` publishing `ghostExclFragNat γC 1`!
    have hpre_cwake :
        (cpuLse ∗ mutI ∗ futexMutexReleaseCode (childAddr + 72#64) ∗ regsOwn rbC6 ∗
         (ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝))) ⊢
        (noteI ∗ noteWakeCode (childAddr + 104#64) ∗ regsOwn rbC6 ∗ ghostExclFragNat γC 1 ∗
         (pers ∗ (isMainThread -∗ ⌜False⌝))) := by
      refine Entails.trans (Q := regsOwn rbC6 ∗ ghostExclFragNat γC 1 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) (by sep_cancel) ?_
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_noteI h_cWake))))))).trans ?_
      sep_perm
    refine hpre_cwake.trans (notewakeup_spec hsubNn (by decide) hc4_x21 fun y0 y1 y2 y8 => ?_)
    have hpc128 : childAddr + 104#64 + 24#64 = childAddr + 128#64 := by decide
    rw [hpc128]
    let rbC7 : MachineRegs := { rbC6 with x0 := y0, x1 := y1, x2 := y2, x8 := y8 }
    let rbC8 : MachineRegs := { rbC7 with x8 := SYS_EXIT }
    -- `childAddr + 128`: `MOVZ X8, #93` (`SYS_EXIT`)
    have hc128 : (codeAt (childAddr + 128#64) (leBytes32 wMovzX8Exit) ∗ regsOwn rbC7) ⊢
        WpOneStep futexDemoPost Mask.top (childAddr + 128#64) (fun opc => ⌜opc = some (childAddr + 132#64)⌝ ∗ regsOwn rbC8) :=
      wpOneStep_movz (by decide) dec_movzX8Exit (by decide) (by rfl)
    have hpre_c128 : (noteI ∗ noteWakeCode (childAddr + 104#64) ∗ regsOwn rbC7 ∗ (pers ∗ (isMainThread -∗ ⌜False⌝))) ⊢
        ((codeAt (childAddr + 128#64) (leBytes32 wMovzX8Exit) ∗ regsOwn rbC7) ∗ (pers ∗ (isMainThread -∗ ⌜False⌝))) := by
      refine Entails.trans (Q := regsOwn rbC7 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) (by sep_cancel) ?_
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_childAt 32 (by decide) (childAddr + 128#64) wMovzX8Exit (by decide) (by decide)))))).trans ?_
      sep_perm
    refine hpre_c128.trans (wpOneStep_bind_some_mtWp hc128 ?_)
    -- `childAddr + 132`: `SVC #0` (`SYS_exit`)!
    have hc132 : ((isMainThread -∗ ⌜False⌝) ∗ codeAt (childAddr + 132#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbC8) ⊢
        WpOneStep futexDemoPost Mask.top (childAddr + 132#64) (fun opc => ⌜opc = none⌝) :=
      WpOneStep.step_exit_thread (by decide) rfl
    have hpre_c132 : (regsOwn rbC8 ∗ pers ∗ (isMainThread -∗ ⌜False⌝)) ⊢
        ((isMainThread -∗ ⌜False⌝) ∗ codeAt (childAddr + 132#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbC8) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (h_childAt 33 (by decide) (childAddr + 132#64) svc0InstrWord (by decide) (by decide)))).trans ?_
      sep_perm
    refine (hpre_c132.trans (hc132.trans (WpOneStep.mono fun opc => ?_))).trans WpOneStep.to_mtWp
    cases opc
    · exact pure_elim fun _ => Entails.refl _
    · exact pure_elim fun h => nomatch h
  -- 2. OOM exit helper at `oomAddr`: `MOVZ X0, #0; MOVZ X8, #94; SVC #0`.
  let ioRes : SepProp :=
    stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
    stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
    fsEntries .full futexDemoInitState.fs.entries
  have hoom_wp : ∀ rbO : MachineRegs,
      (pers ∗ regsOwn rbO ∗ ioRes) ⊢ MtWp futexDemoPost Mask.top oomAddr := by
    intro rbO
    let rbO1 : MachineRegs := { rbO with x0 := 0#64 }
    let rbO2 : MachineRegs := { rbO1 with x8 := SYS_EXIT_GROUP }
    have ho0 : (codeAt oomAddr (leBytes32 wMovzX0Zero) ∗ regsOwn rbO) ⊢
        WpOneStep futexDemoPost Mask.top oomAddr (fun opc => ⌜opc = some (oomAddr + 4#64)⌝ ∗ regsOwn rbO1) :=
      wpOneStep_movz (by decide) dec_movzX0Zero rfl rfl
    have hpre_o0 : (pers ∗ regsOwn rbO ∗ ioRes) ⊢
        ((codeAt oomAddr (leBytes32 wMovzX0Zero) ∗ regsOwn rbO) ∗ (pers ∗ ioRes)) := by
      refine (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_oomW 0 (by decide))))).trans ?_
      sep_perm
    refine hpre_o0.trans (wpOneStep_bind_some_mtWp ho0 ?_)
    have ho4 : (codeAt (oomAddr + 4#64) (leBytes32 wMovzX8ExitG) ∗ regsOwn rbO1) ⊢
        WpOneStep futexDemoPost Mask.top (oomAddr + 4#64) (fun opc => ⌜opc = some (oomAddr + 8#64)⌝ ∗ regsOwn rbO2) :=
      wpOneStep_movz (by decide) dec_movzX8ExitG (by decide) rfl
    have hpre_o4 : (regsOwn rbO1 ∗ pers ∗ ioRes) ⊢
        ((codeAt (oomAddr + 4#64) (leBytes32 wMovzX8ExitG) ∗ regsOwn rbO1) ∗ (pers ∗ ioRes)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_oomW 1 (by decide)))))).trans ?_
      sep_perm
    refine hpre_o4.trans (wpOneStep_bind_some_mtWp ho4 ?_)
    have ho8 : (codeAt (oomAddr + 8#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbO2 ∗ ioRes) ⊢
        WpOneStep futexDemoPost Mask.top (oomAddr + 8#64) (fun opc => ⌜opc = none⌝) := by
      dsimp only [ioRes]
      exact WpOneStep.step_exit_group (by decide) rfl (fun _ _ => Or.inr (by dsimp only [rbO2, rbO1]; decide))
    have hpre_o8 : (regsOwn rbO2 ∗ pers ∗ ioRes) ⊢
        (codeAt (oomAddr + 8#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbO2 ∗ ioRes) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (h_oomAt 2 (by decide) (oomAddr + 8#64) svc0InstrWord (by decide) (by decide)))).trans ?_
      sep_perm
    refine (hpre_o8.trans (ho8.trans (WpOneStep.mono fun opc => ?_))).trans WpOneStep.to_mtWp
    cases opc
    · exact pure_elim fun _ => Entails.refl _
    · exact pure_elim fun h => nomatch h
  -- 3. Parent thread: step `SYS_clone` at `mainAddr = 0x1000#64`!
  have hclone_step := WpOneStep.step_clone (onExit := futexDemoPost) (E := Mask.top)
    (pc := mainAddr) (rb := rb0) (dq := .discarded) (tp := futexDemoInitState.tpidrEl0)
    (sas := futexDemoInitState.sigAltStack) (sm := futexDemoInitState.sigMask)
    (by decide) (by rfl) (by decide) (by decide) (by decide) (by decide)
  have hre_init :
      (concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗ mutI ∗ noteI ∗
       regsOwn rb0 ∗ tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
       sigAltStackOwn futexDemoInitState.sigAltStack ∗ sigMaskOwn futexDemoInitState.sigMask ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
       fsEntries .full futexDemoInitState.fs.entries ∗
       ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0) ⊢
      ((codeAt mainAddr (leBytes32 svc0InstrWord) ∗ regsOwn rb0 ∗
        tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
        sigAltStackOwn futexDemoInitState.sigAltStack ∗
        sigMaskOwn futexDemoInitState.sigMask ∗
        spawnGate ∗
        (∀ₛ childTid,
          (⌜2 ≤ childTid⌝ ∗ (myTid childTid -∗ ⌜False⌝)) -∗
          atThread childTid
            ((multiThreaded ∗ regsOwn { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 } ∗
              tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else futexDemoInitState.tpidrEl0) ∗
              sigAltStackOwn {} ∗ sigMaskOwn futexDemoInitState.sigMask ∗ sigPendingOwn 0#64) -∗
             MtWp futexDemoPost Mask.top (mainAddr + 4#64)))) ∗
       (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by
    have hchild_wand :
        (pers ∗ ghostExclFragNat γC 0) ⊢
          (∀ₛ childTid,
            (⌜2 ≤ childTid⌝ ∗ (myTid childTid -∗ ⌜False⌝)) -∗
            atThread childTid
              ((multiThreaded ∗ regsOwn { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 } ∗
                tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else futexDemoInitState.tpidrEl0) ∗
                sigAltStackOwn {} ∗ sigMaskOwn futexDemoInitState.sigMask ∗ sigPendingOwn 0#64) -∗
               MtWp futexDemoPost Mask.top (mainAddr + 4#64))) := by
      refine sepForall_intro fun childTid => sepImp_intro ?_
      have hdropM : ((pers ∗ ghostExclFragNat γC 0) ∗
          (⌜2 ≤ childTid⌝ ∗ (myTid childTid -∗ ⌜False⌝))) ⊢
          (⌜2 ≤ childTid⌝ ∗ (pers ∗ ghostExclFragNat γC 0)) := by sep_cancel
      refine hdropM.trans (pure_sepConj_elim_left fun htidB => ?_)
      have hnotMain : emp ⊢ atThread childTid (isMainThread -∗ ⌜False⌝) := by
        rw [atThread_sepImp, atThread_isMainThread, atThread_pure]
        refine sepImp_intro (pure_sepConj_elim_right fun heq => ?_)
        have : childTid ≠ mainTid := by dsimp [Tid, mainTid] at htidB ⊢; omega
        exact absurd heq this
      have hlift : (pers ∗ ghostExclFragNat γC 0) ⊢
          atThread childTid ((pers ∗ ghostExclFragNat γC 0) ∗ (isMainThread -∗ ⌜False⌝)) := by
        rw [atThread_sepConj, Objective.atThread_eq]
        refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
        exact sepConj_mono_right _ hnotMain
      refine hlift.trans (atThread_mono (sepImp_intro ?_))
      have hspC : (if rb0.x1 == 0#64 then rb0.sp else rb0.x1) = childSp := by decide
      have hdrop :
          (((pers ∗ ghostExclFragNat γC 0) ∗ (isMainThread -∗ ⌜False⌝)) ∗
           multiThreaded ∗
           regsOwn { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 } ∗
           tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else futexDemoInitState.tpidrEl0) ∗
           sigAltStackOwn {} ∗ sigMaskOwn futexDemoInitState.sigMask ∗ sigPendingOwn 0#64) ⊢
          (pers ∗ (isMainThread -∗ ⌜False⌝) ∗
           regsOwn { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 } ∗
           ghostExclFragNat γC 0) := by sep_cancel
      exact hdrop.trans (hchild_wp _ rfl hrb0_x19 hrb0_x20 hrb0_x21 hspC)
    have hpackP :
        (concMode ∗ cpuLse ∗ singleThread .full ∗ demoCodeCtx ∗ mutI ∗ noteI ∗
         regsOwn rb0 ∗ tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗ sigMaskOwn futexDemoInitState.sigMask ∗
         stdoutStream (ProcessOutcome.traceStreamBytes .stdout futexDemoInitState.trace) ∗
         stderrStream (ProcessOutcome.traceStreamBytes .stderr futexDemoInitState.trace) ∗
         fsEntries .full futexDemoInitState.fs.entries ∗
         ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0) ⊢
        (pers ∗ regsOwn rb0 ∗ tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗ sigMaskOwn futexDemoInitState.sigMask ∗
         singleThread .full ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0) := by
      dsimp only [pers, ioRes]; sep_perm
    refine hpackP.trans ?_
    have hpers3 : pers ⊢ (codeAt mainAddr (leBytes32 svc0InstrWord) ∗ pers ∗ pers) := by
      refine hdupP.trans (sepConj_mono (h_mainAt 0 (by decide) _ _ (by decide) (by decide)) hdupP)
    refine (sepConj_mono_left _ hpers3).trans ?_
    have hre2 :
        ((codeAt mainAddr (leBytes32 svc0InstrWord) ∗ pers ∗ pers) ∗
         regsOwn rb0 ∗ tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
         sigAltStackOwn futexDemoInitState.sigAltStack ∗ sigMaskOwn futexDemoInitState.sigMask ∗
         singleThread .full ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclFragNat γC 0 ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt mainAddr (leBytes32 svc0InstrWord) ∗ regsOwn rb0 ∗
          tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
          sigAltStackOwn futexDemoInitState.sigAltStack ∗ sigMaskOwn futexDemoInitState.sigMask ∗
          singleThread .full ∗ (pers ∗ ghostExclFragNat γC 0)) ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by sep_perm
    exact hre2.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono singleThread_to_spawnGate hchild_wand)))))))
  change _ ⊢ MtWp futexDemoPost Mask.top mainAddr
  refine hre_init.trans (wpOneStep_bind_some_mtWp hclone_step ?_)
  -- Unpack parent's return value from `SYS_clone` (`childTid > 0` OR `-EAGAIN`/`-ENOMEM`).
  have hre_post :
      ((tpidrOwn .discarded futexDemoInitState.tpidrEl0 ∗
        sigAltStackOwn futexDemoInitState.sigAltStack ∗
        sigMaskOwn futexDemoInitState.sigMask ∗
        ((∃ₛ childTid : Nat, ⌜2 ≤ childTid ∧ childTid < Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗ regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid }) ∨ₛ
         (∃ₛ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ spawnGate ∗ regsOwn { rb0 with x0 := err }))) ∗
       pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
      (((∃ₛ childTid : Nat, ⌜2 ≤ childTid ∧ childTid < Process.PID_MAX_LIMIT⌝ ∗
           multiThreaded ∗ regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid }) ∨ₛ
        (∃ₛ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ spawnGate ∗ regsOwn { rb0 with x0 := err })) ∗
       pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) := by sep_cancel
  refine hre_post.trans ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · -- Parent success branch (`x0 = childTid`, `2 ≤ childTid < PID_MAX_LIMIT`)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun childTid => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun htid => ?_
    have hdropT : ((multiThreaded ∗ regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid }) ∗
        pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        (regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid } ∗
         pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) := by sep_cancel
    refine hdropT.trans ?_
    let rbP0 : MachineRegs := { rb0 with x0 := BitVec.ofNat 64 childTid }
    have htid_ne0 : BitVec.ofNat 64 childTid ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      have hlt : childTid < 2 ^ 64 := by
        have := htid.2; unfold Process.PID_MAX_LIMIT at this; omega
      rw [Nat.mod_eq_of_lt hlt] at this
      omega
    have htid_bit63 : (BitVec.ofNat 64 childTid).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]
      have hlt : childTid < 2 ^ 63 := by
        have := htid.2; unfold Process.PID_MAX_LIMIT at this; omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    -- `mainAddr + 4`: `CBZ X0, #+252` (not taken)
    have hp4 : (codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbP0) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 4#64) (fun opc => ⌜opc = some (mainAddr + 8#64)⌝ ∗ regsOwn rbP0) :=
      wpOneStep_cbz_x64 (by decide) dec_cbzX0Child (by
        have hcond : (rbP0.readReg .W64 .x0 == 0#64) = false := beq_false_of_ne htid_ne0
        rw [hcond]; decide)
    have hpre_p4 : (regsOwn rbP0 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbP0) ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 1 (by decide)))))).trans ?_
      sep_perm
    refine hpre_p4.trans (wpOneStep_bind_some_mtWp hp4 ?_)
    -- `mainAddr + 8`: `TBNZ X0, #63, #+504` (not taken)
    have hp8 : (codeAt (mainAddr + 8#64) (leBytes32 wTbnzX0Oom) ∗ regsOwn rbP0) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 8#64) (fun opc => ⌜opc = some (mainAddr + 12#64)⌝ ∗ regsOwn rbP0) :=
      wpOneStep_tbnz_x64 (by decide) dec_tbnzX0Oom (by
        change (if ((BitVec.ofNat 64 childTid).getLsbD 63 == true) then mainAddr + 8#64 + 504#64 else mainAddr + 8#64 + 4#64) = mainAddr + 12#64
        rw [htid_bit63]; decide)
    have hpre_p8 : (regsOwn rbP0 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt (mainAddr + 8#64) (leBytes32 wTbnzX0Oom) ∗ regsOwn rbP0) ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 2 (by decide)))))).trans ?_
      sep_perm
    refine hpre_p8.trans (wpOneStep_bind_some_mtWp hp8 ?_)
    -- `mainAddr + 12`: `ADD X0, X19, #0` -> `x0 := lockAddr`
    let rbP1 : MachineRegs := { rbP0 with x0 := lockAddr }
    have hp12 : (codeAt (mainAddr + 12#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP0) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 12#64) (fun opc => ⌜opc = some (mainAddr + 16#64)⌝ ∗ regsOwn rbP1) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X19 (by decide) (by
        change { rbP0 with x0 := rbP0.x19 } = rbP1; rfl)
    have hpre_p12 : (regsOwn rbP0 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt (mainAddr + 12#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP0) ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 3 (by decide)))))).trans ?_
      sep_perm
    refine hpre_p12.trans (wpOneStep_bind_some_mtWp hp12 ?_)
    -- `mainAddr + 16 .. +68`: Parent acquires 3-state blocking futex mutex!
    have hpre_pacq1 : (regsOwn rbP1 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        (cpuLse ∗ mutI ∗ futexMutexAcquireCode (mainAddr + 16#64) ∗ regsOwn rbP1 ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_cpuLse (hdupP.trans (sepConj_mono h_mutI h_pAcq1)))))))).trans ?_
      sep_perm
    refine hpre_pacq1.trans (futexMutex_acquire hsubNm (by decide) (by decide) (by decide) rfl fun x0' x1' x2' x3' x8' => ?_)
    have hpc72 : mainAddr + 16#64 + 56#64 = mainAddr + 72#64 := by decide
    rw [hpc72]
    let rbP2 : MachineRegs := { rbP1 with x0 := x0', x1 := x1', x2 := x2', x3 := x3', x4 := lockAddr, x8 := x8' }
    -- Unpack `cellRes γP γC`, agree `p = 0`, call V5-verified `incCell` via `BL`!
    have hre_pcr :
        (cpuLse ∗ mutI ∗ futexMutexAcquireCode (mainAddr + 16#64) ∗ regsOwn rbP2 ∗ cellRes γP γC ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) ⊢
        (∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
          (ghostExclAuthNat γP p ∗ ghostExclFragNat γP 0) ∗
          ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
          ghostExclAuthNat γC c ∗ regsOwn rbP2 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) := by
      unfold cellRes
      refine Entails.trans (Q :=
          ((∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
            ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
            ghostExclAuthNat γP p ∗ ghostExclAuthNat γC c) ∗
           regsOwn rbP2 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0)) (by sep_cancel) ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun p => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun c => ?_
      sep_perm
    refine hre_pcr.trans (sepExists_elim fun p => sepExists_elim fun c => pure_sepConj_elim_left fun hpc_le => ?_)
    have hagreeP : (ghostExclAuthNat γP p ∗ ghostExclFragNat γP 0) ⊢
        (⌜p = 0⌝ ∗ ghostExclAuthNat γP p ∗ ghostExclFragNat γP 0) :=
      assert_pure_left (ghostExclAuthNat_agree γP p 0)
    refine (sepConj_mono_left _ hagreeP).trans ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp0_eq => ?_
    subst hp0_eq
    -- `mainAddr + 72`: `ADD X0, X20, #0` -> `x0 := cellAddr`
    let rbP3 : MachineRegs := { rbP2 with x0 := cellAddr }
    have hp72 : (codeAt (mainAddr + 72#64) (leBytes32 wAddX0X20) ∗ regsOwn rbP2) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 72#64) (fun opc => ⌜opc = some (mainAddr + 76#64)⌝ ∗ regsOwn rbP3) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X20 (by decide) (by
        change { rbP2 with x0 := rbP2.x20 } = rbP3; rfl)
    have hpre_p72 :
        ((ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c))) ∗
         ghostExclAuthNat γC c ∗ regsOwn rbP2 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt (mainAddr + 72#64) (leBytes32 wAddX0X20) ∗ regsOwn rbP2) ∗
         (pers ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c))) ∗
          ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_mainAt 18 (by decide) (mainAddr + 72#64) wAddX0X20 (by decide) (by decide))))))))).trans ?_
      sep_perm
    refine hpre_p72.trans (wpOneStep_bind_some_mtWp hp72 ?_)
    -- `mainAddr + 76`: real AArch64 `BL incCellAddr` invoking our ProofLib V5 Tier-1 verified `incCell`!
    have hspP3 : rbP3.sp.toNat % 16 = 0 := by
      dsimp only [rbP3, rbP2, rbP1, rbP0]; rw [hrb0_sp]; decide
    have hfnSpecP := incCell_fnSpecAt (onExit := futexDemoPost) (BitVec.ofNat 64 (40 + 0 + c))
    have hpre_p76 :
        (regsOwn rbP3 ∗ pers ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c))) ∗
         ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0) ⊢
        (concMode ∗ codeAt (mainAddr + 76#64) (leBytes32 wBlParentInc) ∗
         FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))) ∗
         regsOwn rbP3 ∗ StackBelow rbP3.sp 0 ∗
         (incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))).pre
           ((incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))).sig.readArgs { rbP3 with x30 := mainAddr + 76#64 + 4#64 }) ∗
         (pers ∗ ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0)) := by
      have hpers3 : pers ⊢ (concMode ∗ codeAt (mainAddr + 76#64) (leBytes32 wBlParentInc) ∗
          FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))) ∗ pers) := by
        refine hdupP.trans (sepConj_mono h_conc ?_)
        refine hdupP.trans (sepConj_mono (h_mainAt 19 (by decide) _ _ (by decide) (by decide)) ?_)
        exact hdupP.trans (sepConj_mono (h_incC.trans hfnSpecP) (Entails.refl _))
      have hst0 : emp ⊢ StackBelow rbP3.sp 0 := by simp [StackBelow]; exact Entails.refl _
      refine (sepConj_mono_right _ (sepConj_mono_left _ hpers3)).trans ?_
      refine (by rw [sepConj_emp]; exact Entails.refl _ : _ ⊢ _ ∗ emp).trans ?_
      refine (sepConj_mono_right _ hst0).trans ?_
      change _ ⊢ (concMode ∗ codeAt (mainAddr + 76#64) (leBytes32 wBlParentInc) ∗
         FnSpecAt futexDemoPost incCellAddr (incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))) ∗
         regsOwn rbP3 ∗ StackBelow rbP3.sp 0 ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c))) ∗
         (pers ∗ ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0))
      sep_perm
    refine hpre_p76.trans (mtWp_bl_fnSpecAt rbP3 0 _ (by decide) dec_blParentInc (by decide) hspP3 (Nat.le_refl 0) ?_)
    have hpc80 : mainAddr + 76#64 + 4#64 = mainAddr + 80#64 := by decide
    rw [hpc80]
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rbP4 => ?_
    rw [← sepConj_assoc, sepConj_comm concMode, sepConj_assoc]
    refine pure_sepConj_elim_left fun hpresP => ?_
    have hp4_x19 : rbP4.x19 = lockAddr := hpresP.x19_eq.trans hrb0_x19
    have hp4_x20 : rbP4.x20 = cellAddr := hpresP.x20_eq.trans hrb0_x20
    have hp4_x21 : rbP4.x21 = doneAddr := hpresP.x21_eq.trans hrb0_x21
    -- Update ghost token `γP : 0 -> 1` via `bupd` before releasing mutex!
    have hnormPostP :
        (incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))).post
          ((incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))).sig.readArgs { rbP3 with x30 := mainAddr + 80#64 })
          ((incCellCallSpec (BitVec.ofNat 64 (40 + 0 + c))).sig.readRets rbP4) =
        ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c) + 1#64)) := rfl
    rw [hnormPostP]
    have hupdP :
        (concMode ∗ regsOwn rbP4 ∗ StackBelow rbP3.sp 0 ∗
         ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c) + 1#64)) ∗
         (pers ∗ ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0)) ⊢
        |==> (regsOwn rbP4 ∗ cellRes γP γC ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) := by
      have hre :
          (concMode ∗ regsOwn rbP4 ∗ StackBelow rbP3.sp 0 ∗
           ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 0 + c) + 1#64)) ∗
           (pers ∗ ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0 ∗ ghostExclAuthNat γC c ∗ ioRes ∗ ghostExclNat γClaim 0)) ⊢
          ((ghostExclAuthNat γP 0 ∗ ghostExclFragNat γP 0) ∗
           (regsOwn rbP4 ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗
            ghostExclAuthNat γC c ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0)) := by
        have hv : BitVec.ofNat 64 (40 + 0 + c) + 1#64 = BitVec.ofNat 64 (40 + 1 + c) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [hv]; sep_cancel
      refine hre.trans ((sepConj_mono_left _ (ghostExclAuthNat_update γP 0 0 1)).trans ((AtomSep.bupd_frame_r _ _).trans (AtomSep.bupd_mono ?_)))
      have hpackR : (ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗
          ghostExclAuthNat γP 1 ∗ ghostExclAuthNat γC c) ⊢ cellRes γP γC := by
        unfold cellRes
        refine Entails.trans ?_ (sepExists_intro _ 1)
        refine Entails.trans ?_ (sepExists_intro _ c)
        exact pure_sepConj_intro_left ⟨Nat.le_refl 1, hpc_le.2⟩ (Entails.refl _)
      have hre2 : ((ghostExclAuthNat γP 1 ∗ ghostExclFragNat γP 1) ∗
          regsOwn rbP4 ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗
          ghostExclAuthNat γC c ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) ⊢
          (regsOwn rbP4 ∗ (ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗
           ghostExclAuthNat γP 1 ∗ ghostExclAuthNat γC c) ∗
           ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) := by sep_perm
      exact hre2.trans (sepConj_mono_right _ (sepConj_mono_left _ hpackR))
    refine (hupdP.trans (AtomSep.bupd_mono ?_)).trans MtWp.bupd_left
    -- `mainAddr + 80`: `ADD X0, X19, #0`
    let rbP5 : MachineRegs := { rbP4 with x0 := lockAddr }
    have hp80 : (codeAt (mainAddr + 80#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP4) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 80#64) (fun opc => ⌜opc = some (mainAddr + 84#64)⌝ ∗ regsOwn rbP5) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X19 (by decide) (by
        change { rbP4 with x0 := rbP4.x19 } = rbP5; dsimp only [rbP5]; rw [hp4_x19])
    have hpre_p80 : (regsOwn rbP4 ∗ cellRes γP γC ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) ⊢
        ((codeAt (mainAddr + 80#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP4) ∗
         (cellRes γP γC ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_mainAt 20 (by decide) (mainAddr + 80#64) wAddX0X19 (by decide) (by decide)))))))).trans ?_
      sep_perm
    refine hpre_p80.trans (wpOneStep_bind_some_mtWp hp80 ?_)
    -- `mainAddr + 84 .. +112`: Parent releases 3-state blocking futex mutex!
    have hpre_prel : (regsOwn rbP5 ∗ cellRes γP γC ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) ⊢
        (cpuLse ∗ mutI ∗ futexMutexReleaseCode (mainAddr + 84#64) ∗ regsOwn rbP5 ∗ cellRes γP γC ∗
         (ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0)) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_cpuLse (hdupP.trans (sepConj_mono h_mutI h_pRel)))))))))).trans ?_
      sep_perm
    refine hpre_prel.trans (futexMutex_release hsubNm (by decide) (by decide) (by decide) rfl fun y0 y1 y2 y8 => ?_)
    have hpc116 : mainAddr + 84#64 + 32#64 = mainAddr + 116#64 := by decide
    rw [hpc116]
    let rbP6 : MachineRegs := { rbP5 with x0 := y0, x1 := y1, x2 := y2, x8 := y8 }
    -- `mainAddr + 116 .. +148`: Go-style blocking `notetsleep` join waiting for child!
    have hpre_psleep :
        (cpuLse ∗ mutI ∗ futexMutexReleaseCode (mainAddr + 84#64) ∗ regsOwn rbP6 ∗
         (ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0)) ⊢
        (noteI ∗ noteSleepCode (mainAddr + 116#64) ∗ regsOwn rbP6 ∗ ghostExclNat γClaim 0 ∗
         (ghostExclFragNat γP 1 ∗ pers ∗ ioRes)) := by
      refine Entails.trans (Q := regsOwn rbP6 ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes ∗ ghostExclNat γClaim 0) (by sep_cancel) ?_
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_noteI h_pSleep))))))).trans ?_
      sep_perm
    refine hpre_psleep.trans (notetsleep_spec hsubNn (by decide) hp4_x21 fun z0 z1 z2 z3 z8 => ?_)
    have hpc152 : mainAddr + 116#64 + 36#64 = mainAddr + 152#64 := by decide
    rw [hpc152]
    let rbP7 : MachineRegs := { rbP6 with x0 := z0, x1 := z1, x2 := z2, x3 := z3, x8 := z8 }
    -- Parent now owns BOTH `ghostExclFragNat γP 1` AND `ghostExclFragNat γC 1`!
    -- `mainAddr + 152`: `ADD X0, X19, #0`
    let rbP8 : MachineRegs := { rbP7 with x0 := lockAddr }
    have hp152 : (codeAt (mainAddr + 152#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP7) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 152#64) (fun opc => ⌜opc = some (mainAddr + 156#64)⌝ ∗ regsOwn rbP8) :=
      wpOneStep_add_x64_zero (by decide) dec_addX0X19 (by decide) (by
        change { rbP7 with x0 := rbP7.x19 } = rbP8; dsimp only [rbP8, rbP7, rbP6, rbP5]; rw [hp4_x19])
    have hpre_p152 :
        (noteI ∗ noteSleepCode (mainAddr + 116#64) ∗ regsOwn rbP7 ∗ ghostExclFragNat γC 1 ∗
         (ghostExclFragNat γP 1 ∗ pers ∗ ioRes)) ⊢
        ((codeAt (mainAddr + 152#64) (leBytes32 wAddX0X19) ∗ regsOwn rbP7) ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 1 ∗ ghostExclFragNat γC 1)) := by
      refine Entails.trans (Q := regsOwn rbP7 ∗ ghostExclFragNat γC 1 ∗ ghostExclFragNat γP 1 ∗ pers ∗ ioRes) (by sep_cancel) ?_
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_mainAt 38 (by decide) (mainAddr + 152#64) wAddX0X19 (by decide) (by decide)))))))).trans ?_
      sep_perm
    refine hpre_p152.trans (wpOneStep_bind_some_mtWp hp152 ?_)
    -- `mainAddr + 156 .. +208`: Final mutex acquire -> proves `*cellAddr = 42`!
    have hpre_pacq2 :
        (regsOwn rbP8 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 1 ∗ ghostExclFragNat γC 1) ⊢
        (cpuLse ∗ mutI ∗ futexMutexAcquireCode (mainAddr + 156#64) ∗ regsOwn rbP8 ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 1 ∗ ghostExclFragNat γC 1)) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans
        (sepConj_mono_left _ (hdupP.trans (sepConj_mono h_cpuLse (hdupP.trans (sepConj_mono h_mutI h_pAcq2)))))))).trans ?_
      sep_perm
    refine hpre_pacq2.trans (futexMutex_acquire hsubNm (by decide) (by decide) (by decide) rfl fun w0 w1 w2 w3 w8 => ?_)
    have hpc212 : mainAddr + 156#64 + 56#64 = mainAddr + 212#64 := by decide
    rw [hpc212]
    let rbP9 : MachineRegs := { rbP8 with x0 := w0, x1 := w1, x2 := w2, x3 := w3, x4 := lockAddr, x8 := w8 }
    have hre_fin :
        (cpuLse ∗ mutI ∗ futexMutexAcquireCode (mainAddr + 156#64) ∗ regsOwn rbP9 ∗ cellRes γP γC ∗
         (pers ∗ ioRes ∗ ghostExclFragNat γP 1 ∗ ghostExclFragNat γC 1)) ⊢
        (∃ₛ p c : Nat,
          (ghostExclAuthNat γP p ∗ ghostExclFragNat γP 1) ∗
          (ghostExclAuthNat γC c ∗ ghostExclFragNat γC 1) ∗
          ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
          regsOwn rbP9 ∗ pers ∗ ioRes) := by
      unfold cellRes
      refine Entails.trans (Q :=
          ((∃ₛ p c : Nat, ⌜p ≤ 1 ∧ c ≤ 1⌝ ∗
            ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + p + c))) ∗
            ghostExclAuthNat γP p ∗ ghostExclAuthNat γC c) ∗
           regsOwn rbP9 ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 1 ∗ ghostExclFragNat γC 1)) (by sep_cancel) ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun p => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun c => ?_
      sep_cancel
    refine hre_fin.trans (sepExists_elim fun p => sepExists_elim fun c => ?_)
    refine (sepConj_mono_left _ (assert_pure_left (ghostExclAuthNat_agree γP p 1))).trans ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp1 => ?_; subst hp1
    refine (sepConj_mono_right _ (sepConj_mono_left _ (assert_pure_left (ghostExclAuthNat_agree γC c 1)))).trans ?_
    have hpullC : ((ghostExclAuthNat γP 1 ∗ ghostExclFragNat γP 1) ∗
        (⌜c = 1⌝ ∗ ghostExclAuthNat γC c ∗ ghostExclFragNat γC 1) ∗
        ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗ regsOwn rbP9 ∗ pers ∗ ioRes) ⊢
        (⌜c = 1⌝ ∗ ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + c))) ∗ regsOwn rbP9 ∗ pers ∗ ioRes) := by
      sep_cancel
    refine hpullC.trans (pure_sepConj_elim_left fun hc1 => ?_); subst hc1
    -- `mainAddr + 212`: `LDR X0, [X20]` -> `x0 := 42#64`!
    let rbP10 : MachineRegs := { rbP9 with x0 := 42#64 }
    have hp212 : (codeAt (mainAddr + 212#64) (leBytes32 wLdrX0X20) ∗ regsOwn rbP9 ∗ ptsTo cellAddr .full (leBytes64 42#64)) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 212#64) (fun opc =>
          ⌜opc = some (mainAddr + 216#64)⌝ ∗ regsOwn rbP10 ∗ ptsTo cellAddr .full (leBytes64 42#64)) := by
      have h1 := step_ldr_x0_x20 (onExit := futexDemoPost) (E := Mask.top) (pc := mainAddr + 212#64)
        (rb := rbP9) (v := 42#64) (by decide) (by dsimp only [rbP9, rbP8, rbP7, rbP6, rbP5]; exact hp4_x20)
      have hpc216 : mainAddr + 212#64 + 4#64 = mainAddr + 216#64 := by decide
      simpa only [hpc216] using h1
    have hpre_p212 : (ptsTo cellAddr .full (leBytes64 (BitVec.ofNat 64 (40 + 1 + 1))) ∗ regsOwn rbP9 ∗ pers ∗ ioRes) ⊢
        ((codeAt (mainAddr + 212#64) (leBytes32 wLdrX0X20) ∗ regsOwn rbP9 ∗ ptsTo cellAddr .full (leBytes64 42#64)) ∗
         (pers ∗ ioRes)) := by
      refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _
        (h_mainAt 53 (by decide) (mainAddr + 212#64) wLdrX0X20 (by decide) (by decide))))))).trans ?_
      change _ ⊢ ((codeAt (mainAddr + 212#64) (leBytes32 wLdrX0X20) ∗ regsOwn rbP9 ∗
        ptsTo cellAddr .full (leBytes64 42#64)) ∗ (pers ∗ ioRes))
      sep_perm
    refine hpre_p212.trans (wpOneStep_bind_some_mtWp hp212 ?_)
    -- `mainAddr + 216`: `MOVZ X8, #94` (`SYS_EXIT_GROUP`)
    let rbP11 : MachineRegs := { rbP10 with x8 := SYS_EXIT_GROUP }
    have hp216 : (codeAt (mainAddr + 216#64) (leBytes32 wMovzX8ExitG) ∗ regsOwn rbP10) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 216#64) (fun opc => ⌜opc = some (mainAddr + 220#64)⌝ ∗ regsOwn rbP11) :=
      wpOneStep_movz (by decide) dec_movzX8ExitG (by decide) rfl
    have hpre_p216 : ((regsOwn rbP10 ∗ ptsTo cellAddr .full (leBytes64 42#64)) ∗ pers ∗ ioRes) ⊢
        ((codeAt (mainAddr + 216#64) (leBytes32 wMovzX8ExitG) ∗ regsOwn rbP10) ∗ (pers ∗ ioRes)) := by
      refine Entails.trans (Q := regsOwn rbP10 ∗ pers ∗ ioRes) (by sep_cancel) ?_
      refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (h_mainAt 54 (by decide) (mainAddr + 216#64) wMovzX8ExitG (by decide) (by decide)))))).trans ?_
      sep_perm
    refine hpre_p216.trans (wpOneStep_bind_some_mtWp hp216 ?_)
    -- `mainAddr + 220`: `SVC #0` (`SYS_exit_group(42)`)!
    have hp220 : (codeAt (mainAddr + 220#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbP11 ∗ ioRes) ⊢
        WpOneStep futexDemoPost Mask.top (mainAddr + 220#64) (fun opc => ⌜opc = none⌝) := by
      dsimp only [ioRes]
      exact WpOneStep.step_exit_group (by decide) rfl (fun _ _ => Or.inl (by dsimp only [rbP11, rbP10]; decide))
    have hpre_p220 : (regsOwn rbP11 ∗ pers ∗ ioRes) ⊢
        (codeAt (mainAddr + 220#64) (leBytes32 svc0InstrWord) ∗ regsOwn rbP11 ∗ ioRes) := by
      refine (sepConj_mono_right _ (sepConj_mono_left _ (h_mainAt 55 (by decide) (mainAddr + 220#64) svc0InstrWord (by decide) (by decide)))).trans ?_
      sep_perm
    refine (hpre_p220.trans (hp220.trans (WpOneStep.mono fun opc => ?_))).trans WpOneStep.to_mtWp
    cases opc
    · exact pure_elim fun _ => Entails.refl _
    · exact pure_elim fun h => nomatch h
  · -- Parent OOM branches (`-EAGAIN` or `-ENOMEM`) -> `CBZ` not taken, `TBNZ` taken -> `oomAddr` -> exit `0`.
    have herr_branch : ∀ err : BitVec 64, err ≠ 0#64 → err.getLsbD 63 = true →
        (regsOwn { rb0 with x0 := err } ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
          MtWp futexDemoPost Mask.top (mainAddr + 4#64) := by
      intro err hne hbit
      let rbE : MachineRegs := { rb0 with x0 := err }
      have he4 : (codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbE) ⊢
          WpOneStep futexDemoPost Mask.top (mainAddr + 4#64) (fun opc => ⌜opc = some (mainAddr + 8#64)⌝ ∗ regsOwn rbE) :=
        wpOneStep_cbz_x64 (by decide) dec_cbzX0Child (by
          have hcond : (rbE.readReg .W64 .x0 == 0#64) = false := beq_false_of_ne hne
          rw [hcond]; decide)
      have hpre_e4 : (regsOwn rbE ∗ pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
          ((codeAt (mainAddr + 4#64) (leBytes32 wCbzX0Child) ∗ regsOwn rbE) ∗ (pers ∗ ioRes)) := by
        refine Entails.trans (Q := regsOwn rbE ∗ pers ∗ ioRes) (by sep_cancel) ?_
        refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 1 (by decide)))))).trans ?_
        sep_perm
      refine hpre_e4.trans (wpOneStep_bind_some_mtWp he4 ?_)
      have he8 : (codeAt (mainAddr + 8#64) (leBytes32 wTbnzX0Oom) ∗ regsOwn rbE) ⊢
          WpOneStep futexDemoPost Mask.top (mainAddr + 8#64) (fun opc => ⌜opc = some oomAddr⌝ ∗ regsOwn rbE) :=
        wpOneStep_tbnz_x64 (by decide) dec_tbnzX0Oom (by
          change (if (err.getLsbD 63 == true) then mainAddr + 8#64 + 504#64 else mainAddr + 8#64 + 4#64) = oomAddr
          rw [hbit]; decide)
      have hpre_e8 : (regsOwn rbE ∗ pers ∗ ioRes) ⊢
          ((codeAt (mainAddr + 8#64) (leBytes32 wTbnzX0Oom) ∗ regsOwn rbE) ∗ (pers ∗ ioRes)) := by
        refine (sepConj_mono_right _ (sepConj_mono_left _ (hdupP.trans (sepConj_mono_left _ (by simpa using h_mainW 2 (by decide)))))).trans ?_
        sep_perm
      refine hpre_e8.trans (wpOneStep_bind_some_mtWp he8 ?_)
      exact (by sep_perm : (regsOwn rbE ∗ pers ∗ ioRes) ⊢ (pers ∗ regsOwn rbE ∗ ioRes)).trans (hoom_wp rbE)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun err => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun herr => ?_
    have hdropSg : ((spawnGate ∗ regsOwn { rb0 with x0 := err }) ∗
        pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) ⊢
        (regsOwn { rb0 with x0 := err } ∗
         pers ∗ ioRes ∗ ghostExclFragNat γP 0 ∗ ghostExclNat γClaim 0) := by sep_cancel
    refine hdropSg.trans ?_
    rcases herr with rfl | rfl
    · exact herr_branch (-Arm64.EAGAIN) (by decide) (by decide)
    · exact herr_branch (-ENOMEM) (by decide) (by decide)

end ProofLib.Arm64.Testing.Concurrency.V5ConcurrentTests
