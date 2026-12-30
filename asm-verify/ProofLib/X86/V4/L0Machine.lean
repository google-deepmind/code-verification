/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.X86.V4.L1StateRel

/-!
# ProofLib V4 x86-64 `L0Machine` & `IslandMachineBridge` (`ProofLib.X86.V4.L0Machine`)

- **Layer / Role**: Untrusted x86-64 V4 L0 → L1 machine instantiation (`prooflib-x86`,
  `Role::Proof`, zero `Arm64` and zero `prooflib-arm64` imports).
- **Purpose**: Instantiates the shared `ProofLib.Core.V4.L1` interfaces (`L0Machine` and
  `IslandMachineBridge`) directly on real `X86.State`, `X86.Instr`, `X86.X86DivW`, `X86.ExecAt`,
  and `x86V4Arch`:
  1. Read/write/type/preservation laws for `x86ReadLoc`, `x86WriteOneLoc`, and `x86WriteLocs`;
  2. Concrete `LeakEvent` → `List X86.Effect` translation (`x86DivWOf`, `x86RawInputsEffs`,
     `x86TranslateLeak`) matching `X86.instEffects` for `.ditSafe` (`pxor`), `.leakInputs`
     (`bsf` → `.nonDit`), and fail-closed `.varTime` (`addsd`);
  3. `x86L0Machine` and `x86IslandMachine` with `readLoc_eq := rfl` and `writeLocs_eq := rfl`;
  4. Decidable `checkIsaIslandOp` acceptance/rejection witnesses across all three `RawTiming`
     classes and `l1StepSimG_to_wpAtEff` lifting `X86L1StepSimG` rules into `L0Machine.wpAtEff`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L1
open _root_.X86 (X86Regs)
open scoped X86.SepNotation

local instance (priority := high) : DecidableEq X86Loc := x86LocDecEq
local instance (priority := high) : DecidableEq x86V4Arch.Loc := x86LocDecEq

/-! ## 1. `X86.State` Location Read/Write & Eligibility Preservation Laws -/

theorem x86ReadLoc_ty (s : X86.State) (l : X86Loc) :
    (x86ReadLoc s l).ty = x86LocValTy l := by
  cases l with
  | gpr _ => rfl
  | xmm _ => rfl
  | flag f => cases f <;> rfl
  | ymmHi _ => rfl

private theorem regFile_get_set_eq (rf : X86.RegFile) (r : X86.Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by
  cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) {r1 r2 : X86.Reg64} (hne : r1 ≠ r2)
    (v : BitVec 64) :
    (rf.set r2 v).get r1 = rf.get r1 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem xmmRegFile_get_set_eq (xf : X86.XmmRegFile) (x : X86.XmmReg) (v : BitVec 128) :
    (xf.set x v).get x = v := by
  cases x <;> rfl

private theorem xmmRegFile_get_set_ne (xf : X86.XmmRegFile) {x1 x2 : X86.XmmReg} (hne : x1 ≠ x2)
    (v : BitVec 128) :
    (xf.set x2 v).get x1 = xf.get x1 := by
  cases x1 <;> cases x2 <;> first | exact absurd rfl hne | rfl

private theorem vecHiFile_getHi16_setHi16_eq (vf : X86.VecHiFile) (x : X86.XmmReg) (v : BitVec 384) :
    (vf.setHi16 x v).getHi16 x = v := by
  cases x <;> rfl

private theorem vecHiFile_getHi16_setHi16_ne (vf : X86.VecHiFile) {x1 x2 : X86.XmmReg} (hne : x1 ≠ x2)
    (v : BitVec 384) :
    (vf.setHi16 x2 v).getHi16 x1 = vf.getHi16 x1 := by
  cases x1 <;> cases x2 <;> first | exact absurd rfl hne | rfl

theorem x86ReadLoc_writeOneLoc_eq (s : X86.State) (l : X86Loc) (v : Val)
    (hty : v.ty = x86LocValTy l) :
    x86ReadLoc (x86WriteOneLoc s l v) l = v := by
  cases l with
  | gpr r =>
      cases v with
      | int w bv =>
          cases w <;> simp_all [x86LocValTy, Val.ty, x86WriteOneLoc, x86ReadLoc,
            X86.CpuState.writeReg64, X86.CpuState.readReg64, Val.as64, regFile_get_set_eq]
      | _ => simp [x86LocValTy, Val.ty] at hty
  | xmm x =>
      cases v with
      | v128 bv =>
          simp [x86WriteOneLoc, x86ReadLoc, X86.CpuState.writeXmm, X86.CpuState.readXmm,
            Val.as128, xmmRegFile_get_set_eq]
      | _ => simp [x86LocValTy, Val.ty] at hty
  | flag f =>
      cases v with
      | bool b => cases f <;> rfl
      | _ => simp [x86LocValTy, Val.ty] at hty
  | ymmHi x =>
      cases v with
      | v128 bv =>
          simp only [x86WriteOneLoc, x86ReadLoc, Val.as128, vecHiFile_getHi16_setHi16_eq]
          congr 1
          ext i hi
          simp [hi]
          omega
      | _ => simp [x86LocValTy, Val.ty] at hty

theorem x86ReadLoc_writeOneLoc_ne (s : X86.State) (l l' : X86Loc) (v : Val) (hne : l' ≠ l) :
    x86ReadLoc (x86WriteOneLoc s l v) l' = x86ReadLoc s l' := by
  cases l with
  | gpr r =>
      cases l' with
      | gpr r' =>
          have hrr' : r' ≠ r := fun h => hne (congrArg X86Loc.gpr h)
          simp only [x86WriteOneLoc, x86ReadLoc, X86.CpuState.writeReg64, X86.CpuState.readReg64,
            regFile_get_set_ne _ hrr']
      | xmm _ => rfl
      | flag f' => cases f' <;> rfl
      | ymmHi _ => rfl
  | xmm x =>
      cases l' with
      | gpr _ => rfl
      | xmm x' =>
          have hxx' : x' ≠ x := fun h => hne (congrArg X86Loc.xmm h)
          simp only [x86WriteOneLoc, x86ReadLoc, X86.CpuState.writeXmm, X86.CpuState.readXmm,
            xmmRegFile_get_set_ne _ hxx']
      | flag f' => cases f' <;> rfl
      | ymmHi _ => rfl
  | flag f =>
      cases l' with
      | gpr _ => cases f <;> rfl
      | xmm _ => cases f <;> rfl
      | flag f' =>
          have hff' : f' ≠ f := fun h => hne (congrArg X86Loc.flag h)
          cases f <;> cases f' <;> first | exact absurd rfl hff' | rfl
      | ymmHi _ => cases f <;> rfl
  | ymmHi x =>
      cases l' with
      | gpr _ => rfl
      | xmm _ => rfl
      | flag f' => cases f' <;> rfl
      | ymmHi x' =>
          have hxx' : x' ≠ x := fun h => hne (congrArg X86Loc.ymmHi h)
          simp only [x86WriteOneLoc, x86ReadLoc, vecHiFile_getHi16_setHi16_ne _ hxx']

theorem x86WriteOneLoc_eligible_preserves_sp (s : X86.State) (l : X86Loc) (v : Val)
    (hElig : x86EligibleLoc l = true) :
    (x86WriteOneLoc s l v).readReg64 .rsp = s.readReg64 .rsp := by
  cases l with
  | gpr r =>
      have hne : X86.Reg64.rsp ≠ r := by
        intro heq; subst heq; simp [x86EligibleLoc] at hElig
      simp only [x86WriteOneLoc, X86.CpuState.writeReg64, X86.CpuState.readReg64,
        regFile_get_set_ne _ hne]
  | xmm _ => rfl
  | flag f => cases f <;> rfl
  | ymmHi _ => rfl

theorem x86WriteOneLoc_preserves_tls (s : X86.State) (l : X86Loc) (v : Val) :
    (x86WriteOneLoc s l v).fsBase = s.fsBase := by
  cases l with
  | gpr _ => rfl
  | xmm _ => rfl
  | flag f => cases f <;> rfl
  | ymmHi _ => rfl

theorem x86WriteLocs_eligible_preserves_sp (s : X86.State)
    (outLocs : List X86Loc) (outs : List Val)
    (hElig : x86EligibleLocs outLocs = true) :
    (x86WriteLocs s (outLocs.zip outs)).readReg64 .rsp = s.readReg64 .rsp := by
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
      cases outs with
      | nil => rfl
      | cons v vs =>
          simp only [x86EligibleLocs, List.all_cons, Bool.and_eq_true] at hElig
          change (x86WriteLocs (x86WriteOneLoc s l v) (rest.zip vs)).readReg64 .rsp = s.readReg64 .rsp
          rw [ih (x86WriteOneLoc s l v) vs hElig.2,
            x86WriteOneLoc_eligible_preserves_sp s l v hElig.1]

theorem x86WriteLocs_eligible_preserves_tls (s : X86.State)
    (outLocs : List X86Loc) (outs : List Val)
    (_hElig : x86EligibleLocs outLocs = true) :
    (x86WriteLocs s (outLocs.zip outs)).fsBase = s.fsBase := by
  suffices ∀ (st : X86.State) (ups : List (X86Loc × Val)),
      (x86WriteLocs st ups).fsBase = st.fsBase from this s (outLocs.zip outs)
  intro st ups
  induction ups generalizing st with
  | nil => rfl
  | cons p rest ih =>
      change (x86WriteLocs (x86WriteOneLoc st p.1 p.2) rest).fsBase = st.fsBase
      rw [ih (x86WriteOneLoc st p.1 p.2), x86WriteOneLoc_preserves_tls]

/-! ## 2. Concrete x86-64 Effect Translation (`x86DivWOf`, `x86RawInputsEffs`) -/

theorem x86RawInputsEffs_ctSafe (id : RawId) (ins : List Val) :
    CtSafeEffects (x86RawInputsEffs id ins) := by
  unfold x86RawInputsEffs
  split
  · intro e he
    simp only [List.mem_singleton] at he
    subst he; rfl
  · intro e he
    simp only [List.mem_singleton] at he
    subst he; rfl

/-- Concrete `LeakEvent` → `List X86.Effect` translator for `x86L0Machine`. -/
@[expose] def x86TranslateLeak : LeakEvent → List X86.Effect :=
  defaultTranslateLeakEvent x86DivWOf x86RawInputsEffs

/-! ## 3. Concrete `L0Machine` Instantiation (`x86L0Machine`) -/

/-- Instantiate `ProofLib.V4.L1.L0Machine` directly on real `X86.State`, `X86.Instr`,
    `X86.ExecAtEff`, `X86.ctTraceOwn`, and `x86V4Arch`, maintaining fail-closed
    `AsmCore.ctTrace? tr = some tr` in `leakInv` under `LeakModel.traced`. -/
@[expose] def x86L0Machine (cfg : X86.RunCfg) :
    L0Machine X86.SepProp x86V4Arch X86.Instr where
  State := X86.State
  locDecEq := x86LocDecEq
  execAtEff := fun onExit pc =>
    X86.ExecAtEff cfg.prog onExit pc
  execAtEff_mono := fun _ hmono =>
    X86.ExecAtEff.mono hmono
  execAtEff_bupd := fun _ _ => X86.ExecAtEff.bupd
  stateOwn := fun s => X86.regsOwn (X86Regs.ofState s) ∗ X86.fsBaseOwn s.fsBase
  locTy := x86LocValTy
  readLoc := x86ReadLoc
  readLoc_ty := x86ReadLoc_ty
  writeLoc := x86WriteOneLoc
  readLoc_writeLoc_eq := x86ReadLoc_writeOneLoc_eq
  readLoc_writeLoc_ne := x86ReadLoc_writeOneLoc_ne
  spLoc := .gpr .rsp
  lrLoc? := none
  readSp := fun s => s.readReg64 .rsp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.fsBase
  ctTraceOwn := X86.ctTraceOwn
  ditOwn := fun _ _ => X86.pure True
  ditOwn_discarded_pers := fun _ => X86.sepPersistent_pure True
  leakInv := fun tr => X86.pure (AsmCore.ctTrace? tr = some tr)
  divWOf := x86DivWOf
  translateLeak := x86TranslateLeak
  leakInv_pc := fun pc tr => by
    change (X86.pure True ∗ X86.pure (AsmCore.ctTrace? tr = some tr)) ⊢
      |==> X86.pure (AsmCore.ctTrace? (tr ++ [.pc pc]) = some (tr ++ [.pc pc]))
    refine X86.pure_sepConj_elim_left fun _ => X86.pure_elim fun hTr => ?_
    exact X86.Entails.trans (X86.pure_intro (ctTrace?_append hTr (ctTrace?_pc pc)))
      (X86.bupd_intro _)
  leakInv_event := fun ev (tr : List X86.Effect) => by
    change (x86EmitLeak .traced ev ∗ X86.pure (AsmCore.ctTrace? tr = some tr)) ⊢
      |==> X86.pure (AsmCore.ctTrace? (tr ++ x86TranslateLeak ev) =
        some (tr ++ x86TranslateLeak ev))
    by_cases hPres : ev.preservesCT
    · refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim fun hTr => ?_)
      have hEv := ctTrace?_defaultTranslateLeakEvent x86DivWOf x86RawInputsEffs
        x86RawInputsEffs_ctSafe (ev := ev) hPres
      exact X86.Entails.trans (X86.pure_intro (ctTrace?_append hTr hEv)) (X86.bupd_intro _)
    · cases ev with
      | rawVarTime id =>
          simp only [x86EmitLeak]
          exact X86.pure_sepConj_elim_left False.elim
      | blockEntry _ | branch _ _ | switchArm _ _ | memRead _ _ | memWrite _ _
      | divOp _ _ _ _ | indTarget _ | rawInputs _ _ | syscallObs _ _ =>
          exact False.elim (hPres rfl)

/-! ## 4. Concrete `IslandMachineBridge` (`x86IslandMachine`) & Island Checker Witnesses -/

theorem x86Classify_outTys (insn : X86.Instr) (r : RawId) (inLocs outLocs : List X86Loc)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hCls : x86Classify insn = some (r, inLocs, outLocs))
    (hTbl : x86RawTable r = some (eff, timing, retTys)) :
    outLocs.map x86LocValTy = retTys := by
  unfold x86Classify at hCls
  split at hCls
  · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
    rcases hCls with ⟨rfl, rfl, rfl⟩
    simp only [x86RawTable, rawPxor, Option.some.injEq, Prod.mk.injEq] at hTbl
    rcases hTbl with ⟨_, _, rfl⟩; rfl
  · split at hCls
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      simp only [x86RawTable, rawBsf64, Option.some.injEq, Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, _, rfl⟩; rfl
    · cases hCls
  · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
    rcases hCls with ⟨rfl, rfl, rfl⟩
    simp only [x86RawTable, rawAddsd, Option.some.injEq, Prod.mk.injEq] at hTbl
    rcases hTbl with ⟨_, _, rfl⟩; rfl
  · cases hCls

theorem x86RawRel_tys (cfg : X86CallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : x86RawTable r = some (eff, timing, retTys))
    (hRel : x86RawRel cfg r ins outs) :
    outs.map Val.ty = retTys :=
  x86RawRel_tys_of_table cfg r ins outs eff timing retTys hTbl hRel

/-- Build `IslandMachineBridge` tying `x86L0Machine cfg` to `x86IslandSpec` with definitional
    `readLoc_eq := rfl` and `writeLocs_eq := rfl`, discharging all typing, table-agreement, and
    SP/TLS-preservation obligations once and for all. -/
def x86IslandMachine (cfg : X86.RunCfg)
    (step_wp :
      ∀ (lm : LeakModel) (ctx : X86.SepProp) (v4Cfg : X86CallCfg)
        (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
        (pc nextPc : BitVec 64) (insn : X86.Instr) (r : RawId) (inLocs outLocs : List X86Loc)
        (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
        (s : X86.State) (tr : List X86.Effect),
        x86IslandSpec.classify insn = some (r, inLocs, outLocs) →
        x86IslandSpec.table r = some (eff, timing, retTys) →
        (lm = .traced → timing ≠ .varTime) →
        (l1Ctx (x86L0Machine cfg) lm ctx ∗
          (x86L0Machine cfg).stateOwn s ∗
          ctTraceMode (x86L0Machine cfg) lm tr) ⊢
        (x86L0Machine cfg).wpAtEffAt onExit pc nextPc
          (∃ₛ s' : X86.State, ∃ₛ effs : List X86.Effect,
            ⌜x86IslandSpec.step v4Cfg insn s s' effs ∧
              (timing = .ditSafe → effs = [.pc pc]) ∧
              (timing = .leakInputs →
                effs = .pc pc :: x86TranslateLeak (.rawInputs r (inLocs.map (x86ReadLoc s))))⌝ ∗
            (x86L0Machine cfg).stateOwn s' ∗
            ctTraceMode (x86L0Machine cfg) lm (tr ++ effs))) :
    IslandMachineBridge (x86L0Machine cfg) x86IslandSpec where
  rawTable_eq := rfl
  rawRel_eq := rfl
  readLoc_eq := rfl
  writeLocs_eq := rfl
  classify_outTys := x86Classify_outTys
  rawRel_tys := x86RawRel_tys
  eligible_preserves_sp := x86WriteLocs_eligible_preserves_sp
  eligible_preserves_tls := x86WriteLocs_eligible_preserves_tls
  step_wp := fun lm ctx v4Cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr hCls hTbl hNotVarTime _ =>
    step_wp lm ctx v4Cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr hCls hTbl hNotVarTime

/-- `.ditSafe` / `.pureDet` `pxor xmm0, xmm1` passes `checkIsaIslandOp` in both `.erased` and
    `.traced` modes. -/
theorem x86IslandCheck_pxor_ditSafe (lm : LeakModel) :
    checkIsaIslandOp x86IslandSpec lm
      (.sseBitwise .pxor .xmm0 (.xmm .xmm1))
      (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1])
      (.isaRaw rawPxor [1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1]) [.xmm .xmm0]) := by
  cases lm <;> decide

/-- `.leakInputs` / `.pureUndef` `bsf rax, rdi` passes `checkIsaIslandOp` in both `.erased` and
    `.traced` modes. -/
theorem x86IslandCheck_bsf_leakInputs (lm : LeakModel) :
    checkIsaIslandOp x86IslandSpec lm
      (.bsf .Q64 .rax (.reg .rdi))
      (LocMap.ofParams [.gpr .rax, .gpr .rdi])
      (.isaRaw rawBsf64 [1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.gpr .rax, .gpr .rdi])
      [.gpr .rax, .flag .zf, .flag .cf, .flag .pf, .flag .af, .flag .sf, .flag .of]) := by
  cases lm <;> decide

/-- `.varTime` / `.pureDet` `addsd xmm0, xmm1` passes `checkIsaIslandOp` in `.erased` mode. -/
theorem x86IslandCheck_addsd_erased_ok :
    checkIsaIslandOp x86IslandSpec .erased
      (.sseFpBin .add .f64 .xmm0 (.xmm .xmm1))
      (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1])
      (.isaRaw rawAddsd [1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1]) [.xmm .xmm0]) := by
  decide

/-- `.varTime` / `.pureDet` `addsd xmm0, xmm1` is rejected (`none`) in `.traced` CT mode via
    `checkIsaIslandOp_rejects_varTime_traced`. -/
theorem x86IslandCheck_addsd_traced_rejected (locMap : LocMap X86Loc) (op : Op) :
    checkIsaIslandOp x86IslandSpec .traced
      (.sseFpBin .add .f64 .xmm0 (.xmm .xmm1)) locMap op = none :=
  checkIsaIslandOp_rejects_varTime_traced x86IslandSpec
    (r := rawAddsd) (inLocs := [.xmm .xmm0, .xmm .xmm1]) (outLocs := [.xmm .xmm0])
    (eff := .pureDet) (retTys := [.v128]) rfl rfl locMap op

/-- End-to-end `checkIsaIslandOp_sound` instantiation on real `pxor xmm0, xmm1` under any
    static leak model (e.g. `LeakModel.erased`). -/
theorem x86IslandSound_pxor_ditSafe (cfg : X86.RunCfg)
    (B : IslandMachineBridge (x86L0Machine cfg) x86IslandSpec)
    (lm : LeakModel) [StaticLeakModel x86V4Arch lm] (ctx : X86.SepProp) (envCtx : X86EnvCtx)
    (v4Cfg : X86CallCfg)
    (cc : CallConv X86Loc) (fs : FrameState X86Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc nextPc : BitVec 64) (env : List Val) (tr : List X86.Effect)
    (s : X86.State) (k : List Val → X86.SepProp)
    (hPres : cc.preservedLocs = x86PreservedLocs)
    (hCond : B.stepCond lm ctx v4Cfg pc nextPc (.sseBitwise .pxor .xmm0 (.xmm .xmm1)) s) :
    (l1Ctx (x86L0Machine cfg) lm ctx ∗
      L1StepRel (x86L0Machine cfg) lm v4Cfg cc fs
        (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1])
        (PreservedMap.allInReg (.gpr .rsp) cc) .inReg env tr s ∗
      wpOp x86V4Arch lm envCtx v4Cfg fs.ab onExit (.isaRaw rawPxor [1, 0]) env k) ⊢
    (x86L0Machine cfg).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : X86.State, ∃ₛ env' : List Val, ∃ₛ tr' : List X86.Effect,
        L1StepRel (x86L0Machine cfg) lm v4Cfg cc fs
          (LocMap.pushLocs (LocMap.ofParams [.xmm .xmm0, .xmm .xmm1]) [.xmm .xmm0])
          (PreservedMap.allInReg (.gpr .rsp) cc) .inReg env' tr' s' ∗
        k env') :=
  checkIsaIslandOp_sound (x86L0Machine cfg) x86IslandSpec B lm ctx envCtx v4Cfg cc fs onExit
    pc nextPc (.sseBitwise .pxor .xmm0 (.xmm .xmm1)) _ _
    (PreservedMap.allInReg (.gpr .rsp) cc) .inReg (.isaRaw rawPxor [1, 0]) env tr s k
    (x86IslandCheck_pxor_ditSafe lm)
    (by
      intro r inLocs outLocs hCls
      simp only [x86IslandSpec, x86Classify] at hCls
      cases hCls
      refine ⟨?_, by cases hSlot : cc.callerReturnSlot <;> simp [retAddrDisjoint, x86L0Machine, hSlot]⟩
      simp only [PreservedMap.allInReg, hPres]
      rfl)
    hCond

/-! ## 5. Lifting `X86.ReachesEff` into `L0Machine.wpAtEff` -/

/-- Lift any effect-tracked `X86.ReachesEff` derivation directly into `(x86L0Machine cfg).wpAtEff`. -/
theorem reachesEff_to_wpAtEff (cfg : X86.RunCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    {pc : BitVec 64} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : X86.ReachesEff cfg.prog onExit pc P post) :
    P ⊢ (x86L0Machine cfg).wpAtEff onExit pc post :=
  X86.sepImp_intro (X86.ReachesEff.iff_execAtEff.mp h)

end ProofLib.X86.V4
