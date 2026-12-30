/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesortHelpers

import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-!
# Placement Environment, Stack-Frame Helpers & Sequential Branch for `par_mergesort`

Defines the placement-generic `ParMergesortEnv` and `ParMergesortCode rt env` parametrized
abstractly over `rt : MiniThreadRTIface Extra addrs`, together with stack/arg-struct helpers,
the copy loop, shared merge+epilogue (`+0x110..+0x150`), and sequential branch (`+0xec..+0x110`).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
open Iris Iris.BI

/-! ## 1. Placement Environment & Machine-Code Layouts -/

/-- Placement-generic addresses and relocated instruction words for `par_mergesort` and
    `par_sort_worker` (independent of any concrete `MiniThreadRT` implementation). -/
public structure ParMergesortEnv where
  workerPc : BitVec 64
  parSortPc : BitVec 64
  sortPc : BitVec 64
  mergePc : BitVec 64
  wgInitPc : BitVec 64
  wgAddPc : BitVec 64
  wgDonePc : BitVec 64
  wgWaitPc : BitVec 64
  spawnPc : BitVec 64
  gWgs : BitVec 64
  gArgs : BitVec 64
  gStacks : BitVec 64
  wWorkerCall : BitVec 32
  wWorkerDone : BitVec 32
  wAdrpWgs : BitVec 32
  wAddWgs : BitVec 32
  wBlWgInit : BitVec 32
  wBlWgAdd : BitVec 32
  wAdrpArgs : BitVec 32
  wAddArgs : BitVec 32
  wAdrpStacks : BitVec 32
  wAddStacks : BitVec 32
  wAdrpWorker : BitVec 32
  wAddWorker : BitVec 32
  wBlSpawn : BitVec 32
  wBlSelf : BitVec 32
  wBlWgWait : BitVec 32
  wBlSort1 : BitVec 32
  wBlSort2 : BitVec 32
  wBlMerge : BitVec 32

/-- Exact 9 linked machine words of `par_sort_worker`. -/
@[expose] public def parSortWorkerWords (env : ParMergesortEnv) : List (BitVec 32) :=
  [ 0xa9bf4ffe#32, 0xaa0003f3#32, 0xf9400000#32, 0xa9408a61#32,
    0x29431263#32, env.wWorkerCall, 0xf9401260#32, 0xa8c14ffe#32,
    env.wWorkerDone ]

/-- Exact 85 linked machine words of `par_mergesort`. -/
@[expose] public def parMergesortWords (env : ParMergesortEnv) : List (BitVec 32) :=
  [ 0xf100085f#32, 0x54000a63#32, 0xa9ba7bfd#32, 0xa90457f6#32,
    0xd341fc56#32, 0xaa0003f5#32, 0xa9035ff8#32, 0xf101005f#32,
    0x8b160c17#32, 0xa9054ff4#32, 0xaa0203f3#32, 0xaa0103f4#32,
    0xa9016ffc#32, 0xa90267fa#32, 0x540005a3#32, 0x2a0303f9#32,
    0x71000c7f#32, 0x54000548#32, 0x52800068#32, 0x52800029#32,
    0x2a0403f8#32, 0x4b190108#32, 0x2a0403fd#32, 0x1ac8213c#32,
    env.wAdrpWgs,  env.wAddWgs,   0x8b24491a#32, 0xaa1a03e0#32,
    env.wBlWgInit, 0xaa1a03e0#32, 0x52800021#32, env.wBlWgAdd,
    0x52800508#32, env.wAdrpArgs, env.wAddArgs,  0x9ba82701#32,
    env.wAdrpStacks, env.wAddStacks, 0x8b1d3529#32, 0x1100073b#32,
    0x11000708#32, env.wAdrpWorker, env.wAddWorker, 0x91400922#32,
    0xa9005035#32, 0xf9000836#32, 0x2903203b#32, 0xf900103a#32,
    env.wBlSpawn,  0x8b160e81#32, 0xcb160262#32, 0x0b180384#32,
    0xaa1703e0#32, 0x2a1b03e3#32, 0xcb160279#32, env.wBlSelf,
    0xaa1a03e0#32, env.wBlWgWait, 0x1400000a#32, 0xaa1503e0#32,
    0xaa1403e1#32, 0xaa1603e2#32, env.wBlSort1,  0x8b160e81#32,
    0xcb160262#32, 0xaa1703e0#32, 0xcb160279#32, env.wBlSort2,
    0xaa1403e0#32, 0xaa1503e1#32, 0xaa1603e2#32, 0xaa1703e3#32,
    0xaa1903e4#32, env.wBlMerge,  0xf8408688#32, 0xf1000673#32,
    0xf80086a8#32, 0x54ffffa1#32, 0xa9454ff4#32, 0xa94457f6#32,
    0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xa8c67bfd#32,
    0xd65f03c0#32 ]

/-- Either unrelaxed `ADRP + ADD` or `ld.lld`-relaxed `NOP + ADR` loading `target` into `rd`
    across instruction pair `(w0, w1)` at `(pc, pc + 4)`. -/
@[expose] public def AdrPairAt (pc : BitVec 64) (w0 w1 : BitVec 32) (rd : Reg) (target : BitVec 64) :
    Prop :=
  (∃ (imm : BitVec 64) (lo : BitVec 12),
    Arm64.decode w0 = some (.adr true rd imm) ∧
    Arm64.decode w1 = some (.addSubImm .W64 .ADD rd rd lo false) ∧
    ((pc &&& 0xfffffffffffff000#64) + imm) + lo.zeroExtend 64 = target) ∨
  (Arm64.decode w0 = some .nop ∧
   ∃ (imm : BitVec 64),
    Arm64.decode w1 = some (.adr false rd imm) ∧
    (pc + 4#64) + imm = target)

/-- Step a 2-instruction `AdrPairAt` sequence (`ADRP + ADD` or `NOP + ADR`) in `wpStop`. -/
public theorem wpStop_adrPair {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat) (w0 w1 : BitVec 32)
    (rd : Reg) (target : BitVec 64) (rb : MachineRegs)
    (halign : base.toNat % 4 = 0)
    (hw0 : ws[idx]? = some w0) (hw1 : ws[idx + 1]? = some w1)
    (hpair : AdrPairAt (base + BitVec.ofNat 64 (4 * idx)) w0 w1 rd target)
    (hreadWr : ∀ (v : BitVec 64), (rb.writeReg64 rd v).readReg64 rd = v)
    (hwrWr : ∀ (v1 v2 : BitVec 64), (rb.writeReg64 rd v1).writeReg64 rd v2 = rb.writeReg64 rd v2) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗
            wpStop prog stop tid E (base + BitVec.ofNat 64 (4 * (idx + 2))))) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 (4 * idx)) := by
  have hpc1 : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hpc2 : base + BitVec.ofNat 64 (4 * (idx + 1)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  rcases hpair with ⟨imm, lo, hd0, hd1, haddr⟩ | ⟨hd0, imm, hd1, haddr⟩
  · let page := ((base + BitVec.ofNat 64 (4 * idx)) &&& 0xfffffffffffff000#64) + imm
    have hev0 : evalPureWord? (base + BitVec.ofNat 64 (4 * idx)) w0 rb =
        some (base + BitVec.ofNat 64 (4 * (idx + 1)), rb.writeReg64 rd page) := by
      dsimp only [evalPureWord?]; rw [hd0]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAdrPure, page, hpc1]
    have hev1 : evalPureWord? (base + BitVec.ofNat 64 (4 * (idx + 1))) w1 (rb.writeReg64 rd page) =
        some (base + BitVec.ofNat 64 (4 * (idx + 2)), rb.writeReg64 rd target) := by
      dsimp only [evalPureWord?]; rw [hd1]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
        AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.readReg,
        MachineRegs.writeReg, hreadWr, hwrWr, page, haddr, hpc2]
    mt_apply (wpStop_pure_at base ws idx rb (mod4_add halign (by rw [BitVec.toNat_ofNat]; omega)) hw0 hev0)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (wpStop_pure_at base ws (idx + 1) (rb.writeReg64 rd page)
      (mod4_add halign (by rw [BitVec.toNat_ofNat]; omega)) hw1 hev1)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hK
  · have hev0 : evalPureWord? (base + BitVec.ofNat 64 (4 * idx)) w0 rb =
        some (base + BitVec.ofNat 64 (4 * (idx + 1)), rb) := by
      dsimp only [evalPureWord?]; rw [hd0]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, hpc1]
    have hev1 : evalPureWord? (base + BitVec.ofNat 64 (4 * (idx + 1))) w1 rb =
        some (base + BitVec.ofNat 64 (4 * (idx + 2)), rb.writeReg64 rd target) := by
      dsimp only [evalPureWord?]; rw [hd1]
      rw [hpc1] at haddr
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAdrPure, haddr, hpc2]
    mt_apply (wpStop_pure_at base ws idx rb (mod4_add halign (by rw [BitVec.toNat_ofNat]; omega)) hw0 hev0)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (wpStop_pure_at base ws (idx + 1) rb
      (mod4_add halign (by rw [BitVec.toNat_ofNat]; omega)) hw1 hev1)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hK

/-- Validity obligations for a `ParMergesortEnv` against an abstract `addrs : MtRuntimeAddrs`. -/
public structure ParMergesortEnv.Valid (addrs : MtRuntimeAddrs) (env : ParMergesortEnv) : Prop where
  hWorkerAl : env.workerPc.toNat % 4 = 0
  hParSortAl : env.parSortPc.toNat % 4 = 0
  hSortAddr : addrs.sortU64Addr = some env.sortPc
  hMergeAddr : addrs.mergeU64Addr = some env.mergePc
  hWgInitAddr : addrs.wgInitAddr = some env.wgInitPc
  hWgAddAddr : addrs.wgAddAddr = some env.wgAddPc
  hWgDoneAddr : addrs.wgDoneAddr = some env.wgDonePc
  hWgWaitAddr : addrs.wgWaitAddr = some env.wgWaitPc
  hSpawnAddr : addrs.spawnAddr = env.spawnPc
  hWgsAl : env.gWgs.toNat % 4 = 0
  hWgsVa : env.gWgs.toNat + 60 ≤ USER_VA_LIMIT
  hStacksAl : env.gStacks.toNat % 16 = 0
  hStacksLo : 16 ≤ env.gStacks.toNat
  hStacksVa : env.gStacks.toNat + 122880 ≤ USER_VA_LIMIT
  hDecWorkerCall : Arm64.decode env.wWorkerCall = some (.bl (env.parSortPc - (env.workerPc + 0x14#64)))
  hDecWorkerDone : Arm64.decode env.wWorkerDone = some (.b (env.wgDonePc - (env.workerPc + 0x20#64)))
  hDecBlWgInit : Arm64.decode env.wBlWgInit = some (.bl (env.wgInitPc - (env.parSortPc + 0x70#64)))
  hDecBlWgAdd : Arm64.decode env.wBlWgAdd = some (.bl (env.wgAddPc - (env.parSortPc + 0x7c#64)))
  hDecBlSpawn : Arm64.decode env.wBlSpawn = some (.bl (env.spawnPc - (env.parSortPc + 0xc0#64)))
  hDecBlSelf : Arm64.decode env.wBlSelf = some (.bl (env.parSortPc - (env.parSortPc + 0xdc#64)))
  hDecBlWgWait : Arm64.decode env.wBlWgWait = some (.bl (env.wgWaitPc - (env.parSortPc + 0xe4#64)))
  hDecBlSort1 : Arm64.decode env.wBlSort1 = some (.bl (env.sortPc - (env.parSortPc + 0xf8#64)))
  hDecBlSort2 : Arm64.decode env.wBlSort2 = some (.bl (env.sortPc - (env.parSortPc + 0x10c#64)))
  hDecBlMerge : Arm64.decode env.wBlMerge = some (.bl (env.mergePc - (env.parSortPc + 0x124#64)))
  hAdrpWgs : AdrPairAt (env.parSortPc + 0x60#64) env.wAdrpWgs env.wAddWgs .x8 env.gWgs
  hAdrpArgs : AdrPairAt (env.parSortPc + 0x84#64) env.wAdrpArgs env.wAddArgs .x9 env.gArgs
  hAdrpStacks : AdrPairAt (env.parSortPc + 0x90#64) env.wAdrpStacks env.wAddStacks .x9 env.gStacks
  hAdrpWorker : AdrPairAt (env.parSortPc + 0xa4#64) env.wAdrpWorker env.wAddWorker .x0 env.workerPc

/-- Persistent code bundle for `par_mergesort`, `par_sort_worker`, and abstract `rt.RuntimeCode`. -/
public def ParMergesortCode {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) : MtIPropFor Extra :=
  iprop(codeWords env.workerPc (parSortWorkerWords env) ∗
        codeWords env.parSortPc (parMergesortWords env) ∗
        rt.RuntimeCode)

public theorem parMergesortCode_eq {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) :
    ParMergesortCode rt env =
      iprop(codeWords env.workerPc (parSortWorkerWords env) ∗
            codeWords env.parSortPc (parMergesortWords env) ∗
            rt.RuntimeCode) := by unfold ParMergesortCode; rfl

public theorem parMergesortCode_intro {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) :
    iprop(codeWords (Extra := Extra) env.workerPc (parSortWorkerWords env) ∗
          codeWords env.parSortPc (parMergesortWords env) ∗
          rt.RuntimeCode) ⊢
      ParMergesortCode rt env := by
  unfold ParMergesortCode; exact entails_refl

public instance instPersistentParMergesortCode {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) :
    Persistent (ParMergesortCode rt env) := by
  unfold ParMergesortCode; infer_instance

/-! ## 2. Stack-Frame, Argument-Struct & Pure-Step Helpers -/

public def frame96 {Extra : Nat → Iris.GFunctor} (sp : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 sp (.own 1) v0 ∗ ptsTo64 (sp + 8#64) (.own 1) v1 ∗
        ptsTo64 (sp + 0x10#64) (.own 1) v2 ∗ ptsTo64 (sp + 0x18#64) (.own 1) v3 ∗
        ptsTo64 (sp + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp + 0x28#64) (.own 1) v5 ∗
        ptsTo64 (sp + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp + 0x38#64) (.own 1) v7 ∗
        ptsTo64 (sp + 0x40#64) (.own 1) v8 ∗ ptsTo64 (sp + 0x48#64) (.own 1) v9 ∗
        ptsTo64 (sp + 0x50#64) (.own 1) v10 ∗ ptsTo64 (sp + 0x58#64) (.own 1) v11)

public theorem frame96_eq {Extra : Nat → Iris.GFunctor} (sp : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) :
    frame96 (Extra := Extra) sp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 =
      iprop(ptsTo64 sp (.own 1) v0 ∗ ptsTo64 (sp + 8#64) (.own 1) v1 ∗
            ptsTo64 (sp + 0x10#64) (.own 1) v2 ∗ ptsTo64 (sp + 0x18#64) (.own 1) v3 ∗
            ptsTo64 (sp + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp + 0x28#64) (.own 1) v5 ∗
            ptsTo64 (sp + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp + 0x38#64) (.own 1) v7 ∗
            ptsTo64 (sp + 0x40#64) (.own 1) v8 ∗ ptsTo64 (sp + 0x48#64) (.own 1) v9 ∗
            ptsTo64 (sp + 0x50#64) (.own 1) v10 ∗ ptsTo64 (sp + 0x58#64) (.own 1) v11) := by
  unfold frame96; rfl

public theorem pcr_x23 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x23 = a.x23 := h.2.2.2.2.1
public theorem pcr_x24 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x24 = a.x24 := h.2.2.2.2.2.1
public theorem pcr_x25 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x25 = a.x25 := h.2.2.2.2.2.2.1
public theorem pcr_x26 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x26 = a.x26 := h.2.2.2.2.2.2.2.1
public theorem pcr_x27 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x27 = a.x27 := h.2.2.2.2.2.2.2.2.1
public theorem pcr_x28 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x28 = a.x28 := h.2.2.2.2.2.2.2.2.2.1
public theorem pcr_x29 {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x29 = a.x29 := h.2.2.2.2.2.2.2.2.2.2.1

private theorem bv_add_eq {p a b c : BitVec 64} (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_bl_target (base off tgt : BitVec 64) :
    base + off + (tgt - (base + off)) = tgt := by
  rw [BitVec.add_comm (base + off), BitVec.sub_add_cancel]

private theorem mod16_sub_const {x c : BitVec 64}
    (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) : (x - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem evalPureWord_mov64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : rb.readReg64 rm = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, readReg64_xzr, hrm, Nat.zero_mod, BitVec.shiftLeft_zero,
    BitVec.zero_or, Bool.false_eq_true, hpc]

private theorem evalPureWord_addShift64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {sh : Nat} {rb : MachineRegs} (vn vm : BitVec 64) (hsh : sh < 64)
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL sh))
    (hrn : rb.readReg64 rn = vn) (hrm : rb.readReg64 rm = vm) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (vn + (vm <<< sh))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, hrn, hrm, Nat.mod_eq_of_lt hsh, hpc]

private theorem evalPureWord_subShift64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (vn vm : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUB rd rn rm .LSL 0))
    (hrn : rb.readReg64 rn = vn) (hrm : rb.readReg64 rm = vm) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (vn - vm)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, hrn, hrm, Nat.zero_mod, BitVec.shiftLeft_zero, hpc]

private theorem evalPureWord_subsImm64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} {vn : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS rd rn imm false))
    (hrn : rb.readReg64 rn = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', (rb.writeReg64 rd (vn - imm.zeroExtend 64)).setPState
      (AtomSep.subPState vn (imm.zeroExtend 64))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W64, writeReg_W64, hrn, hpc]

private theorem evalPureWord_bl {pc pc' imm tgt : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bl imm))
    (htgt : pc + imm = tgt) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (tgt, rb.writeReg64 .x30 pc') := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, htgt, hpc]

private theorem evalPureWord_ret {pc : BitVec 64} (tgt : BitVec 64) {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.ret .x30)) (hx30 : rb.readReg64 .x30 = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hx30]

private theorem evalPureWord_bCond_false {pc pc' imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = false) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, Bool.false_eq_true, hpc]

private theorem evalPureWord_bCond_true {pc tgt imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = true) (htgt : pc + imm = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, htgt]

private theorem entails_cut_pure {Extra : Nat → Iris.GFunctor} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q := by
  mt_start as hK; mt_apply hK; mt_pure; exact h

local macro "pm_pure" hCode:ident hEr:ident hR:ident idx:term:max hev:term:max : tactic => do
  let halignId := Lean.mkIdent `halign
  let envId := Lean.mkIdent `env
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_pure_at ($envId).parSortPc (parMergesortWords $envId) $idx _ (mod4_add $halignId (by decide)) rfl $hev)
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

public theorem ptsToBytes_to_frame16 {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    ptsToBytes (Extra := Extra) sp (.own 1) bs ⊢
      iprop(∃ v0 v1 : BitVec 64, ptsTo64 sp (.own 1) v0 ∗ ptsTo64 (sp + 8#64) (.own 1) v1) := by
  rw [ptsToBytes_split_ptsTo64 sp (.own 1) bs (by omega) (by omega),
      ptsToBytes_split_ptsTo64 (sp + 8#64) (.own 1) (bs.drop 8) (by simp [hlen]) (by simp [hlen]),
      show (bs.drop 8).drop 8 = [] by rw [List.eq_nil_iff_length_eq_zero]; simp [hlen],
      ptsToBytes_nil]
  mt_start as ⟨h0, ⟨h1, _⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0); mt_exists (Arm64.word64OfBytesLE (bs.drop 8) 0)
  mt_splitl [h0]; · mt_exact h0
  mt_exact h1

public theorem ptsToBytes_to_arg40 {Extra : Nat → Iris.GFunctor}
    (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 40) :
    ptsToBytes (Extra := Extra) p (.own 1) bs ⊢
      iprop(∃ (v0 v1 v2 v5 : BitVec 64) (v3 v4 : BitVec 32),
        ptsTo64 p (.own 1) v0 ∗ ptsTo64 (p + 8#64) (.own 1) v1 ∗
        ptsTo64 (p + 0x10#64) (.own 1) v2 ∗ ptsTo32 (p + 0x18#64) (.own 1) v3 ∗
        ptsTo32 (p + 0x1c#64) (.own 1) v4 ∗ ptsTo64 (p + 0x20#64) (.own 1) v5) := by
  rw [ptsToBytes_split_ptsTo64 p (.own 1) bs (by omega) (by omega),
      ptsToBytes_split_ptsTo64 (p + 8#64) (.own 1) _ (by simp [hlen]) (by simp [hlen]),
      bv_add_eq (a := 8#64) (b := 8#64) (c := 0x10#64) rfl,
      ptsToBytes_split_ptsTo64 (p + 0x10#64) (.own 1) _ (by simp [hlen]) (by simp [hlen]),
      bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl,
      ptsToBytes_split_ptsTo32 (p + 0x18#64) (.own 1) _ (by simp [hlen]) (by simp [hlen]),
      bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl,
      ptsToBytes_split_ptsTo32 (p + 0x1c#64) (.own 1) _ (by simp [hlen]) (by simp [hlen]),
      bv_add_eq (a := 0x1c#64) (b := 4#64) (c := 0x20#64) rfl,
      ptsToBytes_split_ptsTo64 (p + 0x20#64) (.own 1) _ (by simp [hlen]) (by simp [hlen]),
      show (((((bs.drop 8).drop 8).drop 8).drop 4).drop 4).drop 8 = [] by
        rw [List.eq_nil_iff_length_eq_zero]; simp [hlen],
      ptsToBytes_nil]
  mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, _⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0)
  mt_exists (Arm64.word64OfBytesLE (bs.drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE ((bs.drop 8).drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE (((((bs.drop 8).drop 8).drop 8).drop 4).drop 4) 0)
  mt_exists (Arm64.word32OfBytesLE (((bs.drop 8).drop 8).drop 8) 0)
  mt_exists (Arm64.word32OfBytesLE ((((bs.drop 8).drop 8).drop 8).drop 4) 0)
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · mt_exact h3
  mt_splitl [h4]; · mt_exact h4
  mt_exact h5

public theorem ptsToBytes_to_frame96 {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 96) :
    ptsToBytes (Extra := Extra) sp (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64,
        frame96 sp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) := by
  have h1 := ptsToBytes_split_at (Extra := Extra) sp (.own 1) bs 48 (by omega) (by omega)
  rw [h1, show sp + BitVec.ofNat 64 48 = sp + 0x30#64 from rfl]
  have hlo : (bs.take 48).length = 48 := by simp [hlen]
  have hhi : (bs.drop 48).length = 48 := by simp [hlen]
  have hhalf : ∀ (q : BitVec 64) (cs : List (BitVec 8)), cs.length = 48 →
      ptsToBytes (Extra := Extra) q (.own 1) cs ⊢
        iprop(∃ a0 a1 a2 a3 a4 a5 : BitVec 64,
          ptsTo64 q (.own 1) a0 ∗ ptsTo64 (q + 8#64) (.own 1) a1 ∗
          ptsTo64 (q + 0x10#64) (.own 1) a2 ∗ ptsTo64 (q + 0x18#64) (.own 1) a3 ∗
          ptsTo64 (q + 0x20#64) (.own 1) a4 ∗ ptsTo64 (q + 0x28#64) (.own 1) a5) := by
    intro q cs hcs
    rw [ptsToBytes_split_ptsTo64 q (.own 1) cs (by omega) (by omega),
        ptsToBytes_split_ptsTo64 (q + 8#64) (.own 1) _ (by simp [hcs]) (by simp [hcs]),
        bv_add_eq (a := 8#64) (b := 8#64) (c := 0x10#64) rfl,
        ptsToBytes_split_ptsTo64 (q + 0x10#64) (.own 1) _ (by simp [hcs]) (by simp [hcs]),
        bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl,
        ptsToBytes_split_ptsTo64 (q + 0x18#64) (.own 1) _ (by simp [hcs]) (by simp [hcs]),
        bv_add_eq (a := 0x18#64) (b := 8#64) (c := 0x20#64) rfl,
        ptsToBytes_split_ptsTo64 (q + 0x20#64) (.own 1) _ (by simp [hcs]) (by simp [hcs]),
        bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl,
        ptsToBytes_split_ptsTo64 (q + 0x28#64) (.own 1) _ (by simp [hcs]) (by simp [hcs]),
        show (((((cs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8 = [] by
          rw [List.eq_nil_iff_length_eq_zero]; simp [hcs],
        ptsToBytes_nil]
    mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, _⟩⟩⟩⟩⟩⟩
    mt_exists (Arm64.word64OfBytesLE cs 0)
    mt_exists (Arm64.word64OfBytesLE (cs.drop 8) 0)
    mt_exists (Arm64.word64OfBytesLE ((cs.drop 8).drop 8) 0)
    mt_exists (Arm64.word64OfBytesLE (((cs.drop 8).drop 8).drop 8) 0)
    mt_exists (Arm64.word64OfBytesLE ((((cs.drop 8).drop 8).drop 8).drop 8) 0)
    mt_exists (Arm64.word64OfBytesLE (((((cs.drop 8).drop 8).drop 8).drop 8).drop 8) 0)
    mt_splitl [h0]; · mt_exact h0
    mt_splitl [h1]; · mt_exact h1
    mt_splitl [h2]; · mt_exact h2
    mt_splitl [h3]; · mt_exact h3
    mt_splitl [h4]; · mt_exact h4
    mt_exact h5
  mt_start as ⟨hL, hR⟩
  mt_apply (entails_cut (hhalf sp _ hlo)); mt_splitl [hL]; · mt_exact hL
  · mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (hhalf (sp + 0x30#64) _ hhi)); mt_splitl [hR]; · mt_exact hR
    · mt_intro ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨%v10, ⟨%v11, ⟨h6, ⟨h7, ⟨h8, ⟨h9, ⟨h10, h11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_exists v0; mt_exists v1; mt_exists v2; mt_exists v3; mt_exists v4; mt_exists v5
      mt_exists v6; mt_exists v7; mt_exists v8; mt_exists v9; mt_exists v10; mt_exists v11
      unfold frame96
      rw [bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl,
          bv_add_eq (a := 0x30#64) (b := 0x10#64) (c := 0x40#64) rfl,
          bv_add_eq (a := 0x30#64) (b := 0x18#64) (c := 0x48#64) rfl,
          bv_add_eq (a := 0x30#64) (b := 0x20#64) (c := 0x50#64) rfl,
          bv_add_eq (a := 0x30#64) (b := 0x28#64) (c := 0x58#64) rfl]
      mt_splitl [h0]; · mt_exact h0
      mt_splitl [h1]; · mt_exact h1
      mt_splitl [h2]; · mt_exact h2
      mt_splitl [h3]; · mt_exact h3
      mt_splitl [h4]; · mt_exact h4
      mt_splitl [h5]; · mt_exact h5
      mt_splitl [h6]; · mt_exact h6
      mt_splitl [h7]; · mt_exact h7
      mt_splitl [h8]; · mt_exact h8
      mt_splitl [h9]; · mt_exact h9
      mt_splitl [h10]; · mt_exact h10
      mt_exact h11

public theorem frame96_to_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) :
    frame96 (Extra := Extra) sp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ⊢
      iprop(∃ bs : List (BitVec 8), ⌜bs.length = 96⌝ ∗ ptsToBytes sp (.own 1) bs) := by
  let xs : List (BitVec 64) := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  have hlen : (u64ArrayBytes xs).length = 96 := by rw [u64ArrayBytes_length]; rfl
  have heq : frame96 (Extra := Extra) sp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 =
      ptsToBytes sp (.own 1) (u64ArrayBytes xs) := by
    rw [← ptsToU64s_eq_ptsToBytes]
    dsimp only [xs, frame96]
    rw [ptsToU64s_cons _ (.own 1) v0 _ (by simp),
        ptsToU64s_cons _ (.own 1) v1 _ (by simp),
        ptsToU64s_cons _ (.own 1) v2 _ (by simp),
        ptsToU64s_cons _ (.own 1) v3 _ (by simp),
        ptsToU64s_cons _ (.own 1) v4 _ (by simp),
        ptsToU64s_cons _ (.own 1) v5 _ (by simp),
        ptsToU64s_cons _ (.own 1) v6 _ (by simp),
        ptsToU64s_cons _ (.own 1) v7 _ (by simp),
        ptsToU64s_cons _ (.own 1) v8 _ (by simp),
        ptsToU64s_cons _ (.own 1) v9 _ (by simp),
        ptsToU64s_cons _ (.own 1) v10 _ (by simp),
        ptsToU64s_singleton,
        bv_add_eq (a := 8#64) (b := 8#64) (c := 0x10#64) rfl,
        bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl,
        bv_add_eq (a := 0x18#64) (b := 8#64) (c := 0x20#64) rfl,
        bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl,
        bv_add_eq (a := 0x28#64) (b := 8#64) (c := 0x30#64) rfl,
        bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl,
        bv_add_eq (a := 0x38#64) (b := 8#64) (c := 0x40#64) rfl,
        bv_add_eq (a := 0x40#64) (b := 8#64) (c := 0x48#64) rfl,
        bv_add_eq (a := 0x48#64) (b := 8#64) (c := 0x50#64) rfl,
        bv_add_eq (a := 0x50#64) (b := 8#64) (c := 0x58#64) rfl]
  rw [heq]
  mt_start as hB; mt_exists (u64ArrayBytes xs); mt_splitl []; · mt_pure; exact hlen
  · mt_exact hB

public theorem sortU64_eq_merge {xs : List (BitVec 64)} (h2 : 2 ≤ xs.length) :
    sortU64 xs = mergeU64 (sortU64 (xs.take (xs.length / 2))) (sortU64 (xs.drop (xs.length / 2))) := by
  conv => lhs; unfold sortU64
  simp [show ¬ xs.length ≤ 1 by omega]

public theorem lsr1_ofNat64 {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) :
    Arm64.evalBitfield .W64 .UBFM x (BitVec.ofNat 64 n) 1 63 = BitVec.ofNat 64 (n / 2) := by
  dsimp only [Arm64.evalBitfield]
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && 63 % 64 + 1 == 64) = true := by decide
  simp only [hcond, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

public theorem setWidth64_ofNat32 {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

public theorem setWidth64_add1_ofNat32 {k : Nat} (hk : k + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k + 1#32) = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]

public theorem shl3_ofNat64 {k : Nat} (hk : 8 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
  omega

public theorem shl13_ofNat64 {slot : Nat} (hs : slot < 15) :
    (BitVec.ofNat 64 slot) <<< 13 = BitVec.ofNat 64 (8192 * slot) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : slot < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8192 * slot < 2 ^ 64)]
  omega

public theorem lslv_w32_pow {depth : Nat} (hd : depth < 4) :
    BitVec.setWidth 64 (Arm64.shift32 1#32 .LSL ((4294967296 - depth % 4294967296 + 3) % 4294967296)) =
      BitVec.ofNat 64 (2 ^ (3 - depth)) := by
  have hc : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

public theorem uxtw2_ofNat64 {slot : Nat} (hs : slot < 15) :
    Arm64.extendVal .W64 (BitVec.ofNat 64 slot) .UXTW 2 = BitVec.ofNat 64 (4 * slot) := by
  unfold Arm64.extendVal
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : slot < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : slot < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 4 * slot < 2 ^ 64)]
  omega

public theorem umaddl_40 {slot : Nat} (hs : slot < 15) :
    BitVec.setWidth 64 (BitVec.ofNat 32 slot) * 40#64 = BitVec.ofNat 64 (40 * slot) := by
  rw [setWidth64_ofNat32 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : slot < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 40 * slot < 2 ^ 64)]
  omega

public theorem sub_mid_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 (n - n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - n / 2 < 2 ^ 64)]
  omega

/-! ## 3. Copy Loop & Shared Merge + Epilogue (`+0x110 .. +0x150`) -/

private theorem par_mergesort_copy_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {env : ParMergesortEnv}
    (halign : env.parSortPc.toNat % 4 = 0) :
    ∀ (src dstOld : List (BitVec 64)) (srcP dstP : BitVec 64) (rb : MachineRegs) (r : ExclRes),
      src ≠ [] → src.length = dstOld.length → 8 * src.length < 2 ^ 64 →
      rb.x19 = BitVec.ofNat 64 src.length → rb.x20 = srcP → rb.x21 = dstP →
      iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64s srcP (.own 1) src ∗ ptsToU64s dstP (.own 1) dstOld ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rb.sp ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64s srcP (.own 1) src -∗ ptsToU64s dstP (.own 1) src -∗
              wpStop Program.pureMem stop tid E (env.parSortPc + 0x138#64))) ⊢
        wpStop Program.pureMem stop tid E (env.parSortPc + 0x128#64) := by
  intro src; induction src with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro dstOld srcP dstP rb r _ hlen hbound hx19 hx20 hx21
    cases dstOld with
    | nil => simp at hlen
    | cons dOld dRest =>
      have htlen : rest.length = dRest.length := by simp at hlen; exact hlen
      mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hSrcAll, ⟨hDstAll, hK⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons srcP (.own 1) x rest (by simp at hbound ⊢; omega))))
      mt_splitl [hSrcAll]; · mt_exact hSrcAll
      mt_intro ⟨hS0, hST⟩
      mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons dstP (.own 1) dOld dRest (by simp at hbound hlen ⊢; omega))))
      mt_splitl [hDstAll]; · mt_exact hDstAll
      mt_intro ⟨hD0, hDT⟩
      mt_apply (wpStop_step_one (wpOneStep_ldr64_postIdx (ea := srcP) (v := x) (dq := .own 1) (rb := rb)
        (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xf8408688#32 = some (.ldr .W64 .W64 false .x8 (.PostIndex .x20 8#64)))
        (by intro h; cases h) (by rw [readReg64_x20, hx20])))
      mt_splitl [hR, hS0]
      · mt_splitl []
        · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x128#64)
            (ws := parMergesortWords env) 74 rfl rfl)
          mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_exact hS0
      · mt_modintro; mt_intro ⟨hR, hS0⟩
        let rb1 := (rb.writeReg64 .x20 (srcP + 8#64)).writeReg64 .x8 x
        let fl := AtomSep.subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64
        have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        have hev75 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 75)) 0xf1000673#32 rb1 =
            some (env.parSortPc + 0x130#64, (rb1.writeReg64 .x19 (BitVec.ofNat 64 rest.length)).setPState fl) := by
          have h := evalPureWord_subsImm64
            (pc := env.parSortPc + BitVec.ofNat 64 (4 * 75)) (pc' := env.parSortPc + 0x130#64)
            (rb := rb1) (vn := BitVec.ofNat 64 (rest.length + 1))
            (by decide : Arm64.decode 0xf1000673#32 = some (.addSubImm .W64 .SUBS .x19 .x19 1#12 false))
            (by reg_proj [rb1, hx19]; rfl) (bv_add_eq (a := 0x12c#64) (b := 4#64) (c := 0x130#64) rfl)
          simpa only [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, hsub1] using h
        rw [bv_add_eq (a := 0x128#64) (b := 4#64) (c := 0x12c#64) rfl]
        pm_pure hCode hEr hR 75 hev75
        let rb2 := (rb1.writeReg64 .x19 (BitVec.ofNat 64 rest.length)).setPState fl
        mt_apply (wpStop_step_one (wpOneStep_str64_postIdx (ea := dstP) (old := dOld) (rb := rb2) (r := r)
          (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xf80086a8#32 = some (.str .W64 .x8 (.PostIndex .x21 8#64)))
          (by intro h; cases h) (by reg_proj [rb2, rb1, hx21])))
        mt_splitl [hR, hEx, hD0]
        · mt_splitl []
          · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x130#64)
              (ws := parMergesortWords env) 76 rfl rfl)
            mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_exact hD0
        · mt_modintro; mt_intro ⟨hR, ⟨hEx, hD0⟩⟩
          let rb3 := rb2.writeReg64 .x21 (dstP + 8#64)
          have hx8v : rb2.readReg64 .x8 = x := by reg_proj [rb2, rb1]
          rw [hx8v]
          cases rest with
          | nil =>
            cases dRest with
            | cons _ _ => simp at htlen
            | nil =>
              have hcond0 : AsmCore.ConditionHolds .NE rb3.pstate = false := by
                rw [show rb3.pstate = fl by reg_proj [rb3, rb2]]
                simp [AsmCore.ConditionHolds, fl, AtomSep.subPState_z]
              have hev77 := evalPureWord_bCond_false
                (pc := env.parSortPc + BitVec.ofNat 64 (4 * 77)) (pc' := env.parSortPc + 0x138#64) (rb := rb3)
                (by decide : Arm64.decode 0x54ffffa1#32 = some (.bCond .NE (-0x0c#64)))
                hcond0 (bv_add_eq (a := 0x134#64) (b := 4#64) (c := 0x138#64) rfl)
              rw [bv_add_eq (a := 0x130#64) (b := 4#64) (c := 0x134#64) rfl]
              pm_pure hCode hEr hR 77 hev77
              mt_specialize hK with %rb3
              mt_apply (entails_cut_pure (⟨by reg_proj [rb3, rb2, rb1], by reg_proj [rb3, rb2, rb1], by reg_proj [rb3, rb2, rb1]⟩ :
                rb3.sp = rb.sp ∧ rb3.x29 = rb.x29 ∧ rb3.x30 = rb.x30))
              mt_intro hP; mt_specialize hK with hP hR hEx
              mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons srcP (.own 1) x [] (by decide)).symm))
              mt_splitl [hS0, hST]
              · mt_splitl [hS0]; · mt_exact hS0
                mt_exact hST
              · mt_intro hSrcFull
                mt_specialize hK with hSrcFull
                mt_apply hK
                mt_apply (entails_of_eq (ptsToU64s_cons dstP (.own 1) x [] (by decide)).symm)
                mt_splitl [hD0]; · mt_exact hD0
                mt_exact hDT
          | cons y ys =>
            have hne1 : BitVec.ofNat 64 (ys.length + 1 + 1) ≠ 1#64 := fun heq => by
              have h := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)] at h
              change ys.length + 1 + 1 = 1 at h; omega
            have hcond1 : AsmCore.ConditionHolds .NE rb3.pstate = true := by
              rw [show rb3.pstate = fl by reg_proj [rb3, rb2]]
              simp [AsmCore.ConditionHolds, fl, AtomSep.subPState_z, beq_false_of_ne hne1]
            have hev77 := evalPureWord_bCond_true
              (pc := env.parSortPc + BitVec.ofNat 64 (4 * 77)) (tgt := env.parSortPc + 0x128#64) (rb := rb3)
              (by decide : Arm64.decode 0x54ffffa1#32 = some (.bCond .NE (-0x0c#64)))
              hcond1 (bv_add_eq (a := 0x134#64) (b := -0x0c#64) (c := 0x128#64) rfl)
            rw [bv_add_eq (a := 0x130#64) (b := 4#64) (c := 0x134#64) rfl]
            pm_pure hCode hEr hR 77 hev77
            mt_apply (ih dRest (srcP + 8#64) (dstP + 8#64) rb3 none (List.cons_ne_nil _ _) htlen
              (by simp at hbound ⊢; omega)
              (by reg_proj [rb3, rb2, rb1]) (by reg_proj [rb3, rb2, rb1]) (by reg_proj [rb3, rb2, rb1]))
            mt_splitl []; · mt_exact hCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hEx]; · mt_exact hEx
            mt_splitl [hST]; · mt_exact hST
            mt_splitl [hDT]; · mt_exact hDT
            mt_intro %rb' %hp hR' hEx' hST' hDT'
            mt_specialize hK with %rb'
            mt_apply (entails_cut_pure (⟨hp.1.trans (by reg_proj [rb3, rb2, rb1]),
              hp.2.1.trans (by reg_proj [rb3, rb2, rb1]),
              hp.2.2.trans (by reg_proj [rb3, rb2, rb1])⟩ :
              rb'.sp = rb.sp ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30))
            mt_intro hP; mt_specialize hK with hP hR' hEx'
            mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons srcP (.own 1) x (y :: ys)
              (by simp at hbound ⊢; omega)).symm))
            mt_splitl [hS0, hST']
            · mt_splitl [hS0]; · mt_exact hS0
              mt_exact hST'
            · mt_intro hSrcFull
              mt_specialize hK with hSrcFull
              mt_apply hK
              mt_apply (entails_of_eq (ptsToU64s_cons dstP (.own 1) x (y :: ys)
                (by simp at hbound ⊢; omega)).symm)
              mt_splitl [hD0]; · mt_exact hD0
              mt_exact hDT'

private theorem par_mergesort_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {env : ParMergesortEnv}
    {origRb rb : MachineRegs}
    (halign : env.parSortPc.toNat % 4 = 0)
    (hspOrig : origRb.sp.toNat % 16 = 0)
    (hsp : rb.sp = origRb.sp - 0x60#64) :
    iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
            origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
            regsOwnAt tid rb' -∗
            (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
              ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
            wpStop Program.pureMem stop tid E origRb.x30)) ⊢
      wpStop Program.pureMem stop tid E (env.parSortPc + 0x138#64) := by
  have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact mod16_sub_const hspOrig (by decide)
  unfold frame96
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨⟨hF0, ⟨hF1, ⟨hF2, ⟨hF3, ⟨hF4, ⟨hF5, ⟨hF6, ⟨hF7, ⟨hF8, ⟨hF9, ⟨hF10, hF11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, hK⟩⟩⟩⟩
  let sp' := origRb.sp - 0x60#64
  mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := sp' + 0x50#64) (v1 := origRb.x20) (v2 := origRb.x19)
    (dq := .own 1) (rb := rb) (mod4_add halign (by decide))
    (by decide : Arm64.decode 0xa9454ff4#32 = some (.ldp .W64 false .x20 .x19 (.Offset .sp 0x50#64)))
    (fun _ => hsp16) (by rw [readReg64_sp, hsp])))
  mt_splitl [hR, hF10, hF11]
  · mt_splitl []
    · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x138#64)
        (ws := parMergesortWords env) 78 rfl rfl); mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hF10]; · mt_exact hF10
    rw [bv_add_eq (a := 0x50#64) (b := 8#64) (c := 0x58#64) rfl]; mt_exact hF11
  · mt_modintro; mt_intro ⟨hR, ⟨hF10, hF11⟩⟩
    rw [bv_add_eq (a := 0x50#64) (b := 8#64) (c := 0x58#64) rfl,
        bv_add_eq (a := 0x138#64) (b := 4#64) (c := 0x13c#64) rfl]
    let rb1 := (rb.writeReg64 .x20 origRb.x20).writeReg64 .x19 origRb.x19
    mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := sp' + 0x40#64) (v1 := origRb.x22) (v2 := origRb.x21)
      (dq := .own 1) (rb := rb1) (mod4_add halign (by decide))
      (by decide : Arm64.decode 0xa94457f6#32 = some (.ldp .W64 false .x22 .x21 (.Offset .sp 0x40#64)))
      (fun _ => by rw [show rb1.sp = rb.sp by reg_proj [rb1]]; exact hsp16)
      (by rw [readReg64_sp]; reg_proj [rb1, hsp, sp'])))
    mt_splitl [hR, hF8, hF9]
    · mt_splitl []
      · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x13c#64)
          (ws := parMergesortWords env) 79 rfl rfl); mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hF8]; · mt_exact hF8
      rw [bv_add_eq (a := 0x40#64) (b := 8#64) (c := 0x48#64) rfl]; mt_exact hF9
    · mt_modintro; mt_intro ⟨hR, ⟨hF8, hF9⟩⟩
      rw [bv_add_eq (a := 0x40#64) (b := 8#64) (c := 0x48#64) rfl,
          bv_add_eq (a := 0x13c#64) (b := 4#64) (c := 0x140#64) rfl]
      let rb2 := (rb1.writeReg64 .x22 origRb.x22).writeReg64 .x21 origRb.x21
      mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := sp' + 0x30#64) (v1 := origRb.x24) (v2 := origRb.x23)
        (dq := .own 1) (rb := rb2) (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xa9435ff8#32 = some (.ldp .W64 false .x24 .x23 (.Offset .sp 0x30#64)))
        (fun _ => by rw [show rb2.sp = rb.sp by reg_proj [rb2, rb1]]; exact hsp16)
        (by rw [readReg64_sp]; reg_proj [rb2, rb1, hsp, sp'])))
      mt_splitl [hR, hF6, hF7]
      · mt_splitl []
        · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x140#64)
            (ws := parMergesortWords env) 80 rfl rfl); mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hF6]; · mt_exact hF6
        rw [bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl]; mt_exact hF7
      · mt_modintro; mt_intro ⟨hR, ⟨hF6, hF7⟩⟩
        rw [bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl,
            bv_add_eq (a := 0x140#64) (b := 4#64) (c := 0x144#64) rfl]
        let rb3 := (rb2.writeReg64 .x24 origRb.x24).writeReg64 .x23 origRb.x23
        mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := sp' + 0x20#64) (v1 := origRb.x26) (v2 := origRb.x25)
          (dq := .own 1) (rb := rb3) (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xa94267fa#32 = some (.ldp .W64 false .x26 .x25 (.Offset .sp 0x20#64)))
          (fun _ => by rw [show rb3.sp = rb.sp by reg_proj [rb3, rb2, rb1]]; exact hsp16)
          (by rw [readReg64_sp]; reg_proj [rb3, rb2, rb1, hsp, sp'])))
        mt_splitl [hR, hF4, hF5]
        · mt_splitl []
          · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x144#64)
              (ws := parMergesortWords env) 81 rfl rfl); mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hF4]; · mt_exact hF4
          rw [bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl]; mt_exact hF5
        · mt_modintro; mt_intro ⟨hR, ⟨hF4, hF5⟩⟩
          rw [bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl,
              bv_add_eq (a := 0x144#64) (b := 4#64) (c := 0x148#64) rfl]
          let rb4 := (rb3.writeReg64 .x26 origRb.x26).writeReg64 .x25 origRb.x25
          mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := sp' + 0x10#64) (v1 := origRb.x28) (v2 := origRb.x27)
            (dq := .own 1) (rb := rb4) (mod4_add halign (by decide))
            (by decide : Arm64.decode 0xa9416ffc#32 = some (.ldp .W64 false .x28 .x27 (.Offset .sp 0x10#64)))
            (fun _ => by rw [show rb4.sp = rb.sp by reg_proj [rb4, rb3, rb2, rb1]]; exact hsp16)
            (by rw [readReg64_sp]; reg_proj [rb4, rb3, rb2, rb1, hsp, sp'])))
          mt_splitl [hR, hF2, hF3]
          · mt_splitl []
            · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x148#64)
                (ws := parMergesortWords env) 82 rfl rfl); mt_exact hCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hF2]; · mt_exact hF2
            rw [bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl]; mt_exact hF3
          · mt_modintro; mt_intro ⟨hR, ⟨hF2, hF3⟩⟩
            rw [bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl,
                bv_add_eq (a := 0x148#64) (b := 4#64) (c := 0x14c#64) rfl]
            let rb5 := (rb4.writeReg64 .x28 origRb.x28).writeReg64 .x27 origRb.x27
            mt_apply (wpStop_step_one (wpOneStep_ldp64_postIdx (ea := sp') (v1 := origRb.x29) (v2 := origRb.x30)
              (dq := .own 1) (rb := rb5) (mod4_add halign (by decide))
              (by decide : Arm64.decode 0xa8c67bfd#32 = some (.ldp .W64 false .x29 .x30 (.PostIndex .sp 0x60#64)))
              (fun _ => by rw [show rb5.sp = rb.sp by reg_proj [rb5, rb4, rb3, rb2, rb1]]; exact hsp16)
              (by rw [readReg64_sp]; reg_proj [rb5, rb4, rb3, rb2, rb1, hsp, sp'])))
            mt_splitl [hR, hF0, hF1]
            · mt_splitl []
              · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x14c#64)
                  (ws := parMergesortWords env) 83 rfl rfl); mt_exact hCode
              mt_splitl []; · mt_exact hEr
              mt_splitl [hR]; · mt_exact hR
              mt_splitl [hF0]; · mt_exact hF0
              mt_exact hF1
            · mt_modintro; mt_intro ⟨hR, ⟨hF0, hF1⟩⟩
              rw [BitVec.sub_add_cancel origRb.sp 0x60#64]
              let rb6 := ((rb5.writeReg64 .sp origRb.sp).writeReg64 .x29 origRb.x29).writeReg64 .x30 origRb.x30
              have hev84 := evalPureWord_ret origRb.x30 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 84)) (rb := rb6)
                (by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30))
                (by reg_proj [rb6])
              rw [bv_add_eq (a := 0x14c#64) (b := 4#64) (c := 0x150#64) rfl]
              pm_pure hCode hEr hR 84 hev84
              mt_specialize hK with %rb6
              have hpcr : PreservesCalleeRegs origRb rb6 := by
                reg_proj [PreservesCalleeRegs, rb6, rb5, rb4, rb3, rb2, rb1]
              mt_apply (entails_cut_pure hpcr)
              mt_intro hP; mt_specialize hK with hP hR
              mt_apply hK
              mt_apply (frame96_to_ptsToBytes sp' origRb.x29 origRb.x30 origRb.x28 origRb.x27
                origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19)
              unfold frame96
              mt_splitl [hF0]; · mt_exact hF0
              mt_splitl [hF1]; · mt_exact hF1
              mt_splitl [hF2]; · mt_exact hF2
              mt_splitl [hF3]; · mt_exact hF3
              mt_splitl [hF4]; · mt_exact hF4
              mt_splitl [hF5]; · mt_exact hF5
              mt_splitl [hF6]; · mt_exact hF6
              mt_splitl [hF7]; · mt_exact hF7
              mt_splitl [hF8]; · mt_exact hF8
              mt_splitl [hF9]; · mt_exact hF9
              mt_splitl [hF10]; · mt_exact hF10
              mt_exact hF11

public theorem par_mergesort_merge_and_epilogue {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs tmpOld : List (BitVec 64)}
    {origRb rb : MachineRegs} {r : ExclRes}
    (henv : env.Valid addrs) (h2 : 2 ≤ xs.length) (hbound : 8 * xs.length < 2 ^ 64)
    (htmp : tmpOld.length = xs.length) (hspOrig : origRb.sp.toNat % 16 = 0)
    (hsp : rb.sp = origRb.sp - 0x60#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 xs.length) (hx20 : rb.x20 = tmp)
    (hx21 : rb.x21 = a) (hx22 : rb.x22 = BitVec.ofNat 64 (xs.length / 2))
    (hx23 : rb.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2)))
    (hx25 : rb.x25 = BitVec.ofNat 64 (xs.length - xs.length / 2)) :
    iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗
          rt.RuntimeCode ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64s a (.own 1) (sortU64 (xs.take (xs.length / 2))) ∗
          ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (sortU64 (xs.drop (xs.length / 2))) ∗
          ptsToU64s tmp (.own 1) tmpOld ∗
          frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
            origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64s a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
            (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
              ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
            wpStop Program.pureMem stop tid E origRb.x30)) ⊢
      wpStop Program.pureMem stop tid E (env.parSortPc + 0x110#64) := by
  have halign := henv.hParSortAl
  mt_start as ⟨#hCode, ⟨#hRt, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hL, ⟨hRi, ⟨hTmp, ⟨hFr, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let mid := xs.length / 2
  let rlen := xs.length - mid
  let rb1 := rb.writeReg64 .x0 tmp
  let rb2 := rb1.writeReg64 .x1 a
  let rb3 := rb2.writeReg64 .x2 (BitVec.ofNat 64 mid)
  let rb4 := rb3.writeReg64 .x3 (a + BitVec.ofNat 64 (8 * mid))
  let rb5 := rb4.writeReg64 .x4 (BitVec.ofNat 64 rlen)
  let rb6 := rb5.writeReg64 .x30 (env.parSortPc + 0x128#64)
  have hev68 := evalPureWord_mov64 tmp (pc := env.parSortPc + BitVec.ofNat 64 (4 * 68)) (pc' := env.parSortPc + 0x114#64) (rb := rb)
    (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0))
    (by reg_proj [hx20]) (bv_add_eq (a := 0x110#64) (b := 4#64) (c := 0x114#64) rfl)
  have hev69 := evalPureWord_mov64 a (pc := env.parSortPc + BitVec.ofNat 64 (4 * 69)) (pc' := env.parSortPc + 0x118#64) (rb := rb1)
    (by decide : Arm64.decode 0xaa1503e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0))
    (by reg_proj [rb1, hx21]) (bv_add_eq (a := 0x114#64) (b := 4#64) (c := 0x118#64) rfl)
  have hev70 := evalPureWord_mov64 (BitVec.ofNat 64 mid) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 70)) (pc' := env.parSortPc + 0x11c#64) (rb := rb2)
    (by decide : Arm64.decode 0xaa1603e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x22 .LSL 0))
    (by reg_proj [rb2, rb1, hx22, mid]) (bv_add_eq (a := 0x118#64) (b := 4#64) (c := 0x11c#64) rfl)
  have hev71 := evalPureWord_mov64 (a + BitVec.ofNat 64 (8 * mid)) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 71)) (pc' := env.parSortPc + 0x120#64) (rb := rb3)
    (by decide : Arm64.decode 0xaa1703e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .x23 .LSL 0))
    (by reg_proj [rb3, rb2, rb1, hx23, mid]) (bv_add_eq (a := 0x11c#64) (b := 4#64) (c := 0x120#64) rfl)
  have hev72 := evalPureWord_mov64 (BitVec.ofNat 64 rlen) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 72)) (pc' := env.parSortPc + 0x124#64) (rb := rb4)
    (by decide : Arm64.decode 0xaa1903e4#32 = some (.logicalShift .W64 .ORR .x4 .xzr .x25 .LSL 0))
    (by reg_proj [rb4, rb3, rb2, rb1, hx25, rlen, mid]) (bv_add_eq (a := 0x120#64) (b := 4#64) (c := 0x124#64) rfl)
  have hev73 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 73)) (pc' := env.parSortPc + 0x128#64)
    (tgt := env.mergePc) (rb := rb5) henv.hDecBlMerge
    (bv_bl_target env.parSortPc 0x124#64 env.mergePc) (bv_add_eq (a := 0x124#64) (b := 4#64) (c := 0x128#64) rfl)
  pm_pure hCode hEr hR 68 hev68
  pm_pure hCode hEr hR 69 hev69
  pm_pure hCode hEr hR 70 hev70
  pm_pure hCode hEr hR 71 hev71
  pm_pure hCode hEr hR 72 hev72
  pm_pure hCode hEr hR 73 hev73
  have hlenL : (sortU64 (xs.take mid)).length = mid := by
    rw [sortU64_length, List.length_take]; omega
  have hlenR : (sortU64 (xs.drop mid)).length = rlen := by
    rw [sortU64_length, List.length_drop]
  mt_apply (rt.merge_u64_spec (dst := tmp) (left := a) (right := a + BitVec.ofNat 64 (8 * mid))
    (dqL := .own 1) (dqR := .own 1) (dstOld := tmpOld)
    (lxs := sortU64 (xs.take mid)) (rxs := sortU64 (xs.drop mid)) (rb := rb6) (r := r)
    henv.hMergeAddr (by omega) (by omega)
    (by reg_proj [rb6, rb5, rb4, rb3, rb2, rb1])
    (by reg_proj [rb6, rb5, rb4, rb3, rb2])
    (by rw [hlenL]; reg_proj [rb6, rb5, rb4, rb3])
    (by reg_proj [rb6, rb5, rb4])
    (by rw [hlenR]; reg_proj [rb6, rb5]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTmp]; · mt_exact hTmp
  mt_splitl [hL]; · mt_exact hL
  mt_splitl [hRi]; · mt_exact hRi
  mt_intro %rbM %hcsM hR hEx hTmpM hLM hRM
  rw [← sortU64_eq_merge h2]
  have hAeq := (ptsToU64s_append (Extra := Extra) a (.own 1) (sortU64 (xs.take mid)) (sortU64 (xs.drop mid)) (by omega)).symm
  rw [hlenL] at hAeq
  mt_apply (entails_cut (entails_of_eq hAeq))
  mt_splitl [hLM, hRM]
  · mt_splitl [hLM]; · mt_exact hLM
    mt_exact hRM
  · mt_intro hAold
    have hAoldLen : (sortU64 (xs.take mid) ++ sortU64 (xs.drop mid)).length = xs.length := by
      simp [hlenL, hlenR, rlen]; omega
    have hSortLen : (sortU64 xs).length = xs.length := sortU64_length xs
    have hSortNe : sortU64 xs ≠ [] := fun h => by rw [h] at hSortLen; simp at hSortLen; omega
    mt_apply (wpStop_pc_eq (by reg_proj [rb6] : rb6.x30 = env.parSortPc + 0x128#64))
    mt_apply (par_mergesort_copy_loop halign (sortU64 xs)
      (sortU64 (xs.take mid) ++ sortU64 (xs.drop mid)) tmp a rbM none
      hSortNe (by omega) (by omega)
      (by rw [hcsM.x19_eq, hSortLen]; reg_proj [rb6, rb5, rb4, rb3, rb2, rb1, hx19])
      (by rw [hcsM.x20_eq]; reg_proj [rb6, rb5, rb4, rb3, rb2, rb1, hx20])
      (by rw [hcsM.x21_eq]; reg_proj [rb6, rb5, rb4, rb3, rb2, rb1, hx21]))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hTmpM]; · mt_exact hTmpM
    mt_splitl [hAold]; · mt_exact hAold
    mt_intro %rbC %hpC hR hEx hTmpC hAC
    mt_apply (par_mergesort_epilogue halign hspOrig (by rw [hpC.1, hcsM.sp_eq]; reg_proj [rb6, rb5, rb4, rb3, rb2, rb1, hsp]))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hFr]; · mt_exact hFr
    mt_intro %rbE %hcsE hR hFr'
    mt_specialize hK with %rbE
    mt_apply (entails_cut_pure hcsE)
    mt_intro hP; mt_specialize hK with hP hR hEx hAC
    mt_apply (entails_cut (show ptsToU64s (Extra := Extra) tmp (.own 1) (sortU64 xs) ⊢
      iprop(∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') by
        mt_start as hT; mt_exists (sortU64 xs); mt_splitl []; · mt_pure; exact hSortLen
        · mt_exact hT))
    mt_splitl [hTmpC]; · mt_exact hTmpC
    · mt_intro hTmpEx; mt_specialize hK with hTmpEx hFr'; mt_exact hK

/-! ## 4. Sequential Branch (`+0xec .. +0x110`) -/

public theorem par_mergesort_seq_branch {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs tmpOld : List (BitVec 64)}
    {stkCap : Nat} {stkBytes : List (BitVec 8)}
    {origRb rb : MachineRegs} {r : ExclRes}
    (henv : env.Valid addrs) (h2 : 2 ≤ xs.length) (hbound : 8 * xs.length < 2 ^ 64)
    (htmp : tmpOld.length = xs.length)
    (hstk : sortStackNeed xs.length ≤ stkCap) (hstkCap : stkCap < 2 ^ 64)
    (hstkLen : stkBytes.length = stkCap)
    (hspOrig : origRb.sp.toNat % 16 = 0) (hsp : rb.sp = origRb.sp - 0x60#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 xs.length) (hx20 : rb.x20 = tmp)
    (hx21 : rb.x21 = a) (hx22 : rb.x22 = BitVec.ofNat 64 (xs.length / 2))
    (hx23 : rb.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2))) :
    iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗
          rt.RuntimeCode ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
          ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
          frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
            origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64s a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
            (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
            (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
              ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
            wpStop Program.pureMem stop tid E origRb.x30)) ⊢
      wpStop Program.pureMem stop tid E (env.parSortPc + 0xec#64) := by
  have halign := henv.hParSortAl
  have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact mod16_sub_const hspOrig (by decide)
  let mid := xs.length / 2
  let rlen := xs.length - mid
  rw [ptsToU64s_split_at a (.own 1) xs mid (by omega) (by omega),
      ptsToU64s_split_at tmp (.own 1) tmpOld mid (by omega) (by omega)]
  mt_start as ⟨#hCode, ⟨#hRt, ⟨#hEr, ⟨hR, ⟨hEx, ⟨⟨hAL, hAR⟩, ⟨⟨hTL, hTR⟩, ⟨hStk, ⟨hFr, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let rb1 := rb.writeReg64 .x0 a
  let rb2 := rb1.writeReg64 .x1 tmp
  let rb3 := rb2.writeReg64 .x2 (BitVec.ofNat 64 mid)
  let rb4 := rb3.writeReg64 .x30 (env.parSortPc + 0xfc#64)
  have hev59 := evalPureWord_mov64 a (pc := env.parSortPc + BitVec.ofNat 64 (4 * 59)) (pc' := env.parSortPc + 0xf0#64) (rb := rb)
    (by decide : Arm64.decode 0xaa1503e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0))
    (by reg_proj [hx21]) (bv_add_eq (a := 0xec#64) (b := 4#64) (c := 0xf0#64) rfl)
  have hev60 := evalPureWord_mov64 tmp (pc := env.parSortPc + BitVec.ofNat 64 (4 * 60)) (pc' := env.parSortPc + 0xf4#64) (rb := rb1)
    (by decide : Arm64.decode 0xaa1403e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0))
    (by reg_proj [rb1, hx20]) (bv_add_eq (a := 0xf0#64) (b := 4#64) (c := 0xf4#64) rfl)
  have hev61 := evalPureWord_mov64 (BitVec.ofNat 64 mid) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 61)) (pc' := env.parSortPc + 0xf8#64) (rb := rb2)
    (by decide : Arm64.decode 0xaa1603e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x22 .LSL 0))
    (by reg_proj [rb2, rb1, hx22, mid]) (bv_add_eq (a := 0xf4#64) (b := 4#64) (c := 0xf8#64) rfl)
  have hev62 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 62)) (pc' := env.parSortPc + 0xfc#64)
    (tgt := env.sortPc) (rb := rb3) henv.hDecBlSort1
    (bv_bl_target env.parSortPc 0xf8#64 env.sortPc) (bv_add_eq (a := 0xf8#64) (b := 4#64) (c := 0xfc#64) rfl)
  pm_pure hCode hEr hR 59 hev59
  pm_pure hCode hEr hR 60 hev60
  pm_pure hCode hEr hR 61 hev61
  pm_pure hCode hEr hR 62 hev62
  have htakeLen : (xs.take mid).length = mid := by simp [List.length_take]; omega
  have htakeTmpLen : (tmpOld.take mid).length = mid := by simp [List.length_take, htmp]; omega
  have hstkL : sortStackNeed (xs.take mid).length ≤ stkCap :=
    Nat.le_trans (sortStackNeed_le_of_le (by omega)) hstk
  have hrb4sp : rb4.sp = rb.sp := by reg_proj [rb4, rb3, rb2, rb1]
  rw [← hrb4sp]
  mt_apply (rt.sort_u64_spec (a := a) (tmp := tmp) (xs := xs.take mid) (tmpOld := tmpOld.take mid)
    (stkCap := stkCap) (stkBytes := stkBytes) (rb := rb4) (r := r)
    henv.hSortAddr (by omega) (by omega) hstkL hstkCap hstkLen
    (by rw [hrb4sp]; exact hsp16)
    (by reg_proj [rb4, rb3, rb2, rb1])
    (by reg_proj [rb4, rb3, rb2])
    (by rw [htakeLen]; reg_proj [rb4, rb3]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hAL]; · mt_exact hAL
  mt_splitl [hTL]; · mt_exact hTL
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro %rbS1 %hcs1 hR hEx hAL' hTL' hStk1
  rw [hrb4sp]
  mt_cases hTL' as ⟨%tmp1, ⟨%htmp1Len, hTL'⟩⟩
  mt_cases hStk1 as ⟨%stk1, ⟨%hstk1Len, hStk1⟩⟩
  have hS1x19 : rbS1.x19 = BitVec.ofNat 64 xs.length := hcs1.x19_eq.trans (by reg_proj [rb4, rb3, rb2, rb1, hx19])
  have hS1x20 : rbS1.x20 = tmp := hcs1.x20_eq.trans (by reg_proj [rb4, rb3, rb2, rb1, hx20])
  have hS1x21 : rbS1.x21 = a := hcs1.x21_eq.trans (by reg_proj [rb4, rb3, rb2, rb1, hx21])
  have hS1x22 : rbS1.x22 = BitVec.ofNat 64 mid := hcs1.x22_eq.trans (by reg_proj [rb4, rb3, rb2, rb1, hx22, mid])
  have hS1x23 : rbS1.x23 = a + BitVec.ofNat 64 (8 * mid) := (pcr_x23 hcs1).trans (by reg_proj [rb4, rb3, rb2, rb1, hx23, mid])
  have hS1sp : rbS1.sp = rb.sp := hcs1.sp_eq.trans hrb4sp
  let rb5 := rbS1.writeReg64 .x1 (tmp + BitVec.ofNat 64 (8 * mid))
  let rb6 := rb5.writeReg64 .x2 (BitVec.ofNat 64 rlen)
  let rb7 := rb6.writeReg64 .x0 (a + BitVec.ofNat 64 (8 * mid))
  let rb8 := rb7.writeReg64 .x25 (BitVec.ofNat 64 rlen)
  let rb9 := rb8.writeReg64 .x30 (env.parSortPc + 0x110#64)
  have hev63 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 63)) 0x8b160e81#32 rbS1 =
      some (env.parSortPc + 0x100#64, rb5) := by
    have h := evalPureWord_addShift64 tmp (BitVec.ofNat 64 mid) (by decide)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 63)) (pc' := env.parSortPc + 0x100#64) (rb := rbS1)
      (by decide : Arm64.decode 0x8b160e81#32 = some (.addSubShift .W64 .ADD .x1 .x20 .x22 .LSL 3))
      (by reg_proj [hS1x20]) (by reg_proj [hS1x22]) (bv_add_eq (a := 0xfc#64) (b := 4#64) (c := 0x100#64) rfl)
    simpa only [shl3_ofNat64 (by omega : 8 * mid < 2 ^ 64)] using h
  have hev64 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 64)) 0xcb160262#32 rb5 =
      some (env.parSortPc + 0x104#64, rb6) := by
    have h := evalPureWord_subShift64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 mid)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 64)) (pc' := env.parSortPc + 0x104#64) (rb := rb5)
      (by decide : Arm64.decode 0xcb160262#32 = some (.addSubShift .W64 .SUB .x2 .x19 .x22 .LSL 0))
      (by reg_proj [rb5, hS1x19]) (by reg_proj [rb5, hS1x22]) (bv_add_eq (a := 0x100#64) (b := 4#64) (c := 0x104#64) rfl)
    rw [show BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 rlen from
      sub_mid_ofNat64 (by omega : xs.length < 2 ^ 64)] at h
    exact h
  have hev65 := evalPureWord_mov64 (a + BitVec.ofNat 64 (8 * mid))
    (pc := env.parSortPc + BitVec.ofNat 64 (4 * 65)) (pc' := env.parSortPc + 0x108#64) (rb := rb6)
    (by decide : Arm64.decode 0xaa1703e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x23 .LSL 0))
    (by reg_proj [rb6, rb5, hS1x23]) (bv_add_eq (a := 0x104#64) (b := 4#64) (c := 0x108#64) rfl)
  have hev66 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 66)) 0xcb160279#32 rb7 =
      some (env.parSortPc + 0x10c#64, rb8) := by
    have h := evalPureWord_subShift64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 mid)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 66)) (pc' := env.parSortPc + 0x10c#64) (rb := rb7)
      (by decide : Arm64.decode 0xcb160279#32 = some (.addSubShift .W64 .SUB .x25 .x19 .x22 .LSL 0))
      (by reg_proj [rb7, rb6, rb5, hS1x19]) (by reg_proj [rb7, rb6, rb5, hS1x22])
      (bv_add_eq (a := 0x108#64) (b := 4#64) (c := 0x10c#64) rfl)
    rw [show BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 rlen from
      sub_mid_ofNat64 (by omega : xs.length < 2 ^ 64)] at h
    exact h
  have hev67 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 67))
    (pc' := env.parSortPc + 0x110#64) (tgt := env.sortPc) (rb := rb8) henv.hDecBlSort2
    (bv_bl_target env.parSortPc 0x10c#64 env.sortPc) (bv_add_eq (a := 0x10c#64) (b := 4#64) (c := 0x110#64) rfl)
  mt_apply (wpStop_pc_eq (by reg_proj [rb4] : rb4.x30 = env.parSortPc + BitVec.ofNat 64 (4 * 63)))
  pm_pure hCode hEr hR 63 hev63
  pm_pure hCode hEr hR 64 hev64
  pm_pure hCode hEr hR 65 hev65
  pm_pure hCode hEr hR 66 hev66
  pm_pure hCode hEr hR 67 hev67
  have hdropLen : (xs.drop mid).length = rlen := List.length_drop
  have hdropTmpLen : (tmpOld.drop mid).length = rlen := by simp [List.length_drop, htmp, rlen]
  have hstkR : sortStackNeed (xs.drop mid).length ≤ stkCap :=
    Nat.le_trans (sortStackNeed_le_of_le (by omega)) hstk
  have hrb9sp : rb9.sp = rb.sp := by reg_proj [rb9, rb8, rb7, rb6, rb5, hS1sp]
  rw [← hrb9sp]
  mt_apply (rt.sort_u64_spec (a := a + BitVec.ofNat 64 (8 * mid)) (tmp := tmp + BitVec.ofNat 64 (8 * mid))
    (xs := xs.drop mid) (tmpOld := tmpOld.drop mid)
    (stkCap := stkCap) (stkBytes := stk1) (rb := rb9) (r := none)
    henv.hSortAddr (by omega) (by omega) hstkR hstkCap hstk1Len
    (by rw [hrb9sp]; exact hsp16)
    (by reg_proj [rb9, rb8, rb7])
    (by reg_proj [rb9, rb8, rb7, rb6, rb5])
    (by rw [hdropLen]; reg_proj [rb9, rb8, rb7, rb6]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hAR]; · mt_exact hAR
  mt_splitl [hTR]; · mt_exact hTR
  mt_splitl [hStk1]; · mt_exact hStk1
  mt_intro %rbS2 %hcs2 hR hEx hAR' hTR' hStk2
  mt_cases hTR' as ⟨%tmp2, ⟨%htmp2Len, hTR'⟩⟩
  rw [hrb9sp]
  have hTeq := (ptsToU64s_append (Extra := Extra) tmp (.own 1) tmp1 tmp2 (by omega)).symm
  rw [htmp1Len, htakeLen] at hTeq
  mt_apply (entails_cut (entails_of_eq hTeq))
  mt_splitl [hTL', hTR']
  · mt_splitl [hTL']; · mt_exact hTL'
    mt_exact hTR'
  · mt_intro hTmpFull
    mt_apply (wpStop_pc_eq (by reg_proj [rb9] : rb9.x30 = env.parSortPc + 0x110#64))
    mt_apply (par_mergesort_merge_and_epilogue rt (a := a) (tmp := tmp) (xs := xs) (tmpOld := tmp1 ++ tmp2)
      (origRb := origRb) (rb := rbS2) (r := none) henv h2 hbound
      (by simp [htmp1Len, htmp2Len, htakeLen, hdropLen, rlen]; omega) hspOrig
      (by rw [hcs2.sp_eq, hrb9sp]; exact hsp)
      (by rw [hcs2.x19_eq]; reg_proj [rb9, rb8, rb7, rb6, rb5, hS1x19])
      (by rw [hcs2.x20_eq]; reg_proj [rb9, rb8, rb7, rb6, rb5, hS1x20])
      (by rw [hcs2.x21_eq]; reg_proj [rb9, rb8, rb7, rb6, rb5, hS1x21])
      (by rw [hcs2.x22_eq]; reg_proj [rb9, rb8, rb7, rb6, rb5, hS1x22, mid])
      (by rw [pcr_x23 hcs2]; reg_proj [rb9, rb8, rb7, rb6, rb5, hS1x23, mid])
      (by rw [pcr_x25 hcs2]; reg_proj [rb9, rb8, rlen, mid]))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hAL']; · mt_exact hAL'
    mt_splitl [hAR']; · mt_exact hAR'
    mt_splitl [hTmpFull]; · mt_exact hTmpFull
    mt_splitl [hFr]; · mt_exact hFr
    mt_intro %rbE %hcsE hR hEx hAF hTmpF hFrF
    mt_specialize hK with %rbE
    mt_apply (entails_cut_pure hcsE)
    mt_intro hP; mt_specialize hK with hP hR hEx hAF hTmpF hStk2 hFrF; mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
