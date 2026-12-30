/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilMemSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilWorker
import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import ProofLib.Arm64.Concurrent.Lib.ElfBridge

/-!
# Parametric Main-Thread Verification for `barrier_stencil` (`BarrierStencilMain`)

Proves `c_main_spec` and `start_to_panicFree_spec` for `barrier_stencil` completely parametrically
over an abstract `rt : MiniThreadRTIface Extra addrs` (never unfolding `rt`'s predicates and
never importing `Runtime.Impl` or internal `Runtime.*` modules).
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil

open Arm64 Arm64.Process AtomSep AtomSep.MtIris Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. `c_main` Machine Code, Relocations & Branch Eval Lemmas -/

/-- The 35 relocated instruction words of `c_main` (3 unreachable panic-path words at `+0x170..+0x178`
    require no behavioral constraints). -/
public structure CMainRelocWords where
  w08 : BitVec 32
  w0c : BitVec 32
  w24 : BitVec 32
  w34 : BitVec 32
  w38 : BitVec 32
  w3c : BitVec 32
  w40 : BitVec 32
  w64 : BitVec 32
  w68 : BitVec 32
  w74 : BitVec 32
  w78 : BitVec 32
  w7c : BitVec 32
  w84 : BitVec 32
  w8c : BitVec 32
  w90 : BitVec 32
  w94 : BitVec 32
  w98 : BitVec 32
  w9c : BitVec 32
  wa0 : BitVec 32
  wc4 : BitVec 32
  wd4 : BitVec 32
  we8 : BitVec 32
  wec : BitVec 32
  wf0 : BitVec 32
  wf8 : BitVec 32
  wfc : BitVec 32
  w100 : BitVec 32
  w104 : BitVec 32
  w12c : BitVec 32
  w13c : BitVec 32
  w140 : BitVec 32
  w144 : BitVec 32
  w148 : BitVec 32
  w150 : BitVec 32
  w170 : BitVec 32
  w174 : BitVec 32
  w178 : BitVec 32

/-- Exact 95-instruction template of `c_main` parameterized by its relocated words. -/
@[expose] public def cMainWords (r : CMainRelocWords) : List (BitVec 32) :=
  [ 0xf81b0ffe#32, 0xa9044ff4#32, r.w08, r.w0c,
    0xaa1403e0#32, 0x52a00021#32, 0xa90167fa#32, 0xa9025ff8#32,
    0xa90357f6#32, r.w24, 0xb4000980#32, 0xaa0003f3#32,
    0xaa1f03e8#32, r.w34, r.w38, r.w3c,
    r.w40, 0x38686a8b#32, 0x3828692b#32, 0x3828694b#32,
    0x91000508#32, 0xeb08027f#32, 0x54ffff61#32, 0xf100127f#32,
    0x52800088#32, r.w64, r.w68, 0x9a883274#32,
    0x2a1403e1#32, r.w74, r.w78, r.w7c,
    0xaa1503e0#32, r.w84, 0xaa1f03f9#32, r.w8c,
    r.w90, r.w94, r.w98, r.w9c,
    r.wa0, 0xaa1403fa#32, 0x9ad40b28#32, 0x8b190279#32,
    0xaa1503e0#32, 0x52800021#32, 0xf9000ad3#32, 0x9ad40b29#32,
    0xa90026c8#32, r.wc4, 0xaa1803e0#32, 0xaa1603e1#32,
    0xaa1703e2#32, r.wd4, 0xf100075a#32, 0x910062d6#32,
    0x91400af7#32, 0x54fffe21#32, r.we8, r.wec,
    r.wf0, 0xaa1f03f6#32, r.wf8, r.wfc,
    r.w100, r.w104, 0x37000096#32, 0xaa1403e0#32,
    0xaa1503e1#32, 0x14000003#32, 0xaa1503e0#32, 0xaa1403e1#32,
    0xaa1f03e2#32, 0xaa1303e3#32, 0xaa1303e4#32, r.w12c,
    0x910006d6#32, 0xf10012df#32, 0x54fffe81#32, r.w13c,
    r.w140, r.w144, r.w148, 0xaa1303e2#32,
    r.w150, 0x340000e0#32, 0xa9444ff4#32, 0xa94357f6#32,
    0xa9425ff8#32, 0xa94167fa#32, 0xf84507fe#32, 0xd65f03c0#32,
    r.w170, r.w174, r.w178 ]

/-- Relocation witness bundle for `c_main`. -/
public structure CMainRelocsOk (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs)
    (r : CMainRelocWords) (barInitPc wgInitPc wgAddPc wgWaitPc memeqPc : BitVec 64) : Prop where
  halign : addrs.cMainAddr.toNat % 4 = 0
  hbarInit : addrs.barrierInitAddr = some barInitPc
  hwgInit : addrs.wgInitAddr = some wgInitPc
  hwgAdd : addrs.wgAddAddr = some wgAddPc
  hwgWait : addrs.wgWaitAddr = some wgWaitPc
  hmemeq : addrs.memeqAddr = some memeqPc
  hpairData : IsAdrpAddPair (addrs.cMainAddr + 0x08#64) .x20 paddrs.gDataAddr r.w08 r.w0c
  hblRead : IsBlWord (addrs.cMainAddr + 0x24#64) addrs.readStdinLimitAddr r.w24
  hpairBufA : IsAdrpAddPair (addrs.cMainAddr + 0x34#64) .x9 paddrs.gBufAAddr r.w34 r.w38
  hpairRefA : IsAdrpAddPair (addrs.cMainAddr + 0x3c#64) .x10 paddrs.gRefAAddr r.w3c r.w40
  hpairBar : IsAdrpAddPair (addrs.cMainAddr + 0x64#64) .x0 paddrs.gBarAddr r.w64 r.w68
  hblBarInit : IsBlWord (addrs.cMainAddr + 0x74#64) barInitPc r.w74
  hpairWg1 : IsAdrpAddPair (addrs.cMainAddr + 0x78#64) .x21 paddrs.gWgAddr r.w78 r.w7c
  hblWgInit : IsBlWord (addrs.cMainAddr + 0x84#64) wgInitPc r.w84
  hpairArgs : IsAdrpAddPair (addrs.cMainAddr + 0x8c#64) .x22 paddrs.gArgsAddr r.w8c r.w90
  hpairStacks : IsAdrpAddPair (addrs.cMainAddr + 0x94#64) .x23 (paddrs.gStacksAddr + 8192#64) r.w94 r.w98
  hpairWorker : IsAdrpAddPair (addrs.cMainAddr + 0x9c#64) .x24 paddrs.stencilWorkerAddr r.w9c r.wa0
  hblWgAdd : IsBlWord (addrs.cMainAddr + 0xc4#64) wgAddPc r.wc4
  hblSpawn : IsBlWord (addrs.cMainAddr + 0xd4#64) addrs.spawnAddr r.wd4
  hpairWg2 : IsAdrpAddPair (addrs.cMainAddr + 0xe8#64) .x0 paddrs.gWgAddr r.we8 r.wec
  hblWgWait : IsBlWord (addrs.cMainAddr + 0xf0#64) wgWaitPc r.wf0
  hpairRefA2 : IsAdrpAddPair (addrs.cMainAddr + 0xf8#64) .x20 paddrs.gRefAAddr r.wf8 r.wfc
  hpairRefB : IsAdrpAddPair (addrs.cMainAddr + 0x100#64) .x21 paddrs.gRefBAddr r.w100 r.w104
  hblStep : IsBlWord (addrs.cMainAddr + 0x12c#64) paddrs.stencilStepRangeAddr r.w12c
  hpairBufA2 : IsAdrpAddPair (addrs.cMainAddr + 0x13c#64) .x0 paddrs.gBufAAddr r.w13c r.w140
  hpairRefA3 : IsAdrpAddPair (addrs.cMainAddr + 0x144#64) .x1 paddrs.gRefAAddr r.w144 r.w148
  hblMemeq : IsBlWord (addrs.cMainAddr + 0x150#64) memeqPc r.w150

/-- Placement-generic persistent code predicate for `c_main`. -/
public def cMainCode {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) : MtIPropFor Extra :=
  iprop(∃ (r : CMainRelocWords) (barInitPc wgInitPc wgAddPc wgWaitPc memeqPc : BitVec 64),
    ⌜CMainRelocsOk paddrs addrs r barInitPc wgInitPc wgAddPc wgWaitPc memeqPc⌝ ∗
    codeWords addrs.cMainAddr (cMainWords r))

public theorem cMainCode_eq {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) :
    cMainCode (Extra := Extra) paddrs addrs =
      iprop(∃ (r : CMainRelocWords) (barInitPc wgInitPc wgAddPc wgWaitPc memeqPc : BitVec 64),
        ⌜CMainRelocsOk paddrs addrs r barInitPc wgInitPc wgAddPc wgWaitPc memeqPc⌝ ∗
        codeWords addrs.cMainAddr (cMainWords r)) := by
  unfold cMainCode; rfl

public instance instPersistentCMainCode {Extra : Nat → Iris.GFunctor}
    (paddrs : BarrierStencilAddrs) (addrs : MtRuntimeAddrs) :
    Persistent (cMainCode (Extra := Extra) paddrs addrs) := by
  unfold cMainCode; infer_instance

section MainHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem ipm_elim_fupd_wpStop {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {A B : MtIPropFor Extra}
    (h : A ⊢ iprop(|={E}=> B)) :
    iprop(A ∗ (B -∗ wpStop Program.pureMem stop tid E pc)) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_fupd_step h .rfl (by mt_start as ⟨hB, hK⟩; mt_specialize hK with hB; mt_exact hK)

private theorem eval_cbz_x0_0x158 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x28#64) 0xb4000980#32 rb =
      some (if rb.x0 == 0#64 then pc + 0x158#64 else pc + 0x2c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0xb4000980#32 = some (.cbz .W64 false .x0 0x130#64) by decide]
  by_cases hz : rb.x0 == 0#64 <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      show pc + 0x28#64 + 0x130#64 = pc + 0x158#64 by bv_omega,
      show pc + 0x28#64 + 4#64 = pc + 0x2c#64 by bv_omega]

private theorem eval_bne_0x44 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x58#64) 0x54ffff61#32 rb =
      some (if ConditionHolds .NE rb.pstate then pc + 0x44#64 else pc + 0x5c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54ffff61#32 = some (.bCond .NE 18446744073709551596#64) by decide]
  by_cases hz : ConditionHolds .NE rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 0x58#64 + 18446744073709551596#64 = pc + 0x44#64 by bv_omega,
      show pc + 0x58#64 + 4#64 = pc + 0x5c#64 by bv_omega]

private theorem eval_bne_0xa8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0xe4#64) 0x54fffe21#32 rb =
      some (if ConditionHolds .NE rb.pstate then pc + 0xa8#64 else pc + 0xe8#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54fffe21#32 = some (.bCond .NE 18446744073709551556#64) by decide]
  by_cases hz : ConditionHolds .NE rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 0xe4#64 + 18446744073709551556#64 = pc + 0xa8#64 by bv_omega,
      show pc + 0xe4#64 + 4#64 = pc + 0xe8#64 by bv_omega]

private theorem eval_tbnz_w22_0x118 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x108#64) 0x37000096#32 rb =
      some (if rb.x22.getLsbD 0 then pc + 0x118#64 else pc + 0x10c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x37000096#32 = some (.tbz .W32 true .x22 0 0x10#64) by decide]
  by_cases hb : rb.x22.getLsbD 0 <;>
    simp [hb, isPureRegInstr, AtomSep.evalPureInstr?,
      MachineRegs.readReg64, MachineRegs.readGpr,
      show pc + 0x108#64 + 0x10#64 = pc + 0x118#64 by bv_omega,
      show pc + 0x108#64 + 4#64 = pc + 0x10c#64 by bv_omega]

private theorem eval_b_0x120 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x114#64) 0x14000003#32 rb = some (pc + 0x120#64, rb) := by
  simp only [evalPureWord?, show Arm64.decode 0x14000003#32 = some (.b 0xc#64) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?,
    show pc + 0x114#64 + 0xc#64 = pc + 0x120#64 by bv_omega]

private theorem eval_bne_0x108 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x138#64) 0x54fffe81#32 rb =
      some (if ConditionHolds .NE rb.pstate then pc + 0x108#64 else pc + 0x13c#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x54fffe81#32 = some (.bCond .NE 18446744073709551568#64) by decide]
  by_cases hz : ConditionHolds .NE rb.pstate <;>
    simp [hz, isPureRegInstr, AtomSep.evalPureInstr?,
      show pc + 0x138#64 + 18446744073709551568#64 = pc + 0x108#64 by bv_omega,
      show pc + 0x138#64 + 4#64 = pc + 0x13c#64 by bv_omega]

private theorem eval_cbz_w0_0x170 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? (pc + 0x154#64) 0x340000e0#32 rb =
      some (if rb.x0.truncate 32 == 0#32 then pc + 0x170#64 else pc + 0x158#64, rb) := by
  simp only [evalPureWord?,
    show Arm64.decode 0x340000e0#32 = some (.cbz .W32 false .x0 0x1c#64) by decide]
  have hze : ((rb.x0.truncate 32).zeroExtend 64 == 0#64) = (rb.x0.truncate 32 == 0#32) := by
    by_cases h : rb.x0.truncate 32 = 0#32
    · simp [h]
    · have hne : (rb.x0.truncate 32).zeroExtend 64 ≠ 0#64 := by
        intro h0; apply h; apply BitVec.eq_of_toNat_eq
        have h2 := congrArg BitVec.toNat h0
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2 ⊢
        omega
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
  by_cases hz : rb.x0.truncate 32 == 0#32 <;>
    simp [isPureRegInstr, AtomSep.evalPureInstr?,
      MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
      hze, hz,
      show pc + 0x154#64 + 0x1c#64 = pc + 0x170#64 by bv_omega,
      show pc + 0x154#64 + 4#64 = pc + 0x158#64 by bv_omega]

private theorem eval_ret_main (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := rfl

private theorem split_stack_80_to_10words (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 80) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      iprop(∃ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64),
        ptsTo64 base (.own 1) v0 ∗ ptsTo64 (base + 8#64) (.own 1) v1 ∗
        ptsTo64 (base + 16#64) (.own 1) v2 ∗ ptsTo64 (base + 24#64) (.own 1) v3 ∗
        ptsTo64 (base + 32#64) (.own 1) v4 ∗ ptsTo64 (base + 40#64) (.own 1) v5 ∗
        ptsTo64 (base + 48#64) (.own 1) v6 ∗ ptsTo64 (base + 56#64) (.own 1) v7 ∗
        ptsTo64 (base + 64#64) (.own 1) v8 ∗ ptsTo64 (base + 72#64) (.own 1) v9) := by
  have hsp := ptsToBytes_split_at (Extra := Extra) base (.own 1) bs 16 (by omega) (by omega)
  have h16len : (bs.take 16).length = 16 := by simp [hlen]
  have h64len : (bs.drop 16).length = 64 := by simp [hlen]
  have s0 := ptsToBytes_split_ptsTo64 (Extra := Extra) base (.own 1) (bs.take 16) (by omega) (by omega)
  have s1 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 8#64) (.own 1) ((bs.take 16).drop 8) (by simp [h16len]) (by simp [h16len])
  have hnil : ((bs.take 16).drop 8).drop 8 = [] := List.eq_nil_of_length_eq_zero (by simp [])
  rw [hsp, s0, s1, hnil, ptsToBytes_nil]
  mt_start as ⟨⟨h0, ⟨h1, _⟩⟩, h64⟩
  mt_apply (ipm_elim_entails (split_stack_64_to_8words (Extra := Extra) (base + 16#64) (bs.drop 16) h64len))
  mt_splitl [h64]; · mt_exact h64
  mt_intro ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨h2, ⟨h3, ⟨h4, ⟨h5, ⟨h6, ⟨h7, ⟨h8, h9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE (bs.take 16) 0)
  mt_exists (Arm64.word64OfBytesLE ((bs.take 16).drop 8) 0)
  mt_exists v2; mt_exists v3; mt_exists v4; mt_exists v5; mt_exists v6; mt_exists v7; mt_exists v8; mt_exists v9
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · rw [add_bv64_assoc base 16#64 8#64 24#64 rfl] at *; mt_exact h3
  mt_splitl [h4]; · rw [add_bv64_assoc base 16#64 16#64 32#64 rfl] at *; mt_exact h4
  mt_splitl [h5]; · rw [add_bv64_assoc base 16#64 24#64 40#64 rfl] at *; mt_exact h5
  mt_splitl [h6]; · rw [add_bv64_assoc base 16#64 32#64 48#64 rfl] at *; mt_exact h6
  mt_splitl [h7]; · rw [add_bv64_assoc base 16#64 40#64 56#64 rfl] at *; mt_exact h7
  mt_splitl [h8]; · rw [add_bv64_assoc base 16#64 48#64 64#64 rfl] at *; mt_exact h8
  rw [add_bv64_assoc base 16#64 56#64 72#64 rfl] at *; mt_exact h9

private theorem split_args_24_to_3words (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 24) :
    ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
      iprop(∃ (a0 a1 a2 : BitVec 64),
        ptsTo64 base (.own 1) a0 ∗ ptsTo64 (base + 8#64) (.own 1) a1 ∗
        ptsTo64 (base + 16#64) (.own 1) a2) := by
  have s0 := ptsToBytes_split_ptsTo64 (Extra := Extra) base (.own 1) bs (by omega) (by omega)
  have s1 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 8#64) (.own 1) (bs.drop 8) (by simp [hlen]) (by simp [hlen])
  have s2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (base + 16#64) (.own 1) ((bs.drop 8).drop 8) (by simp [hlen]) (by simp [hlen])
  have hnil : (((bs.drop 8).drop 8).drop 8) = [] := List.eq_nil_of_length_eq_zero (by simp [hlen])
  rw [s0, s1, add_bv64_assoc base 8#64 8#64 16#64 rfl, s2, hnil, ptsToBytes_nil]
  mt_start as ⟨h0, ⟨h1, ⟨h2, _⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0)
  mt_exists (Arm64.word64OfBytesLE (bs.drop 8) 0)
  mt_exists (Arm64.word64OfBytesLE ((bs.drop 8).drop 8) 0)
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_exact h2

private theorem stencilRange_full (src : List (BitVec 8)) :
    stencilRange src 0 src.length = stencilStep src := by
  rw [stencilRange_eq_slice src 0 src.length (Nat.zero_le _) (Nat.le_refl _)]
  simp only [List.drop_zero, Nat.sub_zero, ← stencilStep_length src, List.take_length]

/-! ## 2. `c_main` Epilogue & Three Helper Loops -/

/-- Shared epilogue at `pc + 0x158..+0x16c`: restores callee-saved registers and `ret`s to `rb0.x30`. -/
private theorem c_main_epilogue {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {r : CMainRelocWords}
    {rb0 rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 80#64) :
    let sp' := rb0.sp - 80#64
    let ws := cMainWords r
    iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 sp' (.own 1) rb0.x30 ∗
          ptsTo64 (sp' + 16#64) (.own 1) rb0.x26 ∗ ptsTo64 (sp' + 24#64) (.own 1) rb0.x25 ∗
          ptsTo64 (sp' + 32#64) (.own 1) rb0.x24 ∗ ptsTo64 (sp' + 40#64) (.own 1) rb0.x23 ∗
          ptsTo64 (sp' + 48#64) (.own 1) rb0.x22 ∗ ptsTo64 (sp' + 56#64) (.own 1) rb0.x21 ∗
          ptsTo64 (sp' + 64#64) (.own 1) rb0.x20 ∗ ptsTo64 (sp' + 72#64) (.own 1) rb0.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E rb0.x30)) ⊢
      wpStop Program.pureMem stop tid E (pc + 0x158#64) := by
  intro sp' ws
  have hsp'_align : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
  mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hS0, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, ⟨hS9, hCont⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let r1 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20 }
  let r2 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22 }
  let r3 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24 }
  let r4 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26 }
  let r5 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x30 := rb0.x30, sp := sp' + 80#64 }
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x158#64) (ea := sp' + 64#64) (ws := ws) (cidx := 86) (align4_add pc 0x158#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (off := 64#64) (dq := .own 1) (v1 := rb0.x20) (v2 := rb0.x19) (rb := rb) (by decide) (fun _ => hsp'_align)
    (show rb.sp + 64#64 = sp' + 64#64 by rw [hsp]))
  rw [add_bv64_assoc sp' 64#64 8#64 72#64 rfl, add_bv64_assoc pc 0x158#64 4#64 0x15c#64 rfl]
  mt_frame; mt_intro hRegs hS8 hS9
  mt_apply (ipm_regs_rw tid (show (rb.writeReg64 .x20 rb0.x20).writeReg64 .x19 rb0.x19 = r1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x15c#64) (ea := sp' + 48#64) (ws := ws) (cidx := 87) (align4_add pc 0x15c#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (off := 48#64) (dq := .own 1) (v1 := rb0.x22) (v2 := rb0.x21) (rb := r1) (by decide) (fun _ => hsp'_align)
    (show rb.sp + 48#64 = sp' + 48#64 by rw [hsp]))
  rw [add_bv64_assoc sp' 48#64 8#64 56#64 rfl, add_bv64_assoc pc 0x15c#64 4#64 0x160#64 rfl]
  mt_frame; mt_intro hRegs hS6 hS7
  mt_apply (ipm_regs_rw tid (show (r1.writeReg64 .x22 rb0.x22).writeReg64 .x21 rb0.x21 = r2 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x160#64) (ea := sp' + 32#64) (ws := ws) (cidx := 88) (align4_add pc 0x160#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x24) (rt2 := .x23) (off := 32#64) (dq := .own 1) (v1 := rb0.x24) (v2 := rb0.x23) (rb := r2) (by decide) (fun _ => hsp'_align)
    (show rb.sp + 32#64 = sp' + 32#64 by rw [hsp]))
  rw [add_bv64_assoc sp' 32#64 8#64 40#64 rfl, add_bv64_assoc pc 0x160#64 4#64 0x164#64 rfl]
  mt_frame; mt_intro hRegs hS4 hS5
  mt_apply (ipm_regs_rw tid (show (r2.writeReg64 .x24 rb0.x24).writeReg64 .x23 rb0.x23 = r3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldp64_offset_at (basePc := pc) (pc := pc + 0x164#64) (ea := sp' + 16#64) (ws := ws) (cidx := 89) (align4_add pc 0x164#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x26) (rt2 := .x25) (off := 16#64) (dq := .own 1) (v1 := rb0.x26) (v2 := rb0.x25) (rb := r3) (by decide) (fun _ => hsp'_align)
    (show rb.sp + 16#64 = sp' + 16#64 by rw [hsp]))
  rw [add_bv64_assoc sp' 16#64 8#64 24#64 rfl, add_bv64_assoc pc 0x164#64 4#64 0x168#64 rfl]
  mt_frame; mt_intro hRegs hS2 hS3
  mt_apply (ipm_regs_rw tid (show (r3.writeReg64 .x26 rb0.x26).writeReg64 .x25 rb0.x25 = r4 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_ldr64_postIdx_at (basePc := pc) (pc := pc + 0x168#64) (ea := sp') (ws := ws) (cidx := 90) (align4_add pc 0x168#64 halign rfl) rfl rfl
    (rn := .sp) (rt := .x30) (off := 80#64) (dq := .own 1) (v := rb0.x30) (rb := r4) (by decide) (fun _ => hsp'_align) hsp)
  rw [add_bv64_assoc pc 0x168#64 4#64 0x16c#64 rfl]
  mt_frame; mt_intro hRegs hS0
  mt_apply (ipm_regs_rw tid (show (r4.writeReg64 .sp (sp' + 80#64)).writeReg64 .x30 rb0.x30 = r5 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x16c#64) (ws := ws) (idx := 91) (align4_add pc 0x16c#64 halign rfl) rfl rfl (eval_ret_main (pc + 0x16c#64) r5))
  mt_frame; mt_intro hRegs
  mt_specialize hCont with %r5 hRegs
  mt_exact hCont

/-- Copy loop at `pc + 0x44..+0x58`: copies `srcBs` (`len` bytes) from `gData` to `gBufA` and `gRefA`. -/
private theorem c_main_copy_loop {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc gData gBufA gRefA : BitVec 64} {r : CMainRelocWords}
    {srcBs : List (BitVec 8)} {len : Nat}
    (halign : pc.toNat % 4 = 0)
    (hlen : srcBs.length = len) (hlen_bound : len ≤ 65536) :
    let ws := cMainWords r
    ∀ (rem k : Nat) (bufA refA : List (BitVec 8)) (rb0 rb : MachineRegs) (ex : ExclRes)
      (_hrem : rem = len - k) (_hk : k < len)
      (hbufLen : bufA.length = len) (hrefLen : refA.length = len),
      (∀ (j : Nat) (hj : j < k), bufA[j]'(by omega) = srcBs[j]'(by omega)) →
      (∀ (j : Nat) (hj : j < k), refA[j]'(by omega) = srcBs[j]'(by omega)) →
      PreservesCalleeRegs rb0 rb →
      rb.x8 = BitVec.ofNat 64 k → rb.x9 = gBufA → rb.x10 = gRefA →
      rb.x19 = BitVec.ofNat 64 len → rb.x20 = gData →
      iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            ptsToBytes gData (.own 1) srcBs ∗
            ptsToBytes gBufA (.own 1) bufA ∗
            ptsToBytes gRefA (.own 1) refA ∗
            (∀ (rb' : MachineRegs) (_ : PreservesCalleeRegs rb0 rb'),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes gData (.own 1) srcBs -∗
              ptsToBytes gBufA (.own 1) srcBs -∗
              ptsToBytes gRefA (.own 1) srcBs -∗
              wpStop Program.pureMem stop tid E (pc + 0x5c#64))) ⊢
        wpStop Program.pureMem stop tid E (pc + 0x44#64) := by
  intro ws rem
  induction rem with
  | zero => intro k _ _ _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k bufA refA rb0 rb ex hrem hk hbufLen hrefLen hbufInv hrefInv hcal hx8 hx9 hx10 hx19 hx20
    have hsrcLenLe : srcBs.length ≤ 2 ^ 64 := by omega
    have hbufLenLe : bufA.length ≤ 2 ^ 64 := by omega
    have hrefLenLe : refA.length ≤ 2 ^ 64 := by omega
    have hkSrc : k < srcBs.length := by omega
    have hkBuf : k < bufA.length := by omega
    have hkRef : k < refA.length := by omega
    let bk := (srcBs[k]'hkSrc).zeroExtend 64
    let bk32 := (bk.truncate 32).zeroExtend 64
    let rb1 : MachineRegs := { rb with x11 := bk32 }
    let rb2 : MachineRegs := { rb with x8 := rb.x8 + 1#64, x11 := bk32 }
    let ps1 := AtomSep.subPState rb.x19 (rb.x8 + 1#64)
    let rb3 : MachineRegs := { rb with x8 := rb.x8 + 1#64, x11 := bk32, pstate := ps1 }
    have hbyte_eq : (rb1.readReg64 .x11).truncate 8 = srcBs[k]'hkSrc := by
      change bk32.truncate 8 = srcBs[k]'hkSrc
      simp only [bk32, bk]
      apply BitVec.eq_of_getLsbD_eq; intro m hm
      simp [BitVec.truncate, BitVec.zeroExtend, hm]
    mt_start as ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hSrc, ⟨hBuf, ⟨hRef, hCont⟩⟩⟩⟩⟩⟩⟩
    -- +0x44: ldrb w11, [x20, x8]
    mt_apply (wpStop_step_ldrb_regOff_bytes (basePc := pc) (pc := pc + 0x44#64) (ws := ws) (cidx := 17) (align4_add pc 0x44#64 halign rfl) rfl rfl
      (rn := .x20) (rm := .x8) (rt := .x11) (dq := .own 1) (bs := srcBs) (rb := rb) (by decide) (by decide) hkSrc hsrcLenLe
      (show rb.x20 + rb.x8 = gData + BitVec.ofNat 64 k by rw [hx20, hx8]))
    mt_frame; mt_intro hRegs hSrc
    mt_apply (ipm_regs_rw tid (show rb.writeReg .W32 .x11 bk = rb1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x44#64 4#64 0x48#64 rfl]
    -- +0x48: strb w11, [x9, x8]
    mt_apply (wpStop_step_strb_regOff_bytes (basePc := pc) (pc := pc + 0x48#64) (ws := ws) (cidx := 18) (align4_add pc 0x48#64 halign rfl) rfl rfl
      (rn := .x9) (rm := .x8) (rt := .x11) (bs := bufA) (rb := rb1) (ex := ex) (by decide) (by decide) hkBuf hbufLenLe
      (show rb.x9 + rb.x8 = gBufA + BitVec.ofNat 64 k by rw [hx9, hx8]))
    mt_frame; mt_intro hRegs hEx hBuf
    rw [add_bv64_assoc pc 0x48#64 4#64 0x4c#64 rfl]
    -- +0x4c: strb w11, [x10, x8]
    mt_apply (wpStop_step_strb_regOff_bytes (basePc := pc) (pc := pc + 0x4c#64) (ws := ws) (cidx := 19) (align4_add pc 0x4c#64 halign rfl) rfl rfl
      (rn := .x10) (rm := .x8) (rt := .x11) (bs := refA) (rb := rb1) (ex := none) (by decide) (by decide) hkRef hrefLenLe
      (show rb.x10 + rb.x8 = gRefA + BitVec.ofNat 64 k by rw [hx10, hx8]))
    mt_frame; mt_intro hRegs hEx hRef
    rw [add_bv64_assoc pc 0x4c#64 4#64 0x50#64 rfl]
    -- +0x50: add x8, x8, #1
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x50#64) (ws := ws) (idx := 20) (align4_add pc 0x50#64 halign rfl) rfl rfl
      (eval_flat (eval_add_imm64_val (rb := rb1) (rd := .x8) (rn := .x8) (imm := 1#12) (sh := false) (vn := rb.x8) (by decide) rfl) (rfl : _ = rb2)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x50#64 4#64 0x54#64 rfl]
    -- +0x54: cmp x19, x8
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x54#64) (ws := ws) (idx := 21) (align4_add pc 0x54#64 halign rfl) rfl rfl
      (eval_flat (eval_subs_reg64_val (rb := rb2) (rd := .xzr) (rn := .x19) (rm := .x8) (vn := rb.x19) (vm := rb.x8 + 1#64) (by decide) rfl rfl) (rfl : _ = rb3)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x54#64 4#64 0x58#64 rfl]
    -- +0x58: b.ne +0x44
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x58#64) (ws := ws) (idx := 22) (align4_add pc 0x58#64 halign rfl) rfl rfl
      (eval_bne_0x44 pc rb3))
    mt_frame; mt_intro hRegs
    have hx8_inc : rb.x8 + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [hx8, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have hne_flag : ConditionHolds .NE rb3.pstate = decide (rem' ≠ 0) := by
      change ConditionHolds .NE (AtomSep.subPState rb.x19 (rb.x8 + 1#64)) = decide (rem' ≠ 0)
      rw [AtomSep.conditionHolds_NE_subPState, hx19, hx8_inc]
      by_cases h0 : rem' = 0
      · have hkl : k + 1 = len := by omega
        simp [h0, hkl]
      · have hne : BitVec.ofNat 64 len ≠ BitVec.ofNat 64 (k + 1) := by
          intro h; have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2; omega
        simp [h0, hne]
    rw [hne_flag]
    by_cases h0 : rem' = 0
    · simp only [show (decide (rem' ≠ 0) = true) = False by simp [h0], ↓reduceIte]
      have hbufFinal : bufA.set k ((rb1.readReg64 .x11).truncate 8) = srcBs := by
        rw [hbyte_eq]
        apply List.ext_getElem (by simp [hbufLen, hlen])
        intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]; exact hbufInv j (by simp [hbufLen] at hj1; omega)
      have hrefFinal : refA.set k ((rb1.readReg64 .x11).truncate 8) = srcBs := by
        rw [hbyte_eq]
        apply List.ext_getElem (by simp [hrefLen, hlen])
        intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]; exact hrefInv j (by simp [hrefLen] at hj1; omega)
      mt_apply (ipm_ptsToBytes_rw (a1 := gBufA) (dq := .own 1) rfl hbufFinal); mt_splitl [hBuf]; · mt_exact hBuf
      mt_intro hBuf
      mt_apply (ipm_ptsToBytes_rw (a1 := gRefA) (dq := .own 1) rfl hrefFinal); mt_splitl [hRef]; · mt_exact hRef
      mt_intro hRef
      have hcal' : PreservesCalleeRegs rb0 rb3 := hcal
      mt_specialize hCont with %rb3 %hcal' hRegs hEx hSrc hBuf hRef
      mt_exact hCont
    · simp only [show (decide (rem' ≠ 0) = true) = True by simp [h0], ↓reduceIte]
      let bufA' := bufA.set k (srcBs[k]'hkSrc)
      let refA' := refA.set k (srcBs[k]'hkSrc)
      have hbufInv' : ∀ (j : Nat) (hj : j < k + 1), bufA'[j]'(by simp [bufA', hbufLen]; omega) = srcBs[j]'(by omega) := by
        intro j hj; by_cases hjk : j = k
        · subst hjk; simp [bufA', List.getElem_set_self]
        · simp only [bufA']; rw [List.getElem_set_ne (by omega)]; exact hbufInv j (by omega)
      have hrefInv' : ∀ (j : Nat) (hj : j < k + 1), refA'[j]'(by simp [refA', hrefLen]; omega) = srcBs[j]'(by omega) := by
        intro j hj; by_cases hjk : j = k
        · subst hjk; simp [refA', List.getElem_set_self]
        · simp only [refA']; rw [List.getElem_set_ne (by omega)]; exact hrefInv j (by omega)
      mt_apply (ipm_ptsToBytes_rw (a1 := gBufA) (dq := .own 1) rfl (show bufA.set k ((rb1.readReg64 .x11).truncate 8) = bufA' by rw [hbyte_eq]))
      mt_splitl [hBuf]; · mt_exact hBuf
      mt_intro hBuf
      mt_apply (ipm_ptsToBytes_rw (a1 := gRefA) (dq := .own 1) rfl (show refA.set k ((rb1.readReg64 .x11).truncate 8) = refA' by rw [hbyte_eq]))
      mt_splitl [hRef]; · mt_exact hRef
      mt_intro hRef
      have hih := ih (k + 1) bufA' refA' rb0 rb3 none (by omega) (by omega)
        (by simp [bufA', hbufLen]) (by simp [refA', hrefLen]) hbufInv' hrefInv' hcal
        hx8_inc hx9 hx10 hx19 hx20
      mt_apply hih; mt_frame

/-- Per-worker spawn package handed from `c_main`'s spawn loop into worker `i : Fin W`. -/
private def workerSpawnPkg {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 : List (BitVec 8)) (i : Fin W) : MtIPropFor Extra :=
  iprop((∃ (a0 a1 a2 : BitVec 64),
          ptsTo64 (paddrs.gArgsAddr + BitVec.ofNat 64 (24 * i.val)) (.own 1) a0 ∗
          ptsTo64 (paddrs.gArgsAddr + BitVec.ofNat 64 (24 * i.val) + 8#64) (.own 1) a1 ∗
          ptsTo64 (paddrs.gArgsAddr + BitVec.ofNat 64 (24 * i.val) + 16#64) (.own 1) a2) ∗
        (∃ (stk : List (BitVec 8)), ⌜stk.length = 8192⌝ ∗
          ptsToBytes (paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) stk) ∗
        rt.BarrierTok γ_bar 0 i ∗
        ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0 ∗
        workerWriteSlice paddrs.gBufBAddr W bs0.length i)

/-- Suffix of worker spawn packages for workers `w, w+1, ..., W-1`. -/
private def remainingWorkers {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 : List (BitVec 8)) : (w : Nat) → MtIPropFor Extra
  | w =>
    if h : w < W then
      iprop(workerSpawnPkg rt paddrs γ_bar W bs0 ⟨w, h⟩ ∗
            remainingWorkers rt paddrs γ_bar W bs0 (w + 1))
    else
      iprop(emp)
  termination_by w => W - w

private theorem remainingWorkers_ge {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 : List (BitVec 8)) {w : Nat} (hw : W ≤ w) :
    remainingWorkers (Extra := Extra) rt paddrs γ_bar W bs0 w = iprop(emp) := by
  rw [remainingWorkers]; simp [Nat.not_lt.mpr hw]

private theorem remainingWorkers_lt {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 : List (BitVec 8)) {w : Nat} (hw : w < W) :
    remainingWorkers (Extra := Extra) rt paddrs γ_bar W bs0 w =
      iprop(workerSpawnPkg rt paddrs γ_bar W bs0 ⟨w, hw⟩ ∗
            remainingWorkers rt paddrs γ_bar W bs0 (w + 1)) := by
  rw [remainingWorkers]; simp [hw]

/-- Split a contiguous buffer of `k * stride` bytes into `bigSepFin k` slices of `stride` bytes. -/
private theorem ptsToBytes_split_stride (base : BitVec 64) (stride : Nat) :
    ∀ (k : Nat) (bs : List (BitVec 8)),
      bs.length = k * stride → k * stride ≤ 2 ^ 64 →
      ptsToBytes (Extra := Extra) base (.own 1) bs ⊢
        bigSepFin k (fun i : Fin k =>
          iprop(∃ s : List (BitVec 8), ⌜s.length = stride⌝ ∗
            ptsToBytes (base + BitVec.ofNat 64 (stride * i.val)) (.own 1) s)) := by
  intro k
  induction k generalizing base with
  | zero =>
    intro bs hlen _
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil; rw [ptsToBytes_nil, bigSepFin_zero]
  | succ k ih =>
    intro bs hlen hbound
    have hsplit := ptsToBytes_split_at (Extra := Extra) base (.own 1) bs stride
      (by rw [hlen, Nat.succ_mul]; omega) (by omega)
    rw [hsplit, bigSepFin_succ]
    mt_start as ⟨hHead, hTail⟩
    mt_splitl [hHead]
    · mt_exists (bs.take stride)
      mt_splitl []
      · mt_pure; simp [hlen, Nat.succ_mul]
      · simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; mt_exact hHead
    · have htailLen : (bs.drop stride).length = k * stride := by simp [hlen, Nat.succ_mul]
      have hih := ih (base + BitVec.ofNat 64 stride) (bs.drop stride) htailLen (by rw [Nat.succ_mul] at hbound; omega)
      mt_apply (ipm_elim_entails hih); mt_splitl [hTail]; · mt_exact hTail
      mt_intro hRest
      have hmono :
          bigSepFin k (fun i : Fin k =>
            iprop(∃ s : List (BitVec 8), ⌜s.length = stride⌝ ∗
              ptsToBytes (Extra := Extra) (base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * i.val)) (.own 1) s)) ⊢
          bigSepFin k (fun i : Fin k =>
            iprop(∃ s : List (BitVec 8), ⌜s.length = stride⌝ ∗
              ptsToBytes (base + BitVec.ofNat 64 (stride * (i.val + 1))) (.own 1) s)) := by
        refine bigSepFin_mono fun i => ?_
        mt_start as ⟨%s, ⟨%hsLen, hPts⟩⟩
        mt_exists s; mt_splitl []; · mt_pure; exact hsLen
        rw [show base + BitVec.ofNat 64 (stride * (i.val + 1)) =
            base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * i.val) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
        mt_exact hPts
      mt_apply hmono; mt_exact hRest

/-- Pack a `bigSepFin W` into our suffix list `remainingWorkers` (for `w = 0..W`). -/
private theorem bigSepFin_to_remaining {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 : List (BitVec 8)) :
    ∀ (P : Fin W → MtIPropFor Extra),
      (∀ i : Fin W, P i ⊢ workerSpawnPkg rt paddrs γ_bar W bs0 i) →
      bigSepFin W P ⊢ remainingWorkers rt paddrs γ_bar W bs0 0 := by
  intro P hP
  suffices hgen : ∀ (k : Nat) (hk : k ≤ W),
      bigSepFin k (fun j : Fin k => P ⟨W - k + j.val, by omega⟩) ⊢
        remainingWorkers rt paddrs γ_bar W bs0 (W - k) by
    have h0 := hgen W (Nat.le_refl W)
    simpa only [Nat.sub_self, Nat.zero_add] using h0
  intro k
  induction k with
  | zero =>
    intro hk
    rw [bigSepFin_zero, remainingWorkers_ge _ _ _ _ _ (by omega)]
  | succ k ih =>
    intro hk
    rw [bigSepFin_succ, remainingWorkers_lt _ _ _ _ _ (by omega)]
    mt_start as ⟨hHead, hTail⟩
    mt_splitl [hHead]
    · mt_apply (hP ⟨W - (k + 1), by omega⟩)
      have hidx0 : (⟨W - (k + 1), by omega⟩ : Fin W) = ⟨W - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ := by ext; simp
      rw [hidx0]; mt_exact hHead
    · have hsub : W - (k + 1) + 1 = W - k := by omega
      rw [hsub]
      mt_apply (ih (by omega))
      have hmono :
          bigSepFin k (fun j : Fin k => P ⟨W - (k + 1) + (j.val + 1), by have := j.isLt; omega⟩) ⊢
          bigSepFin k (fun j : Fin k => P ⟨W - k + j.val, by have := j.isLt; omega⟩) := by
        refine bigSepFin_mono fun j => ?_
        have hidx : (⟨W - (k + 1) + (j.val + 1), by have := j.isLt; omega⟩ : Fin W) = ⟨W - k + j.val, by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
      mt_apply hmono; mt_exact hTail

/-- Assemble `remainingWorkers rt paddrs γ_bar W bs0 0` from the BSS `g_args` (96B) & `g_stacks` (32768B)
    buffers plus the three `bigSepFin W` arrays produced before the spawn loop. -/
private theorem build_remainingWorkers {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    (paddrs : BarrierStencilAddrs) (γ_bar : rt.BarrierHandle) (W : Nat)
    (bs0 argsBs stacksBs : List (BitVec 8))
    (hW4 : W ≤ 4) (hargsLen : argsBs.length = 96) (hstacksLen : stacksBs.length = 32768) :
    iprop(ptsToBytes paddrs.gArgsAddr (.own 1) argsBs ∗
          ptsToBytes paddrs.gStacksAddr (.own 1) stacksBs ∗
          bigSepFin W (rt.BarrierTok γ_bar 0) ∗
          bigSepFin W (fun i => ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0) ∗
          bigSepFin W (workerWriteSlice paddrs.gBufBAddr W bs0.length)) ⊢
      remainingWorkers rt paddrs γ_bar W bs0 0 := by
  have hargsTake := ptsToBytes_split_at (Extra := Extra) paddrs.gArgsAddr (.own 1) argsBs (W * 24) (by omega) (by omega)
  have hstksTake := ptsToBytes_split_at (Extra := Extra) paddrs.gStacksAddr (.own 1) stacksBs (W * 8192) (by omega) (by omega)
  mt_start as ⟨hArgsAll, ⟨hStksAll, ⟨hToks, ⟨hBufAs, hBufBs⟩⟩⟩⟩
  mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gArgsAddr (.own 1) argsBs ⊢
      iprop(ptsToBytes paddrs.gArgsAddr (.own 1) (argsBs.take (W * 24)) ∗
            ptsToBytes (paddrs.gArgsAddr + BitVec.ofNat 64 (W * 24)) (.own 1) (argsBs.drop (W * 24))) by rw [hargsTake]))
  mt_splitl [hArgsAll]; · mt_exact hArgsAll
  mt_intro ⟨hArgsW, _⟩
  mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gStacksAddr (.own 1) stacksBs ⊢
      iprop(ptsToBytes paddrs.gStacksAddr (.own 1) (stacksBs.take (W * 8192)) ∗
            ptsToBytes (paddrs.gStacksAddr + BitVec.ofNat 64 (W * 8192)) (.own 1) (stacksBs.drop (W * 8192))) by rw [hstksTake]))
  mt_splitl [hStksAll]; · mt_exact hStksAll
  mt_intro ⟨hStksW, _⟩
  mt_apply (ipm_elim_entails (ptsToBytes_split_stride paddrs.gArgsAddr 24 W (argsBs.take (W * 24)) (by simp [hargsLen]; omega) (by omega)))
  mt_splitl [hArgsW]; · mt_exact hArgsW
  mt_intro hArgsFin
  mt_apply (ipm_elim_entails (ptsToBytes_split_stride paddrs.gStacksAddr 8192 W (stacksBs.take (W * 8192)) (by simp [hstacksLen]; omega) (by omega)))
  mt_splitl [hStksW]; · mt_exact hStksW
  mt_intro hStksFin
  -- Zip the 5 `bigSepFin W` arrays together
  have hzip1 := (bigSepFin_sep (Extra := Extra) (n := W)
    (P := fun i : Fin W => iprop(∃ s : List (BitVec 8), ⌜s.length = 24⌝ ∗ ptsToBytes (paddrs.gArgsAddr + BitVec.ofNat 64 (24 * i.val)) (.own 1) s))
    (Q := fun i : Fin W => iprop(∃ s : List (BitVec 8), ⌜s.length = 8192⌝ ∗ ptsToBytes (paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) s))).2
  have hzip2 := (bigSepFin_sep (Extra := Extra) (n := W)
    (P := fun i : Fin W => rt.BarrierTok γ_bar 0 i)
    (Q := fun i : Fin W => iprop(ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0 ∗ workerWriteSlice paddrs.gBufBAddr W bs0.length i))).2
  have hzip3 := (bigSepFin_sep (Extra := Extra) (n := W)
    (P := fun i : Fin W => ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0)
    (Q := fun i : Fin W => workerWriteSlice paddrs.gBufBAddr W bs0.length i)).2
  have hzipAll := (bigSepFin_sep (Extra := Extra) (n := W)
    (P := fun i : Fin W => iprop((∃ s : List (BitVec 8), ⌜s.length = 24⌝ ∗ ptsToBytes (paddrs.gArgsAddr + BitVec.ofNat 64 (24 * i.val)) (.own 1) s) ∗
      (∃ s : List (BitVec 8), ⌜s.length = 8192⌝ ∗ ptsToBytes (paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) s)))
    (Q := fun i : Fin W => iprop(rt.BarrierTok γ_bar 0 i ∗
      (ptsToBytes paddrs.gBufAAddr (.own (workerFrac W i)) bs0 ∗ workerWriteSlice paddrs.gBufBAddr W bs0.length i)))).2
  mt_apply (bigSepFin_to_remaining rt paddrs γ_bar W bs0 _ ?_)
  · mt_apply hzipAll
    mt_splitl [hArgsFin, hStksFin]
    · mt_apply hzip1; mt_splitl [hArgsFin]; · mt_exact hArgsFin
      mt_exact hStksFin
    · mt_apply hzip2; mt_splitl [hToks]; · mt_exact hToks
      mt_apply hzip3; mt_splitl [hBufAs]; · mt_exact hBufAs
      mt_exact hBufBs
  · intro i
    mt_start as ⟨⟨⟨%argBs, ⟨%hasLen, hArgB⟩⟩, hStk⟩, ⟨hTok, ⟨hA, hB⟩⟩⟩
    unfold workerSpawnPkg
    mt_splitl [hArgB]
    · mt_apply (split_args_24_to_3words _ argBs hasLen); mt_exact hArgB
    mt_splitl [hStk]; · mt_exact hStk
    mt_splitl [hTok]; · mt_exact hTok
    mt_splitl [hA]; · mt_exact hA
    mt_exact hB

/-- Spawn loop at `pc + 0xa8..+0xe4`: fills `g_args[w]`, calls `mt_wg_add(&g_wg, 1)`, and spawns
    `stencil_worker(&g_args[w])` with 8 KiB stack `g_stacks[w]` for `w = 0 .. W - 1`. -/
private theorem c_main_spawn_loop
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {paddrs : BarrierStencilAddrs} {r : CMainRelocWords}
    {barInitPc wgInitPc wgAddPc wgWaitPc memeqPc : BitVec 64}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {N_mu N_gen N_wg : AtomSep.MtIris.Namespace} {γ_bar : rt.BarrierHandle} {γ_wg : rt.WgHandle}
    {W : Nat} {bs0 : List (BitVec 8)}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hrel : CMainRelocsOk paddrs addrs r barInitPc wgInitPc wgAddPc wgWaitPc memeqPc)
    (halignS : paddrs.stencilStepRangeAddr.toNat % 4 = 0)
    (hstacksAlign : paddrs.gStacksAddr.toNat % 16 = 0)
    (hstacksLow : 16 < paddrs.gStacksAddr.toNat)
    (hstacksHigh : paddrs.gStacksAddr.toNat + 32768 ≤ USER_VA_LIMIT)
    (hW1 : 1 ≤ W) (hW4 : W ≤ 4) (hlen_bound : bs0.length ≤ 65536) :
    let pc := addrs.cMainAddr
    let ws := cMainWords r
    let Q_wg : Fin W → MtIPropFor Extra :=
      fun j => ptsToBytes paddrs.gBufAAddr (.own (workerFrac W j)) (stencilRounds 4 bs0)
    ∀ (rem w : Nat) (rb0 rb : MachineRegs) (ex : ExclRes),
      rem = W - w → w < W →
      PreservesCalleeRegs rb0 rb →
      rb.x19 = BitVec.ofNat 64 bs0.length →
      rb.x20 = BitVec.ofNat 64 W →
      rb.x21 = paddrs.gWgAddr →
      rb.x22 = paddrs.gArgsAddr + BitVec.ofNat 64 (24 * w) →
      rb.x23 = paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x24 = paddrs.stencilWorkerAddr →
      rb.x25 = BitVec.ofNat 64 (w * bs0.length) →
      rb.x26 = BitVec.ofNat 64 (W - w) →
      iprop(rt.RuntimeCode ∗
            rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
              (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
              (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
            rt.WaitGroup N_wg paddrs.gWgAddr γ_wg W Q_wg ∗
            codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
            stencilWorkerCode paddrs addrs ∗
            codeWords pc ws ∗ erasedTrace ∗
            (singleThread (.own 1) ∨ multiThreaded) ∗
            regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            tpidrOwnAt tid dqTp tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            rt.WgAdder γ_wg w ∗
            remainingWorkers rt paddrs γ_bar W bs0 w ∗
            (∀ (rb' : MachineRegs) (_ : rb'.sp = rb0.sp ∧ rb'.x19 = BitVec.ofNat 64 bs0.length),
              multiThreaded -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              tpidrOwnAt tid dqTp tp -∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
              ownMtFrag (atTid tid (fragSigMask sm)) -∗
              rt.WgAdder γ_wg W -∗
              wpStop Program.pureMem stop tid ⊤ (pc + 0xe8#64))) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 0xa8#64) := by
  intro pc ws Q_wg rem
  induction rem with
  | zero => intro w _ _ _ hrem hw; omega
  | succ rem' ih =>
    intro w rb0 rb ex hrem hw hcal hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26
    have halign : pc.toNat % 4 = 0 := hrel.halign
    let argAddr := paddrs.gArgsAddr + BitVec.ofNat 64 (24 * w)
    let stkTop := paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    let stkBase := paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * w)
    have hWpos : 0 < W := by omega
    have hwMulLt : w * bs0.length < 2 ^ 64 := by
      have : w * bs0.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hlen_bound
      omega
    have hw1MulLt : (w + 1) * bs0.length < 2 ^ 64 := by
      have : (w + 1) * bs0.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hlen_bound
      omega
    have hx20_nz : (rb.x20 == 0#64) = false := by
      rw [hx20, beq_eq_false_iff_ne]
      intro h; have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2; omega
    have hudiv1 : (if (rb.x20 == 0#64) = true then 0#64 else rb.x25 / rb.x20) = BitVec.ofNat 64 (segStart W bs0.length w) := by
      simp only [hx20_nz, Bool.false_eq_true, ↓reduceIte]
      rw [hx25, hx20]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, segStart,
        Nat.mod_eq_of_lt hwMulLt, show W % 2 ^ 64 = W by omega]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hwMulLt)).symm
    have hx25_next : rb.x19 + rb.x25 = BitVec.ofNat 64 ((w + 1) * bs0.length) := by
      rw [hx19, hx25, ← BitVec.ofNat_add]; congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hudiv2 : (if (rb.x20 == 0#64) = true then 0#64 else BitVec.ofNat 64 ((w + 1) * bs0.length) / rb.x20) = BitVec.ofNat 64 (segEnd W bs0.length w) := by
      simp only [hx20_nz, Bool.false_eq_true, ↓reduceIte]
      rw [hx20]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, segEnd,
        Nat.mod_eq_of_lt hw1MulLt, show W % 2 ^ 64 = W by omega]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw1MulLt)).symm
    mt_start as ⟨#hRt, ⟨#hBar, ⟨#hWg, ⟨#hCodeS, ⟨#hCodeW, ⟨#hCode, ⟨#hTr, ⟨hTh, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hAdder, ⟨hRem, hCont⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rw [remainingWorkers_lt rt paddrs γ_bar W bs0 hw] at *
    mt_cases hRem as ⟨hPkg, hRemRest⟩
    unfold workerSpawnPkg at *
    mt_cases hPkg as ⟨⟨%a0, ⟨%a1, ⟨%a2, ⟨hA0, ⟨hA1, hA2⟩⟩⟩⟩⟩, ⟨⟨%stkBs, ⟨%hstkLen, hStk⟩⟩, ⟨hBarTok, ⟨hBufA, hBufB⟩⟩⟩⟩
    -- +0xa8..+0xc4: compute segStart/segEnd, fill g_args[w], call mt_wg_add(&g_wg, 1)
    let r1 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (segStart W bs0.length w) }
    let r2 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (segStart W bs0.length w), x25 := BitVec.ofNat 64 ((w + 1) * bs0.length) }
    let r3 : MachineRegs := { rb with x0 := paddrs.gWgAddr, x8 := BitVec.ofNat 64 (segStart W bs0.length w), x25 := BitVec.ofNat 64 ((w + 1) * bs0.length) }
    let r4 : MachineRegs := { rb with x0 := paddrs.gWgAddr, x1 := 1#64, x8 := BitVec.ofNat 64 (segStart W bs0.length w), x25 := BitVec.ofNat 64 ((w + 1) * bs0.length) }
    let r5 : MachineRegs := { rb with x0 := paddrs.gWgAddr, x1 := 1#64, x8 := BitVec.ofNat 64 (segStart W bs0.length w), x9 := BitVec.ofNat 64 (segEnd W bs0.length w), x25 := BitVec.ofNat 64 ((w + 1) * bs0.length) }
    let rCallWg : MachineRegs := { rb with x0 := paddrs.gWgAddr, x1 := 1#64, x8 := BitVec.ofNat 64 (segStart W bs0.length w), x9 := BitVec.ofNat 64 (segEnd W bs0.length w), x25 := BitVec.ofNat 64 ((w + 1) * bs0.length), x30 := pc + 0xc4#64 + 4#64 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xa8#64) (ws := ws) (idx := 42) (align4_add pc 0xa8#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := r1) (eval_udiv64_val (rb := rb) (rd := .x8) (rn := .x25) (rm := .x20) (vn := rb.x25) (vm := rb.x20) (by decide) rfl rfl)
        (by change { rb with x8 := if (rb.x20 == 0#64) = true then 0#64 else rb.x25 / rb.x20 } = r1; rw [hudiv1])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xa8#64 4#64 0xac#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xac#64) (ws := ws) (idx := 43) (align4_add pc 0xac#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := r2) (eval_add_reg64_val (rb := r1) (rd := .x25) (rn := .x19) (rm := .x25) (vn := rb.x19) (vm := rb.x25) (by decide) rfl rfl)
        (by change { rb with x8 := BitVec.ofNat 64 (segStart W bs0.length w), x25 := rb.x19 + rb.x25 } = r2; rw [hx25_next])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xac#64 4#64 0xb0#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xb0#64) (ws := ws) (idx := 44) (align4_add pc 0xb0#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := r2) (rd := .x0) (rm := .x21) (vm := paddrs.gWgAddr) (by decide) hx21) (rfl : _ = r3)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xb0#64 4#64 0xb4#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xb4#64) (ws := ws) (idx := 45) (align4_add pc 0xb4#64 halign rfl) rfl rfl
      (eval_flat (eval_movz32 (rb := r3) (rd := .x1) (imm := 1#16) (hw := 0) (by decide)) (rfl : _ = r4)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xb4#64 4#64 0xb8#64 rfl]
    -- +0xb8: str x19, [x22, #0x10]
    mt_apply (wpStop_step_str64_at (basePc := pc) (pc := pc + 0xb8#64) (ea := argAddr + 16#64) (ws := ws) (cidx := 46) (align4_add pc 0xb8#64 halign rfl) rfl rfl
      (rn := .x22) (rt := .x19) (off := 16#64) (old := a2) (rb := r4) (ex := ex) (by decide) (by decide)
      (show rb.x22 + 16#64 = argAddr + 16#64 by rw [hx22]))
    mt_frame; mt_intro hRegs hEx hA2
    rw [add_bv64_assoc pc 0xb8#64 4#64 0xbc#64 rfl]
    -- +0xbc: udiv x9, x25, x20
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xbc#64) (ws := ws) (idx := 47) (align4_add pc 0xbc#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := r5) (eval_udiv64_val (rb := r4) (rd := .x9) (rn := .x25) (rm := .x20) (vn := BitVec.ofNat 64 ((w + 1) * bs0.length)) (vm := rb.x20) (by decide) rfl rfl)
        (by change { rb with x0 := paddrs.gWgAddr, x1 := 1#64, x8 := BitVec.ofNat 64 (segStart W bs0.length w), x9 := if (rb.x20 == 0#64) = true then 0#64 else BitVec.ofNat 64 ((w + 1) * bs0.length) / rb.x20, x25 := BitVec.ofNat 64 ((w + 1) * bs0.length) } = r5; rw [hudiv2])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xbc#64 4#64 0xc0#64 rfl]
    -- +0xc0: stp x8, x9, [x22]
    mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0xc0#64) (ea := argAddr) (ws := ws) (cidx := 48) (align4_add pc 0xc0#64 halign rfl) rfl rfl
      (rn := .x22) (rt1 := .x8) (rt2 := .x9) (off := 0#64) (old1 := a0) (old2 := a1) (rb := r5) (ex := none) (by decide) (fun h => by cases h)
      (show rb.x22 + 0#64 = argAddr by rw [BitVec.add_zero, hx22]))
    mt_frame; mt_intro hRegs hEx hA0 hA1
    rw [add_bv64_assoc pc 0xc0#64 4#64 0xc4#64 rfl]
    -- +0xc4: bl mt_wg_add
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xc4#64) (ws := ws) (idx := 49) (align4_add pc 0xc4#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblWgAdd r5) (rfl : _ = rCallWg)))
    mt_frame; mt_intro hRegs
    mt_apply (rt.wg_add_one_spec (N := N_wg) (γ := γ_wg) (M := W) (k := w) (Q := Q_wg) (rb := rCallWg) (r := none)
      hrel.hwgAdd CoPset.subseteq_top rfl rfl hw)
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hAdder]; · mt_exact hAdder
    mt_intro %rbWg hcalWg hRegs hEx hAdder hWgTok
    mt_cases hcalWg as %hcalWg
    rw [show rCallWg.x30 = pc + 0xc8#64 by change pc + 0xc4#64 + 4#64 = pc + 0xc8#64; bv_omega]
    have hx19_w : rbWg.x19 = BitVec.ofNat 64 bs0.length := hcalWg.1.trans hx19
    have hx20_w : rbWg.x20 = BitVec.ofNat 64 W := hcalWg.2.1.trans hx20
    have hx21_w : rbWg.x21 = paddrs.gWgAddr := hcalWg.2.2.1.trans hx21
    have hx22_w : rbWg.x22 = argAddr := hcalWg.2.2.2.1.trans hx22
    have hx23_w : rbWg.x23 = stkTop := hcalWg.2.2.2.2.1.trans hx23
    have hx24_w : rbWg.x24 = paddrs.stencilWorkerAddr := hcalWg.2.2.2.2.2.1.trans hx24
    have hx25_w : rbWg.x25 = BitVec.ofNat 64 ((w + 1) * bs0.length) := hcalWg.2.2.2.2.2.2.1
    have hx26_w : rbWg.x26 = BitVec.ofNat 64 (W - w) := hcalWg.2.2.2.2.2.2.2.1.trans hx26
    -- +0xc8..+0xd4: mov x0, x24; mov x1, x22; mov x2, x23; bl mt_spawn
    let rs1 : MachineRegs := { rbWg with x0 := paddrs.stencilWorkerAddr }
    let rs2 : MachineRegs := { rbWg with x0 := paddrs.stencilWorkerAddr, x1 := argAddr }
    let rs3 : MachineRegs := { rbWg with x0 := paddrs.stencilWorkerAddr, x1 := argAddr, x2 := stkTop }
    let rCallSp : MachineRegs := { rbWg with x0 := paddrs.stencilWorkerAddr, x1 := argAddr, x2 := stkTop, x30 := pc + 0xd4#64 + 4#64 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xc8#64) (ws := ws) (idx := 50) (align4_add pc 0xc8#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbWg) (rd := .x0) (rm := .x24) (vm := paddrs.stencilWorkerAddr) (by decide) hx24_w) (rfl : _ = rs1)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xc8#64 4#64 0xcc#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xcc#64) (ws := ws) (idx := 51) (align4_add pc 0xcc#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rs1) (rd := .x1) (rm := .x22) (vm := argAddr) (by decide) hx22_w) (rfl : _ = rs2)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xcc#64 4#64 0xd0#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xd0#64) (ws := ws) (idx := 52) (align4_add pc 0xd0#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rs2) (rd := .x2) (rm := .x23) (vm := stkTop) (by decide) hx23_w) (rfl : _ = rs3)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xd0#64 4#64 0xd4#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xd4#64) (ws := ws) (idx := 53) (align4_add pc 0xd4#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblSpawn rs3) (rfl : _ = rCallSp)))
    mt_frame; mt_intro hRegs
    have hstkTopAlign : stkTop.toNat % 16 = 0 := by
      have : stkTop = paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) := rfl
      have hmul : (8192 * (w + 1)) % 16 = 0 := by omega
      bv_omega
    have hstkTopNe16 : stkTop ≠ 16#64 := by
      intro h; have h2 := congrArg BitVec.toNat h
      simp only [stkTop, BitVec.toNat_add, BitVec.toNat_ofNat] at h2
      have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
      have : (paddrs.gStacksAddr.toNat + 8192 * (w + 1)) % 2 ^ 64 = paddrs.gStacksAddr.toNat + 8192 * (w + 1) := by
        apply Nat.mod_eq_of_lt; omega
      omega
    have hstkBaseEq : stkTop - BitVec.ofNat 64 8192 = stkBase := by
      simp only [stkTop, stkBase]
      have : 8192 * (w + 1) = 8192 * w + 8192 := by omega
      rw [this, BitVec.ofNat_add]; bv_omega
    -- Call `rt.spawn_spec_ret` handing off worker `w`'s resources and discharging the child thread!
    let P_child : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗
            rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
              (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
              (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
            rt.WaitGroup N_wg paddrs.gWgAddr γ_wg W Q_wg ∗
            codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
            stencilWorkerCode paddrs addrs ∗
            ptsTo64 argAddr (.own 1) (BitVec.ofNat 64 (segStart W bs0.length w)) ∗
            ptsTo64 (argAddr + 8#64) (.own 1) (BitVec.ofNat 64 (segEnd W bs0.length w)) ∗
            ptsTo64 (argAddr + 16#64) (.own 1) (BitVec.ofNat 64 bs0.length) ∗
            rt.BarrierTok γ_bar 0 ⟨w, hw⟩ ∗
            ptsToBytes paddrs.gBufAAddr (.own (workerFrac W ⟨w, hw⟩)) bs0 ∗
            workerWriteSlice paddrs.gBufBAddr W bs0.length ⟨w, hw⟩ ∗
            rt.WgWorkerTok γ_wg w)
    let F_parent : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗
            rt.Barrier N_mu N_gen paddrs.gBarAddr γ_bar W
              (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
              (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0) ∗
            rt.WaitGroup N_wg paddrs.gWgAddr γ_wg W Q_wg ∗
            codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
            stencilWorkerCode paddrs addrs ∗
            codeWords pc ws ∗
            rt.WgAdder γ_wg (w + 1) ∗
            remainingWorkers rt paddrs γ_bar W bs0 (w + 1) ∗
            (∀ (rb' : MachineRegs) (_ : rb'.sp = rb0.sp ∧ rb'.x19 = BitVec.ofNat 64 bs0.length),
              multiThreaded -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              tpidrOwnAt tid dqTp tp -∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
              ownMtFrag (atTid tid (fragSigMask sm)) -∗
              rt.WgAdder γ_wg W -∗
              wpStop Program.pureMem stop tid ⊤ (pc + 0xe8#64)))
    mt_apply (rt.spawn_spec_ret (stop := stop) (tid := tid) (E := ⊤)
      (fn := paddrs.stencilWorkerAddr) (arg := argAddr) (stackTop := stkTop)
      (stackSize := 8192) (stackBytes := stkBs) (rb := rCallSp) (r := none)
      (dq := dqTp) (tp := tp) (sas := sas) (sm := sm) (P_child := P_child) (F := F_parent)
      hstkTopAlign (by omega) (by decide) hstkLen rfl rfl rfl hstkTopNe16 ?_ ?_)
    · -- Frame all preconditions of `rt.spawn_spec_ret`
      mt_splitl []; · mt_exact hRt
      mt_splitl [hTh]; · mt_exact hTh
      mt_splitl [hRegs]; · mt_exact hRegs
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hTp]; · mt_exact hTp
      mt_splitl [hSas]; · mt_exact hSas
      mt_splitl [hSm]; · mt_exact hSm
      mt_splitl []; · mt_exact hTr
      mt_splitl [hStk]; · rw [hstkBaseEq]; mt_exact hStk
      mt_splitl [hA0, hA1, hA2, hBarTok, hBufA, hBufB, hWgTok]
      · dsimp only [P_child]
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hBar
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hCodeS
        mt_splitl []; · mt_exact hCodeW
        mt_splitl [hA0]; · mt_exact hA0
        mt_splitl [hA1]; · mt_exact hA1
        mt_splitl [hA2]; · rw [show r4.readReg64 .x19 = BitVec.ofNat 64 bs0.length from hx19]; mt_exact hA2
        mt_splitl [hBarTok]; · mt_exact hBarTok
        mt_splitl [hBufA]; · mt_exact hBufA
        mt_splitl [hBufB]; · mt_exact hBufB
        mt_exact hWgTok
      · dsimp only [F_parent]
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hBar
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hCodeS
        mt_splitl []; · mt_exact hCodeW
        mt_splitl []; · mt_exact hCode
        mt_splitl [hAdder]; · mt_exact hAdder
        mt_splitl [hRemRest]; · mt_exact hRemRest
        mt_exact hCont
    · -- Parent continuation after `mt_spawn` returns to `pc + 0xd8`
      intro rbSp hcalSp
      rw [show rCallSp.x30 = pc + 0xd8#64 by change pc + 0xd4#64 + 4#64 = pc + 0xd8#64; bv_omega]
      dsimp only [F_parent]
      mt_start as ⟨#hMt, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hTr, ⟨#hRt, ⟨#hBar, ⟨#hWg, ⟨#hCodeS, ⟨#hCodeW, ⟨#hCode, ⟨hAdder, ⟨hRemRest, hCont⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have hx19_s : rbSp.x19 = BitVec.ofNat 64 bs0.length := hcalSp.1.trans hx19_w
      have hx20_s : rbSp.x20 = BitVec.ofNat 64 W := hcalSp.2.1.trans hx20_w
      have hx21_s : rbSp.x21 = paddrs.gWgAddr := hcalSp.2.2.1.trans hx21_w
      have hx22_s : rbSp.x22 = argAddr := hcalSp.2.2.2.1.trans hx22_w
      have hx23_s : rbSp.x23 = stkTop := hcalSp.2.2.2.2.1.trans hx23_w
      have hx24_s : rbSp.x24 = paddrs.stencilWorkerAddr := hcalSp.2.2.2.2.2.1.trans hx24_w
      have hx25_s : rbSp.x25 = BitVec.ofNat 64 ((w + 1) * bs0.length) := hcalSp.2.2.2.2.2.2.1.trans hx25_w
      have hx26_s : rbSp.x26 = BitVec.ofNat 64 (W - w) := hcalSp.2.2.2.2.2.2.2.1.trans hx26_w
      have hsp_s : rbSp.sp = rb0.sp := hcalSp.2.2.2.2.2.2.2.2.2.2.2.2.trans (hcalWg.2.2.2.2.2.2.2.2.2.2.2.2.trans hcal.2.2.2.2.2.2.2.2.2.2.2.2)
      -- +0xd8: subs x26, x26, #1; +0xdc: add x22, x22, #0x18; +0xe0: add x23, x23, #0x2, lsl #12; +0xe4: b.ne +0xa8
      let psEnd := AtomSep.subPState rbSp.x26 1#64
      let re1 : MachineRegs := { rbSp with x26 := rbSp.x26 - 1#64, pstate := psEnd }
      let re2 : MachineRegs := { rbSp with x22 := rbSp.x22 + 0x18#64, x26 := rbSp.x26 - 1#64, pstate := psEnd }
      let re3 : MachineRegs := { rbSp with x22 := rbSp.x22 + 0x18#64, x23 := rbSp.x23 + 0x2000#64, x26 := rbSp.x26 - 1#64, pstate := psEnd }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xd8#64) (ws := ws) (idx := 54) (align4_add pc 0xd8#64 halign rfl) rfl rfl
        (eval_flat (eval_subs_imm64_val (rb := rbSp) (rd := .x26) (rn := .x26) (imm := 1#12) (vn := rbSp.x26) (by decide) rfl) (rfl : _ = re1)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0xd8#64 4#64 0xdc#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xdc#64) (ws := ws) (idx := 55) (align4_add pc 0xdc#64 halign rfl) rfl rfl
        (eval_flat (eval_add_imm64_val (rb := re1) (rd := .x22) (rn := .x22) (imm := 0x18#12) (sh := false) (vn := rbSp.x22) (by decide) rfl) (rfl : _ = re2)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0xdc#64 4#64 0xe0#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xe0#64) (ws := ws) (idx := 56) (align4_add pc 0xe0#64 halign rfl) rfl rfl
        (eval_flat (eval_add_imm64_val (rb := re2) (rd := .x23) (rn := .x23) (imm := 2#12) (sh := true) (vn := rbSp.x23) (by decide) rfl) (rfl : _ = re3)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0xe0#64 4#64 0xe4#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xe4#64) (ws := ws) (idx := 57) (align4_add pc 0xe4#64 halign rfl) rfl rfl
        (eval_bne_0xa8 pc re3))
      mt_frame; mt_intro hRegs
      have hne_end : ConditionHolds .NE re3.pstate = decide (rem' ≠ 0) := by
        change ConditionHolds .NE (AtomSep.subPState rbSp.x26 1#64) = decide (rem' ≠ 0)
        rw [AtomSep.conditionHolds_NE_subPState, hx26_s]
        by_cases h0 : rem' = 0
        · have hw1 : W - w = 1 := by omega
          simp [h0, hw1]
        · have hne : BitVec.ofNat 64 (W - w) ≠ 1#64 := by
            intro h; have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2; omega
          simp [h0, hne]
      rw [hne_end]
      by_cases h0 : rem' = 0
      · simp only [show (decide (rem' ≠ 0) = true) = False by simp [h0], ↓reduceIte]
        have hwW : w + 1 = W := by omega
        have hp : re3.sp = rb0.sp ∧ re3.x19 = BitVec.ofNat 64 bs0.length := ⟨hsp_s, hx19_s⟩
        mt_specialize hCont with %re3 %hp hMt hRegs hEx hTp hSas hSm
        mt_apply hCont
        mt_apply (show rt.WgAdder γ_wg (w + 1) ⊢ rt.WgAdder γ_wg W by rw [hwW])
        mt_exact hAdder
      · simp only [show (decide (rem' ≠ 0) = true) = True by simp [h0], ↓reduceIte]
        have hx26_next : rbSp.x26 - 1#64 = BitVec.ofNat 64 (W - (w + 1)) := by
          rw [hx26_s]; have h1 : W - w = (W - (w + 1)) + 1 := by omega
          conv => lhs; rw [h1, BitVec.ofNat_add]
          bv_omega
        have hx22_next : rbSp.x22 + 0x18#64 = paddrs.gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) := by
          rw [hx22_s]; simp only [argAddr]
          rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
        have hx23_next : rbSp.x23 + 0x2000#64 = paddrs.gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + 1)) := by
          rw [hx23_s]; simp only [stkTop]
          rw [BitVec.add_assoc, show (0x2000#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, ← BitVec.ofNat_add,
            show 8192 * (w + 1) + 8192 = 8192 * (w + 1 + 1) by omega]
        have hih := ih (w + 1) re3 re3 none (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hx19_s hx20_s hx21_s hx22_next hx23_next hx24_s hx25_s hx26_next
        mt_apply hih
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hBar
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hCodeS
        mt_splitl []; · mt_exact hCodeW
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl []; · mt_apply BI.or_intro_r; mt_exact hMt
        mt_splitl [hRegs]; · mt_exact hRegs
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hTp]; · mt_exact hTp
        mt_splitl [hSas]; · mt_exact hSas
        mt_splitl [hSm]; · mt_exact hSm
        mt_splitl [hAdder]; · mt_exact hAdder
        mt_splitl [hRemRest]; · mt_exact hRemRest
        mt_intro %rbEnd %hpEnd hMtE hRegsE hExE hTpE hSasE hSmE hAddE
        have hpEnd' : rbEnd.sp = rb0.sp ∧ rbEnd.x19 = BitVec.ofNat 64 bs0.length :=
          ⟨hpEnd.1.trans hsp_s, hpEnd.2⟩
        mt_specialize hCont with %rbEnd %hpEnd' hMtE hRegsE hExE hTpE hSasE hSmE hAddE
        mt_exact hCont
    · -- Child thread obligation: invoke `stencil_worker_spec`!
      intro childTid childRb stackBytes' _ hcx0 hcsp _ hcsLen
      dsimp only [P_child]
      mt_start as ⟨#hRet, ⟨⟨#hRt, ⟨#hBar, ⟨#hWg, ⟨#hCodeS, ⟨#hCodeW, ⟨hA0, ⟨hA1, ⟨hA2, ⟨hBarTok, ⟨hBufA, ⟨hBufB, hWgTok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨_, ⟨hCStk, ⟨hCRegs, ⟨hCEx, ⟨_, ⟨_, ⟨_, #hCTr⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have hsplitC := ptsToBytes_split_at (Extra := Extra) (stkTop - BitVec.ofNat 64 8192) (.own 1) stackBytes' 8096 (by omega) (by omega)
      mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) (stkTop - BitVec.ofNat 64 8192) (.own 1) stackBytes' ⊢
          iprop(ptsToBytes (stkTop - BitVec.ofNat 64 8192) (.own 1) (stackBytes'.take 8096) ∗
                ptsToBytes (stkTop - BitVec.ofNat 64 8192 + BitVec.ofNat 64 8096) (.own 1) (stackBytes'.drop 8096)) by rw [hsplitC]))
      mt_splitl [hCStk]; · mt_exact hCStk
      mt_intro ⟨_, hStk96⟩
      have hWSpec := stencil_worker_spec (Extra := Extra) rt (paddrs := paddrs) (stop := stop)
        (tid := childTid) (N_mu := N_mu) (N_gen := N_gen) (N_wg := N_wg)
        (γ_bar := γ_bar) (γ_wg := γ_wg) (W := W) (i := ⟨w, hw⟩) (bs0 := bs0)
        (argAddr := argAddr) (stkBs := stackBytes'.drop 8096) (rb := childRb) (ex := none)
        halignS hWpos hlen_bound hcx0 (hcsp ▸ hstkTopAlign) (by simp [hcsLen])
      dsimp only at hWSpec
      mt_apply hWSpec
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hBar
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hCodeS
      mt_splitl []; · mt_exact hCodeW
      mt_splitl []; · mt_exact hCTr
      mt_splitl [hCRegs]; · mt_exact hCRegs
      mt_splitl [hCEx]; · mt_exact hCEx
      mt_splitl [hStk96]
      · rw [show childRb.sp - 96#64 = stkTop - BitVec.ofNat 64 8192 + BitVec.ofNat 64 8096 by rw [hcsp]; bv_omega]
        mt_exact hStk96
      mt_splitl [hA0]; · mt_exact hA0
      mt_splitl [hA1]; · mt_exact hA1
      mt_splitl [hA2]; · mt_exact hA2
      mt_splitl [hBarTok]; · mt_exact hBarTok
      mt_splitl [hBufA]; · mt_exact hBufA
      mt_splitl [hBufB]; · mt_exact hBufB
      mt_splitl [hWgTok]; · mt_exact hWgTok
      mt_exact hRet

/-- Sequential reference 4-round stencil loop at `pc + 0x108..+0x138`: computes `stencilRounds 4 bs0`
    in `g_ref_a` using `g_ref_b` as ping-pong scratch. -/
private theorem c_main_seq_ref_loop
    {paddrs : BarrierStencilAddrs} {addrs : MtRuntimeAddrs} {r : CMainRelocWords}
    {barInitPc wgInitPc wgAddPc wgWaitPc memeqPc : BitVec 64}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {bs0 : List (BitVec 8)}
    (hrel : CMainRelocsOk paddrs addrs r barInitPc wgInitPc wgAddPc wgWaitPc memeqPc)
    (halignS : paddrs.stencilStepRangeAddr.toNat % 4 = 0)
    (hlen_bound : bs0.length ≤ 65536) :
    let pc := addrs.cMainAddr
    let ws := cMainWords r
    ∀ (rem k : Nat) (otherBs : List (BitVec 8)) (rb0 rb : MachineRegs) (ex : ExclRes),
      rem = 4 - k → k < 4 →
      otherBs.length = bs0.length →
      PreservesCalleeRegs rb0 rb →
      rb.x19 = BitVec.ofNat 64 bs0.length →
      rb.x20 = paddrs.gRefAAddr →
      rb.x21 = paddrs.gRefBAddr →
      rb.x22 = BitVec.ofNat 64 k →
      iprop(codeWords (Extra := Extra) paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
            codeWords pc ws ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            ptsToBytes (if k % 2 == 0 then paddrs.gRefAAddr else paddrs.gRefBAddr) (.own 1) (stencilRounds k bs0) ∗
            ptsToBytes (if k % 2 == 0 then paddrs.gRefBAddr else paddrs.gRefAAddr) (.own 1) otherBs ∗
            (∀ (rb' : MachineRegs) (ex' : ExclRes) (_ : rb'.sp = rb0.sp ∧ rb'.x19 = BitVec.ofNat 64 bs0.length),
              regsOwnAt tid rb' -∗ exclMonAt tid ex' -∗
              ptsToBytes paddrs.gRefAAddr (.own 1) (stencilRounds 4 bs0) -∗
              wpStop Program.pureMem stop tid E (pc + 0x13c#64))) ⊢
        wpStop Program.pureMem stop tid E (pc + 0x108#64) := by
  intro pc ws rem
  induction rem with
  | zero => intro k _ _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k otherBs rb0 rb ex hrem hk hotherLen hcal hx19 hx20 hx21 hx22
    have halign : pc.toNat % 4 = 0 := hrel.halign
    let curSrc := if k % 2 == 0 then paddrs.gRefAAddr else paddrs.gRefBAddr
    let curDst := if k % 2 == 0 then paddrs.gRefBAddr else paddrs.gRefAAddr
    mt_start as ⟨#hCodeS, ⟨#hCode, ⟨#hTr, ⟨hRegs, ⟨hEx, ⟨hSrc, ⟨hDst, hCont⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x108#64) (ws := ws) (idx := 66) (align4_add pc 0x108#64 halign rfl) rfl rfl
      (eval_tbnz_w22_0x118 pc rb))
    mt_frame; mt_intro hRegs
    have hbit0 : rb.x22.getLsbD 0 = decide (k % 2 = 1) := by
      rw [hx22]; simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    rw [hbit0]
    have hAfter :
        ∀ rb1 : MachineRegs,
          PreservesCalleeRegs rb rb1 →
          rb1.x0 = curSrc → rb1.x1 = curDst →
          rb1.x19 = BitVec.ofNat 64 bs0.length →
          rb1.x20 = paddrs.gRefAAddr → rb1.x21 = paddrs.gRefBAddr →
          rb1.x22 = BitVec.ofNat 64 k →
          iprop(regsOwnAt (Extra := Extra) tid rb1 ∗ exclMonAt tid ex ∗
                ptsToBytes curSrc (.own 1) (stencilRounds k bs0) ∗
                ptsToBytes curDst (.own 1) otherBs ∗
                (∀ (rb' : MachineRegs) (ex' : ExclRes) (_ : rb'.sp = rb0.sp ∧ rb'.x19 = BitVec.ofNat 64 bs0.length),
                  regsOwnAt tid rb' -∗ exclMonAt tid ex' -∗
                  ptsToBytes paddrs.gRefAAddr (.own 1) (stencilRounds 4 bs0) -∗
                  wpStop Program.pureMem stop tid E (pc + 0x13c#64)) ∗
                codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
                codeWords pc ws ∗ erasedTrace) ⊢
            wpStop Program.pureMem stop tid E (pc + 0x120#64) := by
      intro rb1 hcal1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1 hx22_1
      mt_start as ⟨hRegs, ⟨hEx, ⟨hSrc, ⟨hDst, ⟨hCont, ⟨#hCodeS, ⟨#hCode, #hTr⟩⟩⟩⟩⟩⟩⟩
      let r1a : MachineRegs := { rb1 with x2 := 0#64 }
      let r1b : MachineRegs := { rb1 with x2 := 0#64, x3 := BitVec.ofNat 64 bs0.length }
      let r1c : MachineRegs := { rb1 with x2 := 0#64, x3 := BitVec.ofNat 64 bs0.length, x4 := BitVec.ofNat 64 bs0.length }
      let rCall : MachineRegs := { rb1 with x2 := 0#64, x3 := BitVec.ofNat 64 bs0.length, x4 := BitVec.ofNat 64 bs0.length, x30 := pc + 0x12c#64 + 4#64 }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x120#64) (ws := ws) (idx := 72) (align4_add pc 0x120#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb1) (rd := .x2) (rm := .xzr) (vm := 0#64) (by decide) rfl) (rfl : _ = r1a)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x120#64 4#64 0x124#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x124#64) (ws := ws) (idx := 73) (align4_add pc 0x124#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := r1a) (rd := .x3) (rm := .x19) (vm := BitVec.ofNat 64 bs0.length) (by decide) hx19_1) (rfl : _ = r1b)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x124#64 4#64 0x128#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x128#64) (ws := ws) (idx := 74) (align4_add pc 0x128#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := r1b) (rd := .x4) (rm := .x19) (vm := BitVec.ofNat 64 bs0.length) (by decide) hx19_1) (rfl : _ = r1c)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x128#64 4#64 0x12c#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x12c#64) (ws := ws) (idx := 75) (align4_add pc 0x12c#64 halign rfl) rfl rfl
        (eval_flat (hrel.hblStep r1c) (rfl : _ = rCall)))
      mt_frame; mt_intro hRegs
      mt_apply (stencil_step_range_spec (Extra := Extra) (dq := .own 1) (rb := rCall) (ex := ex)
        (start := 0) (stopIdx := bs0.length) (len := bs0.length)
        halignS (stencilRounds_length k bs0) hlen_bound (Nat.zero_le _) (Nat.le_refl _)
        (by simpa using hotherLen) hx0_1 hx1_1 rfl rfl rfl)
      mt_splitl []; · mt_exact hCodeS
      mt_splitl []; · mt_exact hTr
      mt_splitl [hRegs]; · mt_exact hRegs
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hSrc]; · mt_exact hSrc
      mt_splitl [hDst]; · rw [show curDst + BitVec.ofNat 64 0 = curDst by simp]; mt_exact hDst
      mt_intro %rb2 %ex2 %hcal2 hRegs hEx hSrc hDst
      rw [show rCall.x30 = pc + 0x130#64 by change pc + 0x12c#64 + 4#64 = pc + 0x130#64; bv_omega]
      have hx22_2 : rb2.x22 = BitVec.ofNat 64 k := hcal2.2.2.2.1.trans hx22_1
      have hx22_inc : rb2.x22 + 1#64 = BitVec.ofNat 64 (k + 1) := by
        rw [hx22_2, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      let r2a : MachineRegs := { rb2 with x22 := rb2.x22 + 1#64 }
      let rbNext : MachineRegs := { rb2 with x22 := rb2.x22 + 1#64, pstate := AtomSep.subPState (rb2.x22 + 1#64) 4#64 }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x130#64) (ws := ws) (idx := 76) (align4_add pc 0x130#64 halign rfl) rfl rfl
        (eval_flat (eval_add_imm64_val (rb := rb2) (rd := .x22) (rn := .x22) (imm := 1#12) (sh := false) (vn := rb2.x22) (by decide) rfl) (rfl : _ = r2a)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x130#64 4#64 0x134#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x134#64) (ws := ws) (idx := 77) (align4_add pc 0x134#64 halign rfl) rfl rfl
        (eval_flat (eval_subs_imm64_val (rb := r2a) (rd := .xzr) (rn := .x22) (imm := 4#12) (vn := rb2.x22 + 1#64) (by decide) rfl) (rfl : _ = rbNext)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x134#64 4#64 0x138#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x138#64) (ws := ws) (idx := 78) (align4_add pc 0x138#64 halign rfl) rfl rfl
        (eval_bne_0x108 pc rbNext))
      mt_frame; mt_intro hRegs
      have hdstEq : stencilRange (stencilRounds k bs0) 0 bs0.length = stencilRounds (k + 1) bs0 := by
        rw [← stencilRounds_length k bs0, stencilRange_full, ← stencilRounds_succ_right]
      mt_apply (ipm_ptsToBytes_rw (a1 := curDst + BitVec.ofNat 64 0) (a2 := curDst) (dq := .own 1) (by simp) hdstEq)
      mt_splitl [hDst]; · mt_exact hDst
      mt_intro hDst
      have hcmp4 : ConditionHolds .NE rbNext.pstate = decide (rem' ≠ 0) := by
        change ConditionHolds .NE (AtomSep.subPState (rb2.x22 + 1#64) 4#64) = decide (rem' ≠ 0)
        rw [AtomSep.conditionHolds_NE_subPState, hx22_inc]
        by_cases h0 : rem' = 0
        · have hk3 : k + 1 = 4 := by omega
          simp [h0, hk3]
        · have hne : BitVec.ofNat 64 (k + 1) ≠ 4#64 := by
            intro h; have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2; omega
          simp [h0, hne]
      rw [hcmp4]
      have hsp2 : rbNext.sp = rb0.sp :=
        hcal2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hcal1.2.2.2.2.2.2.2.2.2.2.2.2.trans hcal.2.2.2.2.2.2.2.2.2.2.2.2)
      have hx19_2 : rbNext.x19 = BitVec.ofNat 64 bs0.length := hcal2.1.trans hx19_1
      by_cases h0 : rem' = 0
      · have hk3 : k = 3 := by omega
        subst hk3
        simp only [show (decide (rem' ≠ 0) = true) = False by simp [h0], ↓reduceIte]
        have hp : rbNext.sp = rb0.sp ∧ rbNext.x19 = BitVec.ofNat 64 bs0.length := ⟨hsp2, hx19_2⟩
        mt_specialize hCont with %rbNext %ex2 %hp hRegs hEx
        mt_apply hCont
        mt_exact hDst
      · simp only [show (decide (rem' ≠ 0) = true) = True by simp [h0], ↓reduceIte]
        have hpar : ((k + 1) % 2 == 0) = !(k % 2 == 0) := by
          have : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases this with h | h <;> simp [Nat.add_mod, h]
        have hnextSrc : (if (k + 1) % 2 == 0 then paddrs.gRefAAddr else paddrs.gRefBAddr) = curDst := by
          simp only [curDst, hpar]; cases (k % 2 == 0) <;> rfl
        have hnextDst : (if (k + 1) % 2 == 0 then paddrs.gRefBAddr else paddrs.gRefAAddr) = curSrc := by
          simp only [curSrc, hpar]; cases (k % 2 == 0) <;> rfl
        have hih := ih (k + 1) (stencilRounds k bs0) rbNext rbNext ex2 (by omega) (by omega)
          (stencilRounds_length k bs0)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hx19_2 (hcal2.2.1.trans hx20_1) (hcal2.2.2.1.trans hx21_1) hx22_inc
        mt_apply hih
        mt_splitl []; · mt_exact hCodeS
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hTr
        mt_splitl [hRegs]; · mt_exact hRegs
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hDst]; · rw [hnextSrc]; mt_exact hDst
        mt_splitl [hSrc]; · rw [hnextDst]; mt_exact hSrc
        mt_intro %rbEnd %exEnd %hpEnd hRegsE hExE hRefE
        have hpEnd' : rbEnd.sp = rb0.sp ∧ rbEnd.x19 = BitVec.ofNat 64 bs0.length :=
          ⟨hpEnd.1.trans hsp2, hpEnd.2⟩
        mt_specialize hCont with %rbEnd %exEnd %hpEnd' hRegsE hExE hRefE
        mt_exact hCont
    by_cases hodd : k % 2 = 1
    · simp only [hodd, _root_.decide_true, ↓reduceIte]
      let rbO0 : MachineRegs := { rb with x0 := paddrs.gRefBAddr }
      let rbO1 : MachineRegs := { rb with x0 := paddrs.gRefBAddr, x1 := paddrs.gRefAAddr }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x118#64) (ws := ws) (idx := 70) (align4_add pc 0x118#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb) (rd := .x0) (rm := .x21) (vm := paddrs.gRefBAddr) (by decide) hx21) (rfl : _ = rbO0)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x118#64 4#64 0x11c#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x11c#64) (ws := ws) (idx := 71) (align4_add pc 0x11c#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := rbO0) (rd := .x1) (rm := .x20) (vm := paddrs.gRefAAddr) (by decide) hx20) (rfl : _ = rbO1)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x11c#64 4#64 0x120#64 rfl]
      have hcurSrc : curSrc = paddrs.gRefBAddr := by simp [curSrc, hodd]
      have hcurDst : curDst = paddrs.gRefAAddr := by simp [curDst, hodd]
      mt_apply (hAfter rbO1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hcurSrc.symm hcurDst.symm hx19 hx20 hx21 hx22)
      mt_frame
      mt_splitl [hSrc]; · rw [hcurSrc]; mt_exact hSrc
      rw [hcurDst]; mt_exact hDst
    · have heven : k % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      let rbE0 : MachineRegs := { rb with x0 := paddrs.gRefAAddr }
      let rbE1 : MachineRegs := { rb with x0 := paddrs.gRefAAddr, x1 := paddrs.gRefBAddr }
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x10c#64) (ws := ws) (idx := 67) (align4_add pc 0x10c#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := rb) (rd := .x0) (rm := .x20) (vm := paddrs.gRefAAddr) (by decide) hx20) (rfl : _ = rbE0)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x10c#64 4#64 0x110#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x110#64) (ws := ws) (idx := 68) (align4_add pc 0x110#64 halign rfl) rfl rfl
        (eval_flat (eval_mov64_val (rb := rbE0) (rd := .x1) (rm := .x21) (vm := paddrs.gRefBAddr) (by decide) hx21) (rfl : _ = rbE1)))
      mt_frame; mt_intro hRegs
      rw [add_bv64_assoc pc 0x110#64 4#64 0x114#64 rfl]
      mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x114#64) (ws := ws) (idx := 69) (align4_add pc 0x114#64 halign rfl) rfl rfl
        (eval_b_0x120 pc rbE1))
      mt_frame; mt_intro hRegs
      have hcurSrc : curSrc = paddrs.gRefAAddr := by simp [curSrc, heven]
      have hcurDst : curDst = paddrs.gRefBAddr := by simp [curDst, heven]
      mt_apply (hAfter rbE1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hcurSrc.symm hcurDst.symm hx19 hx20 hx21 hx22)
      mt_frame

/-! ## 3. Complete Parametric `c_main_spec` & `start_to_panicFree_spec` -/

/-- Address alignment & bounds preconditions for `barrier_stencil`'s static globals and functions. -/
public structure BarrierStencilLayoutOk (paddrs : BarrierStencilAddrs) : Prop where
  halignS : paddrs.stencilStepRangeAddr.toNat % 4 = 0
  hbarAlign : paddrs.gBarAddr.toNat % 4 = 0
  hbarBound : (paddrs.gBarAddr + 8#64).toNat + 4 ≤ USER_VA_LIMIT
  hwgAlign : paddrs.gWgAddr.toNat % 4 = 0
  hwgBound : paddrs.gWgAddr.toNat + 4 ≤ USER_VA_LIMIT
  hstacksAlign : paddrs.gStacksAddr.toNat % 16 = 0
  hstacksLow : 16 < paddrs.gStacksAddr.toNat
  hstacksHigh : paddrs.gStacksAddr.toNat + 32768 ≤ USER_VA_LIMIT

/-- Parametric specification for `barrier_stencil`'s `c_main` over an abstract
    `rt : MiniThreadRTIface Extra addrs`. Proves that on arbitrary `stdin` (`rem`), `c_main`
    completes without ever calling `mt_panic` and returns cleanly to `rb.x30`. -/
public theorem c_main_spec
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {paddrs : BarrierStencilAddrs}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {rb : MachineRegs} {ex : ExclRes}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rem stkBs dataBs bufABs bufBBs refABs refBBs barBs argsBs stacksBs : List (BitVec 8)}
    {wgOld : BitVec 32}
    (hlay : BarrierStencilLayoutOk paddrs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hstkLen : stkBs.length = 80)
    (hdataLen : dataBs.length = 65536)
    (hbufALen : bufABs.length = 65536)
    (hbufBLen : bufBBs.length = 65536)
    (hrefALen : refABs.length = 65536)
    (hrefBLen : refBBs.length = 65536)
    (hbarLen : barBs.length = 16)
    (hargsLen : argsBs.length = 96)
    (hstacksLen : stacksBs.length = 32768) :
    iprop(rt.RuntimeCode ∗
          codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
          stencilWorkerCode paddrs addrs ∗
          cMainCode paddrs addrs ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt tid rb ∗ exclMonAt tid ex ∗
          tpidrOwnAt tid dqTp tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          ownMtFrag (atTid tid (fragStdin rem)) ∗
          ptsToBytes (rb.sp - 80#64) (.own 1) stkBs ∗
          ptsToBytes paddrs.gDataAddr (.own 1) dataBs ∗
          ptsToBytes paddrs.gBufAAddr (.own 1) bufABs ∗
          ptsToBytes paddrs.gBufBAddr (.own 1) bufBBs ∗
          ptsToBytes paddrs.gRefAAddr (.own 1) refABs ∗
          ptsToBytes paddrs.gRefBAddr (.own 1) refBBs ∗
          ptsToBytes paddrs.gBarAddr (.own 1) barBs ∗
          ptsTo32 paddrs.gWgAddr (.own 1) wgOld ∗
          ptsToBytes paddrs.gArgsAddr (.own 1) argsBs ∗
          ptsToBytes paddrs.gStacksAddr (.own 1) stacksBs ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ addrs.cMainAddr := by
  let pc := addrs.cMainAddr
  let sp' := rb.sp - 80#64
  have hsp'_align : sp'.toNat % 16 = 0 := by change (rb.sp - 80#64).toNat % 16 = 0; bv_omega
  mt_start as ⟨#hRt, ⟨#hCodeS, ⟨#hCodeW, ⟨#hCodeM0, ⟨#hTr, ⟨hSingle, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStdin, ⟨hStk, ⟨hData, ⟨hBufA, ⟨hBufB, ⟨hRefA, ⟨hRefB, ⟨hBarB, ⟨hWg32, ⟨hArgs, ⟨hStacks, hCont⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  unfold cMainCode at *
  mt_cases hCodeM0 as ⟨%r, ⟨%barInitPc, ⟨%wgInitPc, ⟨%wgAddPc, ⟨%wgWaitPc, ⟨%memeqPc, ⟨%hrel, hCode⟩⟩⟩⟩⟩⟩⟩
  have halign : pc.toNat % 4 = 0 := hrel.halign
  let ws := cMainWords r
  -- Split 80B stack frame into 10 words
  mt_apply (ipm_elim_entails (split_stack_80_to_10words (Extra := Extra) sp' stkBs hstkLen))
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨hS0, ⟨_, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, hS9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Prologue +0x00..+0x24
  let rb1 : MachineRegs := { rb with sp := sp' }
  let rb2 : MachineRegs := { rb with x20 := paddrs.gDataAddr, sp := sp' }
  let rb3 : MachineRegs := { rb with x0 := paddrs.gDataAddr, x20 := paddrs.gDataAddr, sp := sp' }
  let rb4 : MachineRegs := { rb with x0 := paddrs.gDataAddr, x1 := 0x10000#64, x20 := paddrs.gDataAddr, sp := sp' }
  let rCallRead : MachineRegs := { rb with x0 := paddrs.gDataAddr, x1 := 0x10000#64, x20 := paddrs.gDataAddr, x30 := pc + 0x24#64 + 4#64, sp := sp' }
  mt_apply (wpStop_step_str64_preIdx_at (basePc := pc) (pc := pc) (ea := sp') (ws := ws) (cidx := 0) halign rfl (by bv_omega)
    (rn := .sp) (rt := .x30) (off := -80#64) (old := v0) (rb := rb) (ex := ex) (by decide) (fun _ => hsp)
    (by simp [MachineRegs.readReg64, sp']; bv_omega))
  mt_frame; mt_intro hRegs hEx hS0
  mt_apply (ipm_regs_rw tid (show rb.writeReg64 .sp sp' = rb1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 4#64) (ea := sp' + 64#64) (ws := ws) (cidx := 1) (align4_add pc 4#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (off := 64#64) (old1 := v8) (old2 := v9) (rb := rb1) (ex := none) (by decide) (fun _ => hsp'_align) rfl)
  rw [add_bv64_assoc sp' 64#64 8#64 72#64 rfl, add_bv64_assoc pc 4#64 4#64 8#64 rfl]
  mt_frame; mt_intro hRegs hEx hS8 hS9
  mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 8#64) (ws := ws) (idx := 2) (rb := rb1) (align4_add pc 8#64 halign rfl) rfl rfl rfl hrel.hpairData)
  mt_frame; mt_intro hRegs
  mt_apply (ipm_regs_rw tid (show rb1.writeReg64 .x20 paddrs.gDataAddr = rb2 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs
  rw [add_bv64_assoc pc 8#64 8#64 0x10#64 rfl]
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x10#64) (ws := ws) (idx := 4) (align4_add pc 0x10#64 halign rfl) rfl rfl
    (eval_flat (eval_mov64_val (rb := rb2) (rd := .x0) (rm := .x20) (vm := paddrs.gDataAddr) (by decide) rfl) (rfl : _ = rb3)))
  mt_frame; mt_intro hRegs
  rw [add_bv64_assoc pc 0x10#64 4#64 0x14#64 rfl]
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x14#64) (ws := ws) (idx := 5) (align4_add pc 0x14#64 halign rfl) rfl rfl
    (eval_flat (eval_movz32 (rb := rb3) (rd := .x1) (imm := 1#16) (hw := 16) (by decide)) (rfl : _ = rb4)))
  mt_frame; mt_intro hRegs
  rw [add_bv64_assoc pc 0x14#64 4#64 0x18#64 rfl]
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0x18#64) (ea := sp' + 16#64) (ws := ws) (cidx := 6) (align4_add pc 0x18#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x26) (rt2 := .x25) (off := 16#64) (old1 := v2) (old2 := v3) (rb := rb4) (ex := none) (by decide) (fun _ => hsp'_align) rfl)
  rw [add_bv64_assoc sp' 16#64 8#64 24#64 rfl, add_bv64_assoc pc 0x18#64 4#64 0x1c#64 rfl]
  mt_frame; mt_intro hRegs hEx hS2 hS3
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0x1c#64) (ea := sp' + 32#64) (ws := ws) (cidx := 7) (align4_add pc 0x1c#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x24) (rt2 := .x23) (off := 32#64) (old1 := v4) (old2 := v5) (rb := rb4) (ex := none) (by decide) (fun _ => hsp'_align) rfl)
  rw [add_bv64_assoc sp' 32#64 8#64 40#64 rfl, add_bv64_assoc pc 0x1c#64 4#64 0x20#64 rfl]
  mt_frame; mt_intro hRegs hEx hS4 hS5
  mt_apply (wpStop_step_stp64_offset_at (basePc := pc) (pc := pc + 0x20#64) (ea := sp' + 48#64) (ws := ws) (cidx := 8) (align4_add pc 0x20#64 halign rfl) rfl rfl
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (off := 48#64) (old1 := v6) (old2 := v7) (rb := rb4) (ex := none) (by decide) (fun _ => hsp'_align) rfl)
  rw [add_bv64_assoc sp' 48#64 8#64 56#64 rfl, add_bv64_assoc pc 0x20#64 4#64 0x24#64 rfl]
  mt_frame; mt_intro hRegs hEx hS6 hS7
  -- +0x24: bl mt_read_stdin_limit(g_data, 65536)
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x24#64) (ws := ws) (idx := 9) (align4_add pc 0x24#64 halign rfl) rfl rfl
    (eval_flat (hrel.hblRead rb4) (rfl : _ = rCallRead)))
  mt_frame; mt_intro hRegs
  have hReadSpec := rt.read_stdin_limit_spec (stop := stop) (tid := tid) (E := ⊤)
    (buf := paddrs.gDataAddr) (rb := rCallRead) (rem := rem) (oldBuf := dataBs)
    (limit := 65536) (r := none) rfl rfl (by omega) (by decide) (by omega)
  dsimp only at hReadSpec
  mt_apply hReadSpec
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hTr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rbR hR hRegs _ hData hEx
  mt_cases hR as %hR
  obtain ⟨hcalR, hx0R⟩ := hR
  rw [show rCallRead.x30 = pc + 0x28#64 by change pc + 0x24#64 + 4#64 = pc + 0x28#64; bv_omega]
  let bs0 := rem.take 65536
  have hbs0LenLe : bs0.length ≤ 65536 := List.length_take_le 65536 rem
  have hspR : rbR.sp = sp' := hcalR.2.2.2.2.2.2.2.2.2.2.2.2
  have hx20R : rbR.x20 = paddrs.gDataAddr := hcalR.2.1
  -- +0x28: cbz x0, +0x158
  mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x28#64) (ws := ws) (idx := 10) (align4_add pc 0x28#64 halign rfl) rfl rfl
    (eval_cbz_x0_0x158 pc rbR))
  mt_frame; mt_intro hRegs
  by_cases hlen0 : bs0.length = 0
  · -- Early exit (`len == 0`) directly to epilogue `+0x158`
    have hz : (rbR.x0 == 0#64) = true := by rw [hx0R, hlen0]; rfl
    simp only [hz, ↓reduceIte]
    have hepi := c_main_epilogue (Extra := Extra) (stop := stop) (tid := tid) (E := ⊤) (pc := pc) (r := r) (rb0 := rb) (rb := rbR) halign hsp hspR
    dsimp only at hepi
    mt_apply hepi
    mt_frame
  · -- Main path (`1 ≤ bs0.length ≤ 65536`)
    have hnz : (rbR.x0 == 0#64) = false := by
      rw [hx0R, beq_eq_false_iff_ne]
      intro h; have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2
      have hne0 : (rem.take 65536).length ≠ 0 := hlen0
      have hle0 : (rem.take 65536).length ≤ 65536 := hbs0LenLe
      omega
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    -- Split `g_data`, `g_buf_a`, `g_buf_b`, `g_ref_a`, `g_ref_b` at `bs0.length`
    have hsplitData := ptsToBytes_split_at (Extra := Extra) paddrs.gDataAddr (.own 1) (bs0 ++ dataBs.drop bs0.length) bs0.length (by simp) (by simp [hdataLen]; omega)
    have htakeData : (bs0 ++ dataBs.drop bs0.length).take bs0.length = bs0 := by simp
    mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gDataAddr (.own 1) (bs0 ++ dataBs.drop bs0.length) ⊢
        iprop(ptsToBytes paddrs.gDataAddr (.own 1) bs0 ∗
              ptsToBytes (paddrs.gDataAddr + BitVec.ofNat 64 bs0.length) (.own 1) ((bs0 ++ dataBs.drop bs0.length).drop bs0.length)) by rw [hsplitData, htakeData]))
    mt_splitl [hData]; · mt_exact hData
    mt_intro ⟨hDataN, _⟩
    have hsplitA := ptsToBytes_split_at (Extra := Extra) paddrs.gBufAAddr (.own 1) bufABs bs0.length (by omega) (by omega)
    mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gBufAAddr (.own 1) bufABs ⊢
        iprop(ptsToBytes paddrs.gBufAAddr (.own 1) (bufABs.take bs0.length) ∗
              ptsToBytes (paddrs.gBufAAddr + BitVec.ofNat 64 bs0.length) (.own 1) (bufABs.drop bs0.length)) by rw [hsplitA]))
    mt_splitl [hBufA]; · mt_exact hBufA
    mt_intro ⟨hBufAN, _⟩
    have hsplitB := ptsToBytes_split_at (Extra := Extra) paddrs.gBufBAddr (.own 1) bufBBs bs0.length (by omega) (by omega)
    mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gBufBAddr (.own 1) bufBBs ⊢
        iprop(ptsToBytes paddrs.gBufBAddr (.own 1) (bufBBs.take bs0.length) ∗
              ptsToBytes (paddrs.gBufBAddr + BitVec.ofNat 64 bs0.length) (.own 1) (bufBBs.drop bs0.length)) by rw [hsplitB]))
    mt_splitl [hBufB]; · mt_exact hBufB
    mt_intro ⟨hBufBN, _⟩
    have hsplitRA := ptsToBytes_split_at (Extra := Extra) paddrs.gRefAAddr (.own 1) refABs bs0.length (by omega) (by omega)
    mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gRefAAddr (.own 1) refABs ⊢
        iprop(ptsToBytes paddrs.gRefAAddr (.own 1) (refABs.take bs0.length) ∗
              ptsToBytes (paddrs.gRefAAddr + BitVec.ofNat 64 bs0.length) (.own 1) (refABs.drop bs0.length)) by rw [hsplitRA]))
    mt_splitl [hRefA]; · mt_exact hRefA
    mt_intro ⟨hRefAN, _⟩
    have hsplitRB := ptsToBytes_split_at (Extra := Extra) paddrs.gRefBAddr (.own 1) refBBs bs0.length (by omega) (by omega)
    mt_apply (ipm_elim_entails (show ptsToBytes (Extra := Extra) paddrs.gRefBAddr (.own 1) refBBs ⊢
        iprop(ptsToBytes paddrs.gRefBAddr (.own 1) (refBBs.take bs0.length) ∗
              ptsToBytes (paddrs.gRefBAddr + BitVec.ofNat 64 bs0.length) (.own 1) (refBBs.drop bs0.length)) by rw [hsplitRB]))
    mt_splitl [hRefB]; · mt_exact hRefB
    mt_intro ⟨hRefBN, _⟩
    -- +0x2c..+0x40: setup copy loop
    let rc1 : MachineRegs := { rbR with x19 := BitVec.ofNat 64 bs0.length }
    let rc2 : MachineRegs := { rbR with x8 := 0#64, x19 := BitVec.ofNat 64 bs0.length }
    let rc3 : MachineRegs := { rbR with x8 := 0#64, x9 := paddrs.gBufAAddr, x19 := BitVec.ofNat 64 bs0.length }
    let rc4 : MachineRegs := { rbR with x8 := 0#64, x9 := paddrs.gBufAAddr, x10 := paddrs.gRefAAddr, x19 := BitVec.ofNat 64 bs0.length }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x2c#64) (ws := ws) (idx := 11) (align4_add pc 0x2c#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbR) (rd := .x19) (rm := .x0) (vm := BitVec.ofNat 64 bs0.length) (by decide) hx0R) (rfl : _ = rc1)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x2c#64 4#64 0x30#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x30#64) (ws := ws) (idx := 12) (align4_add pc 0x30#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rc1) (rd := .x8) (rm := .xzr) (vm := 0#64) (by decide) rfl) (rfl : _ = rc2)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x30#64 4#64 0x34#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x34#64) (ws := ws) (idx := 13) (rb := rc2) (align4_add pc 0x34#64 halign rfl) rfl rfl rfl hrel.hpairBufA)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rc2.writeReg64 .x9 paddrs.gBufAAddr = rc3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x34#64 8#64 0x3c#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x3c#64) (ws := ws) (idx := 15) (rb := rc3) (align4_add pc 0x3c#64 halign rfl) rfl rfl rfl hrel.hpairRefA)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rc3.writeReg64 .x10 paddrs.gRefAAddr = rc4 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x3c#64 8#64 0x44#64 rfl]
    -- Copy loop (`g_data -> g_buf_a, g_ref_a`)
    mt_apply (c_main_copy_loop (Extra := Extra) (r := r) halign rfl hbs0LenLe
      bs0.length 0 (bufABs.take bs0.length) (refABs.take bs0.length) rc4 rc4 none
      (by omega) (by omega) (by simp [hbufALen]; omega) (by simp [hrefALen]; omega)
      (fun _ hj => by omega) (fun _ hj => by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl hx20R)
    mt_frame
    mt_intro %rbC %hcalC hRegs hEx _ hBufAN hRefAN
    have hx19C : rbC.x19 = BitVec.ofNat 64 bs0.length := hcalC.1
    have hspC : rbC.sp = sp' := hcalC.2.2.2.2.2.2.2.2.2.2.2.2.trans hspR
    -- +0x5c..+0x74: compute W = min(len, 4), call mt_barrier_init(&g_bar, W)
    let W := min bs0.length 4
    have hW1 : 1 ≤ W := by omega
    have hW4 : W ≤ 4 := by omega
    have hcselW : (if ConditionHolds .CC (AtomSep.subPState rbC.x19 4#64) then rbC.x19 else 4#64) =
        BitVec.ofNat 64 W := by
      rw [hx19C, AtomSep.conditionHolds_CC_subPState]
      by_cases hlt : bs0.length < 4
      · have hbv : BitVec.ofNat 64 bs0.length < 4#64 := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
        simp [hbv, W, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · have hbv : ¬ (BitVec.ofNat 64 bs0.length < 4#64) := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
        simp [hbv, W, Nat.min_eq_right (show 4 ≤ bs0.length by omega)]
    let psW := AtomSep.subPState rbC.x19 4#64
    let rbB1 : MachineRegs := { rbC with pstate := psW }
    let rbB2 : MachineRegs := { rbC with x8 := 4#64, pstate := psW }
    let rbB3 : MachineRegs := { rbC with x0 := paddrs.gBarAddr, x8 := 4#64, pstate := psW }
    let rbB4 : MachineRegs := { rbC with x0 := paddrs.gBarAddr, x8 := 4#64, x20 := BitVec.ofNat 64 W, pstate := psW }
    let rbB5 : MachineRegs := { rbC with x0 := paddrs.gBarAddr, x1 := ((BitVec.ofNat 64 W).truncate 32).zeroExtend 64, x8 := 4#64, x20 := BitVec.ofNat 64 W, pstate := psW }
    let rCallBar : MachineRegs := { rbC with x0 := paddrs.gBarAddr, x1 := ((BitVec.ofNat 64 W).truncate 32).zeroExtend 64, x8 := 4#64, x20 := BitVec.ofNat 64 W, x30 := pc + 0x74#64 + 4#64, pstate := psW }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x5c#64) (ws := ws) (idx := 23) (align4_add pc 0x5c#64 halign rfl) rfl rfl
      (eval_flat (eval_subs_imm64_val (rb := rbC) (rd := .xzr) (rn := .x19) (imm := 4#12) (vn := rbC.x19) (by decide) rfl) (rfl : _ = rbB1)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x5c#64 4#64 0x60#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x60#64) (ws := ws) (idx := 24) (align4_add pc 0x60#64 halign rfl) rfl rfl
      (eval_flat (eval_movz32 (rb := rbB1) (rd := .x8) (imm := 4#16) (hw := 0) (by decide)) (rfl : _ = rbB2)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x60#64 4#64 0x64#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x64#64) (ws := ws) (idx := 25) (rb := rbB2) (align4_add pc 0x64#64 halign rfl) rfl rfl rfl hrel.hpairBar)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rbB2.writeReg64 .x0 paddrs.gBarAddr = rbB3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x64#64 8#64 0x6c#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x6c#64) (ws := ws) (idx := 27) (align4_add pc 0x6c#64 halign rfl) rfl rfl
      (eval_flat (rbFlat := rbB4) (eval_csel64_val (rb := rbB3) (rd := .x20) (rn := .x19) (rm := .x8) (cc := .CC) (vn := rbC.x19) (vm := 4#64) (by decide) rfl rfl)
        (by change { rbC with x0 := paddrs.gBarAddr, x8 := 4#64, x20 := if ConditionHolds .CC psW then rbC.x19 else 4#64, pstate := psW } = rbB4; dsimp only [psW]; rw [hcselW])))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x6c#64 4#64 0x70#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x70#64) (ws := ws) (idx := 28) (align4_add pc 0x70#64 halign rfl) rfl rfl
      (eval_flat (eval_mov32_val (rb := rbB4) (rd := .x1) (rm := .x20) (vm := BitVec.ofNat 64 W) (by decide) rfl) (rfl : _ = rbB5)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x70#64 4#64 0x74#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x74#64) (ws := ws) (idx := 29) (align4_add pc 0x74#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblBarInit rbB5) (rfl : _ = rCallBar)))
    mt_frame; mt_intro hRegs
    mt_apply (rt.barrier_init_spec (b := paddrs.gBarAddr) (n := W) (bs := barBs) (rb := rCallBar) (r := none)
      hrel.hbarInit rfl
      (show (((BitVec.ofNat 64 W).truncate 32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 W by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega)
      hbarLen)
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hBarB]; · mt_exact hBarB
    mt_intro hRegs hEx hBarInit
    rw [show rCallBar.x30 = pc + 0x78#64 by change pc + 0x74#64 + 4#64 = pc + 0x78#64; bv_omega]
    -- Allocate reusable generation barrier `rt.Barrier` via `rt.barrier_alloc` + `barrier_shift_round`!
    let N_mu := nsChild nsRoot 0
    let N_gen := nsChild nsRoot 1
    let N_wg := nsChild nsRoot 2
    mt_apply (ipm_elim_fupd_wpStop (rt.barrier_alloc N_mu N_gen ⊤ W
      (barP paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
      (barQ paddrs.gBufAAddr paddrs.gBufBAddr W bs0)
      (nsChild_disjoint nsRoot (by decide)) hlay.hbarAlign hlay.hbarBound (by omega) (by omega)
      (fun rd => barrier_shift_round paddrs.gBufAAddr paddrs.gBufBAddr W bs0 hW1 hW4 (Nat.le_trans hbs0LenLe (by decide)) _ rd)))
    mt_splitl [hBarInit]; · mt_exact hBarInit
    mt_intro ⟨%γ_bar, ⟨#hBar, hBarToks⟩⟩
    -- +0x78..+0x84: call mt_wg_init(&g_wg)
    let rbW1 : MachineRegs := { rCallBar with x21 := paddrs.gWgAddr }
    let rbW2 : MachineRegs := { rCallBar with x0 := paddrs.gWgAddr, x21 := paddrs.gWgAddr }
    let rCallWgI : MachineRegs := { rCallBar with x0 := paddrs.gWgAddr, x21 := paddrs.gWgAddr, x30 := pc + 0x84#64 + 4#64 }
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x78#64) (ws := ws) (idx := 30) (rb := rCallBar) (align4_add pc 0x78#64 halign rfl) rfl rfl rfl hrel.hpairWg1)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rCallBar.writeReg64 .x21 paddrs.gWgAddr = rbW1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x78#64 8#64 0x80#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x80#64) (ws := ws) (idx := 32) (align4_add pc 0x80#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbW1) (rd := .x0) (rm := .x21) (vm := paddrs.gWgAddr) (by decide) rfl) (rfl : _ = rbW2)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x80#64 4#64 0x84#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x84#64) (ws := ws) (idx := 33) (align4_add pc 0x84#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblWgInit rbW2) (rfl : _ = rCallWgI)))
    mt_frame; mt_intro hRegs
    mt_apply (rt.wg_init_spec (wg := paddrs.gWgAddr) (old := wgOld) (rb := rCallWgI) (r := none) hrel.hwgInit rfl)
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hWg32]; · mt_exact hWg32
    mt_intro hRegs hEx hWgZero
    rw [show rCallWgI.x30 = pc + 0x88#64 by change pc + 0x84#64 + 4#64 = pc + 0x88#64; bv_omega]
    -- Allocate WaitGroup `rt.WaitGroup` via `rt.wg_alloc`!
    let Q_wg : Fin W → MtIPropFor Extra :=
      fun j => ptsToBytes paddrs.gBufAAddr (.own (workerFrac W j)) (stencilRounds 4 bs0)
    mt_apply (ipm_elim_fupd_wpStop (rt.wg_alloc N_wg ⊤ W Q_wg hlay.hwgAlign hlay.hwgBound (by omega)))
    mt_splitl [hWgZero]; · mt_exact hWgZero
    mt_intro ⟨%γ_wg, ⟨#hWg, ⟨hWgAdder, hWgWaiter⟩⟩⟩
    -- +0x88..+0xa4: spawn loop setup
    let rs0 : MachineRegs := { rCallWgI with x25 := 0#64 }
    let rs1 : MachineRegs := { rCallWgI with x22 := paddrs.gArgsAddr, x25 := 0#64 }
    let rs2 : MachineRegs := { rCallWgI with x22 := paddrs.gArgsAddr, x23 := paddrs.gStacksAddr + 8192#64, x25 := 0#64 }
    let rs3 : MachineRegs := { rCallWgI with x22 := paddrs.gArgsAddr, x23 := paddrs.gStacksAddr + 8192#64, x24 := paddrs.stencilWorkerAddr, x25 := 0#64 }
    let rs4 : MachineRegs := { rCallWgI with x22 := paddrs.gArgsAddr, x23 := paddrs.gStacksAddr + 8192#64, x24 := paddrs.stencilWorkerAddr, x25 := 0#64, x26 := BitVec.ofNat 64 W }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x88#64) (ws := ws) (idx := 34) (align4_add pc 0x88#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rCallWgI) (rd := .x25) (rm := .xzr) (vm := 0#64) (by decide) rfl) (rfl : _ = rs0)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x88#64 4#64 0x8c#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x8c#64) (ws := ws) (idx := 35) (rb := rs0) (align4_add pc 0x8c#64 halign rfl) rfl rfl rfl hrel.hpairArgs)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rs0.writeReg64 .x22 paddrs.gArgsAddr = rs1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x8c#64 8#64 0x94#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x94#64) (ws := ws) (idx := 37) (rb := rs1) (align4_add pc 0x94#64 halign rfl) rfl rfl rfl hrel.hpairStacks)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rs1.writeReg64 .x23 (paddrs.gStacksAddr + 8192#64) = rs2 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x94#64 8#64 0x9c#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x9c#64) (ws := ws) (idx := 39) (rb := rs2) (align4_add pc 0x9c#64 halign rfl) rfl rfl rfl hrel.hpairWorker)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rs2.writeReg64 .x24 paddrs.stencilWorkerAddr = rs3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x9c#64 8#64 0xa4#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xa4#64) (ws := ws) (idx := 41) (align4_add pc 0xa4#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rs3) (rd := .x26) (rm := .x20) (vm := BitVec.ofNat 64 W) (by decide) rfl) (rfl : _ = rs4)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xa4#64 4#64 0xa8#64 rfl]
    -- Split `g_buf_a` into `W` read fractions and `g_buf_b` into `W` disjoint write slices, then pack `remainingWorkers`
    mt_apply (ipm_elim_entails (ptsToBytes_split_fracs (Extra := Extra) (addr := paddrs.gBufAAddr) (bs := bs0) hW1 hW4).1)
    mt_splitl [hBufAN]; · mt_exact hBufAN
    mt_intro hBufAFracs
    have hbufBToSlices :
        ptsToBytes (Extra := Extra) paddrs.gBufBAddr (.own 1) (bufBBs.take bs0.length) ⊢
          bigSepFin W (workerWriteSlice paddrs.gBufBAddr W bs0.length) := by
      have hblen : (bufBBs.take bs0.length).length = bs0.length := by simp [hbufBLen]; omega
      refine (ptsToBytes_split_slices (Extra := Extra) (addr := paddrs.gBufBAddr) (dq := .own 1)
        (bs := bufBBs.take bs0.length) (W := W) (by omega) (by omega)).1.trans ?_
      rw [hblen]
      refine bigSepFin_mono fun i => ?_
      mt_start as hSl
      unfold workerWriteSlice
      mt_exists (((bufBBs.take bs0.length).drop (segStart W bs0.length i.val)).take (segEnd W bs0.length i.val - segStart W bs0.length i.val))
      mt_splitl []
      · mt_pure; have hse := segEnd_le_len (len := bs0.length) (by omega) i.isLt; simp [hblen]; omega
      · mt_exact hSl
    mt_apply (ipm_elim_entails hbufBToSlices); mt_splitl [hBufBN]; · mt_exact hBufBN
    mt_intro hBufBSlices
    mt_apply (ipm_elim_entails (build_remainingWorkers rt paddrs γ_bar W bs0 argsBs stacksBs hW4 hargsLen hstacksLen))
    mt_splitl [hArgs, hStacks, hBarToks, hBufAFracs, hBufBSlices]
    · mt_splitl [hArgs]; · mt_exact hArgs
      mt_splitl [hStacks]; · mt_exact hStacks
      mt_splitl [hBarToks]; · mt_exact hBarToks
      mt_splitl [hBufAFracs]; · mt_exact hBufAFracs
      mt_exact hBufBSlices
    mt_intro hRem0
    -- Execute spawn loop (`w = 0 .. W - 1`)
    mt_apply (c_main_spawn_loop rt (paddrs := paddrs) (r := r) (stop := stop) (tid := tid)
      (N_mu := N_mu) (N_gen := N_gen) (N_wg := N_wg) (γ_bar := γ_bar) (γ_wg := γ_wg)
      (W := W) (bs0 := bs0) (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
      hrel hlay.halignS hlay.hstacksAlign hlay.hstacksLow hlay.hstacksHigh hW1 hW4 hbs0LenLe
      W 0 rs4 rs4 none (by omega) (by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hx19C rfl rfl (by change paddrs.gArgsAddr = _; simp) rfl rfl (by change 0#64 = _; simp) rfl)
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hBar
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hCodeS
    mt_splitl []; · mt_exact hCodeW
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hSingle]; · mt_apply BI.or_intro_l; mt_exact hSingle
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hTp]; · mt_exact hTp
    mt_splitl [hSas]; · mt_exact hSas
    mt_splitl [hSm]; · mt_exact hSm
    mt_splitl [hWgAdder]; · mt_exact hWgAdder
    mt_splitl [hRem0]; · mt_exact hRem0
    mt_intro %rbSp %hpSp _ hRegs hEx _ _ _ hWgAdder
    have hspSp : rbSp.sp = sp' := hpSp.1.trans hspC
    have hx19Sp : rbSp.x19 = BitVec.ofNat 64 bs0.length := hpSp.2
    -- +0xe8..+0xf0: adrp+add x0, g_wg; bl mt_wg_wait(&g_wg) (with £ 1!)
    let rw1 : MachineRegs := { rbSp with x0 := paddrs.gWgAddr }
    let rCallWait : MachineRegs := { rbSp with x0 := paddrs.gWgAddr, x30 := pc + 0xf0#64 + 4#64 }
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0xe8#64) (ws := ws) (idx := 58) (rb := rbSp) (align4_add pc 0xe8#64 halign rfl) rfl rfl rfl hrel.hpairWg2)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rbSp.writeReg64 .x0 paddrs.gWgAddr = rw1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0xe8#64 8#64 0xf0#64 rfl]
    mt_apply (wpStop_step_pure_lc_at (basePc := pc) (pc := pc + 0xf0#64) (ws := ws) (idx := 60) (align4_add pc 0xf0#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblWgWait rw1) (rfl : _ = rCallWait)))
    mt_frame; mt_intro hLc hRegs
    mt_apply (rt.wg_wait_spec (N := N_wg) (γ := γ_wg) (M := W) (Q := Q_wg) (rb := rCallWait)
      hrel.hwgWait CoPset.subseteq_top rfl)
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hTr
    mt_splitl [hLc]; · mt_exact hLc
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hWgAdder]; · mt_exact hWgAdder
    mt_splitl [hWgWaiter]; · mt_exact hWgWaiter
    mt_intro %rbW hcalW hRegs _ hQAll
    mt_cases hcalW as %hcalW
    rw [show rCallWait.x30 = pc + 0xf4#64 by change pc + 0xf0#64 + 4#64 = pc + 0xf4#64; bv_omega]
    -- Reassemble `bigSepFin W Q_wg` into full `ptsToBytes g_buf_a (.own 1) (stencilRounds 4 bs0)`!
    mt_apply (ipm_elim_entails (ptsToBytes_split_fracs (Extra := Extra) (addr := paddrs.gBufAAddr) (bs := stencilRounds 4 bs0) hW1 hW4).2)
    mt_splitl [hQAll]; · mt_exact hQAll
    mt_intro hBufAFinal
    have hspW : rbW.sp = sp' := hcalW.2.2.2.2.2.2.2.2.2.2.2.2.trans hspSp
    have hx19W : rbW.x19 = BitVec.ofNat 64 bs0.length := hcalW.1.trans hx19Sp
    -- +0xf4..+0x104: setup sequential reference stencil loop
    let rq1 : MachineRegs := { rbW with x22 := 0#64 }
    let rq2 : MachineRegs := { rbW with x20 := paddrs.gRefAAddr, x22 := 0#64 }
    let rq3 : MachineRegs := { rbW with x20 := paddrs.gRefAAddr, x21 := paddrs.gRefBAddr, x22 := 0#64 }
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0xf4#64) (ws := ws) (idx := 61) (align4_add pc 0xf4#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rbW) (rd := .x22) (rm := .xzr) (vm := 0#64) (by decide) rfl) (rfl : _ = rq1)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0xf4#64 4#64 0xf8#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0xf8#64) (ws := ws) (idx := 62) (rb := rq1) (align4_add pc 0xf8#64 halign rfl) rfl rfl rfl hrel.hpairRefA2)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rq1.writeReg64 .x20 paddrs.gRefAAddr = rq2 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0xf8#64 8#64 0x100#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x100#64) (ws := ws) (idx := 64) (rb := rq2) (align4_add pc 0x100#64 halign rfl) rfl rfl rfl hrel.hpairRefB)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rq2.writeReg64 .x21 paddrs.gRefBAddr = rq3 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x100#64 8#64 0x108#64 rfl]
    -- Sequential 4-round stencil loop (`g_ref_a -> stencilRounds 4 bs0`)
    mt_apply (c_main_seq_ref_loop (Extra := Extra) (paddrs := paddrs) (addrs := addrs) (r := r) (stop := stop) (tid := tid) (E := ⊤) (bs0 := bs0)
      hrel hlay.halignS hbs0LenLe 4 0 (refBBs.take bs0.length) rq3 rq3 none rfl (by decide)
      (by simp [hrefBLen]; omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hx19W rfl rfl rfl)
    mt_splitl []; · mt_exact hCodeS
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hRefAN]; · simp only [show (0 : Nat) % 2 == 0 from rfl, ↓reduceIte, stencilRounds]; mt_exact hRefAN
    mt_splitl [hRefBN]; · simp only [show (0 : Nat) % 2 == 0 from rfl, ↓reduceIte]; mt_exact hRefBN
    mt_intro %rbSeq %exSeq %hpSeq hRegs _ hRefAFinal
    have hspSeq : rbSeq.sp = sp' := hpSeq.1.trans hspW
    have hx19Seq : rbSeq.x19 = BitVec.ofNat 64 bs0.length := hpSeq.2
    -- +0x13c..+0x154: mt_memeq(g_buf_a, g_ref_a, len) -> 1#64, cbz w0 falls through to epilogue +0x158!
    let rm1 : MachineRegs := { rbSeq with x0 := paddrs.gBufAAddr }
    let rm2 : MachineRegs := { rbSeq with x0 := paddrs.gBufAAddr, x1 := paddrs.gRefAAddr }
    let rm3 : MachineRegs := { rbSeq with x0 := paddrs.gBufAAddr, x1 := paddrs.gRefAAddr, x2 := BitVec.ofNat 64 bs0.length }
    let rCallEq : MachineRegs := { rbSeq with x0 := paddrs.gBufAAddr, x1 := paddrs.gRefAAddr, x2 := BitVec.ofNat 64 bs0.length, x30 := pc + 0x150#64 + 4#64 }
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x13c#64) (ws := ws) (idx := 79) (rb := rbSeq) (align4_add pc 0x13c#64 halign rfl) rfl rfl rfl hrel.hpairBufA2)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rbSeq.writeReg64 .x0 paddrs.gBufAAddr = rm1 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x13c#64 8#64 0x144#64 rfl]
    mt_apply (wpStop_step_adrp_add_at (basePc := pc) (pc := pc + 0x144#64) (ws := ws) (idx := 81) (rb := rm1) (align4_add pc 0x144#64 halign rfl) rfl rfl rfl hrel.hpairRefA3)
    mt_frame; mt_intro hRegs
    mt_apply (ipm_regs_rw tid (show rm1.writeReg64 .x1 paddrs.gRefAAddr = rm2 from rfl)); mt_splitl [hRegs]; · mt_exact hRegs
    mt_intro hRegs
    rw [add_bv64_assoc pc 0x144#64 8#64 0x14c#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x14c#64) (ws := ws) (idx := 83) (align4_add pc 0x14c#64 halign rfl) rfl rfl
      (eval_flat (eval_mov64_val (rb := rm2) (rd := .x2) (rm := .x19) (vm := BitVec.ofNat 64 bs0.length) (by decide) hx19Seq) (rfl : _ = rm3)))
    mt_frame; mt_intro hRegs
    rw [add_bv64_assoc pc 0x14c#64 4#64 0x150#64 rfl]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x150#64) (ws := ws) (idx := 84) (align4_add pc 0x150#64 halign rfl) rfl rfl
      (eval_flat (hrel.hblMemeq rm3) (rfl : _ = rCallEq)))
    mt_frame; mt_intro hRegs
    mt_apply (rt.memeq_spec (a := paddrs.gBufAAddr) (b := paddrs.gRefAAddr) (rb := rCallEq)
      (dq1 := .own 1) (dq2 := .own 1) (bs1 := stencilRounds 4 bs0) (bs2 := stencilRounds 4 bs0)
      (n := bs0.length) hrel.hmemeq rfl rfl rfl (stencilRounds_length 4 bs0) (stencilRounds_length 4 bs0) (by omega))
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hTr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hBufAFinal]; · mt_exact hBufAFinal
    mt_splitl [hRefAFinal]; · mt_exact hRefAFinal
    mt_intro %rbEq hEq hRegs _ _
    mt_cases hEq as %hEq
    obtain ⟨hcalEq, hx0Eq⟩ := hEq
    rw [show rCallEq.x30 = pc + 0x154#64 by change pc + 0x150#64 + 4#64 = pc + 0x154#64; bv_omega]
    mt_apply (wpStop_step_pure_at (basePc := pc) (pc := pc + 0x154#64) (ws := ws) (idx := 85) (align4_add pc 0x154#64 halign rfl) rfl rfl
      (eval_cbz_w0_0x170 pc rbEq))
    mt_frame; mt_intro hRegs
    have hneq0 : (rbEq.x0.truncate 32 == 0#32) = false := by
      have hx1 : rbEq.x0 = 1#64 := by simpa using hx0Eq
      rw [hx1]; decide
    simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
    have hspEq : rbEq.sp = sp' := hcalEq.2.2.2.2.2.2.2.2.2.2.2.2.trans hspSeq
    have hepi := c_main_epilogue (Extra := Extra) (stop := stop) (tid := tid) (E := ⊤) (pc := pc) (r := r) (rb0 := rb) (rb := rbEq) halign hsp hspEq
    dsimp only at hepi
    mt_apply hepi
    mt_frame

/-- Complete parametric `_start` -> panic-free exit theorem over an abstract
    `rt : MiniThreadRTIface Extra addrs`. -/
public theorem start_to_panicFree_spec
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {paddrs : BarrierStencilAddrs}
    {rb : MachineRegs} {ex : ExclRes}
    {dqTp dqFs : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rem outBs stkBs dataBs bufABs bufBBs refABs refBBs barBs argsBs stacksBs : List (BitVec 8)}
    {entries : FsPath → Option FsEntry} {wgOld : BitVec 32}
    (hlay : BarrierStencilLayoutOk paddrs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hstkLen : stkBs.length = 80)
    (hdataLen : dataBs.length = 65536)
    (hbufALen : bufABs.length = 65536)
    (hbufBLen : bufBBs.length = 65536)
    (hrefALen : refABs.length = 65536)
    (hrefBLen : refBBs.length = 65536)
    (hbarLen : barBs.length = 16)
    (hargsLen : argsBs.length = 96)
    (hstacksLen : stacksBs.length = 32768) :
    iprop(rt.RuntimeCode ∗
          codeWords paddrs.stencilStepRangeAddr stencilStepRangeWords ∗
          stencilWorkerCode paddrs addrs ∗
          cMainCode paddrs addrs ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid ex ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ownMtFrag (atTid mainTid (fragStdin rem)) ∗
          ownMtFrag (atTid mainTid (fragStdout outBs)) ∗
          ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries dqFs entries)) ∗
          ptsToBytes (rb.sp - 80#64) (.own 1) stkBs ∗
          ptsToBytes paddrs.gDataAddr (.own 1) dataBs ∗
          ptsToBytes paddrs.gBufAAddr (.own 1) bufABs ∗
          ptsToBytes paddrs.gBufBAddr (.own 1) bufBBs ∗
          ptsToBytes paddrs.gRefAAddr (.own 1) refABs ∗
          ptsToBytes paddrs.gRefBAddr (.own 1) refBBs ∗
          ptsToBytes paddrs.gBarAddr (.own 1) barBs ∗
          ptsTo32 paddrs.gWgAddr (.own 1) wgOld ∗
          ptsToBytes paddrs.gArgsAddr (.own 1) argsBs ∗
          ptsToBytes paddrs.gStacksAddr (.own 1) stacksBs) ⊢
      wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ addrs.startAddr := by
  mt_start as ⟨#hRt, ⟨#hCodeS, ⟨#hCodeW, ⟨#hCodeM, ⟨#hTr, ⟨hSingle, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStdin, ⟨hStdout, ⟨hStderr, ⟨hFs, ⟨hStk, ⟨hData, ⟨hBufA, ⟨hBufB, ⟨hRefA, ⟨hRefB, ⟨hBarB, ⟨hWg32, ⟨hArgs, hStacks⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (rt.start_spec_panicFree (rb := rb))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hTr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs hExit
  mt_apply (c_main_spec rt (paddrs := paddrs) (stop := termStop MtPanicFreeExitPhi) (tid := mainTid)
    (rb := { rb with x30 := addrs.startAddr + 4#64 }) (ex := ex)
    (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm) (rem := rem) (stkBs := stkBs)
    (dataBs := dataBs) (bufABs := bufABs) (bufBBs := bufBBs) (refABs := refABs) (refBBs := refBBs)
    (barBs := barBs) (argsBs := argsBs) (stacksBs := stacksBs) (wgOld := wgOld)
    hlay hsp hstkLen hdataLen hbufALen hbufBLen hrefALen hrefBLen hbarLen hargsLen hstacksLen)
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hCodeS
  mt_splitl []; · mt_exact hCodeW
  mt_splitl []; · mt_exact hCodeM
  mt_splitl []; · mt_exact hTr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hBufA]; · mt_exact hBufA
  mt_splitl [hBufB]; · mt_exact hBufB
  mt_splitl [hRefA]; · mt_exact hRefA
  mt_splitl [hRefB]; · mt_exact hRefB
  mt_splitl [hBarB]; · mt_exact hBarB
  mt_splitl [hWg32]; · mt_exact hWg32
  mt_splitl [hArgs]; · mt_exact hArgs
  mt_splitl [hStacks]; · mt_exact hStacks
  mt_intro %rb' hRegs'
  mt_specialize hExit with %rb' %outBs %dqFs %entries hRegs' hStdout hStderr hFs
  mt_exact hExit

end MainHelpers

end CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil
