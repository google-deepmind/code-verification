/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import Iris.BI.DerivedLaws

/-!
# Memory Single-Step Rules & Byte-Buffer Helpers for `barrier_stencil`

Provides self-contained `.tot` single-step rules for the byte/word/pair memory instructions used by
`stencil_step_range`, `stencil_worker`, and `c_main` (`LDRB`, `STRB`, `LDR`/`STR` pre/post-index,
`LDP`/`STP` offset/pre/post-index), along with fractional and slice-partition splitting/recombining
lemmas for `ptsToBytes` over `1 ≤ W ≤ 4` workers.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI Iris.ORA
open CaseStudies.MiniThreadRT.Proofs.Pure

section MemSteps

variable {Extra : Nat → Iris.GFunctor}

private theorem sep_eq_of_equiv {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr; funext n x; exact propext ⟨fun hp => h.1 n x hp, fun hq => h.2 n x hq⟩

local instance : Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc P Q R := sep_eq_of_equiv (BI.sep_assoc (P := P) (Q := Q) (R := R))

local instance : Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm P Q := sep_eq_of_equiv (BI.sep_comm (P := P) (Q := Q))

private theorem entails_of_ac {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem pure_intro_sep {φ : Prop} {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem persist_extract_pure {φ : Prop} {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  refine Entails.trans h1 ?_
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans h2 (pure_elim_sep_l hcont)

private theorem ptsToBytes_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
      ∀ (i : Nat) (hi : i < bs.length),
        ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq bs • {}) := by
    rwa [show fragPtsTo addr dq bs • ({} : MachineFrag) =
      fragPtsTo addr dq bs from ORA.unit_right_id]
  obtain ⟨_, hcan, _, hr8⟩ :=
    AtomSep.canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hs'
  exact ⟨hcan, hr8⟩

private theorem ptsToBytes_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) bs • {}) := by
    rwa [show fragPtsTo addr (.own 1) bs • ({} : MachineFrag) =
      fragPtsTo addr (.own 1) bs from ORA.unit_right_id]
  have hu := ptsTo_to_uninit_rel hlen hs'
  exact (AtomSep.canWrite_of_fragPtsToUninitCore arm64LinuxCpuView hu).2

private theorem ownMtStateAuth_ptsToBytes_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr dq bs) ⊢
      ⌜ms.shared.mem.canRead addr bs.length = true ∧
       ∀ (i : Nat) (hi : i < bs.length),
         ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => ptsToBytes_read_of_mtRel hts hr)

private theorem ownMtStateAuth_ptsToBytes_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr (.own 1) bs) ⊢
      ⌜ms.shared.mem.canWrite addr bs.length = true⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => ptsToBytes_canWrite_of_mtRel hlen hts hr)

private theorem mtHwMonRel_conc_regs_applyThreadSingle_bs
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_writeBytes_apply {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hlen : oldBs.length ≤ 2 ^ 64) (heqLen : oldBs.length = newBs.length)
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs) := by
  simp only [regsOwnAt_eq, ptsToBytes_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by
      change UserVaMapped s'.mem; rw [hmem]
      intro a hmp; rw [AtomSep.perm_writeBytes_core] at hmp; exact hva a hmp)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_bs rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [ORA.assoc, ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel hlen hs
    rw [heqLen, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' hmem htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (hstk := congrArg (·.isStackByte) hos)
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

/-- Generic single-step `.tot` rule for read-only load instructions reading `bs` at `ea`. -/
private theorem wpOneStep_loadBytes_aux {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {dq : DFrac} {bs : List (BitVec 8)} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := Arm64.execInstPure inst s
      s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧ MachineRegs.ofState s' = rb')
    (hicache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).icache = s.icache := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hfpcr : ∀ s : Arm64.State, (Arm64.execInstPure inst s).fpcr = s.fpcr := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hsve : ∀ s : Arm64.State, (Arm64.execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (Arm64.execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cpu = s.cpu := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hexclMon : ∀ s : Arm64.State, (Arm64.execInstPure inst s).exclMon = s.exclMon := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by
      intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq bs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hst', hpc', hmem', htp', hdit', hos', hef', hrb'⟩ := heval s hrb_eq hva hread.1 hread.2
  have hrun' : s'.status = .Running := hst'.trans htrun
  have hpc_eq : s'.pc = pc + 4#64 := hpc'.trans (congrArg (· + 4#64) hts_pc)
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hef']; exact Nat.le_refl _
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq, hexclMon s] at this; exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' ts.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc_eq]
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htp' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (by change ms'.shared.mem = ms.shared.mem; exact hmem')
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ ptsToBytes ea dq bs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

/-- Generic single-step `.tot` rule for memory-writing store instructions updating `oldBs` to `newBs`. -/
private theorem wpOneStep_writeBytes_aux {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (hlen : oldBs.length ≤ 2 ^ 64) (heqLen : oldBs.length = newBs.length)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canWrite ea oldBs.length = true →
      let s' := Arm64.execInstPure inst s
      s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧ MachineRegs.ofState s' = rb')
    (hicache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).icache = s.icache := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hfpcr : ∀ s : Arm64.State, (Arm64.execInstPure inst s).fpcr = s.fpcr := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hsve : ∀ s : Arm64.State, (Arm64.execInstPure inst s).sve = s.sve := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hzva : ∀ s : Arm64.State, (Arm64.execInstPure inst s).zvaGranule = s.zvaGranule := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcache : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cacheLine = s.cacheLine := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcpu : ∀ s : Arm64.State, (Arm64.execInstPure inst s).cpu = s.cpu := by
      intro s; dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by
      intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _)
    fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_canWrite hlen hts) fun hcw => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hst', hpc', hmem', htp', hdit', hos', hef', hrb'⟩ := heval s hrb_eq hva hcw
  have hrun' : s'.status = .Running := hst'.trans htrun
  have hpc_eq : s'.pc = pc + 4#64 := hpc'.trans (congrArg (· + 4#64) hts_pc)
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hef']; exact Nat.le_refl _
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq] at this; exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc_eq]
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply hlen heqLen (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hrb' hmem' htp' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗ erasedTrace ∗
             codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
      (s' := s') (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine Entails.trans (BI.sep_mono_left hsi) ?_
  refine Entails.trans (BI.sep_mono_right BI.sep_elim_left) ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans (pure_intro_sep htn .rfl) ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  refine BI.sep_mono_right ?_
  refine Entails.trans BI.sep_emp.mpr ?_
  exact BI.sep_mono_left wokenRegsPoolU_applyThreadSingle

private theorem ofState_advancePC (s : Arm64.State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := rfl

private theorem checkRegSPAligned_of_cond {s : Arm64.State} {rb : MachineRegs} {rn : Reg}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  by_cases hr : rn = .sp
  · subst hr
    have hspEq : s.sp = rb.sp := by
      have := congrArg MachineRegs.sp hrb
      simpa [MachineRegs.ofState] using this
    have hmod : rb.sp.toNat % 16 = 0 := hsp rfl
    simp only [checkRegSPAligned, CpuState.spAligned, hspEq, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h15 : 15 % 2 ^ 64 = 2 ^ 4 - 1 := by decide
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
    simpa using hmod
  · exact checkRegSPAligned_of_ne_sp hr

private theorem leBytes64_eq_append (v : BitVec 64) :
    leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 (v.extractLsb' 32 32) := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (8 + i) = 40 + i by omega]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (16 + i) = 48 + i by omega]; intro _; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (24 + i) = 56 + i by omega]; intro _; omega

private theorem read64_of_bytes {m : Memory} {ea : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (ea + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 ea = v := by
  have hb : ∀ (i : Nat) (hi : i < 8), m.read8 (ea + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    rw [h i hi]
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  have h0 : m.read8 (ea + 0#64) = v.extractLsb' 0 8 := hb 0 (by omega)
  have h1 : m.read8 (ea + 1#64) = v.extractLsb' 8 8 := hb 1 (by omega)
  have h2 : m.read8 (ea + 2#64) = v.extractLsb' 16 8 := hb 2 (by omega)
  have h3 : m.read8 (ea + 3#64) = v.extractLsb' 24 8 := hb 3 (by omega)
  have h4 : m.read8 (ea + 4#64) = v.extractLsb' 32 8 := hb 4 (by omega)
  have h5 : m.read8 (ea + 5#64) = v.extractLsb' 40 8 := hb 5 (by omega)
  have h6 : m.read8 (ea + 6#64) = v.extractLsb' 48 8 := hb 6 (by omega)
  have h7 : m.read8 (ea + 7#64) = v.extractLsb' 56 8 := hb 7 (by omega)
  simp only [AsmCore.Mem.read64, h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : k < 8
  · simp [h1, hk]
  · have h1' : ¬ (k < 8) := h1
    by_cases h2 : k - 8 < 8
    · simp [h1', h2, hk, show 8 + (k - 8) = k by omega]
    · by_cases h3 : k - 8 - 8 < 8
      · simp [h1', h2, h3, hk, show 16 + (k - 8 - 8) = k by omega]
      · by_cases h4 : k - 8 - 8 - 8 < 8
        · simp [h1', h2, h3, h4, hk, show 24 + (k - 8 - 8 - 8) = k by omega]
        · by_cases h5 : k - 8 - 8 - 8 - 8 < 8
          · simp [h1', h2, h3, h4, h5, hk, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
          · by_cases h6 : k - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h1', h2, h3, h4, h5, h6, hk, show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
            · by_cases h7 : k - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h1', h2, h3, h4, h5, h6, h7, hk, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
              · simp [h1', h2, h3, h4, h5, h6, h7, hk,
                  show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

private theorem writeBytes_append_mem (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    m.writeBytes ea (bs1 ++ bs2) = (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, AsmCore.Mem.writeBytes]
    rw [ih (m.write8 ea b) (ea + 1#64)]
    congr 1
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 rest.length =
      BitVec.ofNat 64 (rest.length + 1) by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega]

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (ea : BitVec 64) (n1 n2 : Nat) :
    m.allPerm p ea (n1 + n2) = (m.allPerm p ea n1 && m.allPerm p (ea + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing ea with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ k ih =>
    have h1 : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [h1]
    simp only [AsmCore.Mem.allPerm]
    rw [ih (ea + 1#64), Bool.and_assoc]
    congr 2
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k + 1) by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega]

private theorem allMetaReadable_add (m : Memory) (ea : BitVec 64) (n1 n2 : Nat) :
    m.allMetaReadable ea (n1 + n2) =
      (m.allMetaReadable ea n1 && m.allMetaReadable (ea + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing ea with
  | zero => simp [AsmCore.Mem.allMetaReadable]
  | succ k ih =>
    have h1 : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [h1]
    simp only [AsmCore.Mem.allMetaReadable]
    rw [ih (ea + 1#64), Bool.and_assoc]
    congr 2
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k + 1) by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega]

private theorem canRead_append {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead ea (n1 + n2) = true) :
    m.canRead ea n1 = true ∧ m.canRead (ea + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canRead, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem canWrite_append {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (h : m.canWrite ea (n1 + n2) = true) :
    m.canWrite ea n1 = true ∧ m.canWrite (ea + BitVec.ofNat 64 n1) n2 = true := by
  simp only [AsmCore.Mem.canWrite, allPerm_add, Bool.and_eq_true] at h ⊢
  exact h

private theorem canWrite_write64 {m : Memory} {ea a : BitVec 64} {v : BitVec 64} {n : Nat}
    (h : m.canWrite a n = true) : (m.write64 ea v).canWrite a n = true := by
  simp only [AsmCore.Mem.canWrite] at h ⊢
  induction n generalizing a with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h ⊢
    have hp : (m.write64 ea v).perm a = m.perm a := by
      rw [AtomSep.write64_eq_writeBytes_core, AtomSep.perm_writeBytes_core]
    exact ⟨hp ▸ h.1, ih h.2⟩

/-! ### Concrete Memory Instruction Rules -/

/-- `LDRB Wt, [Xn, #off]`. -/
public theorem wpOneStep_ldrb_offset {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsTo8 ea dq b)) := by
  have hpt : ptsTo8 (Extra := Extra) ea dq b = ptsToBytes ea dq [b] := by
    rw [ptsTo8_eq, ptsToBytes_eq]
  simp only [hpt]
  refine wpOneStep_loadBytes_aux halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcr hr8 => ?_
  have hrnEq : s.readReg64 rn = rb.readReg64 rn := by
    rw [← MachineRegs.readReg64_ofState, hrb]
  have hb0 : s.mem.read8 ea = b := by
    simpa using hr8 0 (by simp)
  have hcr1 : s.mem.canRead ea 1 = true := by simpa using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr1
  have hs' : Arm64.execInstPure (.ldr .W32 .W8 false rt (.Offset rn off)) s =
      (s.writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, evalAddrMode, hrnEq, hea, huntag, MemWidth.bytes, hcr1,
      AsmCore.Mem.readSized, hb0]
  rw [hs']
  refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64], ?_⟩
  rw [ofState_advancePC, MachineRegs.ofState_writeReg, hrb]

/-- `LDRB Wt, [Xn, Xm]`. -/
public theorem wpOneStep_ldrb_regOff {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsTo8 ea dq b)) := by
  have hpt : ptsTo8 (Extra := Extra) ea dq b = ptsToBytes ea dq [b] := by
    rw [ptsTo8_eq, ptsToBytes_eq]
  simp only [hpt]
  refine wpOneStep_loadBytes_aux halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcr hr8 => ?_
  have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrmEq : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hb0 : s.mem.read8 ea = b := by simpa using hr8 0 (by simp)
  have hcr1 : s.mem.canRead ea 1 = true := by simpa using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr1
  have hext : extendVal .W64 (rb.readReg64 rm) .UXTX 0 = rb.readReg64 rm := by
    simp [extendVal]
  have hs' : Arm64.execInstPure (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)) s =
      (s.writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, evalAddrMode, hext, hrnEq, hrmEq, hea, huntag,
      MemWidth.bytes, hcr1, AsmCore.Mem.readSized, hb0]
  rw [hs']
  refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64], ?_⟩
  rw [ofState_advancePC, MachineRegs.ofState_writeReg, hrb]

/-- `STRB Wt, [Xn, Xm]`. -/
public theorem wpOneStep_strb_regOff {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 8}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo8 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo8 ea (.own 1) ((rb.readReg64 rt).truncate 8))) := by
  have hpt : ∀ b, ptsTo8 (Extra := Extra) ea (.own 1) b = ptsToBytes ea (.own 1) [b] := fun _ => by
    rw [ptsTo8_eq, ptsToBytes_eq]
  simp only [hpt]
  refine wpOneStep_writeBytes_aux (by simp) rfl halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcw => ?_
  have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrmEq : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrtEq : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw1 : s.mem.canWrite ea 1 = true := by simpa using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw1
  have hext : extendVal .W64 (rb.readReg64 rm) .UXTX 0 = rb.readReg64 rm := by
    simp [extendVal]
  have hs' : Arm64.execInstPure (.str .W8 rt (.RegOffset rn rm .UXTX 0)) s =
      (s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])).advancePC := by
    simp [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, evalAddrMode, hext, hrnEq, hrmEq, hrtEq, hea, huntag,
      MemWidth.bytes, hcw1, AsmCore.Mem.writeSized, AsmCore.Mem.writeBytes]
  rw [hs']
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrb⟩

/-- `STR Xt, [Xn, #off]!` (pre-indexed 64-bit store, supports `rn = .sp`). -/
public theorem wpOneStep_str64_preIdx {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  simp only [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_writeBytes_aux (by simp [leBytes64]) (by simp [leBytes64]) halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcw => ?_
  have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrtEq : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hspOk := checkRegSPAligned_of_cond hrb hsp
  have hcw8 : s.mem.canWrite ea 8 = true := by simpa using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw8
  have hs' : Arm64.execInstPure (.str .W64 rt (.PreIndex rn off)) s =
      (((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea)).advancePC := by
    simp [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, hspOk,
      evalAddrMode, hrnEq, hrtEq, hea, huntag, MemWidth.bytes, hcw8, AsmCore.Mem.writeSized,
      AtomSep.write64_eq_writeBytes_core]
  have hrb' : MachineRegs.ofState
      (((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea)).advancePC =
      rb.writeReg64 rn ea := by
    rw [ofState_advancePC, MachineRegs.ofState_writeReg64]
    have hsm : MachineRegs.ofState (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))) = rb := by
      simpa [MachineRegs.ofState, CpuState.storeMem] using hrb
    rw [hsm]
  rw [hs']
  refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
    by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem], hrb'⟩

/-- `LDR Xt, [Xn], #off` (post-indexed 64-bit load, supports `rn = .sp`). -/
public theorem wpOneStep_ldr64_postIdx {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  simp only [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_loadBytes_aux halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcr hr8 => ?_
  have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hspOk := checkRegSPAligned_of_cond hrb hsp
  have hcr8 : s.mem.canRead ea 8 = true := by simpa [leBytes64] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr8
  have hr64 : s.mem.read64 ea = v := read64_of_bytes fun i hi => hr8 i (by simpa [leBytes64] using hi)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) s =
      (((s.writeReg64 rn (ea + off)).writeReg64 rt v)).advancePC := by
    simp [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, hspOk,
      evalAddrMode, hrnEq, hea, huntag, MemWidth.bytes, hcr8, AsmCore.Mem.readSized, hr64,
      CpuState.writeReg]
  have hrb' : MachineRegs.ofState (((s.writeReg64 rn (ea + off)).writeReg64 rt v)).advancePC =
      (rb.writeReg64 rn (ea + off)).writeReg64 rt v := by
    rw [ofState_advancePC, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  rw [hs']
  refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64],
    by simp [CpuState.advancePC, CpuState.writeReg64], hrb'⟩

/-- `STP Xt1, Xt2, [Xn, #off]` (offset 64-bit pair store, supports `rn = .sp`). -/
public theorem wpOneStep_stp64_offset {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpack : ∀ v1 v2,
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])]
    simp [ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_writeBytes_aux (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .stp .W64 rt1 rt2 (.Offset rn off))
    (oldBs := leBytes64 old1 ++ leBytes64 old2)
    (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
    (rb := rb) (rb' := rb) (r := r)
    (by simp [leBytes64]) (by simp [leBytes64]) halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcw => ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
              exclMonAt tid r ∗ (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl)) ?_
    rw [hpack old1 old2]
    refine h1.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
    rw [← hpack]
  · have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hrt1Eq : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hrt2Eq : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hspOk := checkRegSPAligned_of_cond hrb hsp
    have hcw16 : s.mem.canWrite ea (8 + 8) = true := by simpa [leBytes64] using hcw
    obtain ⟨hcw1, hcw2⟩ := canWrite_append hcw16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw2
    have hmemEq : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
        s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
      rw [writeBytes_append_mem]
      simp [AtomSep.write64_eq_writeBytes_core, leBytes64]
    have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
        (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).advancePC := by
      simp [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, hspOk,
        evalAddrMode, hrnEq, hrt1Eq, hrt2Eq, hea, huntag1, huntag2, hcw1, hcw2,
        AsmCore.Mem.writeSized, hmemEq]
    rw [hs']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrb⟩

/-- `STP Xt1, Xt2, [Xn, #off]!` (pre-indexed 64-bit pair store, supports `rn = .sp`). -/
public theorem wpOneStep_stp64_preIdx {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpack : ∀ v1 v2,
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])]
    simp [ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_writeBytes_aux (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .stp .W64 rt1 rt2 (.PreIndex rn off))
    (oldBs := leBytes64 old1 ++ leBytes64 old2)
    (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
    (rb := rb) (rb' := rb.writeReg64 rn ea) (r := r)
    (by simp [leBytes64]) (by simp [leBytes64]) halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcw => ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
              exclMonAt tid r ∗ (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl)) ?_
    rw [hpack old1 old2]
    refine h1.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
    rw [← hpack]
  · have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hrt1Eq : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hrt2Eq : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hspOk := checkRegSPAligned_of_cond hrb hsp
    have hcw16 : s.mem.canWrite ea (8 + 8) = true := by simpa [leBytes64] using hcw
    obtain ⟨hcw1, hcw2⟩ := canWrite_append hcw16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw2
    have hmemEq : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
        s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
      rw [writeBytes_append_mem]
      simp [AtomSep.write64_eq_writeBytes_core, leBytes64]
    have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.PreIndex rn off)) s =
        (((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).writeReg64 rn ea)).advancePC := by
      simp [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, hspOk,
        evalAddrMode, hrnEq, hrt1Eq, hrt2Eq, hea, huntag1, huntag2, hcw1, hcw2,
        AsmCore.Mem.writeSized, hmemEq]
    have hrb' : MachineRegs.ofState
        (((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).writeReg64 rn ea)).advancePC =
        rb.writeReg64 rn ea := by
      rw [ofState_advancePC, MachineRegs.ofState_writeReg64]
      have hsm : MachineRegs.ofState (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) = rb := by
        simpa [MachineRegs.ofState, CpuState.storeMem] using hrb
      rw [hsm]
    rw [hs']
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem],
      by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem], hrb'⟩

/-- `LDP Xt1, Xt2, [Xn, #off]` (offset 64-bit pair load, supports `rn = .sp`). -/
public theorem wpOneStep_ldp64_offset {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpack : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])]
    simp [ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_loadBytes_aux (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .ldp .W64 false rt1 rt2 (.Offset rn off))
    (dq := dq) (bs := leBytes64 v1 ++ leBytes64 v2)
    (rb := rb) (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
    halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcr hr8 => ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
              (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) by ac_rfl)) ?_
    rw [hpack]
    refine h1.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
    rw [← hpack]
  · have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hspOk := checkRegSPAligned_of_cond hrb hsp
    have hcr16 : s.mem.canRead ea (8 + 8) = true := by simpa [leBytes64] using hcr
    obtain ⟨hcr1, hcr2⟩ := canRead_append hcr16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr2
    have hv1 : s.mem.read64 ea = v1 := read64_of_bytes fun i hi => by
      have hi16 : i < (leBytes64 v1 ++ leBytes64 v2).length := by simp [leBytes64]; omega
      have := hr8 i hi16
      rw [List.getElem_append_left (by simp [leBytes64]; omega)] at this
      exact this
    have hv2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_bytes fun i hi => by
      have hi16 : 8 + i < (leBytes64 v1 ++ leBytes64 v2).length := by simp [leBytes64]; omega
      have haddr : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]]
      rw [haddr]
      have := hr8 (8 + i) hi16
      rw [List.getElem_append_right (by simp [leBytes64])] at this
      simpa [leBytes64] using this
    have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
        (((s.writeReg64 rt1 v1).writeReg64 rt2 v2)).advancePC := by
      simp [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, hspOk,
        evalAddrMode, hrnEq, hea, huntag1, huntag2, hcr1, hcr2, AsmCore.Mem.readSized,
        hv1, hv2, CpuState.writeReg]
    have hrb' : MachineRegs.ofState (((s.writeReg64 rt1 v1).writeReg64 rt2 v2)).advancePC =
        (rb.writeReg64 rt1 v1).writeReg64 rt2 v2 := by
      rw [ofState_advancePC, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
    rw [hs']
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64], hrb'⟩

/-- `LDP Xt1, Xt2, [Xn], #off` (post-indexed 64-bit pair load, supports `rn = .sp`). -/
public theorem wpOneStep_ldp64_postIdx {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpack : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])]
    simp [ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_loadBytes_aux (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .ldp .W64 false rt1 rt2 (.PostIndex rn off))
    (dq := dq) (bs := leBytes64 v1 ++ leBytes64 v2)
    (rb := rb) (rb' := ((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)
    halign hdec (by simp) (fun _ _ _ => rfl) fun s hrb hva hcr hr8 => ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
              (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) by ac_rfl)) ?_
    rw [hpack]
    refine h1.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
    rw [← hpack]
  · have hrnEq : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hspOk := checkRegSPAligned_of_cond hrb hsp
    have hcr16 : s.mem.canRead ea (8 + 8) = true := by simpa [leBytes64] using hcr
    obtain ⟨hcr1, hcr2⟩ := canRead_append hcr16
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr2
    have hv1 : s.mem.read64 ea = v1 := read64_of_bytes fun i hi => by
      have hi16 : i < (leBytes64 v1 ++ leBytes64 v2).length := by simp [leBytes64]; omega
      have := hr8 i hi16
      rw [List.getElem_append_left (by simp [leBytes64]; omega)] at this
      exact this
    have hv2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_bytes fun i hi => by
      have hi16 : 8 + i < (leBytes64 v1 ++ leBytes64 v2).length := by simp [leBytes64]; omega
      have haddr : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]]
      rw [haddr]
      have := hr8 (8 + i) hi16
      rw [List.getElem_append_right (by simp [leBytes64])] at this
      simpa [leBytes64] using this
    have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) s =
        ((((s.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)).advancePC := by
      simp [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, hspOk,
        evalAddrMode, hrnEq, hea, huntag1, huntag2, hcr1, hcr2, AsmCore.Mem.readSized,
        hv1, hv2, CpuState.writeReg]
    have hrb' : MachineRegs.ofState
        ((((s.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)).advancePC =
        ((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2 := by
      rw [ofState_advancePC, MachineRegs.ofState_writeReg64,
        MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
    rw [hs']
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64],
      by simp [CpuState.advancePC, CpuState.writeReg64], hrb'⟩

/-! ### Byte-Slice Focusing, Fractional Splitting, and Worker Partition Lemmas -/

/-- Focus byte `i` of `ptsToBytes base dq bs` as `ptsTo8 (base + i) dq bs[i]` with a wand back
    for any replacement byte `b'` (giving `ptsToBytes base dq (bs.set i b')`). -/
public theorem ptsToBytes_focus_byte {base : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {i : Nat} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base dq bs ⊢
      iprop(ptsTo8 (base + BitVec.ofNat 64 i) dq (bs[i]'hi) ∗
        (∀ b' : BitVec 8, ptsTo8 (base + BitVec.ofNat 64 i) dq b' -∗
          ptsToBytes base dq (bs.set i b'))) := by
  have h1 := ptsToBytes_split_at (Extra := Extra) base dq bs i (Nat.le_of_lt hi) hlen
  have hdrop : bs.drop i = bs[i]'hi :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]
  have hlen_tail : 1 + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by simp; omega
  have h2 := ptsToBytes_append (Extra := Extra) (base + BitVec.ofNat 64 i) dq
    [bs[i]'hi] (bs.drop (i + 1)) (by simpa using hlen_tail)
  rw [h1, hdrop, show bs[i]'hi :: bs.drop (i + 1) = [bs[i]'hi] ++ bs.drop (i + 1) from rfl, h2]
  have hpt : ptsToBytes (Extra := Extra) (base + BitVec.ofNat 64 i) dq [bs[i]'hi] =
      ptsTo8 (base + BitVec.ofNat 64 i) dq (bs[i]'hi) := by rw [ptsTo8_eq, ptsToBytes_eq]
  rw [hpt]
  mt_start as ⟨hPre, ⟨hCur, hPost⟩⟩
  mt_splitl [hCur]
  · mt_exact hCur
  · mt_intro %b' hCur'
    have hset : bs.set i b' = bs.take i ++ [b'] ++ bs.drop (i + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        by_cases hlt : k < i
        · simp [List.getElem_append, Nat.ne_of_gt hlt]; intro h; omega
        · by_cases heq : k = i
          · subst heq
            have hlt1 : (bs.take k).length = k := by simp; omega
            simp [hlt1]
          · have hgt : i < k := by omega
            have hlt1 : (bs.take i).length = i := by simp; omega
            have hlt2 : (bs.take i ++ [b']).length = i + 1 := by simp; omega
            simp only [List.getElem_set, List.getElem_append, hlt1, hlt2, Nat.ne_of_lt hgt,
              show ¬ k < i + 1 by omega, ↓reduceIte, List.getElem_drop]
            congr 1; omega
    rw [hset, List.append_assoc,
      ptsToBytes_append base dq (bs.take i) ([b'] ++ bs.drop (i + 1)) (by simp; omega),
      ptsToBytes_append (base + BitVec.ofNat 64 (bs.take i).length) dq [b'] (bs.drop (i + 1)) (by simp; omega)]
    have htl : (bs.take i).length = i := by simp; omega
    rw [htl]
    have hpt' : ptsToBytes (Extra := Extra) (base + BitVec.ofNat 64 i) dq [b'] =
        ptsTo8 (base + BitVec.ofNat 64 i) dq b' := by rw [ptsTo8_eq, ptsToBytes_eq]
    rw [hpt']
    mt_splitl [hPre]; · mt_exact hPre
    mt_splitl [hCur']; · mt_exact hCur'
    mt_exact hPost

/-- Read-only byte focus from `ptsToBytes base dq bs`. -/
public theorem ptsToBytes_focus_byte_ro {base : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {i : Nat} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base dq bs ⊢
      iprop(ptsTo8 (base + BitVec.ofNat 64 i) dq (bs[i]'hi) ∗
        (ptsTo8 (base + BitVec.ofNat 64 i) dq (bs[i]'hi) -∗ ptsToBytes base dq bs)) := by
  refine (ptsToBytes_focus_byte hi hlen).trans ?_
  mt_start as ⟨hCur, hBack⟩
  mt_splitl [hCur]; · mt_exact hCur
  mt_intro hCur'
  mt_specialize hBack with %(bs[i]'hi) hCur'
  rw [List.set_getElem_self hi]
  mt_exact hBack

/-- Fractional share assigned to worker `i : Fin W` for `1 ≤ W ≤ 4`. -/
@[expose] public def workerFrac (W : Nat) (i : Fin W) : Iris.Qp :=
  match W with
  | 1 => 1
  | 2 => Iris.Qp.half 1
  | 3 => if i.val = 0 then Iris.Qp.half 1 else Iris.Qp.half (Iris.Qp.half 1)
  | _ => Iris.Qp.half (Iris.Qp.half 1)

private theorem dfrac_quarter_op_quarter :
    (DFrac.own (Iris.Qp.half (Iris.Qp.half 1)) • DFrac.own (Iris.Qp.half (Iris.Qp.half 1)) : DFrac) =
      DFrac.own (Iris.Qp.half 1) := by
  change DFrac.own (Iris.Qp.half (Iris.Qp.half 1) + Iris.Qp.half (Iris.Qp.half 1)) = _
  rw [Iris.Qp.half_add_half]

/-- Split/recombine full ownership `ptsToBytes addr (.own 1) bs` into `W` fractional shares
    (`1 ≤ W ≤ 4`). -/
public theorem ptsToBytes_split_fracs {addr : BitVec 64} {bs : List (BitVec 8)}
    {W : Nat} (hW1 : 1 ≤ W) (hW4 : W ≤ 4) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊣⊢
      bigSepFin W (fun i => ptsToBytes addr (.own (workerFrac W i)) bs) := by
  have hW : W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 := by omega
  rcases hW with rfl | rfl | rfl | rfl
  · simp only [bigSepFin_succ, bigSepFin_zero, workerFrac]
    exact BI.sep_emp.symm
  · simp only [bigSepFin_succ, bigSepFin_zero, workerFrac]
    rw [← dfrac_half_op_half, ptsToBytes_op]
    exact ⟨BI.sep_mono .rfl BI.sep_emp.2, BI.sep_mono .rfl BI.sep_emp.1⟩
  · simp only [bigSepFin_succ, bigSepFin_zero, workerFrac]
    have h0 : (0 : Fin 3).val = 0 := rfl
    have h1 : (Fin.succ (0 : Fin 2)).val = 1 := rfl
    have h2 : (Fin.succ (Fin.succ (0 : Fin 1))).val = 2 := rfl
    simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide]
    rw [← dfrac_half_op_half, ptsToBytes_op, ← dfrac_quarter_op_quarter, ptsToBytes_op]
    exact ⟨BI.sep_mono .rfl (BI.sep_mono .rfl BI.sep_emp.2),
           BI.sep_mono .rfl (BI.sep_mono .rfl BI.sep_emp.1)⟩
  · simp only [bigSepFin_succ, bigSepFin_zero, workerFrac]
    rw [← dfrac_half_op_half, ptsToBytes_op, ← dfrac_quarter_op_quarter, ptsToBytes_op]
    refine ⟨?_, ?_⟩
    · exact (entails_of_ac (by ac_rfl)).trans (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl BI.sep_emp.2)))
    · exact (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl BI.sep_emp.1))).trans (entails_of_ac (by ac_rfl))

/-- Start byte offset of worker `w`'s slice when partitioning `len` bytes across `W` workers. -/
@[expose] public def segStart (W len w : Nat) : Nat := (w * len) / W

/-- End byte offset of worker `w`'s slice when partitioning `len` bytes across `W` workers. -/
@[expose] public def segEnd (W len w : Nat) : Nat := ((w + 1) * len) / W

public theorem segStart_le_segEnd (W len w : Nat) : segStart W len w ≤ segEnd W len w :=
  Nat.div_le_div_right (Nat.mul_le_mul_right len (Nat.le_succ w))

public theorem segEnd_le_len {W len w : Nat} (hW : 0 < W) (hw : w < W) :
    segEnd W len w ≤ len := by
  calc ((w + 1) * len) / W ≤ (W * len) / W := Nat.div_le_div_right (Nat.mul_le_mul_right len hw)
    _ = len := Nat.mul_div_cancel_left len hW

public theorem segStart_zero (W len : Nat) : segStart W len 0 = 0 := by simp [segStart]

public theorem segEnd_last {W len : Nat} (hW : 0 < W) : segEnd W len (W - 1) = len := by
  have h1 : W - 1 + 1 = W := by omega
  simp [segEnd, h1, Nat.mul_div_cancel_left len hW]

/-- Generic prefix-split helper for `bigSepFin k` over monotone cutpoints `cut 0 = 0 ≤ ... ≤ cut k ≤ bs.length`. -/
private theorem ptsToBytes_split_cuts {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) :
    ∀ (k : Nat) (cut : Nat → Nat),
      (∀ i < k, cut i ≤ cut (i + 1)) →
      cut k ≤ bs.length →
      ptsToBytes (Extra := Extra) (addr + BitVec.ofNat 64 (cut 0)) dq
          ((bs.drop (cut 0)).take (cut k - cut 0)) ⊣⊢
        bigSepFin k (fun i : Fin k =>
          ptsToBytes (addr + BitVec.ofNat 64 (cut i.val)) dq
            ((bs.drop (cut i.val)).take (cut (i.val + 1) - cut i.val)))
  | 0, cut, _, _ => by
    simp [bigSepFin_zero, ptsToBytes_nil]
  | k + 1, cut, hmono, hbound => by
    have h01 : cut 0 ≤ cut 1 := hmono 0 (by omega)
    have h1k : cut 1 ≤ cut (k + 1) := by
      have aux : ∀ j ≤ k, cut 1 ≤ cut (j + 1) := by
        intro j hj
        induction j with
        | zero => exact Nat.le_refl _
        | succ m ih => exact Nat.le_trans (ih (by omega)) (hmono (m + 1) (by omega))
      exact aux k (Nat.le_refl k)
    have hsliceEq :
        (bs.drop (cut 0)).take (cut (k + 1) - cut 0) =
          (bs.drop (cut 0)).take (cut 1 - cut 0) ++
          (bs.drop (cut 1)).take (cut (k + 1) - cut 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_take, List.length_drop, List.length_append] at hj1 hj2
        have hlen1 : ((bs.drop (cut 0)).take (cut 1 - cut 0)).length = cut 1 - cut 0 := by
          simp; omega
        by_cases hlt : j < cut 1 - cut 0
        · rw [List.getElem_append_left (by omega)]
          simp [List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_take, List.getElem_drop, hlen1]
          congr 1; omega
    have hlen1 : ((bs.drop (cut 0)).take (cut 1 - cut 0)).length = cut 1 - cut 0 := by
      simp; omega
    have hlenSum : ((bs.drop (cut 0)).take (cut 1 - cut 0)).length +
        ((bs.drop (cut 1)).take (cut (k + 1) - cut 1)).length ≤ 2 ^ 64 := by
      simp; omega
    rw [hsliceEq, ptsToBytes_append _ dq _ _ hlenSum, hlen1, bigSepFin_succ]
    have haddrEq : addr + BitVec.ofNat 64 (cut 0) + BitVec.ofNat 64 (cut 1 - cut 0) =
        addr + BitVec.ofNat 64 (cut 1) := by
      have : cut 0 + (cut 1 - cut 0) = cut 1 := by omega
      have hof : BitVec.ofNat 64 (cut 0) + BitVec.ofNat 64 (cut 1 - cut 0) = BitVec.ofNat 64 (cut 1) := by
        rw [← BitVec.ofNat_add, this]
      rw [BitVec.add_assoc, hof]
    rw [haddrEq]
    have ih := ptsToBytes_split_cuts (addr := addr) (dq := dq) (bs := bs) hlen
      k (fun j => cut (j + 1)) (fun i hi => hmono (i + 1) (by omega)) hbound
    exact ⟨BI.sep_mono .rfl ih.1, BI.sep_mono .rfl ih.2⟩

/-- Partition/reassemble `ptsToBytes addr dq bs` into `W` contiguous worker slices
    `[segStart W bs.length i, segEnd W bs.length i)`. -/
public theorem ptsToBytes_split_slices {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {W : Nat} (hW : 0 < W) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs ⊣⊢
      bigSepFin W (fun i : Fin W =>
        ptsToBytes (addr + BitVec.ofNat 64 (segStart W bs.length i.val)) dq
          ((bs.drop (segStart W bs.length i.val)).take
            (segEnd W bs.length i.val - segStart W bs.length i.val))) := by
  have h := @ptsToBytes_split_cuts Extra addr dq bs hlen
    W (segStart W bs.length) (fun i _ => segStart_le_segEnd W bs.length i)
    (by simp [segStart, Nat.mul_div_cancel_left bs.length hW])
  have h0 : segStart W bs.length 0 = 0 := segStart_zero W bs.length
  have hW_eq : segStart W bs.length W = bs.length := by
    simp [segStart, Nat.mul_div_cancel_left bs.length hW]
  have hlhs : ptsToBytes (Extra := Extra) (addr + BitVec.ofNat 64 (segStart W bs.length 0)) dq
      ((bs.drop (segStart W bs.length 0)).take (segStart W bs.length W - segStart W bs.length 0)) =
      ptsToBytes addr dq bs := by
    simp [h0, hW_eq]
  rw [hlhs] at h
  simpa [segEnd, segStart] using h

/-- Reassemble `W` worker stencil-output slices directly into `ptsToBytes addr (.own 1) (stencilStep src)`. -/
public theorem ptsToBytes_reassemble_stencil {addr : BitVec 64} {src : List (BitVec 8)}
    {W : Nat} (hW : 0 < W) (hlen : src.length ≤ 2 ^ 64) :
    bigSepFin W (fun i : Fin W =>
      ptsToBytes (Extra := Extra) (addr + BitVec.ofNat 64 (segStart W src.length i.val)) (.own 1)
        (stencilRange src (segStart W src.length i.val) (segEnd W src.length i.val))) ⊣⊢
      ptsToBytes addr (.own 1) (stencilStep src) := by
  have hsplit := ptsToBytes_split_slices (Extra := Extra) (addr := addr) (dq := .own 1)
    (bs := stencilStep src) hW (by rw [stencilStep_length]; exact hlen)
  refine (bigSepFin_congr fun i => ?_).trans hsplit.symm
  rw [stencilStep_length]
  rw [stencilRange_eq_slice src _ _ (segStart_le_segEnd W src.length i.val)
    (segEnd_le_len hW i.isLt)]
  exact .rfl

/-- Convenience lemma: `stencilRounds (r + 1) bs0 = stencilStep (stencilRounds r bs0)`. -/
public theorem stencilRounds_succ_right (r : Nat) (bs0 : List (BitVec 8)) :
    stencilRounds (r + 1) bs0 = stencilStep (stencilRounds r bs0) := by
  induction r generalizing bs0 with
  | zero => rfl
  | succ k ih =>
    simp only [stencilRounds]
    exact ih (stencilStep bs0)

end MemSteps

end CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil
