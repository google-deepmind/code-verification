/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.BV.FlagsCore
import ProofLib.Core.Pure.Bytes

/-!
# Pipeline-Reverse Memory & Atom Stepping Helpers

Untrusted low-level stepping lemmas for `CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse`:
1. Single-step `MtWpUnified` memory rules (`ldrb`/`strb`, `ldr64`/`str64`, `ldp64`/`stp64`)
   derived from two compact generic read/write rules over `fragPtsTo`.
2. `CodeAtom` relocation-aware stepping (`noReloc`, `ADRP+ADD`/`NOP+ADR`, `call26`, `jump26`).
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process AtomSep AtomSep.MtIris AtomSep.ObjLink
open Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm

/-! ## 1. `ptsToBytes` / `ptsTo8` Splitting & Generic Memory-Step Helpers -/

section MemSteps

variable {Extra : Nat → Iris.GFunctor}

public instance instPersistentOwnMtFragCodeAt (tid : Tid) (pc : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (ownMtFrag (Extra := Extra) (atTid tid (fragCodeAt pc bs))) where
  persistent := by
    haveI : Iris.ORA.CoreId (atTid tid (fragCodeAt pc bs)) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_ rfl rfl rfl rfl)⟩
      · funext t
        change Iris.ORA.core (if t == tid then toThreadCpu (fragCodeAt pc bs) else {}) =
          if t == tid then toThreadCpu (fragCodeAt pc bs) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · refine LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
        change Iris.ORA.core ((fragCodeAtCore (Regs := MachineRegs) pc bs).codeMem a) =
          (fragCodeAtCore (Regs := MachineRegs) pc bs).codeMem a
        cases (fragCodeAtCore (Regs := MachineRegs) pc bs).codeMem a <;> rfl
    exact (ownMtFrag_coreId_pers (atTid tid (fragCodeAt pc bs))).trans and_elim_r

public theorem entails_cut_pipe {P Q R : MtIPropFor Extra} (h : P ⊢ Q) :
    iprop(P ∗ (Q -∗ R)) ⊢ R := by
  mt_start as ⟨hP, hQ⟩; mt_apply hQ; mt_apply h; mt_exact hP

public theorem ptsToBytes_singleton (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    ptsToBytes (Extra := Extra) addr dq [b] = ptsTo8 addr dq b := by
  rw [ptsToBytes_eq, ptsTo8_eq]

public theorem ptsToBytes_cons (addr : BitVec 64) (dq : DFrac) (b : BitVec 8)
    (bs : List (BitVec 8)) (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (b :: bs) =
      iprop(ptsTo8 addr dq b ∗ ptsToBytes (addr + 1#64) dq bs) := by
  have h := ptsToBytes_append (Extra := Extra) addr dq [b] bs (by simp; omega)
  simpa [ptsToBytes_singleton] using h

public theorem ptsToBytes_snoc (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (b : BitVec 8) (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (bs ++ [b]) =
      iprop(ptsToBytes addr dq bs ∗ ptsTo8 (addr + BitVec.ofNat 64 bs.length) dq b) := by
  have h := ptsToBytes_append (Extra := Extra) addr dq bs [b] (by simp; omega)
  simpa [ptsToBytes_singleton] using h

public theorem ptsToBytes_split_half (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs =
      iprop(ptsToBytes addr (.own (Iris.Qp.half 1)) bs ∗
            ptsToBytes addr (.own (Iris.Qp.half 1)) bs) := by
  have h1 : (DFrac.own (Iris.Qp.half 1) : DFrac) • DFrac.own (Iris.Qp.half 1) = DFrac.own 1 := by
    change DFrac.own (Iris.Qp.half 1 + Iris.Qp.half 1) = DFrac.own 1
    rw [Iris.Qp.half_add_half]
  rw [← h1, ptsToBytes_op]

public theorem wpStop_pure_step_pipe {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (wpOneStep_evalPureWord halign heval)
    (by mt_start as ⟨#hCw, ⟨hR, ⟨#hEr, hK⟩⟩⟩; mt_frame)
    (by mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK)

public theorem wpStop_one_step_pipe {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    iprop(A ∗ (B -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc hstep .rfl
    (by mt_start as ⟨_, ⟨hB, hK⟩⟩; mt_specialize hK with hB; mt_exact hK)

public theorem ptsTo64_pair_eq_bytes (addr : BitVec 64) (dq : DFrac) (v1 v2 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr dq v1 ∗ ptsTo64 (addr + 8#64) dq v2) =
      ptsToBytes addr dq (leBytes64 v1 ++ leBytes64 v2) := by
  rw [ptsToBytes_append addr dq (leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])]
  rw [ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
  simp only [leBytes64, List.length_cons, List.length_nil]

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'(by simp [leBytes64]; omega)) :
    m.read64 addr = v := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Mem.read64] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0' : i < 8
  · simp [h0']
  · by_cases h1' : i < 16
    · have ha : i - 8 < 8 := by omega
      simp [h0', ha, (show 8 + (i - 8) = i by omega)]
    · by_cases h2' : i < 24
      · have ha : ¬ (i - 8 < 8) := by omega
        have hb : i - 8 - 8 < 8 := by omega
        simp [h0', ha, hb, (show 16 + (i - 8 - 8) = i by omega)]
      · by_cases h3' : i < 32
        · have ha : ¬ (i - 8 < 8) := by omega
          have hb : ¬ (i - 8 - 8 < 8) := by omega
          have hc : i - 8 - 8 - 8 < 8 := by omega
          simp [h0', ha, hb, hc, (show 24 + (i - 8 - 8 - 8) = i by omega)]
        · by_cases h4' : i < 40
          · have ha : ¬ (i - 8 < 8) := by omega
            have hb : ¬ (i - 8 - 8 < 8) := by omega
            have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hd : i - 8 - 8 - 8 - 8 < 8 := by omega
            simp [h0', ha, hb, hc, hd, (show 32 + (i - 8 - 8 - 8 - 8) = i by omega)]
          · by_cases h5' : i < 48
            · have ha : ¬ (i - 8 < 8) := by omega
              have hb : ¬ (i - 8 - 8 < 8) := by omega
              have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
              have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
              have he : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              simp [h0', ha, hb, hc, hd, he, (show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega)]
            · by_cases h6' : i < 56
              · have ha : ¬ (i - 8 < 8) := by omega
                have hb : ¬ (i - 8 - 8 < 8) := by omega
                have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have he : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hf : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0', ha, hb, hc, hd, he, hf, (show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega)]
              · have ha : ¬ (i - 8 < 8) := by omega
                have hb : ¬ (i - 8 - 8 < 8) := by omega
                have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have he : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hf : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hg : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0', ha, hb, hc, hd, he, hf, hg, (show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega)]

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) (a b : Nat) :
    m.allPerm p addr (a + b) = (m.allPerm p addr a && m.allPerm p (addr + BitVec.ofNat 64 a) b) := by
  induction a generalizing addr with
  | zero => simp [Mem.allPerm]
  | succ k ih =>
    rw [Nat.succ_add, Mem.allPerm, Mem.allPerm, ih (addr + 1#64), Bool.and_assoc]
    have haddr : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by bv_omega
    rw [haddr]

private theorem allMetaReadable_add (m : Memory) (addr : BitVec 64) (a b : Nat) :
    m.allMetaReadable addr (a + b) = (m.allMetaReadable addr a && m.allMetaReadable (addr + BitVec.ofNat 64 a) b) := by
  induction a generalizing addr with
  | zero => simp [Mem.allMetaReadable]
  | succ k ih =>
    rw [Nat.succ_add, Mem.allMetaReadable, Mem.allMetaReadable, ih (addr + 1#64), Bool.and_assoc]
    have haddr : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by bv_omega
    rw [haddr]

private theorem checkRegSPAligned_of_cond {s : Arm64.State} {rb : MachineRegs} {rn : Reg}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp =>
    have hs : s.sp = rb.sp := by rw [← hrb]; rfl
    have hmod := hsp rfl
    simp only [checkRegSPAligned, CpuState.spAligned, hs, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact hmod
  | _ => exact checkRegSPAligned_of_ne_sp (by intro h; cases h)

private theorem readBytes_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq bs • {}) := by
    rwa [show fragPtsTo addr dq bs • ({} : MachineFrag) = fragPtsTo addr dq bs from ORA.unit_right_id]
  obtain ⟨_, hcan, _, hr8⟩ := AtomSep.canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hs'
  exact ⟨hcan, hr8⟩

private theorem canWriteBytes_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr (.own 1) bs • {}) := by
    rwa [show fragPtsTo addr (.own 1) bs • ({} : MachineFrag) = fragPtsTo addr (.own 1) bs from ORA.unit_right_id]
  have hu := ptsTo_to_uninit_rel hlen hs'
  exact (AtomSep.canWrite_of_fragPtsToUninitCore arm64LinuxCpuView hu).2

private theorem userVaMapped_writeBytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hva : UserVaMapped m) : UserVaMapped (m.writeBytes addr bs) := by
  intro a hmp
  rw [AtomSep.perm_writeBytes_core] at hmp
  exact hva a hmp

private theorem state_writeReg_fields (s : Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).status = s.status ∧ (s.writeReg w r v).pc = s.pc ∧
    (s.writeReg w r v).mem = s.mem ∧ (s.writeReg w r v).tpidrEl0 = s.tpidrEl0 ∧
    (s.writeReg w r v).dit = s.dit ∧ (s.writeReg w r v).os = s.os ∧
    (s.writeReg w r v).exclFails = s.exclFails := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem state_writeReg64_fields (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status ∧ (s.writeReg64 r v).pc = s.pc ∧
    (s.writeReg64 r v).mem = s.mem ∧ (s.writeReg64 r v).tpidrEl0 = s.tpidrEl0 ∧
    (s.writeReg64 r v).dit = s.dit ∧ (s.writeReg64 r v).os = s.os ∧
    (s.writeReg64 r v).exclFails = s.exclFails := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem state_advancePC_fields (s : Arm64.State) :
    s.advancePC.status = s.status ∧ s.advancePC.pc = s.pc + 4#64 ∧
    s.advancePC.mem = s.mem ∧ s.advancePC.tpidrEl0 = s.tpidrEl0 ∧
    s.advancePC.dit = s.dit ∧ s.advancePC.os = s.os ∧
    s.advancePC.exclFails = s.exclFails :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem state_storeMem_fields (s : Arm64.State) (m : Memory) :
    (s.storeMem m).status = s.status ∧ (s.storeMem m).pc = s.pc ∧
    (s.storeMem m).mem = m ∧ (s.storeMem m).tpidrEl0 = s.tpidrEl0 ∧
    (s.storeMem m).dit = s.dit ∧ (s.storeMem m).os = s.os ∧
    (s.storeMem m).exclFails = s.exclFails :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ofState_storeMem_local (s : Arm64.State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := rfl

private theorem writeReg_fpcr (s : Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr := by
  cases w <;> cases r <;> rfl

private theorem writeReg64_fpcr (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).fpcr = s.fpcr := by
  cases r <;> rfl

private theorem writeReg_hw (s : Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).sve = s.sve ∧ (s.writeReg w r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg w r v).cacheLine = s.cacheLine ∧ (s.writeReg w r v).exclMon = s.exclMon := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem writeReg64_hw (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).sve = s.sve ∧ (s.writeReg64 r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg64 r v).cacheLine = s.cacheLine ∧ (s.writeReg64 r v).exclMon = s.exclMon := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem writeReg_cpu (s : Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).cpu = s.cpu := by
  cases w <;> cases r <;> rfl

private theorem writeReg64_cpu (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).cpu = s.cpu := by
  cases r <;> rfl

private theorem mtHwMonRel_conc_regs_applyThreadSingle_pipe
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

private theorem mtStateAuth_update_regs_writeBytes_apply
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hlen : oldBs.length = newBs.length) (hbound : newBs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb') (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs))) := by
  simp only [regsOwnAt_eq]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact userVaMapped_writeBytes hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_pipe rfl rfl hzva hcache hcpu hhw)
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
    have hu := ptsTo_to_uninit_rel (by omega) hs
    rw [hlen, hswap2] at hu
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

private theorem extract_pure_pipe {P Q R : MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ iprop(⌜φ⌝)) (k : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  (and_intro ((sep_mono h .rfl).trans sep_elim_left) .rfl).trans
    (pure_elim_left fun hφ => k hφ)

private theorem sep_pure_intro_pipe {P Q : MtIPropFor Extra} {φ : Prop}
    (hφ : φ) (hQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) := by
  mt_start as hP
  mt_splitl []
  · mt_pure; exact hφ
  · mt_apply hQ; mt_exact hP

private theorem pure_sep_elim_pipe {P Q : MtIPropFor Extra} {φ : Prop}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hφ, hP⟩
  mt_apply (h hφ)
  mt_exact hP

public theorem wpStop_pc_eq_pipe {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc1 pc2 : BitVec 64} (h : pc1 = pc2) :
    wpStop (Extra := Extra) prog stop tid E pc2 ⊢ wpStop prog stop tid E pc1 :=
  h ▸ .rfl

public theorem pure_intro_pipe {φ : Prop} (h : φ) :
    (iprop(emp) : MtIPropFor Extra) ⊢ iprop(⌜φ⌝) := by
  mt_start as _
  mt_pure; exact h

/-- Generic single-step `.tot` rule for any read-only memory instruction over `ptsToBytes`. -/
private theorem wpOneStep_mem_read {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32}
    {inst : Instr} {bs : List (BitVec 8)} {dq : DFrac} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16) (_hlen : bs.length ≤ 2 ^ 64)
    (hstep : ∀ (ms : MtState) (os : Tid) (ts : ThreadState), ms.threads os = some ts →
      UserVaMapped ms.shared.mem → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      ms.shared.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      ∃ s' : Arm64.State,
        execThreadPure ms os ts inst = ms.applyThreadSingle os ts s' s'.exclMon false ∧
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ MachineRegs.ofState s' = rb' ∧
        s'.mem = ms.shared.mem ∧ s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧
        s'.os = (ms.toThreadSingle ts).os ∧ s'.exclFails.length ≤ ts.exclFails.length ∧
        s'.icache = ms.shared.icache ∧ s'.fpcr = ts.fpcr ∧
        s'.sve = ts.sve ∧ s'.zvaGranule = ms.shared.zvaGranule ∧
        s'.cacheLine = ms.shared.cacheLine ∧ s'.exclMon = ts.exclMon ∧
        s'.cpu = ms.shared.cpu)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  rw [ptsToBytes_eq_atTid tid]
  have hreord1 : iprop((codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
      iprop((ownMtStateAuth ms ∗ codeWord pc word) ∗
        (regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragPtsTo ea dq bs)) ∗ erasedTrace ∗
         ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
         blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) := by
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hP⟩⟩⟩, ⟨hSt, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩; mt_frame
  refine hreord1.trans ?_
  refine extract_pure_pipe (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hts_pc halign hdec) fun hfetch => ?_
  refine (by mt_start as ⟨⟨hSt, #hC⟩, ⟨hR, ⟨hP, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩; mt_frame : _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownMtFrag (atTid tid (fragPtsTo ea dq bs)) ∗ codeWord pc word ∗ erasedTrace ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
       blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine extract_pure_pipe (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine (by mt_start as ⟨⟨hSt, hR⟩, ⟨hP, ⟨#hC, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩; mt_frame : _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗
      ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ∗
      (regsOwnAt tid rb ∗ codeWord pc word ∗ erasedTrace ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
       blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine extract_pure_pipe (ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  refine extract_pure_pipe (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hva := hagree.1
  have hsig := hagree.2.1
  obtain ⟨hcr, hrbs⟩ := readBytes_of_mtRel hts hagree.2.2
  obtain ⟨s', hexec, hrun', hpc', hrb', hmem', htp', hdit', hos', hef', hicache', hfpcr',
    hsve', hzva', hcache', hexclMon', hcpu'⟩ :=
    hstep ms.ms os ts hos_ms hva htrun hts_pc hrb hcr hrbs
  have hfetch_ts : prog.fetchState (ms.toThreadSingle ts) = some inst := hfetch
  have hex_det : (Arm64.execInst inst (ms.toThreadSingle ts)).Rel (Arm64.execInstPure inst (ms.toThreadSingle ts)) := by
    unfold Arm64.execInst; rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet _]; rfl
  refine sep_pure_intro_pipe ⟨_, MtStep.exec hge hos_ms htrun hts_fw hfetch_ts hnot_svc hex_det⟩ ?_
  refine forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (pure_sep_elim_pipe fun hmt => ?_))
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon false := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch_ts hnot_svc hmt hmov (hdet _)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)]; exact hexec
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon false
  have htr_bupd : iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢
      |==> iprop(∃ rem', ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem') := by
    mt_start as ⟨⟨%rem, hTr⟩, #hEr⟩
    mt_apply (entails_cut_pipe (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem))
    mt_splitl [hTr]; · mt_frame
    mt_intro hUpd
    mt_mod hUpd as hTr'
    mt_cases hTr' as ⟨hTr'', _⟩
    mt_modintro
    mt_exact hTr''
  have hmon_bupd : ownExclMonAuth (Extra := Extra) ms ⊢ |==> ownExclMonAuth ms' :=
    exclMon_step_ro (ms := ms) (ms' := ms')
      hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr hexclMon'))
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hno_spawn : (if ms'.nextTid > ms.nextTid
      then threadContU .tot W ms' ms.nextTid ⊤
      else iprop(emp)) = iprop(emp) := by simp [ms', GhostMtState.applyThreadSingle]
  mt_start as ⟨⟨hSt, hP⟩, ⟨hR, ⟨#hC, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (mtStateAuth_update_regs_apply (rb := rb) (s' := s') (newMon := s'.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htp' hdit' hos' hef'
      (hicache := fun a => by rw [hicache']) (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu')))
  mt_splitl [hSt, hR]; · mt_frame
  mt_intro hU1
  mt_mod hU1 as hU1
  mt_cases hU1 as ⟨hSt', hR'⟩
  mt_apply (entails_cut_pipe hmon_bupd)
  mt_splitl [hMon]; · mt_exact hMon
  mt_intro hUm
  mt_mod hUm as hMon'
  mt_apply (entails_cut_pipe htr_bupd)
  mt_splitl [hTr]; · mt_frame
  mt_intro hU2
  mt_mod hU2 as hU2
  mt_cases hU2 as ⟨%rem', hTr'⟩
  mt_modintro
  mt_exists ms'
  rw [hno_spawn]
  mt_splitl []
  · mt_pure
    exact ⟨ms_applyThreadSingle_of_lthreads hl, ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon false⟩
  · mt_splitl [hSt', hSp, hTr', hBl, hMon']
    · mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts htrun hts_fw hrun')
      mt_frame
    · mt_splitl [hR', hP]
      · mt_splitl []
        · mt_pure; exact htn
        · mt_frame
      · mt_splitl []
        · mt_apply (wokenRegsPoolU_applyThreadSingle (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (invOthers := false))
          mt_frame
        · mt_frame

/-- Generic single-step `.tot` rule for any write memory instruction over `ptsToBytes`. -/
private theorem wpOneStep_mem_write {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32}
    {inst : Instr} {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hlen : oldBs.length = newBs.length) (hbound : newBs.length ≤ 2 ^ 64)
    (hstep : ∀ (ms : MtState) (os : Tid) (ts : ThreadState), ms.threads os = some ts →
      UserVaMapped ms.shared.mem → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      ms.shared.mem.canWrite ea oldBs.length = true →
      ∃ s' : Arm64.State,
        execThreadPure ms os ts inst = ms.applyThreadSingle os ts s' s'.exclMon true ∧
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ MachineRegs.ofState s' = rb' ∧
        s'.mem = ms.shared.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧
        s'.os = (ms.toThreadSingle ts).os ∧ s'.exclFails.length ≤ ts.exclFails.length ∧
        s'.icache = ms.shared.icache ∧ s'.fpcr = ts.fpcr ∧
        s'.sve = ts.sve ∧ s'.zvaGranule = ms.shared.zvaGranule ∧ s'.cacheLine = ms.shared.cacheLine ∧
        s'.cpu = ms.shared.cpu)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  rw [ptsToBytes_eq_atTid tid, ptsToBytes_eq_atTid tid]
  have hreord1 : iprop((codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
      iprop((ownMtStateAuth ms ∗ codeWord pc word) ∗
        (regsOwnAt tid rb ∗ exclMonAt tid r ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
         erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
         blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) := by
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hP⟩⟩⟩⟩, ⟨hSt, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩; mt_frame
  refine hreord1.trans ?_
  refine extract_pure_pipe (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hts_pc halign hdec) fun hfetch => ?_
  refine (by mt_start as ⟨⟨hSt, #hC⟩, ⟨hR, ⟨hEx, ⟨hP, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame : _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (exclMonAt tid r ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗ codeWord pc word ∗
       erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
       blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine extract_pure_pipe (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine (by mt_start as ⟨⟨hSt, hR⟩, ⟨hEx, ⟨hP, ⟨#hC, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame : _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗
      ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ∗
      (regsOwnAt tid rb ∗ exclMonAt tid r ∗ codeWord pc word ∗ erasedTrace ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
       blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine extract_pure_pipe (ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  refine extract_pure_pipe (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hva := hagree.1
  have hsig := hagree.2.1
  have hcw := canWriteBytes_of_mtRel hts (by omega) hagree.2.2
  obtain ⟨s', hexec, hrun', hpc', hrb', hmem', htp', hdit', hos', hef', hicache', hfpcr',
    hsve', hzva', hcache', hcpu'⟩ :=
    hstep ms.ms os ts hos_ms hva htrun hts_pc hrb hcw
  have hfetch_ts : prog.fetchState (ms.toThreadSingle ts) = some inst := hfetch
  have hex_det : (Arm64.execInst inst (ms.toThreadSingle ts)).Rel (Arm64.execInstPure inst (ms.toThreadSingle ts)) := by
    unfold Arm64.execInst; rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet _]; rfl
  refine sep_pure_intro_pipe ⟨_, MtStep.exec hge hos_ms htrun hts_fw hfetch_ts hnot_svc hex_det⟩ ?_
  refine forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (pure_sep_elim_pipe fun hmt => ?_))
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch_ts hnot_svc hmt hmov (hdet _)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)]; exact hexec
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have htr_bupd : iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢
      |==> iprop(∃ rem', ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') := by
    mt_start as ⟨⟨%rem, hTr⟩, #hEr⟩
    mt_apply (entails_cut_pipe (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem))
    mt_splitl [hTr]; · mt_frame
    mt_intro hUpd
    mt_mod hUpd as hTr'
    mt_cases hTr' as ⟨hTr'', _⟩
    mt_modintro
    mt_exact hTr''
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hno_spawn : (if ms'.nextTid > ms.nextTid
      then threadContU .tot W ms' ms.nextTid ⊤
      else iprop(emp)) = iprop(emp) := by simp [ms', GhostMtState.applyThreadSingle]
  mt_start as ⟨⟨hSt, hP⟩, ⟨hR, ⟨hEx, ⟨#hC, ⟨#hEr, ⟨hSp, ⟨hTr, ⟨hBl, hMon⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (mtStateAuth_update_regs_writeBytes_apply (rb := rb) (s' := s') (newMon := s'.exclMon) (invOthers := true)
      hlen hbound hts hva hsig hrb' hmem' htp' hdit' hos' hef'
      (hicache := fun a => by rw [hicache']) (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu')))
  mt_splitl [hSt, hR, hP]; · mt_frame
  mt_intro hU1
  mt_mod hU1 as hU1
  mt_cases hU1 as ⟨hSt', ⟨hR', hP'⟩⟩
  mt_apply (entails_cut_pipe (exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r)))
  mt_splitl [hMon, hEx]; · mt_frame
  mt_intro hU2
  mt_mod hU2 as hU2
  mt_cases hU2 as ⟨hMon', hEx'⟩
  mt_apply (entails_cut_pipe htr_bupd)
  mt_splitl [hTr]; · mt_frame
  mt_intro hU3
  mt_mod hU3 as hU3
  mt_cases hU3 as ⟨%rem', hTr'⟩
  mt_modintro
  mt_exists ms'
  rw [hno_spawn]
  mt_splitl []
  · mt_pure
    exact ⟨ms_applyThreadSingle_of_lthreads hl, ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true⟩
  · mt_splitl [hSt', hSp, hTr', hBl, hMon']
    · mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts htrun hts_fw hrun')
      mt_frame
    · mt_splitl [hR', hEx', hP']
      · mt_splitl []
        · mt_pure; exact htn
        · mt_frame
      · mt_splitl []
        · mt_apply (wokenRegsPoolU_applyThreadSingle (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (invOthers := true))
          mt_frame
        · mt_frame

/-- `LDRB Wt, [Xn, Xm]` (register-offset byte load). -/
public theorem wpOneStep_ldrb_regOff {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32}
    {b : BitVec 8} {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsTo8 ea dq b)) := by
  rw [← ptsToBytes_singleton]
  refine wpOneStep_mem_read halign hdec (by intro h; cases h) (by simp) fun ms os ts _ hva hrun hpc hrb hcr hrbs => ?_
  let s := ms.toThreadSingle ts
  have hr8 : s.mem.read8 ea = b := by simpa [s, MtState.toThreadSingle, BitVec.add_zero] using hrbs 0 (by simp)
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn + s.readReg64 rm = ea := by
    rw [← MachineRegs.readReg64_ofState, ← MachineRegs.readReg64_ofState, hrb, hea]
  have hf1 := state_writeReg_fields s .W32 rt (b.zeroExtend 64)
  have hf2 := state_advancePC_fields (s.writeReg .W32 rt (b.zeroExtend 64))
  refine ⟨(s.writeReg .W32 rt (b.zeroExtend 64)).advancePC, ?_, by rw [hf2.1, hf1.1]; exact hrun,
      by rw [hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb],
      by rw [hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      writeReg_fpcr s .W32 rt (b.zeroExtend 64),
      (writeReg_hw s .W32 rt (b.zeroExtend 64)).1,
      (writeReg_hw s .W32 rt (b.zeroExtend 64)).2.1,
      (writeReg_hw s .W32 rt (b.zeroExtend 64)).2.2.1,
      (writeReg_hw s .W32 rt (b.zeroExtend 64)).2.2.2,
      writeReg_cpu s .W32 rt (b.zeroExtend 64)⟩
  have hcr1 : s.mem.canRead ea 1 = true := by simpa [s, MtState.toThreadSingle] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, hsp, evalAddrMode, extendVal, hbase, huntag, MemWidth.bytes, hcr1, Mem.readSized, hr8]

/-- `STRB Wt, [Xn, Xm]` (register-offset byte store). -/
public theorem wpOneStep_strb_regOff {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32}
    {old : BitVec 8} {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo8 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo8 ea (.own 1) ((rb.readReg64 rt).truncate 8))) := by
  rw [← ptsToBytes_singleton, ← ptsToBytes_singleton]
  refine wpOneStep_mem_write halign hdec (by intro h; cases h) rfl (by simp) fun ms os ts _ hva hrun hpc hrb hcw => ?_
  let s := ms.toThreadSingle ts
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn + s.readReg64 rm = ea := by
    rw [← MachineRegs.readReg64_ofState, ← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hwb : s.mem.write8 ea ((rb.readReg64 rt).truncate 8) = s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8] := by
    simp [Mem.writeBytes]
  have hf1 := state_storeMem_fields s (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])
  have hf2 := state_advancePC_fields (s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8]))
  refine ⟨(s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])).advancePC,
      ?_, by rw [hf2.1, hf1.1]; exact hrun,
      by rw [hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, ofState_storeMem_local, hrb],
      by rw [hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcw1 : s.mem.canWrite ea 1 = true := by simpa [s, MtState.toThreadSingle] using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execStr, checkAddrSPAligned,
    AddrMode.baseReg, hsp, evalAddrMode, extendVal, hbase, huntag, MemWidth.bytes, hcw1, Mem.writeSized, hrt, hwb]

/-- `LDRB Wt, [Xn], #off` (post-index byte load). -/
public theorem wpOneStep_ldrb_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {b : BitVec 8} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) ∗
              ptsTo8 ea dq b)) := by
  rw [← ptsToBytes_singleton]
  refine wpOneStep_mem_read halign hdec (by intro h; cases h) (by simp) fun ms os ts _ hva hrun hpc hrb hcr hrbs => ?_
  let s := ms.toThreadSingle ts
  have hr8 : s.mem.read8 ea = b := by simpa [s, MtState.toThreadSingle, BitVec.add_zero] using hrbs 0 (by simp)
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hf1 := state_writeReg64_fields s rn (ea + off)
  have hf2 := state_writeReg_fields (s.writeReg64 rn (ea + off)) .W32 rt (b.zeroExtend 64)
  have hf3 := state_advancePC_fields ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64))
  refine ⟨((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).advancePC,
      ?_, by rw [hf3.1, hf2.1, hf1.1]; exact hrun,
      by rw [hf3.2.1, hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg64, hrb],
      by rw [hf3.2.2.1, hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf3.2.2.2.1, hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf3.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf3.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf3.2.2.2.2.2.2, hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      (writeReg_fpcr _ .W32 rt (b.zeroExtend 64)).trans (writeReg64_fpcr s rn (ea + off)),
      ((writeReg_hw _ .W32 rt (b.zeroExtend 64)).1).trans (writeReg64_hw s rn (ea + off)).1,
      ((writeReg_hw _ .W32 rt (b.zeroExtend 64)).2.1).trans (writeReg64_hw s rn (ea + off)).2.1,
      ((writeReg_hw _ .W32 rt (b.zeroExtend 64)).2.2.1).trans (writeReg64_hw s rn (ea + off)).2.2.1,
      ((writeReg_hw _ .W32 rt (b.zeroExtend 64)).2.2.2).trans (writeReg64_hw s rn (ea + off)).2.2.2,
      (writeReg_cpu _ .W32 rt (b.zeroExtend 64)).trans (writeReg64_cpu s rn (ea + off))⟩
  have hcr1 : s.mem.canRead ea 1 = true := by simpa [s, MtState.toThreadSingle] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, hsp, evalAddrMode, hbase, huntag, MemWidth.bytes, hcr1, Mem.readSized, hr8]

/-- `STRB Wt, [Xn], #off` (post-index byte store). -/
public theorem wpOneStep_strb_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {old : BitVec 8} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo8 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn (ea + off)) ∗
              exclMonAt tid none ∗ ptsTo8 ea (.own 1) ((rb.readReg64 rt).truncate 8))) := by
  rw [← ptsToBytes_singleton, ← ptsToBytes_singleton]
  refine wpOneStep_mem_write halign hdec (by intro h; cases h) rfl (by simp) fun ms os ts _ hva hrun hpc hrb hcw => ?_
  let s := ms.toThreadSingle ts
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hwb : s.mem.write8 ea ((rb.readReg64 rt).truncate 8) = s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8] := by
    simp [Mem.writeBytes]
  have hf1 := state_storeMem_fields s (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])
  have hf2 := state_writeReg64_fields (s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])) rn (ea + off)
  have hf3 := state_advancePC_fields ((s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])).writeReg64 rn (ea + off))
  refine ⟨((s.storeMem (s.mem.writeBytes ea [(rb.readReg64 rt).truncate 8])).writeReg64 rn (ea + off)).advancePC,
      ?_, by rw [hf3.1, hf2.1, hf1.1]; exact hrun,
      by rw [hf3.2.1, hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, ofState_storeMem_local, hrb],
      by rw [hf3.2.2.1, hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf3.2.2.2.1, hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf3.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf3.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf3.2.2.2.2.2.2, hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      writeReg64_fpcr _ rn (ea + off),
      (writeReg64_hw _ rn (ea + off)).1,
      (writeReg64_hw _ rn (ea + off)).2.1,
      (writeReg64_hw _ rn (ea + off)).2.2.1,
      writeReg64_cpu _ rn (ea + off)⟩
  have hcw1 : s.mem.canWrite ea 1 = true := by simpa [s, MtState.toThreadSingle] using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execStr, checkAddrSPAligned,
    AddrMode.baseReg, hsp, evalAddrMode, hbase, huntag, MemWidth.bytes, hcw1, Mem.writeSized, hrt, hwb]

/-- 64-bit unsigned-offset `LDR Xt, [Xn/SP, #off]` (SP-capable). -/
public theorem wpOneStep_ldr64_off {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_mem_read halign hdec (by intro h; cases h) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcr hrbs => ?_
  let s := ms.toThreadSingle ts
  have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 fun i hi => hrbs i (by simpa [leBytes64] using hi)
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr8 : s.mem.canRead ea 8 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr8
  have hf1 := state_writeReg64_fields s rt v
  have hf2 := state_advancePC_fields (s.writeReg64 rt v)
  refine ⟨(s.writeReg64 rt v).advancePC, ?_, by rw [hf2.1, hf1.1]; exact hrun,
      by rw [hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb],
      by rw [hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      writeReg64_fpcr s rt v,
      (writeReg64_hw s rt v).1,
      (writeReg64_hw s rt v).2.1,
      (writeReg64_hw s rt v).2.2.1,
      (writeReg64_hw s rt v).2.2.2,
      writeReg64_cpu s rt v⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag, MemWidth.bytes, hcr8, Mem.readSized, hr64, CpuState.writeReg]

/-- 64-bit post-index `LDR Xt, [Xn/SP], #off` (SP-capable). -/
public theorem wpOneStep_ldr64_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_mem_read halign hdec (by intro h; cases h) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcr hrbs => ?_
  let s := ms.toThreadSingle ts
  have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 fun i hi => hrbs i (by simpa [leBytes64] using hi)
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr8 : s.mem.canRead ea 8 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr8
  have hf1 := state_writeReg64_fields s rn (ea + off)
  have hf2 := state_writeReg64_fields (s.writeReg64 rn (ea + off)) rt v
  have hf3 := state_advancePC_fields ((s.writeReg64 rn (ea + off)).writeReg64 rt v)
  refine ⟨((s.writeReg64 rn (ea + off)).writeReg64 rt v).advancePC, ?_, by rw [hf3.1, hf2.1, hf1.1]; exact hrun,
      by rw [hf3.2.1, hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb],
      by rw [hf3.2.2.1, hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf3.2.2.2.1, hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf3.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf3.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf3.2.2.2.2.2.2, hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      (writeReg64_fpcr _ rt v).trans (writeReg64_fpcr s rn (ea + off)),
      ((writeReg64_hw _ rt v).1).trans (writeReg64_hw s rn (ea + off)).1,
      ((writeReg64_hw _ rt v).2.1).trans (writeReg64_hw s rn (ea + off)).2.1,
      ((writeReg64_hw _ rt v).2.2.1).trans (writeReg64_hw s rn (ea + off)).2.2.1,
      ((writeReg64_hw _ rt v).2.2.2).trans (writeReg64_hw s rn (ea + off)).2.2.2,
      (writeReg64_cpu _ rt v).trans (writeReg64_cpu s rn (ea + off))⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag, MemWidth.bytes, hcr8, Mem.readSized, hr64, CpuState.writeReg]

/-- 64-bit unsigned-offset `STR Xt, [Xn/SP, #off]` (SP-capable). -/
public theorem wpOneStep_str64_off {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {old : BitVec 64} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_mem_write halign hdec (by intro h; cases h) (by simp [leBytes64]) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcw => ?_
  let s := ms.toThreadSingle ts
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw8 : s.mem.canWrite ea 8 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw8
  have hwb : s.mem.write64 ea (rb.readReg64 rt) = s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)) := by
    simp only [Mem.write64, Mem.writeBytes, leBytes64, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have hf1 := state_storeMem_fields s (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))
  have hf2 := state_advancePC_fields (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt))))
  refine ⟨(s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).advancePC,
      ?_, by rw [hf2.1, hf1.1]; exact hrun,
      by rw [hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, ofState_storeMem_local, hrb],
      by rw [hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execStr, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag, MemWidth.bytes, hcw8, Mem.writeSized, hrt, hwb]

/-- 64-bit pre-index `STR Xt, [Xn/SP, #off]!` (SP-capable). -/
public theorem wpOneStep_str64_preIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {old : BitVec 64} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_mem_write halign hdec (by intro h; cases h) (by simp [leBytes64]) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcw => ?_
  let s := ms.toThreadSingle ts
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw8 : s.mem.canWrite ea 8 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw8
  have hwb : s.mem.write64 ea (rb.readReg64 rt) = s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)) := by
    simp only [Mem.write64, Mem.writeBytes, leBytes64, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have hf1 := state_storeMem_fields s (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))
  have hf2 := state_writeReg64_fields (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))) rn ea
  have hf3 := state_advancePC_fields ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea)
  refine ⟨((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea).advancePC,
      ?_, by rw [hf3.1, hf2.1, hf1.1]; exact hrun,
      by rw [hf3.2.1, hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, ofState_storeMem_local, hrb],
      by rw [hf3.2.2.1, hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf3.2.2.2.1, hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf3.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf3.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf3.2.2.2.2.2.2, hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      writeReg64_fpcr _ rn ea,
      (writeReg64_hw _ rn ea).1,
      (writeReg64_hw _ rn ea).2.1,
      (writeReg64_hw _ rn ea).2.2.1,
      writeReg64_cpu _ rn ea⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execStr, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag, MemWidth.bytes, hcw8, Mem.writeSized, hrt, hwb]

/-- 64-bit unsigned-offset `LDP Xt1, Xt2, [Xn/SP, #off]` (SP-capable). -/
public theorem wpOneStep_ldp64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {v1 v2 : BitVec 64} {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpair : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2)) := by
    rw [← ptsTo64_pair_eq_bytes]
  rw [hpair]
  have hpost_eq : (fun (tn : ThreadNextU) => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt (Extra := Extra) tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
        ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) =
      (fun (tn : ThreadNextU) => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt (Extra := Extra) tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
        ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2))) := by
    funext tn; rw [← ptsTo64_pair_eq_bytes]
  rw [hpost_eq]
  refine wpOneStep_mem_read halign hdec (by intro h; cases h) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcr hrbs => ?_
  let s := ms.toThreadSingle ts
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr16 : s.mem.canRead ea 16 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcr
  have hcr1 : s.mem.canRead ea 8 = true := by
    simp only [Mem.canRead, show (16 : Nat) = 8 + 8 from rfl, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at hcr16 ⊢
    exact ⟨hcr16.1.1, hcr16.2.1⟩
  have hcr2 : s.mem.canRead (ea + 8#64) 8 = true := by
    simp only [Mem.canRead, show (16 : Nat) = 8 + 8 from rfl, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at hcr16 ⊢
    exact ⟨hcr16.1.2, hcr16.2.2⟩
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
  have hr1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
    have h := hrbs i (by simp [leBytes64]; omega)
    rw [List.getElem_append_left (by simp [leBytes64]; omega : i < (leBytes64 v1).length)] at h
    exact h
  have hr2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
    have h := hrbs (8 + i) (by simp [leBytes64]; omega)
    have ha : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by bv_omega
    rw [ha]
    rw [List.getElem_append_right (by simp [leBytes64] : (leBytes64 v1).length ≤ 8 + i)] at h
    have hidx : 8 + i - (leBytes64 v1).length = i := by simp [leBytes64]
    simpa [s, MtState.toThreadSingle, hidx] using h
  have hf1 := state_writeReg64_fields s rt1 v1
  have hf2 := state_writeReg64_fields (s.writeReg64 rt1 v1) rt2 v2
  have hf3 := state_advancePC_fields ((s.writeReg64 rt1 v1).writeReg64 rt2 v2)
  refine ⟨((s.writeReg64 rt1 v1).writeReg64 rt2 v2).advancePC, ?_, by rw [hf3.1, hf2.1, hf1.1]; exact hrun,
      by rw [hf3.2.1, hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb],
      by rw [hf3.2.2.1, hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf3.2.2.2.1, hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf3.2.2.2.2.1, hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf3.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf3.2.2.2.2.2.2, hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl,
      (writeReg64_fpcr _ rt2 v2).trans (writeReg64_fpcr s rt1 v1),
      ((writeReg64_hw _ rt2 v2).1).trans (writeReg64_hw s rt1 v1).1,
      ((writeReg64_hw _ rt2 v2).2.1).trans (writeReg64_hw s rt1 v1).2.1,
      ((writeReg64_hw _ rt2 v2).2.2.1).trans (writeReg64_hw s rt1 v1).2.2.1,
      ((writeReg64_hw _ rt2 v2).2.2.2).trans (writeReg64_hw s rt1 v1).2.2.2,
      (writeReg64_cpu _ rt2 v2).trans (writeReg64_cpu s rt1 v1)⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execLdp, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Mem.readSized, hr1, hr2, CpuState.writeReg]

/-- 64-bit unsigned-offset `STP Xt1, Xt2, [Xn/SP, #off]` (SP-capable). -/
public theorem wpOneStep_stp64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32}
    {old1 old2 : BitVec 64} {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpre : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) =
      iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsToBytes ea (.own 1) (leBytes64 old1 ++ leBytes64 old2)) := by
    rw [← ptsTo64_pair_eq_bytes]
  rw [hpre]
  have hpost_eq : (fun (tn : ThreadNextU) => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt (Extra := Extra) tid rb ∗
        exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) =
      (fun (tn : ThreadNextU) => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt (Extra := Extra) tid rb ∗
        exclMonAt tid none ∗ ptsToBytes ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) := by
    funext tn; rw [← ptsTo64_pair_eq_bytes]
  rw [hpost_eq]
  refine wpOneStep_mem_write halign hdec (by intro h; cases h) (by simp [leBytes64]) (by simp [leBytes64]) fun ms os ts _ hva hrun hpc hrb hcw => ?_
  let s := ms.toThreadSingle ts
  have hsp' : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb hsp
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw16 : s.mem.canWrite ea 16 = true := by simpa [s, MtState.toThreadSingle, leBytes64] using hcw
  have hcw1 : s.mem.canWrite ea 8 = true := by
    simp only [Mem.canWrite, show (16 : Nat) = 8 + 8 from rfl, allPerm_add, Bool.and_eq_true] at hcw16 ⊢
    exact hcw16.1
  have hcw2 : s.mem.canWrite (ea + 8#64) 8 = true := by
    simp only [Mem.canWrite, show (16 : Nat) = 8 + 8 from rfl, allPerm_add, Bool.and_eq_true] at hcw16 ⊢
    exact hcw16.2
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hwb : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
      s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
    simp only [Mem.write64, Mem.writeBytes, leBytes64, List.cons_append, List.nil_append,
      BitVec.add_zero, BitVec.add_assoc]
    rfl
  have hf1 := state_storeMem_fields s (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))
  have hf2 := state_advancePC_fields (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))))
  refine ⟨(s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).advancePC,
      ?_, by rw [hf2.1, hf1.1]; exact hrun,
      by rw [hf2.2.1, hf1.2.1]; exact congrArg (· + 4#64) hpc,
      by rw [MachineRegs.ofState_advancePC, ofState_storeMem_local, hrb],
      by rw [hf2.2.2.1, hf1.2.2.1]; rfl, by rw [hf2.2.2.2.1, hf1.2.2.2.1]; rfl,
      by rw [hf2.2.2.2.2.1, hf1.2.2.2.2.1]; rfl, by rw [hf2.2.2.2.2.2.1, hf1.2.2.2.2.2.1],
      by rw [hf2.2.2.2.2.2.2, hf1.2.2.2.2.2.2]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply congrArg (applyThreadExec ms os ts _)
  change execInstPure _ s = _
  simp [execInstPure, execStp, checkAddrSPAligned,
    AddrMode.baseReg, hsp', evalAddrMode, hbase, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Mem.writeSized, hrt1, hrt2, hwb]

/-! ## 2. `CodeAtom` Relocation-Aware Stepping Helpers -/

private theorem drop_take4_eq_leBytes32 (l : List (BitVec 8)) (k : Nat) (hk : k + 4 ≤ l.length) :
    (l.drop k).take 4 = leBytes32 (Arm64.word32OfBytesLE l k) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hk).symm

public theorem codeWord_of_atom_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hw_slice : Arm64.word32OfBytesLE slice off = w := by
    rw [← hw]; exact codeAtomRealizesSlice_noReloc hreal hoff4 hfit hnone
  have htake : (slice.drop off).take 4 = leBytes32 w := by
    rw [← hw_slice]; exact drop_take4_eq_leBytes32 slice off (by omega)
  exact codeWord_of_fragCodeAt_offset (by omega) (by omega) htake

private theorem codeWord_of_atom_slice_off {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true) (hfit : off + 4 ≤ atom.bytes.length) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.word32OfBytesLE slice off) := by
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  exact codeWord_of_fragCodeAt_offset (by omega) (by omega) (drop_take4_eq_leBytes32 slice off (by omega))

private theorem mod4_ofNat64 {off : Nat} (h : off % 4 = 0) : (BitVec.ofNat 64 off).toNat % 4 = 0 := by
  rw [BitVec.toNat_ofNat]
  have hdvd : 4 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact h

/-- Step a pure non-relocated instruction at `base + off` directly from `fragCodeAt base slice`. -/
public theorem wpStop_atom_pure {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 :=
    mod4_add halign4 (mod4_ofNat64 hoff4)
  mt_start as ⟨#hAtom, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut_pipe (codeWord_of_atom_noReloc hreal hoff4 hfit hnone hw))
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCw
  mt_apply (wpStop_pure_step_pipe hal heval)
  mt_frame

/-- Step an `ADRP + ADD` (or `ld.lld`-relaxed `NOP + ADR`) relocation pair at `base + off`. -/
public theorem wpStop_atom_adrpAdd {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rd_bv : BitVec 32} {r1 : RelocSite} {rd : Reg} {target : BitVec 64}
    {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hpair : relaxableAdrpAddAt atom off = some (rd_bv, r1))
    (hw0 : Arm64.word32OfBytesLE atom.bytes off &&& 0x9f000000#32 = 0x90000000#32)
    (hw1 : Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32)
    (hrd0 : Reg.fromZRBits ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5) = rd)
    (hrd1 : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5) = rd)
    (hrn1 : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5) = rd)
    (hrd_adr : Reg.fromZRBits ((adrTemplate rd_bv).extractLsb' 0 5) = rd)
    (hadr_hdr : adrTemplate rd_bv &&& 0x9f000000#32 = 0x10000000#32)
    (hrd_nz : rd ≠ .xzr) (hrd_nsp : rd ≠ .sp) (hrd_v : rd ≠ .gpr 31#5)
    (htgt : pl.resolveTarget r1.target r1.addend = target) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗
            wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff4, hfit8, hcases⟩ := codeAtomRealizesSlice_adrpAdd hreal hpair
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  have hpc4 : pc + 4#64 = base + BitVec.ofNat 64 (off + 4) := by dsimp only [pc]; bv_omega
  have hpc8 : (pc + 4#64) + 4#64 = base + BitVec.ofNat 64 (off + 8) := by dsimp only [pc]; bv_omega
  have hal0 : pc.toNat % 4 = 0 := mod4_add halign4 (mod4_ofNat64 hoff4)
  have hal1 : (pc + 4#64).toNat % 4 = 0 := mod4_add hal0 (by decide)
  rw [htgt] at hcases
  mt_start as ⟨#hAtom, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut_pipe (codeWord_of_atom_slice_off hreal (off := off) (by omega)))
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCw0
  have hcw1_ent := codeWord_of_atom_slice_off (Extra := Extra) hreal (off := off + 4) (by omega)
  rw [← hpc4] at hcw1_ent
  mt_apply (entails_cut_pipe hcw1_ent)
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCw1
  rcases hcases with ⟨hadrp_rng, he0, he1⟩ | ⟨hadr_rng, he0, he1⟩
  · obtain ⟨i0, hdec0, hev0⟩ := decode_adrpWord_eval (pc := pc) (target := target) rb hw0 hadrp_rng
    rw [hrd0] at hev0
    have hpure0 : isPureRegInstr i0 = true := by
      have hd := decode_adrpWord (pc := pc) (target := target) hw0 hadrp_rng
      rw [hdec0] at hd; cases hd; rfl
    have heval0 : evalPureWord? pc (Arm64.word32OfBytesLE slice off) rb =
        some (pc + 4#64, rb.writeReg64 rd (Arm64.Obj.pageOf target)) := by
      dsimp only [pc, base] at hdec0 hev0 ⊢
      rw [he0]; unfold evalPureWord?; simp only [hdec0, hpure0, ↓reduceIte]; exact hev0
    mt_apply (wpStop_pure_step_pipe hal0 heval0)
    mt_frame; mt_intro hR1
    obtain ⟨i1, hdec1, hev1⟩ := decode_addLo12Word_eval (pc := pc + 4#64) (target := target)
      (rb.writeReg64 rd (Arm64.Obj.pageOf target)) hw1
    rw [hrd1, hrn1] at hev1
    have hpure1 : isPureRegInstr i1 = true := by
      have hd := decode_addLo12Word (target := target) hw1
      rw [hdec1] at hd; cases hd; rfl
    have hread : (rb.writeReg64 rd (Arm64.Obj.pageOf target)).readReg64 rd = Arm64.Obj.pageOf target := by
      cases rd with
      | sp => exact absurd rfl hrd_nsp
      | xzr => exact absurd rfl hrd_nz
      | gpr idx =>
        rcases idx with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
        | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
        | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
        | 31, _ => exact absurd rfl hrd_v
        | _ + 32, hn => omega
    have hcomb : Arm64.Obj.pageOf target + (target &&& 0xfff#64) = target :=
      AtomSep.pageOf_add_lo12Of target
    have hwr : (rb.writeReg64 rd (Arm64.Obj.pageOf target)).writeReg64 rd target = rb.writeReg64 rd target := by
      cases rd with
      | sp => exact absurd rfl hrd_nsp
      | xzr => exact absurd rfl hrd_nz
      | gpr idx =>
        rcases idx with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
        | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
        | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
        | 31, _ => exact absurd rfl hrd_v
        | _ + 32, hn => omega
    rw [hread, hcomb, hwr] at hev1
    have heval1 : evalPureWord? (pc + 4#64) (Arm64.word32OfBytesLE slice (off + 4))
        (rb.writeReg64 rd (Arm64.Obj.pageOf target)) = some (pc + 4#64 + 4#64, rb.writeReg64 rd target) := by
      dsimp only [pc, base] at hdec1 hev1 ⊢
      rw [he1]; unfold evalPureWord?; simp only [hdec1, hpure1, ↓reduceIte]; exact hev1
    mt_apply (wpStop_pure_step_pipe hal1 heval1)
    mt_frame; mt_intro hR2; rw [hpc8]; mt_specialize hK with hR2; mt_exact hK
  · have heval0 : evalPureWord? pc (Arm64.word32OfBytesLE slice off) rb = some (pc + 4#64, rb) := by
      rw [he0]
      have hnop : Arm64.decode nopWord = some .nop := by decide
      unfold evalPureWord?; simp only [hnop]; rfl
    mt_apply (wpStop_pure_step_pipe hal0 heval0)
    mt_frame; mt_intro hR1
    obtain ⟨i1, hdec1, hev1⟩ := decode_adrWord_eval (pc := pc + 4#64) (target := target) rb hadr_hdr hadr_rng
    rw [hrd_adr] at hev1
    have hpure1 : isPureRegInstr i1 = true := by
      have hd := decode_adrWord (pc := pc + 4#64) (target := target) hadr_hdr hadr_rng
      rw [hdec1] at hd; cases hd; rfl
    have heval1 : evalPureWord? (pc + 4#64) (Arm64.word32OfBytesLE slice (off + 4)) rb =
        some (pc + 4#64 + 4#64, rb.writeReg64 rd target) := by
      dsimp only [pc, base] at hdec1 hev1 ⊢
      rw [he1]; unfold evalPureWord?; simp only [hdec1, hpure1, ↓reduceIte]; exact hev1
    mt_apply (wpStop_pure_step_pipe hal1 heval1)
    mt_frame; mt_intro hR2; rw [hpc8]; mt_specialize hK with hR2; mt_exact hK

/-- Step a `.call26` (`BL sym`) relocation at `base + off`. -/
public theorem wpStop_atom_call26 {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnp : isInRelaxablePair atom off = false)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hven : pl.veneerAt atom.id off = none)
    (hw0 : Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x94000000#32) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) } -∗
            wpStop prog stop tid E (pl.symAddr sym))) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff4, hfit4, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  have hpc4 : pc + 4#64 = base + BitVec.ofNat 64 (off + 4) := by dsimp only [pc]; bv_omega
  have hal : pc.toNat % 4 = 0 := mod4_add halign4 (mod4_ofNat64 hoff4)
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hven, Option.getD_none, Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at hsingle
  obtain ⟨hbr, hw_eq⟩ := hsingle
  obtain ⟨inst, hdec, hev⟩ := decode_branchWord_bl_eval (pc := pc) (dest := pl.symAddr sym) rb hw0 hbr
  have hpure : isPureRegInstr inst = true := by
    have hd := decode_branchWord_bl (pc := pc) (dest := pl.symAddr sym) hw0 hbr
    rw [hdec] at hd; cases hd; rfl
  have heval : evalPureWord? pc (Arm64.word32OfBytesLE slice off) rb =
      some (pl.symAddr sym, { rb with x30 := base + BitVec.ofNat 64 (off + 4) }) := by
    dsimp only [pc, base] at hdec hev hpc4 ⊢
    rw [hw_eq]; unfold evalPureWord?; simp only [hdec, hpure, ↓reduceIte, ← hpc4]; exact hev
  mt_start as ⟨#hAtom, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut_pipe (codeWord_of_atom_slice_off hreal hfit4))
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCw
  mt_apply (wpStop_pure_step_pipe hal heval)
  mt_frame

/-- Step a `.jump26` (`B sym`) tail-call relocation at `base + off`. -/
public theorem wpStop_atom_jump26 {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .jump26, target := .sym sym false, addend := 0 })
    (hnp : isInRelaxablePair atom off = false)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hven : pl.veneerAt atom.id off = none)
    (hw0 : Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x14000000#32) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb -∗ wpStop prog stop tid E (pl.symAddr sym))) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff4, hfit4, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  have hal : pc.toNat % 4 = 0 := mod4_add halign4 (mod4_ofNat64 hoff4)
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hven, Option.getD_none, Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at hsingle
  obtain ⟨hbr, hw_eq⟩ := hsingle
  obtain ⟨inst, hdec, hev⟩ := decode_branchWord_b_eval (pc := pc) (dest := pl.symAddr sym) rb hw0 hbr
  have hpure : isPureRegInstr inst = true := by
    have hd := decode_branchWord_b (pc := pc) (dest := pl.symAddr sym) hw0 hbr
    rw [hdec] at hd; cases hd; rfl
  have heval : evalPureWord? pc (Arm64.word32OfBytesLE slice off) rb = some (pl.symAddr sym, rb) := by
    dsimp only [pc, base] at hdec hev ⊢
    rw [hw_eq]; unfold evalPureWord?; simp only [hdec, hpure, ↓reduceIte]; exact hev
  mt_start as ⟨#hAtom, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut_pipe (codeWord_of_atom_slice_off hreal hfit4))
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCw
  mt_apply (wpStop_pure_step_pipe hal heval)
  mt_frame

end MemSteps

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
