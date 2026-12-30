/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import Iris.BI.DerivedLaws
import ProofLib.Core.ModelCore
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Single-Step Load/Store Rules for `parallel_count`

Provides placement-generic single-step `wpOneStep`/`wpStop` rules for `LDRB` post-index,
`LDR` (including `SP`), `STR`, `LDP`, and `STP`, plus small BI cut/equality utilities.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs MachineFrag MachineRelProp UserVaMapped SigStateInvCore
  arm64LinuxCpuView fragCodeAt fragPtsTo fragPtsToUninit canRead_and_readBytes_of_fragPtsToCore
  canWrite_of_fragPtsToUninitCore machineRelPropCore_setMem_writeBytes_uninit
  write64_eq_writeBytes_core perm_writeBytes_core)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (BI.sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

public theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra}
    (h : A = B) : A ⊢ B := h ▸ .rfl

private theorem pure_intro_sep_h {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  (BI.sep_emp.mpr.trans BI.sep_comm.mp).trans (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l_h {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hφ, hP⟩; mt_apply (h hφ); mt_exact hP

public theorem pure_observe_h {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  BI.wand_elim ((BI.and_intro h .rfl).trans (BI.imp_elim (BI.pure_elim' fun hφ =>
    BI.imp_intro (BI.and_elim_r.trans (BI.wand_intro ((BI.sep_mono .rfl (BI.forall_elim hφ)).trans
      (BI.sep_comm.mp.trans (BI.wand_elim .rfl))))))))

/-! ## Single-Step Load/Store Helpers (`LDRB` post-idx, `LDR`/`STR`/`LDP`/`STP` 64-bit) -/

section MemSteps

variable {Extra : Nat → Iris.GFunctor}

private theorem checkRegSPAligned_of_cond {s : Arm64.State} {rn : Reg}
    (hsp : rn = .sp → s.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp =>
    have h := hsp rfl
    have hmask : (s.sp &&& 15#64) = 0#64 := BitVec.eq_of_toNat_eq (by
      have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
      rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]; exact h)
    simp [checkRegSPAligned, CpuState.spAligned, hmask]
  | _ => exact checkRegSPAligned_of_ne_sp (by intro h; cases h)

private theorem read8_of_ptsTo8_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq [b]))) :
    ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq [b] • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1, ?_⟩
  simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.2.2 0 (by simp)

private theorem ownMtStateAuth_ptsTo8_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo8 addr dq b) ⊢
      ⌜ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b⌝ := by
  rw [ptsTo8_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => read8_of_ptsTo8_mtRel hts h.2.2)

private theorem read64_of_read8_leBytes64_h {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8; · simp [c0]
  by_cases c1 : i < 16; · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24; · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases c3 : i < 32; · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases c4 : i < 40; · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases c5 : i < 48; · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases c6 : i < 56; · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem userVaMapped_write64_h {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (hva : UserVaMapped m) : UserVaMapped (m.write64 addr v) := by
  rw [write64_eq_writeBytes_core]
  intro a ha; rw [perm_writeBytes_core] at ha; exact hva a ha

private theorem ptsTo64_read_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (leBytes64 v)))) :
    ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (leBytes64 v) • HasUnit.unit) := by rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨by simpa [leBytes64, arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1, ?_⟩
  exact read64_of_read8_leBytes64_h fun i hi => hcr.2.2.2 i hi

private theorem ownMtStateAuth_ptsTo64_read_h {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsTo64_read_mtRel hts h.2.2)

private theorem ptsTo64_canWrite_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) (leBytes64 v)))) :
    ms.shared.mem.canWrite addr 8 = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) (leBytes64 v) • HasUnit.unit) := by rwa [ORA.unit_right_id_L]
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView
    (ptsTo_to_uninit_rel (by simp [leBytes64]) hm')
  simpa [leBytes64, arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsTo64_canWrite_h {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsTo64_canWrite_mtRel hts h.2.2)

private theorem writeBytes_append_mem (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    m.writeBytes ea (bs1 ++ bs2) = (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b bs ih =>
    simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 ea b) (ea + 1#64)]; congr 1; bv_omega

private theorem write64_pair_eq_writeBytes (m : Memory) (ea v1 v2 : BitVec 64) :
    (m.write64 ea v1).write64 (ea + 8#64) v2 = m.writeBytes ea (leBytes64 v1 ++ leBytes64 v2) := by
  rw [writeBytes_append_mem, write64_eq_writeBytes_core, write64_eq_writeBytes_core]; rfl

private theorem ptsTo64_pair_eq_frag (tid : Tid) (ea v1 v2 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) ⊣⊢
      ownMtFrag (atTid tid (fragPtsTo ea (.own 1) (leBytes64 v1 ++ leBytes64 v2))) := by
  rw [ptsTo64_eq_atTid tid ea, ptsTo64_eq_atTid tid (ea + 8#64), ← ownMtFrag_op, ← atTid_op]
  have h := AtomSep.fragPtsTo_append (addr := ea) (dq := .own 1) (bs1 := leBytes64 v1)
    (bs2 := leBytes64 v2) (by simp [leBytes64])
  change ownMtFrag (atTid tid (fragPtsTo ea (.own 1) (leBytes64 v1) •
      fragPtsTo (ea + BitVec.ofNat 64 (leBytes64 v1).length) (.own 1) (leBytes64 v2))) ⊣⊢ _
  rw [← h]; exact .rfl

private theorem writeReg_fpcr (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr := by
  cases w <;> cases r <;> rfl

private theorem writeReg64_fpcr (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).fpcr = s.fpcr := by
  cases r <;> rfl

private theorem writeReg_hw (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).sve = s.sve ∧ (s.writeReg w r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg w r v).cacheLine = s.cacheLine ∧ (s.writeReg w r v).exclMon = s.exclMon := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem writeReg64_hw (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).sve = s.sve ∧ (s.writeReg64 r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg64 r v).cacheLine = s.cacheLine ∧ (s.writeReg64 r v).exclMon = s.exclMon := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem writeReg_cpu (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).cpu = s.cpu := by cases w <;> cases r <;> rfl

private theorem writeReg64_cpu (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).cpu = s.cpu := by cases r <;> rfl

private theorem exclMonPreserved_applyThreadSingle_any {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hmon : newMon = none ∨ newMon = ts.exclMon) :
    ExclMonPreservedOrCleared ms (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  cases invOthers with
  | false => exact exclMonPreserved_applyThreadSingle hts hmon
  | true =>
    intro t ts0 hts0
    by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts0
      simp only [Option.some.injEq] at hts0
      subst hts0
      rcases hmon with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨ts, hts, rfl⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts0
      simp only [↓reduceIte] at hts0
      cases hprev : ms.threads t with
      | none => rw [hprev] at hts0; cases hts0
      | some ts1 =>
        rw [hprev] at hts0; simp only [Option.map_some, Option.some.injEq] at hts0; subst hts0
        unfold ThreadState.invalidateExclMonIfChanged
        cases hm1 : ts1.exclMon with
        | none => exact Or.inl rfl
        | some mon1 =>
          dsimp only
          split
          · exact Or.inl rfl
          · exact Or.inr ⟨ts1, rfl, hm1.symm⟩

private theorem mtStateAuth_update_write128_apply
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {ea old1 old2 new1 new2 : BitVec 64}
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hregs : MachineRegs.ofState s' = MachineRegs.ofState (ms.toThreadSingle ts))
    (hmem : s'.mem = (ms.shared.mem.write64 ea new1).write64 (ea + 8#64) new2)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl)
    (hmon : newMon = none ∨ newMon = ts.exclMon := by exact Or.inl rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                  ptsTo64 ea (.own 1) new1 ∗ ptsTo64 (ea + 8#64) (.own 1) new2) := by
  refine (BI.sep_mono_right (ptsTo64_pair_eq_frag tid ea old1 old2).1).trans ?_
  refine Entails.trans ?_ (bupd_mono (BI.sep_mono_right (ptsTo64_pair_eq_frag tid ea new1 new2).2))
  have hva' : UserVaMapped (ms.applyThreadSingle tid ts s' newMon invOthers).shared.mem := by
    simp only [GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem]
    exact userVaMapped_write64_h (userVaMapped_write64_h hva)
  have hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) :=
    mtSigStateInv_applyThreadSingle hts hsig hos
  let oldBs := leBytes64 old1 ++ leBytes64 old2
  let newBs := leBytes64 new1 ++ leBytes64 new2
  have hrel : ∀ f_frame : MtMachineFrag, UserVaMapped ms.shared.mem → MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragPtsTo ea (.own 1) oldBs) • f_frame) →
      MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers)
        (atTid tid (fragPtsTo ea (.own 1) newBs) • f_frame) := by
    intro f_frame _ _ hprev
    have hframe := mtMachineRelProp_mono_right hprev
    have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hprev
    have hm_prev : MachineRelProp (ms.toThreadSingle ts)
        (fragPtsTo ea (.own 1) oldBs • projectTid tid f_frame) := by
      have hm := hiff.2.1; rwa [projectTid_op, projectTid_atTid] at hm
    have hlen_eq : oldBs.length = newBs.length := by simp [oldBs, newBs, leBytes64]
    have hm_uninit : MachineRelProp (ms.toThreadSingle ts)
        (fragPtsToUninit ea newBs.length • projectTid tid f_frame) := by
      rw [← hlen_eq]; exact ptsTo_to_uninit_rel (by simp [oldBs, leBytes64]) hm_prev
    have hmem_wb : s'.mem = (ms.toThreadSingle ts).mem.writeBytes ea newBs := by
      simpa [GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, newBs, write64_pair_eq_writeBytes] using hmem
    have hm_next_ef : MachineRelProp { s' with exclFails := ts.exclFails }
        (fragPtsTo ea (.own 1) newBs • projectTid tid f_frame) :=
      machineRelPropCore_setMem_writeBytes_uninit arm64LinuxCpuView
        (s := ms.toThreadSingle ts) (s' := { s' with exclFails := ts.exclFails })
        (ea := ea) (newBs := newBs) (bf := projectTid tid f_frame)
        (by simpa [arm64LinuxCpuView] using hmem_wb)
        (by simpa [arm64LinuxCpuView, MachineRegs.ofState] using hregs)
        (by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using htpidr)
        (by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hos)
        (by simp [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle]) hm_uninit hicache
    have hm_next : MachineRelProp s' (fragPtsTo ea (.own 1) newBs • projectTid tid f_frame) := by
      simpa using machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hm_next_ef
    have hmf := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hframe
    refine mtMachineRelProp_applyThreadSingle hts hframe hm_next ?_ hmf.2.2.2.2.2.1
    change ✓ ((none : Option (Excl (AtomSep.DiscreteVal (Option Bool)))) • (f_frame.threads tid).exclMon)
    exact hmf.2.2.2.2.1
  exact ownMtStateAuth_frag_update (Extra := Extra) hva' hsig' hrel
    (by intro _; rw [mtTpidrDiscardOnly_atTid_iff]; simp [TpidrDiscardOnly, fragPtsTo])
    (by intro f_frame hdit_prev; exact mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hdit_prev))
    (by intro _; rw [mtExclMonUnknownOnly_atTid_iff]; simp [ExclMonUnknownOnly, fragPtsTo])
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_preserved_swap
      (fun _ => rfl) (fun _ => rfl)
      rfl rfl hzva hcache (exclMonPreserved_applyThreadSingle_any hts hmon) hhw (hcpu := hcpu))

private theorem ownMtStateAuth_codeWord_agree {ms : GhostMtState} {tid : Tid} {pc : BitVec 64} {word : BitVec 32} :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ⊢
      ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
        MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)))⌝ := by
  rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _

/-- Shared read-only pure-step closing tail for `LDRB`/`LDR`/`LDP`. -/
private theorem wpOneStep_ro_regs_tail {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {tr : List Arm64.Effect}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Keep : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (htrun : ts.status = .Running)
    (hts_fw : ts.futexWait = none) (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms) (hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec : execThreadPure ms.ms os ts inst =
      ms.ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (hpc' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64)
    (hrun' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running)
    (hrb' : MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb')
    (hmem' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem)
    (htpidr' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0)
    (hdit' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit)
    (hos' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os)
    (hexcl' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length)
    (hicache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).icache = ms.shared.icache)
    (hfpcr' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).fpcr = ts.fpcr)
    (hsve' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).sve = ts.sve)
    (hzva' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).zvaGranule = ms.shared.zvaGranule)
    (hcache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cacheLine = ms.shared.cacheLine)
    (hcpu' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cpu = ms.shared.cpu)
    (hexclMon' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon = ts.exclMon)
    (hdet : Arm64.execInstCore inst (ms.toThreadSingle ts) =
      .det (Arm64.execInstPure inst (ms.toThreadSingle ts)) := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ codeWord pc word ∗
          erasedTrace ∗ Keep ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
          (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
          ownExclMonAuth ms) ⊢
      iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
        ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗ |==>
          (∃ ms' : GhostMtState,
            ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
            MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
            (⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ Keep) ∗
            wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
            (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else iprop(emp)))) := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  let s' := Arm64.execInstPure inst (ms.toThreadSingle ts)
  mt_start as ⟨hAuth, ⟨hR, ⟨#hC, ⟨#hEr, ⟨hKeep, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe_h (ownMtStateAuth_movprfxInv (Extra := Extra) ms))
  mt_splitl [hAuth]; (focus mt_exact hAuth); mt_intro %hmov_ms hAuth
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hex_det : (Arm64.execInst inst (ms.toThreadSingle ts)).Rel s' := by
    unfold Arm64.execInst; rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov, hdet]; rfl
  mt_splitl []
  · mt_pure; exact ⟨execThreadPure ms.ms os ts inst, MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩
  mt_intro %ms'_raw %hstep
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon false :=
    (mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov hdet
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)).trans hexec
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres := exclMonPreserved_applyThreadSingle (s' := s') hts (Or.inr hexclMon')
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  mt_cases hTr as ⟨%rem, hTr⟩
  mt_apply (entails_cut (mtStateAuth_update_regs_apply (rb := rb) (rb' := rb') (newMon := s'.exclMon) (invOthers := false)
    hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
    (hicache := fun a => by rw [hicache']) (hfpcr := hfpcr')
    (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu')))
  mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro hU1; mt_mod hU1 as hU1'; mt_cases hU1' as ⟨hAuth', hR'⟩
  mt_apply (entails_cut (exclMon_step_ro (by simp [GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, s', hmem'])
    (by simp [GhostMtState.applyThreadSingle]) hmon_pres))
  mt_splitl [hExAuth]; (focus mt_exact hExAuth); mt_intro hU2; mt_mod hU2 as hExAuth'
  mt_apply (entails_cut (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
    (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem))
  mt_splitl [hTr]; (focus mt_frame); mt_intro hU3; mt_mod hU3 as hTr'
  mt_cases hTr' as ⟨hTr'', _⟩
  mt_cases hTr'' as ⟨%rem', hTr'''⟩
  mt_modintro
  mt_exists ms'
  simp only [hnot_gt, ↓reduceIte]
  mt_splitl []
  · mt_pure
    exact ⟨ms_applyThreadSingle_of_lthreads hl, ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon false⟩
  · mt_splitl [hAuth', hSp, hTr''', hBlk, hExAuth']
    · mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts htrun hts_fw hrun')
      mt_splitl [hAuth']; (focus mt_exact hAuth')
      mt_splitl [hSp]; (focus mt_exact hSp)
      mt_splitl [hTr''']; (focus mt_exact hTr''')
      mt_frame
    · mt_splitl [hR', hKeep]
      · mt_splitl []; (focus (mt_pure; exact htn)); mt_frame
      · mt_splitr []
        · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
        · mt_frame

/-- Single-step `.tot` rule for post-indexed 8-bit load `LDRB Wt, [Xn], #off`. -/
public theorem wpOneStep_ldrb_postIdx {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) ∗
              ptsTo8 ea dq b)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
  mt_apply (pure_observe_h (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
  mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldr .W32 .W8 false rt (.PostIndex rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  mt_apply (pure_observe_h (ownMtStateAuth_regs_eq (rb := rb) hts))
  mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo8_read (addr := ea) (dq := dq) (b := b) hts))
  mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = ea := by
    simpa [MachineRegs.readReg64_ofState, hea] using congrArg (fun r => r.readReg64 rn) hrb_eq
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
  have hs'_eq : Arm64.execInstPure (.ldr .W32 .W8 false rt (.PostIndex rn off)) s =
      ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, show s.readReg64 rn = ea from hs_rn, huntag, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
  dsimp only [s] at hs'_eq
  mt_apply (wpOneStep_ro_regs_tail (W := W) (pc := pc) (word := word) (rb := rb)
    (rb' := (rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64))
    (Keep := iprop(ptsTo8 ea dq b))
    hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
    (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
    (by rw [hs'_eq]; exact htrun)
    (by rw [hs'_eq]; have h1 := MachineRegs.ofState_writeReg64 s rn (ea + off)
        have h2 := MachineRegs.ofState_writeReg (s.writeReg64 rn (ea + off)) .W32 rt (b.zeroExtend 64)
        change MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) = _
        rw [h2, h1, hrb_eq])
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).fpcr = s.fpcr
        rw [writeReg_fpcr, writeReg64_fpcr])
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).sve = s.sve
        rw [(writeReg_hw _ _ _ _).1, (writeReg64_hw _ _ _).1])
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).zvaGranule = s.zvaGranule
        rw [(writeReg_hw _ _ _ _).2.1, (writeReg64_hw _ _ _).2.1])
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).cacheLine = s.cacheLine
        rw [(writeReg_hw _ _ _ _).2.2.1, (writeReg64_hw _ _ _).2.2.1])
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).cpu = s.cpu
        rw [writeReg_cpu, writeReg64_cpu])
    (by rw [hs'_eq]; change ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).exclMon = s.exclMon
        rw [(writeReg_hw _ _ _ _).2.2.2, (writeReg64_hw _ _ _).2.2.2]))
  mt_frame

/-- Single-step `.tot` rule for 64-bit unsigned-offset `LDR Xt, [Rn, #off]` (allowing `Rn = SP`). -/
public theorem wpOneStep_ldr64_any {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
  mt_apply (pure_observe_h (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
  mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldr .W64 .W64 false rt (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  mt_apply (pure_observe_h (ownMtStateAuth_regs_eq (rb := rb) hts))
  mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo64_read_h (addr := ea) (dq := dq) (v := v) hts))
  mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
    simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb_eq
  have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
  have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s =
      (s.writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
      show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
  dsimp only [s] at hs'_eq
  mt_apply (wpOneStep_ro_regs_tail (W := W) (pc := pc) (word := word) (rb := rb)
    (rb' := rb.writeReg64 rt v) (Keep := iprop(ptsTo64 ea dq v))
    hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
    (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
    (by rw [hs'_eq]; exact htrun)
    (by rw [hs'_eq]; change MachineRegs.ofState (s.writeReg64 rt v) = rb.writeReg64 rt v
        rw [MachineRegs.ofState_writeReg64, hrb_eq])
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).fpcr = s.fpcr; exact writeReg_fpcr _ _ _ _)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).sve = s.sve; exact (writeReg_hw _ _ _ _).1)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).zvaGranule = s.zvaGranule; exact (writeReg_hw _ _ _ _).2.1)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).cacheLine = s.cacheLine; exact (writeReg_hw _ _ _ _).2.2.1)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).cpu = s.cpu; exact writeReg_cpu _ _ _ _)
    (by rw [hs'_eq]; change (s.writeReg .W64 rt v).exclMon = s.exclMon; exact (writeReg_hw _ _ _ _).2.2.2))
  mt_frame

/-- Single-step `.tot` rule for 64-bit unsigned-offset `LDP Xt1, Xt2, [Rn, #off]`. -/
public theorem wpOneStep_ldp64_offset {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hPt1, hPt2⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
  mt_apply (pure_observe_h (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
  mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.ldp .W64 false rt1 rt2 (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  mt_apply (pure_observe_h (ownMtStateAuth_regs_eq (rb := rb) hts))
  mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo64_read_h (addr := ea) (dq := dq) (v := v1) hts))
  mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hread1 ⟨hAuth, hPt1⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo64_read_h (addr := ea + 8#64) (dq := dq) (v := v2) hts))
  mt_splitl [hAuth, hPt2]; (focus mt_frame); mt_intro %hread2 ⟨hAuth, hPt2⟩
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
    simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb_eq
  have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread1.1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread2.1
  have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
      ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
    simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
      show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag1, huntag2, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hread1.1, hread2.1, Bool.and_self,
      AsmCore.Mem.readSized, hread1.2, hread2.2]
  dsimp only [s] at hs'_eq
  mt_apply (wpOneStep_ro_regs_tail (W := W) (pc := pc) (word := word) (rb := rb)
    (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
    (Keep := iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2))
    hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
    (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
    (by rw [hs'_eq]; exact htrun)
    (by rw [hs'_eq]; change MachineRegs.ofState ((s.writeReg64 rt1 v1).writeReg64 rt2 v2) = _
        rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb_eq])
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _) (by rw [hs'_eq]; rfl)
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).fpcr = s.fpcr
        rw [writeReg_fpcr, writeReg_fpcr])
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).sve = s.sve
        rw [(writeReg_hw _ _ _ _).1, (writeReg_hw _ _ _ _).1])
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).zvaGranule = s.zvaGranule
        rw [(writeReg_hw _ _ _ _).2.1, (writeReg_hw _ _ _ _).2.1])
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).cacheLine = s.cacheLine
        rw [(writeReg_hw _ _ _ _).2.2.1, (writeReg_hw _ _ _ _).2.2.1])
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).cpu = s.cpu
        rw [writeReg_cpu, writeReg_cpu])
    (by rw [hs'_eq]; change ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).exclMon = s.exclMon
        rw [(writeReg_hw _ _ _ _).2.2.2, (writeReg_hw _ _ _ _).2.2.2]))
  mt_frame

/-- Single-step `.tot` rule for 64-bit unsigned-offset `STP Xt1, Xt2, [Rn, #off]`. -/
public theorem wpOneStep_stp64_offset {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt1, hPt2⟩⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
  mt_apply (pure_observe_h (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
  mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
  have hva := hagree.1; have hsig := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) =
      some (.stp .W64 rt1 rt2 (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  mt_apply (pure_observe_h (ownMtStateAuth_regs_eq (rb := rb) hts))
  mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo64_canWrite_h (addr := ea) (v := old1) hts))
  mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hcw1 ⟨hAuth, hPt1⟩
  mt_apply (pure_observe_h (ownMtStateAuth_ptsTo64_canWrite_h (addr := ea + 8#64) (v := old2) hts))
  mt_splitl [hAuth, hPt2]; (focus mt_frame); mt_intro %hcw2 ⟨hAuth, hPt2⟩
  mt_apply (pure_observe_h (ownMtStateAuth_movprfxInv (Extra := Extra) ms))
  mt_splitl [hAuth]; (focus mt_exact hAuth); mt_intro %hmov_ms hAuth
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
    simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
  have hs_rt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by
    simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt1) hrb_eq
  have hs_rt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by
    simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt2) hrb_eq
  have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  let s' := Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s
  have hs'_eq : s' = (s.storeMem ((s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
    simp only [s', Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
      show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag1, huntag2, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hcw1, hcw2, Bool.and_self,
      show s.readReg64 rt1 = rb.readReg64 rt1 from hs_rt1,
      show s.readReg64 rt2 = rb.readReg64 rt2 from hs_rt2, AsmCore.Mem.writeSized]
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle, htrun]
  have hregs' : MachineRegs.ofState s' = MachineRegs.ofState (ms.toThreadSingle ts) := by rw [hs'_eq]; rfl
  have hmem' : s'.mem = (ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, GhostMtState.shared, MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hos' : s'.os = s.os := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle]
  have hex_det : (Arm64.execInst (.stp .W64 rt1 rt2 (.Offset rn off)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  mt_splitl []
  · mt_pure
    exact ⟨execThreadPure ms.ms os ts (.stp .W64 rt1 rt2 (.Offset rn off)),
      MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hex_det⟩
  · mt_intro %ms'_raw %hstep
    have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
      simpa [execThreadPure, applyThreadExec, instrMayWriteMem, s, s', GhostMtState.toThreadSingle] using
        mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov
          (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
          (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    subst hms'_raw
    let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
    have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
      rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
    have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
      simp [ms', GhostMtState.applyThreadSingle]
    mt_cases hTr as ⟨%rem, hTr⟩
    mt_apply (entails_cut (mtStateAuth_update_write128_apply (newMon := s'.exclMon) (invOthers := true)
      (ea := ea) (old1 := old1) (old2 := old2) (new1 := rb.readReg64 rt1) (new2 := rb.readReg64 rt2)
      hts hva hsig hregs' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [hs'_eq]; exact Nat.le_refl _)
      (hfpcr := by rw [hs'_eq]; rfl)
      (hmov := fun h => by rw [hs'_eq]; exact h)
      (hzva := by rw [hs'_eq]; rfl)
      (hcache := by rw [hs'_eq]; rfl)
      (hcpu := by rw [hs'_eq]; rfl)
      (hmon := Or.inl (by rw [hs'_eq]; rfl))))
    mt_splitl [hAuth, hPt1, hPt2]; (focus mt_frame); mt_intro hU1; mt_mod hU1 as hU1'; mt_cases hU1' as ⟨hAuth', ⟨hPt1', hPt2'⟩⟩
    mt_apply (entails_cut (exclMon_step_write (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r)))
    mt_splitl [hExAuth, hEx]; (focus mt_frame); mt_intro hU2; mt_mod hU2 as hU2'; mt_cases hU2' as ⟨hExAuth', hEx'⟩
    mt_apply (entails_cut (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem))
    mt_splitl [hTr]; (focus mt_frame); mt_intro hU3; mt_mod hU3 as hTr'
    mt_cases hTr' as ⟨hTr'', _⟩
    mt_cases hTr'' as ⟨%rem', hTr'''⟩
    mt_modintro
    mt_exists ms'
    simp only [hnot_gt, ↓reduceIte]
    mt_splitl []
    · mt_pure
      exact ⟨ms_applyThreadSingle_of_lthreads hl, ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true⟩
    · mt_splitl [hAuth', hSp, hTr''', hBlk, hExAuth']
      · mt_apply (mtStateInterpStop_applyThreadSingle_running (rem' := rem') hwf hge hts htrun hts_fw hrun')
        mt_splitl [hAuth']; (focus mt_exact hAuth')
        mt_splitl [hSp]; (focus mt_exact hSp)
        mt_splitl [hTr''']; (focus mt_exact hTr''')
        mt_frame
      · mt_splitl [hR, hEx', hPt1', hPt2']
        · mt_splitl []; (focus (mt_pure; exact htn)); mt_frame
        · mt_splitr []
          · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
          · mt_frame

/-! ### IPM `wpStop` Wrappers -/

public theorem wpStop_ldr64_any {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldr64_any (Extra := Extra) (dq := dq) (v := v) halign hdec hsp hea)
    (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_str64_off {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_str64 (Extra := Extra) (old := old) (r := r) halign hdec hrn hea)
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

public theorem wpStop_ldp64_off {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
      (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
        ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldp64_offset (Extra := Extra) (dq := dq) (v1 := v1) (v2 := v2)
      halign hdec hsp hea)
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
      ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨h1, h2⟩⟩, hK⟩⟩; mt_specialize hK with hR h1 h2; mt_exact hK

public theorem wpStop_stp64_off {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_stp64_offset (Extra := Extra) (old1 := old1) (old2 := old2) (r := r)
      halign hdec hsp hea)
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, ⟨h1, h2⟩⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx h1 h2; mt_exact hK

public theorem wpStop_ldrb_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b ∗
      (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) -∗
        ptsTo8 ea dq b -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldrb_postIdx (Extra := Extra) (dq := dq) (b := b) halign hdec hrn hea)
    (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)) -∗
      ptsTo8 ea dq b -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem ptsToBytes_cons {addr : BitVec 64} {dq : DFrac} {b : BitVec 8} {bs : List (BitVec 8)}
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (b :: bs) ⊣⊢
      iprop(ptsTo8 addr dq b ∗ ptsToBytes (addr + 1#64) dq bs) := by
  have h1 : b :: bs = [b] ++ bs := rfl
  have hlen' : ([b] : List (BitVec 8)).length + bs.length ≤ 2 ^ 64 := by simp; omega
  rw [h1, ptsToBytes_append addr dq [b] bs hlen', ptsToBytes_eq, ptsTo8_eq]
  exact .rfl

end MemSteps

end CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers
