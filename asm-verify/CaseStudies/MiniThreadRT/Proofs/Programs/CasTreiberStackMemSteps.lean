/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.LinuxMemHelpers
public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackSteps

/-!
# 32-bit and 64-bit Memory Stepping Rules for `cas_treiber_stack`

Derives `wpStop` rules for `LDR`/`STR`/`STUR`/`LDP`/`STP` (including `sp`-based,
pre-index, post-index, and register-offset addressing modes) cleanly on top of a
generic `mtStateAuth_update_regs_writeBytes` update and `ptsTo64 ↔ ptsTo32 ∗ ptsTo32`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI

/-! ## 1. `ptsTo64 ↔ ptsTo32 ∗ ptsTo32` & State-Auth Bridges -/

private theorem checkRegSPAligned_any (s : Arm64.State) (rn : Reg)
    (hsp : rn = .sp → s.sp.toNat % 16 = 0) : checkRegSPAligned s rn = true := by
  unfold checkRegSPAligned
  cases rn with
  | sp =>
    have h0 := hsp rfl
    show (s.sp &&& 0xf#64 == 0#64) = true
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hmod : (s.sp &&& 0xf#64).toNat = s.sp.toNat % 16 := by
      rw [BitVec.toNat_and]; change s.sp.toNat &&& (2 ^ 4 - 1) = s.sp.toNat % 2 ^ 4
      exact Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4
    rw [hmod, h0]; rfl
  | _ => rfl

private theorem extractLsb'_truncate_of_le (v : BitVec 64) (lo : Nat) (h : lo + 8 ≤ 32) :
    (v.truncate 32).extractLsb' lo 8 = v.extractLsb' lo 8 := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.truncate, BitVec.getElem_setWidth,
    show lo + i < 32 by omega]

private theorem extractLsb'_extractLsb'_32 (v : BitVec 64) (lo : Nat) (h : lo + 8 ≤ 32) :
    (v.extractLsb' 32 32).extractLsb' lo 8 = v.extractLsb' (32 + lo) 8 := by
  ext i hi
  simp [BitVec.getElem_extractLsb', show lo + i < 32 by omega, Nat.add_assoc]

private theorem leBytes64_eq_append (v : BitVec 64) :
    leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 (v.extractLsb' 32 32) := by
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, _root_.and_true]
  exact ⟨(extractLsb'_truncate_of_le v 0 (by omega)).symm,
         (extractLsb'_truncate_of_le v 8 (by omega)).symm,
         (extractLsb'_truncate_of_le v 16 (by omega)).symm,
         (extractLsb'_truncate_of_le v 24 (by omega)).symm,
         (extractLsb'_extractLsb'_32 v 0 (by omega)).symm,
         (extractLsb'_extractLsb'_32 v 8 (by omega)).symm,
         (extractLsb'_extractLsb'_32 v 16 (by omega)).symm,
         (extractLsb'_extractLsb'_32 v 24 (by omega)).symm⟩

public theorem ptsTo64_to_ptsTo32 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v ⊢
      iprop(ptsTo32 addr dq (v.truncate 32) ∗ ptsTo32 (addr + 4#64) dq (v.extractLsb' 32 32)) := by
  rw [← ptsToBytes_leBytes64_eq, leBytes64_eq_append, ptsToBytes_append addr dq _ _ (by simp)]
  simp only [leBytes32_length, ptsToBytes_leBytes32_eq]
  exact .rfl

private theorem allPerm_8_eq {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} :
    m.allPerm p addr 8 = (m.allPerm p addr 4 && m.allPerm p (addr + 4#64) 4) := by
  have h4 : addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 := by bv_omega
  simp only [AsmCore.Mem.allPerm, h4, Bool.and_true, Bool.and_assoc]

private theorem allMetaReadable_8_eq {m : Memory} {addr : BitVec 64} :
    m.allMetaReadable addr 8 = (m.allMetaReadable addr 4 && m.allMetaReadable (addr + 4#64) 4) := by
  have h4 : addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 := by bv_omega
  simp only [AsmCore.Mem.allMetaReadable, h4, Bool.and_true, Bool.and_assoc]

private theorem mem_canRead8_of_canRead4 {m : Memory} {addr : BitVec 64}
    (h0 : m.canRead addr 4 = true) (h1 : m.canRead (addr + 4#64) 4 = true) :
    m.canRead addr 8 = true := by
  unfold AsmCore.Mem.canRead at h0 h1 ⊢
  rw [allPerm_8_eq, allMetaReadable_8_eq]
  simp only [Bool.and_eq_true] at h0 h1 ⊢
  exact ⟨⟨h0.1, h1.1⟩, ⟨h0.2, h1.2⟩⟩

private theorem mem_canWrite8_of_canWrite4 {m : Memory} {addr : BitVec 64}
    (h0 : m.canWrite addr 4 = true) (h1 : m.canWrite (addr + 4#64) 4 = true) :
    m.canWrite addr 8 = true := by
  unfold AsmCore.Mem.canWrite at h0 h1 ⊢
  rw [allPerm_8_eq]
  simp [h0, h1]

private theorem mem_read64_of_read32 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h0 : m.read32 addr = v.truncate 32)
    (h1 : m.read32 (addr + 4#64) = v.extractLsb' 32 32) :
    m.read64 addr = v := by
  have hcat : m.read64 addr = m.read32 (addr + 4#64) ++ m.read32 addr := by
    unfold AsmCore.Mem.read64 AsmCore.Mem.read32
    have ha0 : addr + 4#64 + 0#64 = addr + 4#64 := by bv_omega
    have ha1 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
    have ha2 : addr + 4#64 + 2#64 = addr + 6#64 := by bv_omega
    have ha3 : addr + 4#64 + 3#64 = addr + 7#64 := by bv_omega
    rw [ha0, ha1, ha2, ha3]
    have hcat_aux (hi : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
        (((hi ++ b3) ++ b2) ++ b1) ++ b0 = hi ++ (((b3 ++ b2) ++ b1) ++ b0) := by
      ext i hi'
      simp only [BitVec.getElem_append]
      by_cases h8 : i < 8
      · simp [h8, show i < 32 by omega]
      · by_cases h16 : i < 16
        · simp [h8, show i < 32 by omega, show i - 8 < 8 by omega]
        · by_cases h24 : i < 24
          · simp [h8, show i < 32 by omega, show ¬ (i - 8 < 8) by omega,
              show i - 8 - 8 < 8 by omega]
          · by_cases h32 : i < 32
            · simp [h8, h32, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega]
            · simp [h8, h32, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 = i - 32 by omega]
    exact hcat_aux _ _ _ _ _
  rw [hcat, h0, h1]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.truncate, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceDIte]
    exact BitVec.getLsbD_eq_getElem (by omega)
  · simp only [h32, ↓reduceDIte, show 32 + (i - 32) = i by omega]
    exact BitVec.getLsbD_eq_getElem (by omega)

private theorem mem_writeBytes_append (m : Memory) (addr : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) := by
  induction bs1 generalizing m addr with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, AsmCore.Mem.writeBytes]
    have hadd : addr + BitVec.ofNat 64 (rest.length + 1) = (addr + 1#64) + BitVec.ofNat 64 rest.length := by
      bv_omega
    rw [hadd]
    exact ih (m.write8 addr b) (addr + 1#64)

private theorem ownMtStateAuth_ptsTo64_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  refine (BI.sep_mono_right (ptsTo64_to_ptsTo32 addr dq v)).trans ?_
  have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗
      (ptsTo32 addr dq (v.truncate 32) ∗ ptsTo32 (addr + 4#64) dq (v.extractLsb' 32 32))) ⊢
      ⌜ms.shared.mem.canRead addr 4 = true ∧ ms.shared.mem.read32 addr = v.truncate 32 ∧
       ∀ (i : Nat) (hi : i < 4), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) =
         (leBytes32 (v.truncate 32))[i]'hi⌝ := by
    refine BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo32_read hts))
  have h2 : iprop(ownMtStateAuth (Extra := Extra) ms ∗
      (ptsTo32 addr dq (v.truncate 32) ∗ ptsTo32 (addr + 4#64) dq (v.extractLsb' 32 32))) ⊢
      ⌜ms.shared.mem.canRead (addr + 4#64) 4 = true ∧
       ms.shared.mem.read32 (addr + 4#64) = v.extractLsb' 32 32 ∧
       ∀ (i : Nat) (hi : i < 4), ms.shared.mem.read8 ((addr + 4#64) + BitVec.ofNat 64 i) =
         (leBytes32 (v.extractLsb' 32 32))[i]'hi⌝ := by
    refine (BI.sep_mono_right BI.sep_comm.mp).trans
      (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo32_read hts)))
  refine (BI.and_intro h1 h2).trans (BI.pure_and.mp.trans (BI.pure_mono fun ⟨⟨hcr0, hr0, _⟩, ⟨hcr1, hr1, _⟩⟩ =>
    ⟨mem_canRead8_of_canRead4 hcr0 hcr1, mem_read64_of_read32 hr0 hr1⟩))

private theorem ownMtStateAuth_ptsTo64_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  refine (BI.sep_mono_right (ptsTo64_to_ptsTo32 addr (.own 1) v)).trans ?_
  have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗
      (ptsTo32 addr (.own 1) (v.truncate 32) ∗ ptsTo32 (addr + 4#64) (.own 1) (v.extractLsb' 32 32))) ⊢
      ⌜ms.shared.mem.canWrite addr 4 = true⌝ :=
    BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo32_canWrite hts))
  have h2 : iprop(ownMtStateAuth (Extra := Extra) ms ∗
      (ptsTo32 addr (.own 1) (v.truncate 32) ∗ ptsTo32 (addr + 4#64) (.own 1) (v.extractLsb' 32 32))) ⊢
      ⌜ms.shared.mem.canWrite (addr + 4#64) 4 = true⌝ :=
    (BI.sep_mono_right BI.sep_comm.mp).trans
      (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo32_canWrite hts)))
  exact (BI.and_intro h1 h2).trans (BI.pure_and.mp.trans (BI.pure_mono fun ⟨h0, h1⟩ =>
    mem_canWrite8_of_canWrite4 h0 h1))

private theorem mtHwMonRel_conc_regs_applyThreadSingle_cts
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

private theorem mtStateAuth_update_regs_writeBytes_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hlen : oldBs.length = newBs.length)
    (hbound : newBs.length ≤ 2 ^ 64)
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
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_cts rfl rfl hzva hcache hcpu hhw)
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
    have hu := ptsTo_to_uninit_rel (hlen ▸ hbound) hs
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

/-! ## 2. Generic Single-Step Memory Helpers -/

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hφ, hP⟩
  mt_apply h hφ
  mt_exact hP

private theorem wpOneStep_memRead_generic {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {P_mem : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (hexec : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ P_mem) ⊢
        ⌜(Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running ∧
         MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb' ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0 ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length⌝)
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
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ P_mem) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ P_mem)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ P_mem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨#hcw, ⟨#htr, ⟨hreg, hpm⟩⟩⟩, ⟨hauth, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      codeWord pc word ∗ erasedTrace ∗ P_mem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨hauth, #hcw⟩, ⟨#htr, ⟨hreg, ⟨hpm, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ P_mem) ∗
      codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨hauth, hreg⟩, ⟨#hcw, ⟨#htr, ⟨hpm, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure (hexec ms ts hts htrun hts_pc hrb_eq hva) fun hstep => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl'⟩ := hstep
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine BI.emp_sep.mpr.trans (BI.sep_mono
    (BI.pure_intro ⟨execThreadPure ms.ms os ts inst,
      MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩) ?_)
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hmt => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hmt hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq, hexclMon s] at this
    exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' ts.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (show _ ⊢ iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
      (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
       erasedTrace ∗ codeWord pc word ∗ P_mem ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
    mt_start as ⟨⟨hauth, hpm⟩, ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
       P_mem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨htrA, ⟨hauth, ⟨hreg, ⟨hmon, ⟨#htr, ⟨#hcw, ⟨hpm, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine bupd_step
    (exclMon_step_ro (ms' := ms')
      hmem' (Nat.le_refl _) hmon_pres)
    (show _ ⊢ iprop(ownExclMonAuth (Extra := Extra) ms ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗ P_mem ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨⟨hauth', hreg'⟩, ⟨htrA, ⟨hmon, ⟨#htr, ⟨#hcw, ⟨hpm, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (show _ ⊢ iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownExclMonAuth ms' ∗
       ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       codeWord pc word ∗ P_mem ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
       blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨hmon', ⟨hauth', ⟨hreg', ⟨htrA, ⟨#htr, ⟨#hcw, ⟨hpm, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans (show _ ⊢ iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
      (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid rb' ∗ ownExclMonAuth ms' ∗
       erasedTrace ∗ codeWord pc word ∗ P_mem ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
    mt_start as ⟨⟨htrA', #htr⟩, ⟨hmon', ⟨hauth', ⟨hreg', ⟨#hcw, ⟨hpm, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  mt_start as ⟨htrA', ⟨hauth', ⟨hreg', ⟨hmon', ⟨#htr, ⟨#hcw, ⟨hpm, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩
  mt_splitl []; · mt_pure; exact ⟨hms'_ms, hrel⟩
  mt_splitl [hauth', hsp, htrA', hblk, hmon']; · mt_apply hsi; mt_frame
  mt_splitl [hreg', hpm]
  · mt_splitl []; · mt_pure; exact htn
    mt_frame
  mt_splitl []; · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
  mt_frame

private theorem wpOneStep_memWriteBytes_generic {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen : oldBs.length = newBs.length)
    (hbound : newBs.length ≤ 2 ^ 64)
    (hexec : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ⊢
        ⌜(Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running ∧
         MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb' ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem.writeBytes ea newBs ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0 ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os ∧
         (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length⌝)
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
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨#hcw, ⟨#htr, ⟨hreg, ⟨hex, hpts⟩⟩⟩⟩, ⟨hauth, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨hauth, #hcw⟩, ⟨#htr, ⟨hreg, ⟨hex, ⟨hpts, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
      codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by
    mt_start as ⟨⟨hauth, hreg⟩, ⟨#hcw, ⟨#htr, ⟨hex, ⟨hpts, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine persist_extract_pure (hexec ms ts hts htrun hts_pc hrb_eq hva) fun hstep => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl'⟩ := hstep
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine BI.emp_sep.mpr.trans (BI.sep_mono
    (BI.pure_intro ⟨execThreadPure ms.ms os ts inst,
      MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩) ?_)
  apply BI.forall_intro; intro ms'_raw
  apply BI.wand_intro_left
  refine pure_elim_sep_l fun hmt => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    have := mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hmt hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
    rw [hexec_eq] at this
    exact this
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (show _ ⊢ iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
      (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
       ownExclMonAuth ms ∗ exclMonAt tid r ∗ erasedTrace ∗ codeWord pc word ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
    mt_start as ⟨⟨hauth, hpts⟩, ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hex, ⟨hsp, ⟨htrA, ⟨hblk, hmon⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hrb' hlen hbound hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache s])
      (hfpcr := hfpcr s)
      (hmov := fun h => by rw [hsve s]; exact h)
      (hzva := hzva s) (hcache := hcache s) (hcpu := hcpu s))
    (show _ ⊢ iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
      (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗ erasedTrace ∗ codeWord pc word ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨htrA, ⟨hauth, ⟨hreg, ⟨hpts, ⟨hmon, ⟨hex, ⟨#htr, ⟨#hcw, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))
    (show _ ⊢ iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       ptsToBytes ea (.own 1) newBs ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨⟨hauth', ⟨hreg', hpts'⟩⟩, ⟨htrA, ⟨hmon, ⟨hex, ⟨#htr, ⟨#hcw, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (show _ ⊢ iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownExclMonAuth ms' ∗ exclMonAt tid none ∗
       ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       ptsToBytes ea (.own 1) newBs ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
       blockedRegsPoolU ms (ms.nextTid - 1))) by
      mt_start as ⟨⟨hmon', hex'⟩, ⟨hauth', ⟨hreg', ⟨hpts', ⟨htrA, ⟨#htr, ⟨#hcw, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans (show _ ⊢ iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
      (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
       ownExclMonAuth ms' ∗
       exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by
    mt_start as ⟨⟨htrA', #htr⟩, ⟨hmon', ⟨hex', ⟨hauth', ⟨hreg', ⟨hpts', ⟨#hcw, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  mt_start as ⟨htrA', ⟨hauth', ⟨hreg', ⟨hpts', ⟨hmon', ⟨hex', ⟨#htr, ⟨#hcw, ⟨hsp, hblk⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_splitl []; · mt_pure; exact ⟨hms'_ms, hrel⟩
  mt_splitl [hauth', hsp, htrA', hblk, hmon']; · mt_apply hsi; mt_frame
  mt_splitl [hreg', hex', hpts']
  · mt_splitl []; · mt_pure; exact htn
    mt_frame
  mt_splitl []; · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
  mt_frame

/-! ## 3. Concrete `wpStop` Memory-Step Wrappers -/

private theorem state_readReg64_eq {ms : GhostMtState} {ts : ThreadState} {rb : MachineRegs}
    (hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb) (r : Reg) :
    (ms.toThreadSingle ts).readReg64 r = rb.readReg64 r := by
  have := congrArg (fun x => x.readReg64 r) hrb
  simpa [MachineRegs.readReg64_ofState] using this

private theorem state_sp_eq {ms : GhostMtState} {ts : ThreadState} {rb : MachineRegs}
    (hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb) :
    (ms.toThreadSingle ts).sp = rb.sp := by
  have := congrArg MachineRegs.sp hrb
  simpa [MachineRegs.ofState] using this

private theorem wpStop_of_wpOneStep_tot {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {P Q : MtIPropFor Extra}
    (hone : P ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ Q))) :
    iprop(P ∗ (Q -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc hone .rfl (by mt_start as ⟨_, ⟨hQ, hK⟩⟩; mt_apply hK; mt_exact hQ)

public theorem wpStop_ldr32_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt (v.zeroExtend 64)) -∗ ptsTo32 ea dq v -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hwr : rb.writeReg .W32 rt (v.zeroExtend 64) = rb.writeReg64 rt (v.zeroExtend 64) := by
    have hv : (v.zeroExtend 64).truncate 32 = v := by
      ext i hi; simp [BitVec.truncate]
    simp only [MachineRegs.writeReg, hv]
  have hone := wpOneStep_ldr32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (dq := dq) (v := v) halign hdec hrn hea
  rw [hwr] at hone
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hpts, hK⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', hpts'⟩
  mt_specialize hK with hreg' hpts'
  mt_exact hK

public theorem wpStop_str32_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_str32 (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (old := old) (r := r) halign hdec hrn hea
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hex, ⟨hpts, hK⟩⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hex, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', ⟨hpts', hex'⟩⟩
  mt_specialize hK with hreg' hex' hpts'
  mt_exact hK

private theorem ofState_advancePC_eq (s : Arm64.State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := rfl

private theorem ofState_storeMem_eq (s : Arm64.State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := rfl

public theorem wpStop_ldr64_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_memRead_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (P_mem := ptsTo64 ea dq v)
    (rb := rb) (rb' := rb.writeReg64 rt v) halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo64_read hts).trans (BI.pure_mono fun hread => ?_)
    have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) (ms.toThreadSingle ts) =
        ((ms.toThreadSingle ts).writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, hspa,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
        huntag, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1,
        AsmCore.Mem.readSized, hread.2]
    rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
            by rw [ofState_advancePC_eq, ← hrb_eq]; exact MachineRegs.ofState_writeReg64 _ rt v,
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hpts, hK⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', hpts'⟩
  mt_specialize hK with hreg' hpts'
  mt_exact hK

public theorem wpStop_ldr64_postIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_memRead_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (P_mem := ptsTo64 ea dq v)
    (rb := rb) (rb' := (rb.writeReg64 rn (ea + off)).writeReg64 rt v) halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo64_read hts).trans (BI.pure_mono fun hread => ?_)
    have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) (ms.toThreadSingle ts) =
        (((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, hspa,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
        huntag, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1,
        AsmCore.Mem.readSized, hread.2]
    rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
            by simp only [CpuState.writeReg]; rw [ofState_advancePC_eq, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb_eq],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hpts, hK⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', hpts'⟩
  mt_specialize hK with hreg' hpts'
  mt_exact hK

public theorem wpStop_ldr64_regOff0 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {v : BitVec 64} {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_memRead_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (P_mem := ptsTo64 ea dq v)
    (rb := rb) (rb' := rb.writeReg64 rt v) halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    refine (ownMtStateAuth_ptsTo64_read hts).trans (BI.pure_mono fun hread => ?_)
    have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 0)) (ms.toThreadSingle ts) =
        ((ms.toThreadSingle ts).writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, extendVal, state_readReg64_eq hrb_eq, BitVec.shiftLeft_zero, hea, huntag,
        MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hread.1,
        AsmCore.Mem.readSized, hread.2]
    rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
            by rw [ofState_advancePC_eq, ← hrb_eq]; exact MachineRegs.ofState_writeReg64 _ rt v,
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hpts, hK⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', hpts'⟩
  mt_specialize hK with hreg' hpts'
  mt_exact hK

public theorem wpStop_ldp64_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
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
  have hone := wpOneStep_memRead_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E)
    (P_mem := iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2))
    (rb := rb) (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2) halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) ⊢
        ⌜(ms.shared.mem.canRead ea 8 = true ∧ ms.shared.mem.read64 ea = v1) ∧
         (ms.shared.mem.canRead (ea + 8#64) 8 = true ∧ ms.shared.mem.read64 (ea + 8#64) = v2)⌝ :=
      (BI.and_intro
        (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts)))
        ((BI.sep_mono_right BI.sep_comm.mp).trans
          (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts))))).trans BI.pure_and.mp
    refine h1.trans (BI.pure_mono fun ⟨hr1, hr2⟩ => ?_)
    have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
    have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr1.1
    have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr2.1
    have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) (ms.toThreadSingle ts) =
        (((ms.toThreadSingle ts).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
      simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, hspa,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
        huntag1, huntag2, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl,
        hr1.1, hr2.1, Bool.and_self, AsmCore.Mem.readSized, hr1.2, hr2.2]
    rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
            by simp only [CpuState.writeReg]; rw [ofState_advancePC_eq, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb_eq],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hp1, ⟨hp2, hK⟩⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hp1, hp2]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', ⟨hp1', hp2'⟩⟩
  mt_specialize hK with hreg' hp1' hp2'
  mt_exact hK

public theorem wpStop_ldp64_postIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_memRead_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E)
    (P_mem := iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2))
    (rb := rb) (rb' := ((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)
    halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts hts htrun hts_pc hrb_eq hva => by
    have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) ⊢
        ⌜(ms.shared.mem.canRead ea 8 = true ∧ ms.shared.mem.read64 ea = v1) ∧
         (ms.shared.mem.canRead (ea + 8#64) 8 = true ∧ ms.shared.mem.read64 (ea + 8#64) = v2)⌝ :=
      (BI.and_intro
        (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts)))
        ((BI.sep_mono_right BI.sep_comm.mp).trans
          (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_read hts))))).trans BI.pure_and.mp
    refine h1.trans (BI.pure_mono fun ⟨hr1, hr2⟩ => ?_)
    have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
    have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr1.1
    have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hr2.1
    have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) (ms.toThreadSingle ts) =
        ((((ms.toThreadSingle ts).writeReg64 rn (ea + off)).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
      simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, hspa,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
        huntag1, huntag2, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl,
        hr1.1, hr2.1, Bool.and_self, AsmCore.Mem.readSized, hr1.2, hr2.2]
    rw [hs'_eq]
    refine ⟨by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
            by simp only [CpuState.writeReg]; rw [ofState_advancePC_eq, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64,
                   MachineRegs.ofState_writeReg64, hrb_eq],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64],
            by simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hp1, ⟨hp2, hK⟩⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hp1, hp2]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', ⟨hp1', hp2'⟩⟩
  mt_specialize hK with hreg' hp1' hp2'
  mt_exact hK

private theorem wpStop_str64_helper {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {inst : Instr} {rb rb' : MachineRegs} {newVal : BitVec 64} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hexec : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      ms.shared.mem.canWrite ea 8 = true →
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running ∧
      MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb' ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem.write64 ea newVal ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0 ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length)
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
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) newVal -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hone := wpOneStep_memWriteBytes_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (ea := ea) (rb := rb) (rb' := rb')
    (oldBs := leBytes64 old) (newBs := leBytes64 newVal) (r := r)
    halign hdec hnot_svc hexec_eq (by simp) (by show 8 ≤ 2 ^ 64; decide)
    (fun ms ts hts htrun hts_pc hrb_eq hva => by
      rw [ptsToBytes_leBytes64_eq]
      refine (ownMtStateAuth_ptsTo64_canWrite hts).trans (BI.pure_mono fun hcw => ?_)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hexec ms ts hts htrun hts_pc hrb_eq hva hcw
      exact ⟨h1, h2, h3, by rw [h4, AtomSep.write64_eq_writeBytes_core], h5, h6, h7, h8⟩)
    hicache hfpcr hsve hzva hcache hcpu hdet
  rw [ptsToBytes_leBytes64_eq] at hone
  simp only [ptsToBytes_leBytes64_eq] at hone
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hex, ⟨hpts, hK⟩⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hex, hpts]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', ⟨hex', hpts'⟩⟩
  mt_specialize hK with hreg' hex' hpts'
  mt_exact hK

public theorem wpStop_str64_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_str64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw => ?_
  have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw
  have hs'_eq : Arm64.execInstPure (.str .W64 rt (.Offset rn off)) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, hspa,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
      huntag, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

public theorem wpStop_str64_unscaled {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.UnscaledOffset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_str64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw => ?_
  have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw
  have hs'_eq : Arm64.execInstPure (.str .W64 rt (.UnscaledOffset rn off)) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, hspa,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
      huntag, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

public theorem wpStop_str64_preIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_str64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw => ?_
  have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw
  have hs'_eq : Arm64.execInstPure (.str .W64 rt (.PreIndex rn off)) (ms.toThreadSingle ts) =
      (((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))).writeReg64 rn ea).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, hspa,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
      huntag, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, MachineRegs.ofState_writeReg64, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

public theorem wpStop_str64_regOff3 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_str64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw => ?_
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw
  have hs'_eq : Arm64.execInstPure (.str .W64 rt (.RegOffset rn rm .UXTX 3)) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, extendVal, state_readReg64_eq hrb_eq, hea, huntag,
      MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hcw, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

private theorem wpStop_stp64_helper {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {inst : Instr} {rb rb' : MachineRegs} {new1 new2 : BitVec 64} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ ms os ts, execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hexec : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      UserVaMapped ms.shared.mem →
      ms.shared.mem.canWrite ea 8 = true →
      ms.shared.mem.canWrite (ea + 8#64) 8 = true →
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running ∧
      MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb' ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem =
        (ms.shared.mem.write64 ea new1).write64 (ea + 8#64) new2 ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0 ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os ∧
      (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length)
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
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) new1 -∗ ptsTo64 (ea + 8#64) (.own 1) new2 -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hlen8 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
  have hpair_old : ptsToBytes (Extra := Extra) ea (.own 1) (leBytes64 old1 ++ leBytes64 old2) =
      iprop(ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) := by
    rw [ptsToBytes_append ea (.own 1) _ _ (by simp)]
    simp only [hlen8, ptsToBytes_leBytes64_eq]
  have hpair_new : ptsToBytes (Extra := Extra) ea (.own 1) (leBytes64 new1 ++ leBytes64 new2) =
      iprop(ptsTo64 ea (.own 1) new1 ∗ ptsTo64 (ea + 8#64) (.own 1) new2) := by
    rw [ptsToBytes_append ea (.own 1) _ _ (by simp)]
    simp only [hlen8, ptsToBytes_leBytes64_eq]
  have hone := wpOneStep_memWriteBytes_generic (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (ea := ea) (rb := rb) (rb' := rb')
    (oldBs := leBytes64 old1 ++ leBytes64 old2) (newBs := leBytes64 new1 ++ leBytes64 new2) (r := r)
    halign hdec hnot_svc hexec_eq (by simp) (by show 16 ≤ 2 ^ 64; decide)
    (hicache := hicache) (hfpcr := hfpcr) (hsve := hsve) (hzva := hzva) (hcache := hcache) (hcpu := hcpu) (hdet := hdet)
    fun ms ts hts htrun hts_pc hrb_eq hva => by
      rw [hpair_old]
      have hcw : iprop(ownMtStateAuth (Extra := Extra) ms ∗
          (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) ⊢
          ⌜ms.shared.mem.canWrite ea 8 = true ∧ ms.shared.mem.canWrite (ea + 8#64) 8 = true⌝ :=
        (BI.and_intro
          (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_canWrite hts)))
          ((BI.sep_mono_right BI.sep_comm.mp).trans
            (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (ownMtStateAuth_ptsTo64_canWrite hts))))).trans BI.pure_and.mp
      refine hcw.trans (BI.pure_mono fun ⟨hcw1, hcw2⟩ => ?_)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hexec ms ts hts htrun hts_pc hrb_eq hva hcw1 hcw2
      have hmem' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem =
          ms.shared.mem.writeBytes ea (leBytes64 new1 ++ leBytes64 new2) := by
        rw [h4, AtomSep.write64_eq_writeBytes_core, AtomSep.write64_eq_writeBytes_core]
        simpa [hlen8] using mem_writeBytes_append ms.shared.mem ea (leBytes64 new1) (leBytes64 new2)
      exact ⟨h1, h2, h3, hmem', h5, h6, h7, h8⟩
  rw [hpair_old] at hone
  simp only [hpair_new] at hone
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hex, ⟨hp1, ⟨hp2, hK⟩⟩⟩⟩⟩⟩
  mt_apply wpStop_of_wpOneStep_tot hone
  mt_splitl [hreg, hex, hp1, hp2]; · mt_frame
  mt_intro hres; mt_cases hres as ⟨hreg', ⟨hex', ⟨hp1', hp2'⟩⟩⟩
  mt_specialize hK with hreg' hex' hp1' hp2'
  mt_exact hK

public theorem wpStop_stp64_offset {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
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
  refine wpStop_stp64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw1 hcw2 => ?_
  have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
  have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw1
  have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw2
  have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).storeMem
        ((ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, hspa,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
      huntag1, huntag2, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl,
      hcw1, hcw2, Bool.and_self, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem],
         by simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

public theorem wpStop_stp64_preIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_stp64_helper halign hdec (by simp) (fun _ _ _ => rfl) fun ms ts _ htrun hts_pc hrb_eq hva hcw1 hcw2 => ?_
  have hspa := checkRegSPAligned_any (ms.toThreadSingle ts) rn (fun h => by rw [state_sp_eq hrb_eq]; exact hsp h)
  have huntag1 : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw1
  have huntag2 : (ms.toThreadSingle ts).untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite (ms.toThreadSingle ts) hva (by decide) (by decide) hcw2
  have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.PreIndex rn off)) (ms.toThreadSingle ts) =
      (((ms.toThreadSingle ts).storeMem
        ((ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).writeReg64 rn ea).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, hspa,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, state_readReg64_eq hrb_eq, hea,
      huntag1, huntag2, MemWidth.bytes, show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl,
      hcw1, hcw2, Bool.and_self, AsmCore.Mem.writeSized]
  rw [hs'_eq]
  exact ⟨by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun],
         by rw [ofState_advancePC_eq, MachineRegs.ofState_writeReg64, ofState_storeMem_eq, hrb_eq],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64],
         by simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle]⟩

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
