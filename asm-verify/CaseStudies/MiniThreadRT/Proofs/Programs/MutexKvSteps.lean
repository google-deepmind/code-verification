/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge

import Iris.BI.DerivedLaws
import Iris.BI.Instances
import ProofLib.Core.ModelCore
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Linked Constants, Code Words, & Single-Step Memory Rules for `mutex_kv`

Provides:
1. Linked symbol addresses, namespaces, and concrete linked machine-word lists for
   `kv_inc_locked`, `kv_get_locked`, `kv_worker`, and `c_main` in `mutex_kv_c.elf`.
2. Small BI/IPM helpers (`entails_cut`, `entails_of_eq`, `pure_observe`, `bupd_to_fupd`,
   `inv_alloc_ns_fupd`).
3. Self-contained single-step `wpStop` memory rules for all load/store addressing modes
   used by `mutex_kv` (`ldr64` offset/unscaled/regOff3/postIdx, `ldr32` postIdx,
   `str64` offset/postIdx, `stp64` offset/preIdx, `ldp64` offset/postIdx).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs MachineFrag MachineRelProp UserVaMapped SigStateInvCore
  arm64LinuxCpuView fragCodeAt fragPtsTo fragPtsToUninit fragRegs
  canRead_and_readBytes_of_fragPtsToCore canWrite_of_fragPtsToUninitCore
  machineRelPropCore_update_regs_writeBytes_uninit
  write64_eq_writeBytes_core perm_writeBytes_core)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Linked Addresses, Namespaces, & Code Words -/

@[expose] public def startPc       : BitVec 64 := 0x1010274#64
@[expose] public def readStdinPc   : BitVec 64 := 0x1010238#64
@[expose] public def mtMutexInitPc : BitVec 64 := 0x1010284#64
@[expose] public def mtMutexLockPc : BitVec 64 := 0x101028c#64
@[expose] public def mtMutexUnlPc  : BitVec 64 := 0x101029c#64
@[expose] public def mtWgInitPc    : BitVec 64 := 0x10102a4#64
@[expose] public def mtWgAddPc     : BitVec 64 := 0x10102ac#64
@[expose] public def mtWgDonePc    : BitVec 64 := 0x10102b4#64
@[expose] public def mtWgWaitPc    : BitVec 64 := 0x10102d8#64
@[expose] public def mtSpawnPc     : BitVec 64 := 0x1010304#64

@[expose] public def kvIncLockedPc : BitVec 64 := 0x101034c#64
@[expose] public def kvGetLockedPc : BitVec 64 := 0x10103bc#64
@[expose] public def kvWorkerPc    : BitVec 64 := 0x101040c#64
@[expose] public def cMainPc       : BitVec 64 := 0x1010498#64

@[expose] public def gKvAddr       : BitVec 64 := 0x1020640#64
@[expose] public def gKeysAddr     : BitVec 64 := 0x10e0640#64
@[expose] public def gKvMuAddr     : BitVec 64 := 0x1100640#64
@[expose] public def gWgAddr       : BitVec 64 := 0x1100644#64
@[expose] public def gDataAddr     : BitVec 64 := 0x1100648#64
@[expose] public def gArgsAddr     : BitVec 64 := 0x1110648#64
@[expose] public def gStacksAddr   : BitVec 64 := 0x1110690#64

/-- Linked runtime symbol address table for `mutex_kv_c.elf`. -/
@[expose] public def mutexKvAddrs : MtRuntimeAddrs where
  startAddr          := startPc
  cMainAddr          := cMainPc
  readStdinLimitAddr := readStdinPc
  spawnAddr          := mtSpawnPc
  mutexInitAddr      := some mtMutexInitPc
  mutexLockAddr      := some mtMutexLockPc
  mutexUnlockAddr    := some mtMutexUnlPc
  wgInitAddr         := some mtWgInitPc
  wgAddAddr          := some mtWgAddPc
  wgDoneAddr         := some mtWgDonePc
  wgWaitAddr         := some mtWgWaitPc

@[expose] public def N_kv_mu  : AtomSep.MtIris.Namespace := nsChild nsRoot 0
@[expose] public def N_kv_wg  : AtomSep.MtIris.Namespace := nsChild nsRoot 1
@[expose] public def N_kv_fin : AtomSep.MtIris.Namespace := nsChild nsRoot 2

/-- Linked instruction words for `kv_inc_locked` at `0x101034c` (28 insns). -/
@[expose] public def kvIncLockedWords : List (BitVec 32) :=
  [ 0x528f3628#32, 0x52800309#32, 0xd503201f#32, 0x1008174a#32,
    0x9b087c0b#32, 0x52900008#32, 0x9240396c#32, 0x9ba9298b#32,
    0xf940096d#32, 0xb400016d#32, 0xf940016d#32, 0xeb0001bf#32,
    0x54000180#32, 0xf1000508#32, 0x9100058b#32, 0x54fffee1#32,
    0xf81f0ffe#32, 0x90ffff80#32, 0x91071800#32, 0x97ffff93#32,
    0x52800028#32, 0xa9002160#32, 0xf9000968#32, 0xd65f03c0#32,
    0xf9400568#32, 0x91000508#32, 0xf9000568#32, 0xd65f03c0#32 ]

/-- Linked instruction words for `kv_get_locked` at `0x10103bc` (20 insns). -/
@[expose] public def kvGetLockedWords : List (BitVec 32) :=
  [ 0x528f3628#32, 0x52800309#32, 0xd503201f#32, 0x100813ca#32,
    0x9b087c0b#32, 0x52900008#32, 0x9240396b#32, 0x9ba9296c#32,
    0xf940098d#32, 0xb40000ed#32, 0xf940018d#32, 0xeb0001bf#32,
    0x540000c0#32, 0xf1000508#32, 0x9100056b#32, 0x54fffee1#32,
    0xaa1f03e0#32, 0xd65f03c0#32, 0xf9400580#32, 0xd65f03c0#32 ]

/-- Linked instruction words for `kv_worker` at `0x101040c` (35 insns). -/
@[expose] public def kvWorkerWords : List (BitVec 32) :=
  [ 0xa9bd5ffe#32, 0xa90157f6#32, 0xa9402016#32, 0xa9024ff4#32,
    0xeb0802df#32, 0x540002a2#32, 0xaa0003f3#32, 0xd503201f#32,
    0x106810b7#32, 0xd503201f#32, 0x10781074#32, 0xf8767af5#32,
    0xaa1403e0#32, 0x97ffff93#32, 0xaa1503e0#32, 0x97ffffc1#32,
    0xaa1503e0#32, 0x97ffffdb#32, 0xaa0003f5#32, 0xaa1403e0#32,
    0x97ffff90#32, 0xb4000175#32, 0xf9400668#32, 0x910006d6#32,
    0xeb0802df#32, 0x54fffe43#32, 0xa9424ff4#32, 0xd503201f#32,
    0x10780e40#32, 0xa94157f6#32, 0xa8c35ffe#32, 0x17ffff8b#32,
    0x90ffff80#32, 0x91069000#32, 0x97ffff54#32 ]

/-- Linked instruction words for `c_main` at `0x1010498` (104 insns). -/
@[expose] public def cMainWords : List (BitVec 32) :=
  [ 0xa9bb6ffe#32, 0xd503201f#32, 0x10780d40#32, 0x52a00021#32,
    0xa90167fa#32, 0xa9025ff8#32, 0xa90357f6#32, 0xa9044ff4#32,
    0x97ffff60#32, 0xd342fc17#32, 0xb40009f7#32, 0xaa0003f4#32,
    0xaa1f03f8#32, 0xd503201f#32, 0x10780bc8#32, 0xd503201f#32,
    0x10680b49#32, 0xaa1703ea#32, 0xb840450b#32, 0xf100054a#32,
    0x8b0b0318#32, 0xf800852b#32, 0x54ffff81#32, 0xd503201f#32,
    0x10780a40#32, 0x97ffff62#32, 0xd503201f#32, 0x10780a13#32,
    0xaa1303e0#32, 0x97ffff66#32, 0xf100429f#32, 0x52800088#32,
    0xaa1f03f9#32, 0x9a8832fa#32, 0x90000814#32, 0x91192294#32,
    0xd0000815#32, 0x911a42b5#32, 0xd503201f#32, 0x10fff6d6#32,
    0xaa1a03fb#32, 0x9ada0b28#32, 0x8b1902f9#32, 0xaa1303e0#32,
    0x52800021#32, 0x9ada0b29#32, 0xa9002688#32, 0x97ffff56#32,
    0xaa1603e0#32, 0xaa1403e1#32, 0xaa1503e2#32, 0x97ffff68#32,
    0xf100077b#32, 0x91004294#32, 0x91400ab5#32, 0x54fffe41#32,
    0xd503201f#32, 0x10780640#32, 0x97ffff56#32, 0xaa1f03e8#32,
    0xaa1f03e9#32, 0xaa1f03ea#32, 0x9000008b#32, 0x9119216b#32,
    0x5290000c#32, 0xf940056d#32, 0xb40000ed#32, 0xf940016d#32,
    0xb40003cd#32, 0xf85f816e#32, 0x8b0a01aa#32, 0x91000529#32,
    0x9b0d21c8#32, 0xf100058c#32, 0x9100616b#32, 0x54fffec1#32,
    0xeb17015f#32, 0x54000301#32, 0xeb17013f#32, 0x540002c8#32,
    0xeb18011f#32, 0x54000281#32, 0xd503201f#32, 0x106802f3#32,
    0xf8408660#32, 0x97ffff74#32, 0xb4000120#32, 0xf10006f7#32,
    0x54ffff81#32, 0xa9444ff4#32, 0xa94357f6#32, 0xa9425ff8#32,
    0xa94167fa#32, 0xa8c56ffe#32, 0xd65f03c0#32, 0xd503201f#32,
    0x50f7dba0#32, 0x97fffef2#32, 0x90ffff80#32, 0x9105c400#32,
    0x97fffeef#32, 0x90ffff80#32, 0x91056000#32, 0x97fffeec#32 ]

/-! ## 2. Small BI / IPM Utilities -/

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (BI.sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

public theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra}
    (h : A = B) : A ⊢ B := h ▸ .rfl

public theorem bupd_to_fupd {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    Iris.BI.Entails (iprop(|==> P) : MtIPropFor Extra) (Iris.fupd E E P) :=
  AtomSep.MtIris.bupd_fupd

public theorem inv_alloc_ns_fupd {Extra : Nat → Iris.GFunctor} (N : AtomSep.MtIris.Namespace) (E : CoPset)
    (P : MtIPropFor Extra) :
    Iris.BI.Entails (BIBase.later P) (Iris.fupd E E (AtomSep.MtIris.inv N.mask P)) :=
  AtomSep.MtIris.inv_alloc_ns N E P

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  (BI.sep_emp.mpr.trans BI.sep_comm.mp).trans (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hφ, hP⟩; mt_apply (h hφ); mt_exact hP

public theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  BI.wand_elim ((BI.and_intro h .rfl).trans (BI.imp_elim (BI.pure_elim' fun hφ =>
    BI.imp_intro (BI.and_elim_r.trans (BI.wand_intro ((BI.sep_mono .rfl (BI.forall_elim hφ)).trans
      (BI.sep_comm.mp.trans (BI.wand_elim .rfl))))))))

/-! ## 3. Single-Step Load/Store Helpers -/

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

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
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

private theorem userVaMapped_write64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (hva : UserVaMapped m) : UserVaMapped (m.write64 addr v) := by
  rw [write64_eq_writeBytes_core]
  intro a ha; rw [perm_writeBytes_core] at ha; exact hva a ha

private theorem ptsTo32_read_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (leBytes32 v)))) :
    ms.shared.mem.canRead addr 4 = true ∧ ms.shared.mem.read32 addr = v := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (leBytes32 v) • HasUnit.unit) := by rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨by simpa [leBytes32, arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1, ?_⟩
  exact read32_of_read8_leBytes32 fun i hi => hcr.2.2.2 i hi

private theorem ownMtStateAuth_ptsTo32_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 32} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 4 = true ∧ ms.shared.mem.read32 addr = v⌝ := by
  rw [ptsTo32_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsTo32_read_mtRel hts h.2.2)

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
  refine ⟨by simpa [leBytes64, arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1, ?_⟩
  exact read64_of_read8_leBytes64 fun i hi => hcr.2.2.2 i hi

private theorem ownMtStateAuth_ptsTo64_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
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
  simpa [leBytes64, arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsTo64_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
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

private theorem mtHwMonRel_conc_regs_applyThreadSingle_mkv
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
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hlen : oldBs.length = newBs.length) (hcap : oldBs.length ≤ 2 ^ 64)
    (hregs : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗
          regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs))) := by
  have hva' : UserVaMapped (ms.applyThreadSingle tid ts s' newMon invOthers).shared.mem := by
    simp only [GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem]
    intro a ha; rw [perm_writeBytes_core] at ha; exact hva a ha
  have hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) :=
    mtSigStateInv_applyThreadSingle hts hsig hos
  have hpre : iprop(regsOwnAt (Extra := Extra) tid rb ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ⊣⊢
      ownMtFrag (atTid tid (fragRegs rb • fragPtsTo ea (.own 1) oldBs)) := by
    rw [regsOwnAt_eq, ← ownMtFrag_op, ← atTid_op]; exact .rfl
  have hpost : iprop(regsOwnAt (Extra := Extra) tid rb' ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs))) ⊣⊢
      ownMtFrag (atTid tid (fragRegs rb' • fragPtsTo ea (.own 1) newBs)) := by
    rw [regsOwnAt_eq, ← ownMtFrag_op, ← atTid_op]; exact .rfl
  refine (BI.sep_mono_right hpre.1).trans ?_
  refine Entails.trans ?_ (bupd_mono (BI.sep_mono_right hpost.2))
  have hrel : ∀ f_frame : MtMachineFrag, UserVaMapped ms.shared.mem → MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • f_frame) →
      MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers)
        (atTid tid (fragRegs rb' • fragPtsTo ea (.own 1) newBs) • f_frame) := by
    intro f_frame _ _ hprev
    have hframe := mtMachineRelProp_mono_right hprev
    have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hprev
    have hm_prev : MachineRelProp (ms.toThreadSingle ts)
        ((fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
      have hm := hiff.2.1; rwa [projectTid_op, projectTid_atTid] at hm
    have hm_uninit : MachineRelProp (ms.toThreadSingle ts)
        ((fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid f_frame) := by
      rw [← hlen]
      have h1 : MachineRelProp (ms.toThreadSingle ts)
          (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid f_frame)) := by
        have heq : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame =
            fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid f_frame) := by
          rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
        rwa [← heq]
      have h2 := ptsTo_to_uninit_rel hcap h1
      have heq2 : (fragRegs rb • fragPtsToUninit ea oldBs.length) • projectTid tid f_frame =
          fragPtsToUninit ea oldBs.length • (fragRegs rb • projectTid tid f_frame) := by
        rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
      rwa [heq2]
    have hm_next_ef : MachineRelProp { s' with exclFails := ts.exclFails }
        ((fragRegs rb' • fragPtsTo ea (.own 1) newBs) • projectTid tid f_frame) :=
      machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
        (s := ms.toThreadSingle ts) (s' := { s' with exclFails := ts.exclFails })
        (rb := rb) (rb' := rb') (ea := ea) (newBs := newBs) (bf := projectTid tid f_frame)
        (by simpa [arm64LinuxCpuView, MachineRegs.ofState] using hregs)
        (by simpa [arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hmem)
        (by simpa [arm64LinuxCpuView, MtState.toThreadSingle] using htpidr)
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, MtState.toThreadSingle]) hm_uninit
        (by simp [arm64LinuxCpuView, hos])
        (by simp [arm64LinuxCpuView, hos])
        hicache
        (hstk := by simp [arm64LinuxCpuView, hos])
    have hm_next : MachineRelProp s' ((fragRegs rb' • fragPtsTo ea (.own 1) newBs) • projectTid tid f_frame) := by
      simpa using machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hm_next_ef
    have hmf := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hframe
    refine mtMachineRelProp_applyThreadSingle hts hframe hm_next ?_ ?_
    · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
        AtomSep.fragPtsToCore] using hiff.2.2.2.2.1
    · have hhw := hiff.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw
  exact ownMtStateAuth_frag_update (Extra := Extra) hva' hsig' hrel
    (by intro _; rw [mtTpidrDiscardOnly_atTid_iff]; trivial)
    (by intro f_frame hdit_prev; exact mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hdit_prev))
    (by intro _; rw [mtExclMonUnknownOnly_atTid_iff]; trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_mkv rfl rfl hzva hcache hcpu hhw)

private theorem ownMtStateAuth_codeWord_agree {ms : GhostMtState} {tid : Tid} {pc : BitVec 64} {word : BitVec 32} :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ⊢
      ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
        MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)))⌝ := by
  rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _

/-- Shared read-only pure-step closing tail for `LDR`/`LDP`. -/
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
    (hicache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).icache = ms.shared.icache := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hfpcr' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).fpcr = ts.fpcr := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hsve' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).sve = ts.sve := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hzva' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).zvaGranule = ms.shared.zvaGranule := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cacheLine = ms.shared.cacheLine := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hcpu' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cpu = ms.shared.cpu := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
    (hexclMon' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon = ts.exclMon := by
      dsimp only [Arm64.execInstPure, Arm64.execLdr, Arm64.execLdp]
      repeat' split
      all_goals rfl)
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
  mt_apply (pure_observe (ownMtStateAuth_movprfxInv (Extra := Extra) ms))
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
    (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache'])
    (hfpcr := hfpcr')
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

/-- Shared read-write pure-step closing tail for `STR`/`STP` (with optional register writeback). -/
private theorem wpOneStep_rw_regs_tail {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {tr : List Arm64.Effect}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {r : ExclRes} {oldBs newBs : List (BitVec 8)}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (htrun : ts.status = .Running)
    (hts_fw : ts.futexWait = none) (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms) (hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hlen : oldBs.length = newBs.length) (hcap : oldBs.length ≤ 2 ^ 64)
    (hexec : execThreadPure ms.ms os ts inst =
      ms.ms.applyThreadSingle os ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hpc' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64)
    (hrun' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).status = .Running)
    (hrb' : MachineRegs.ofState (Arm64.execInstPure inst (ms.toThreadSingle ts)) = rb')
    (hmem' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).tpidrEl0 = ts.tpidrEl0)
    (hdit' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).dit = ts.dit)
    (hos' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).os = (ms.toThreadSingle ts).os)
    (hexcl' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length)
    (hicache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).icache = ms.shared.icache := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hfpcr' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).fpcr = ts.fpcr := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hsve' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).sve = ts.sve := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hzva' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).zvaGranule = ms.shared.zvaGranule := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcache' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cacheLine = ms.shared.cacheLine := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hcpu' : (Arm64.execInstPure inst (ms.toThreadSingle ts)).cpu = ms.shared.cpu := by
      dsimp only [Arm64.execInstPure, Arm64.execStr, Arm64.execStp]
      repeat' split
      all_goals rfl)
    (hdet : Arm64.execInstCore inst (ms.toThreadSingle ts) =
      .det (Arm64.execInstPure inst (ms.toThreadSingle ts)) := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          codeWord pc word ∗ erasedTrace ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
      iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
        ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗ |==>
          (∃ ms' : GhostMtState,
            ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
            MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
            (⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
             ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs))) ∗
            wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
            (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else iprop(emp)))) := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  let s' := Arm64.execInstPure inst (ms.toThreadSingle ts)
  mt_start as ⟨hAuth, ⟨hR, ⟨hEx, ⟨#hC, ⟨#hEr, ⟨hPt, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ownMtStateAuth_movprfxInv (Extra := Extra) ms))
  mt_splitl [hAuth]; (focus mt_exact hAuth); mt_intro %hmov_ms hAuth
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hex_det : (Arm64.execInst inst (ms.toThreadSingle ts)).Rel s' := by
    unfold Arm64.execInst; rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov, hdet]; rfl
  mt_splitl []
  · mt_pure; exact ⟨execThreadPure ms.ms os ts inst, MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩
  mt_intro %ms'_raw %hstep
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    (mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov hdet
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)).trans hexec
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  mt_cases hTr as ⟨%rem, hTr⟩
  mt_apply (entails_cut (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
    (rb := rb) (rb' := rb') (ea := ea) (oldBs := oldBs) (newBs := newBs)
    hts hva hsig hlen hcap hrb' hmem' htpidr' hdit' hos' hexcl'
    (hicache := fun a => by rw [show s'.icache = ms.shared.icache from hicache'])
    (hfpcr := hfpcr')
    (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu')))
  mt_splitl [hAuth, hR, hPt]; (focus mt_frame); mt_intro hU1; mt_mod hU1 as hU1'; mt_cases hU1' as ⟨hAuth', ⟨hR', hPt'⟩⟩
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
    · mt_splitl [hR', hEx', hPt']
      · mt_splitl []; (focus (mt_pure; exact htn)); mt_frame
      · mt_splitr []
        · mt_apply wokenRegsPoolU_applyThreadSingle; mt_frame
        · mt_frame

/-! ### 3.1 Load Rules (`LDR` 64-bit offset/unscaled/regOff3/postIdx, `LDR` 32-bit postIdx, `LDP` offset/postIdx) -/

public theorem wpStop_ldr64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W64 .W64 false rt (.Offset rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v) hts))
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
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := rb.writeReg64 rt v) (Keep := iprop(ptsTo64 ea dq v))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; change MachineRegs.ofState (s.writeReg64 rt v) = rb.writeReg64 rt v
          rw [MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldr64_unscaled {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.UnscaledOffset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W64 .W64 false rt (.UnscaledOffset rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v) hts))
    mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb_eq
    have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.UnscaledOffset rn off)) s =
        (s.writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
        show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
    dsimp only [s] at hs'_eq
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := rb.writeReg64 rt v) (Keep := iprop(ptsTo64 ea dq v))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; change MachineRegs.ofState (s.writeReg64 rt v) = rb.writeReg64 rt v
          rw [MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldr64_regOff3 {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 3) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v) hts))
    mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rn) hrb_eq
    have hs_rm : s.readReg64 rm = rb.readReg64 rm := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun r => r.readReg64 rm) hrb_eq
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.RegOffset rn rm .UXTX 3)) s =
        (s.writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, extendVal, show s.readReg64 rn = rb.readReg64 rn from hs_rn,
        show s.readReg64 rm = rb.readReg64 rm from hs_rm, hea, huntag, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
    dsimp only [s] at hs'_eq
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := rb.writeReg64 rt v) (Keep := iprop(ptsTo64 ea dq v))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; change MachineRegs.ofState (s.writeReg64 rt v) = rb.writeReg64 rt v
          rw [MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldr64_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W64 .W64 false rt (.PostIndex rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v) hts))
    mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = ea := by
      simpa [MachineRegs.readReg64_ofState, hea] using congrArg (fun r => r.readReg64 rn) hrb_eq
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) s =
        ((s.writeReg64 rn (ea + off)).writeReg .W64 rt v).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, show s.readReg64 rn = ea from hs_rn, huntag, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
    dsimp only [s] at hs'_eq
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := (rb.writeReg64 rn (ea + off)).writeReg64 rt v) (Keep := iprop(ptsTo64 ea dq v))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; change MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg64 rt v) = _
          rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) -∗
    ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldr32_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗
      (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) -∗
        ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) ∗
              ptsTo32 ea dq v)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, hPt⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W32 .W32 false rt (.PostIndex rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := dq) (v := v) hts))
    mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hread ⟨hAuth, hPt⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = ea := by
      simpa [MachineRegs.readReg64_ofState, hea] using congrArg (fun r => r.readReg64 rn) hrb_eq
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread.1
    have hs'_eq : Arm64.execInstPure (.ldr .W32 .W32 false rt (.PostIndex rn off)) s =
        ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)).advancePC := by
      simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, show s.readReg64 rn = ea from hs_rn, huntag, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
    dsimp only [s] at hs'_eq
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := (rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64))
      (Keep := iprop(ptsTo32 ea dq v))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]
          change MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) = _
          rw [MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) -∗
    ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

public theorem wpStop_ldp64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
      (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
        ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hPt1, hPt2⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldp .W64 false rt1 rt2 (.Offset rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v1) hts))
    mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hread1 ⟨hAuth, hPt1⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea + 8#64) (dq := dq) (v := v2) hts))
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
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
      (Keep := iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; change MachineRegs.ofState ((s.writeReg64 rt1 v1).writeReg64 rt2 v2) = _
          rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
    ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨h1, h2⟩⟩, hK⟩⟩; mt_specialize hK with hR h1 h2; mt_exact hK

public theorem wpStop_ldp64_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
      (regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
        ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hPt1, hPt2⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea) (dq := dq) (v := v1) hts))
    mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hread1 ⟨hAuth, hPt1⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_read (addr := ea + 8#64) (dq := dq) (v := v2) hts))
    mt_splitl [hAuth, hPt2]; (focus mt_frame); mt_intro %hread2 ⟨hAuth, hPt2⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = ea := by
      simpa [MachineRegs.readReg64_ofState, hea] using congrArg (fun r => r.readReg64 rn) hrb_eq
    have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread1.1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canRead s hagree.1 (by decide) (by decide) hread2.1
    have hs'_eq : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) s =
        (((s.writeReg64 rn (ea + off)).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
      simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
        show s.readReg64 rn = ea from hs_rn, huntag1, huntag2, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hread1.1, hread2.1, Bool.and_self,
        AsmCore.Mem.readSized, hread1.2, hread2.2]
    dsimp only [s] at hs'_eq
    mt_apply (wpOneStep_ro_regs_tail (W := wpStop prog stop) (pc := pc) (word := word) (rb := rb)
      (rb' := ((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2)
      (Keep := iprop(ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp) rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]
          change MachineRegs.ofState (((s.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) = _
          rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64,
              MachineRegs.ofState_writeReg64, hrb_eq])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
    ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨h1, h2⟩⟩, hK⟩⟩; mt_specialize hK with hR h1 h2; mt_exact hK

/-! ### 3.2 Store Rules (`STR` 64-bit offset/postIdx, `STP` 64-bit offset/preIdx) -/

public theorem wpStop_str64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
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

public theorem wpStop_str64_postIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid (rb.writeReg64 rn (ea + off)) -∗ exclMonAt tid none -∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn (ea + off)) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hPt⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.str .W64 rt (.PostIndex rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_canWrite (addr := ea) (v := old) hts))
    mt_splitl [hAuth, hPt]; (focus mt_frame); mt_intro %hcw ⟨hAuth, hPt⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = ea := by
      simpa [MachineRegs.readReg64_ofState, hea] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have hs_rt : s.readReg64 rt = rb.readReg64 rt := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt) hrb_eq
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hagree.1 (by decide) (by decide) hcw
    have hs'_eq : Arm64.execInstPure (.str .W64 rt (.PostIndex rn off)) s =
        ((s.storeMem (s.mem.write64 ea (rb.readReg64 rt))).writeReg64 rn (ea + off)).advancePC := by
      simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalAddrMode, show s.readReg64 rn = ea from hs_rn, huntag, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hcw,
        show s.readReg64 rt = rb.readReg64 rt from hs_rt, AsmCore.Mem.writeSized]
    dsimp only [s] at hs'_eq
    have hptEq : ptsTo64 (Extra := Extra) ea (.own 1) old = ownMtFrag (atTid tid (fragPtsTo ea (.own 1) (leBytes64 old))) :=
      ptsTo64_eq_atTid tid ea (.own 1) old
    have hptEq' : ptsTo64 (Extra := Extra) ea (.own 1) (rb.readReg64 rt) =
        ownMtFrag (atTid tid (fragPtsTo ea (.own 1) (leBytes64 (rb.readReg64 rt)))) :=
      ptsTo64_eq_atTid tid ea (.own 1) (rb.readReg64 rt)
    rw [hptEq] at *
    simp only [hptEq']
    mt_apply (wpOneStep_rw_regs_tail (W := wpStop prog stop) (pc := pc) (ea := ea) (word := word)
      (rb := rb) (rb' := rb.writeReg64 rn (ea + off)) (r := r)
      (oldBs := leBytes64 old) (newBs := leBytes64 (rb.readReg64 rt))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp)
      (by simp [leBytes64]) (by simp [leBytes64])
      rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]
          change MachineRegs.ofState ((s.storeMem _).writeReg64 rn (ea + off)) = rb.writeReg64 rn (ea + off)
          rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn (ea + off)) hrb_eq)
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem,
            GhostMtState.shared, MtState.toThreadSingle, write64_eq_writeBytes_core])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (rb.writeReg64 rn (ea + off)) -∗
    exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

public theorem wpStop_stp64_offset {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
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
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt1, hPt2⟩⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.stp .W64 rt1 rt2 (.Offset rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_canWrite (addr := ea) (v := old1) hts))
    mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hcw1 ⟨hAuth, hPt1⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_canWrite (addr := ea + 8#64) (v := old2) hts))
    mt_splitl [hAuth, hPt2]; (focus mt_frame); mt_intro %hcw2 ⟨hAuth, hPt2⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have hs_rt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt1) hrb_eq
    have hs_rt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt2) hrb_eq
    have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hagree.1 (by decide) (by decide) hcw1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canWrite s hagree.1 (by decide) (by decide) hcw2
    have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
        (s.storeMem ((s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
      simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
        show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag1, huntag2, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hcw1, hcw2, Bool.and_self,
        show s.readReg64 rt1 = rb.readReg64 rt1 from hs_rt1,
        show s.readReg64 rt2 = rb.readReg64 rt2 from hs_rt2, AsmCore.Mem.writeSized]
    dsimp only [s] at hs'_eq
    mt_apply (entails_cut (ptsTo64_pair_eq_frag (Extra := Extra) tid ea old1 old2).1)
    mt_splitl [hPt1, hPt2]; (focus mt_frame); mt_intro hPair
    have hPostEq : ∀ ms',
        iprop(⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ownMtFrag (Extra := Extra) (atTid tid (fragPtsTo ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))))) ⊢
        iprop(⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2)) := fun ms' =>
      BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (ptsTo64_pair_eq_frag tid ea _ _).2))
    mt_apply (BI.sep_mono .rfl (BI.forall_mono fun ms'_raw => BI.wand_mono .rfl
      (bupd_mono (BI.exists_mono fun ms' =>
        BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono (hPostEq ms') .rfl))))))
    mt_apply (wpOneStep_rw_regs_tail (W := wpStop prog stop) (pc := pc) (ea := ea) (word := word)
      (rb := rb) (rb' := rb) (r := r)
      (oldBs := leBytes64 old1 ++ leBytes64 old2)
      (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp)
      (by simp [leBytes64]) (by simp [leBytes64])
      rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]; exact hrb_eq)
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.storeMem, GhostMtState.shared, MtState.toThreadSingle,
            write64_pair_eq_writeBytes])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗
    ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
    wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, ⟨h1, h2⟩⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx h1 h2; mt_exact hK

public theorem wpStop_stp64_preIdx {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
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
  have hstep : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
    apply wpOneStepModeStop_tot_intro_running
    intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
    have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
    mt_start as ⟨⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt1, hPt2⟩⟩⟩⟩⟩, ⟨hAuth, ⟨hSp, ⟨hTr, ⟨hBlk, hExAuth⟩⟩⟩⟩⟩
    mt_apply (pure_observe (ownMtStateAuth_codeWord_agree (tid := tid) (pc := pc) (word := word)))
    mt_splitl [hAuth]; (focus mt_frame); mt_intro %hagree hPair; mt_cases hPair as ⟨hAuth, _⟩
    have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.stp .W64 rt1 rt2 (.PreIndex rn off)) :=
      fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
    mt_apply (pure_observe (ownMtStateAuth_regs_eq (rb := rb) hts))
    mt_splitl [hAuth, hR]; (focus mt_frame); mt_intro %hrb_eq ⟨hAuth, hR⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_canWrite (addr := ea) (v := old1) hts))
    mt_splitl [hAuth, hPt1]; (focus mt_frame); mt_intro %hcw1 ⟨hAuth, hPt1⟩
    mt_apply (pure_observe (ownMtStateAuth_ptsTo64_canWrite (addr := ea + 8#64) (v := old2) hts))
    mt_splitl [hAuth, hPt2]; (focus mt_frame); mt_intro %hcw2 ⟨hAuth, hPt2⟩
    let s := ms.toThreadSingle ts
    have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rn) hrb_eq
    have hs_rt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt1) hrb_eq
    have hs_rt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by
      simpa [MachineRegs.readReg64_ofState] using congrArg (fun x => x.readReg64 rt2) hrb_eq
    have hs_sp : s.sp = rb.sp := by simpa [MachineRegs.ofState] using congrArg MachineRegs.sp hrb_eq
    have huntag1 : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canWrite s hagree.1 (by decide) (by decide) hcw1
    have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
      AtomSep.untagDataAddr_eq_of_canWrite s hagree.1 (by decide) (by decide) hcw2
    have hs'_eq : Arm64.execInstPure (.stp .W64 rt1 rt2 (.PreIndex rn off)) s =
        ((s.storeMem ((s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).writeReg64 rn ea).advancePC := by
      simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned_of_cond (fun h => by rw [hs_sp]; exact hsp h),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode,
        show s.readReg64 rn = rb.readReg64 rn from hs_rn, hea, huntag1, huntag2, MemWidth.bytes,
        show s.mem = ms.shared.mem from rfl, hcw1, hcw2, Bool.and_self,
        show s.readReg64 rt1 = rb.readReg64 rt1 from hs_rt1,
        show s.readReg64 rt2 = rb.readReg64 rt2 from hs_rt2, AsmCore.Mem.writeSized]
    dsimp only [s] at hs'_eq
    mt_apply (entails_cut (ptsTo64_pair_eq_frag (Extra := Extra) tid ea old1 old2).1)
    mt_splitl [hPt1, hPt2]; (focus mt_frame); mt_intro hPair
    have hPostEq : ∀ ms',
        iprop(⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
          ownMtFrag (Extra := Extra) (atTid tid (fragPtsTo ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))))) ⊢
        iprop(⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
          ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2)) := fun ms' =>
      BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (ptsTo64_pair_eq_frag tid ea _ _).2))
    mt_apply (BI.sep_mono .rfl (BI.forall_mono fun ms'_raw => BI.wand_mono .rfl
      (bupd_mono (BI.exists_mono fun ms' =>
        BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono (hPostEq ms') .rfl))))))
    mt_apply (wpOneStep_rw_regs_tail (W := wpStop prog stop) (pc := pc) (ea := ea) (word := word)
      (rb := rb) (rb' := rb.writeReg64 rn ea) (r := r)
      (oldBs := leBytes64 old1 ++ leBytes64 old2)
      (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
      hwf hge hl htrun hts_fw hagree.1 hagree.2.1 hfetch (by simp)
      (by simp [leBytes64]) (by simp [leBytes64])
      rfl
      (by rw [hs'_eq]; exact congrArg (· + 4#64) hts_pc)
      (by rw [hs'_eq]; exact htrun)
      (by rw [hs'_eq]
          change MachineRegs.ofState ((s.storeMem _).writeReg64 rn ea) = rb.writeReg64 rn ea
          rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn ea) hrb_eq)
      (by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem,
            GhostMtState.shared, MtState.toThreadSingle, write64_pair_eq_writeBytes])
      (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; exact Nat.le_refl _))
    mt_frame
  refine wpStop_step_run_lc hstep (R := iprop(regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
    ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
    wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, ⟨h1, h2⟩⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx h1 h2; mt_exact hK

end MemSteps

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
