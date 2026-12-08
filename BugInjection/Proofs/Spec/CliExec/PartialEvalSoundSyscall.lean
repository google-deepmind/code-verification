/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundVm

/-!
# Partial & Relocatable-`mmap` Syscall Evaluator Soundness (`PartialEvalSoundSyscall`)

100% spec-free soundness proof for `PartialEvalCore.fastExecSyscallPartial` against
`Arm64.evalSvcRel Arm64.Syscall.standard` across all 14 supported Linux AArch64 syscalls
(`fcntl`, `openat`, `close`, `read`, `write`, `fstat`, `exit`/`exit_group`, `set_tid_address`,
`futex`, `getpid`/`gettid`, `brk`, static & relocatable `munmap`, `MAP_FIXED` & demonic non-fixed
relocatable `mmap`, and `mprotect`).
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundSyscall

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm

/-! ## 1. Common `wrapSvcState` & Agreement Helpers -/

private theorem user_va_limit_eq : USER_VA_LIMIT = 2 ^ 48 := rfl
private theorem page_size_eq : PAGE_SIZE = 4096 := rfl

private theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sRaw = sRaw := by
  have hmem : (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : Memory) =
      sRaw.mem := by
    cases hsm : sRaw.mem with
    | mk cells =>
      congr 1
      funext a
      by_cases hf : (s.mem.perm a).frozen = true
      · simp only [hf, ↓reduceIte]
        have heq := cells_eq_of_keepsFrozen hkf hf
        rw [hsm] at heq; exact heq.symm
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
  cases sRaw
  dsimp only [wrapSvcState] at hmem htpidr ⊢
  simp only [hmem, htpidr]

private theorem evalSvcRel_det_to_partial {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s sRaw : State}
    (hsvc : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (hgp : GuardedPreserved ps.guardedStatic s.mem sRaw.mem)
    (hgm' : GuardedStaticMapped ps')
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    (∃ s', evalSvcRel Arm64.Syscall.standard s s') ∧
    (∀ s', evalSvcRel Arm64.Syscall.standard s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧
            s.mem.KeepsFrozen s'.mem ∧
            GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
            GuardedStaticMapped ps') := by
  have hwrap : wrapSvcState s sRaw = sRaw := wrapSvcState_eq_of_keepsFrozen hkf htpidr
  refine ⟨⟨sRaw, sRaw, (hsvc sRaw).mpr rfl, hwrap.symm⟩, ?_⟩
  rintro s' ⟨sr, hsr, rfl⟩
  have hsr_eq : sr = sRaw := (hsvc sr).mp hsr
  subst hsr_eq
  rw [hwrap]
  exact ⟨ρ, hag', hkf, hgp, hgm'⟩

private theorem writeReg64_mem (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  cases r with
  | gpr _ => simp only [FastState.writeReg64]; split <;> rfl
  | sp => simp only [FastState.writeReg64]; split <;> rfl
  | xzr => rfl

private theorem setPC_mem (fs : FastState) (pc : BitVec 64) :
    (fs.setPC pc).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [FastState.setPC]; split <;> rfl

private theorem advancePC_mem (fs : FastState) : fs.advancePC.mem = fs.mem :=
  setPC_mem fs _

private theorem setFs_mem (fs : FastState) (ffs : FastFs) : (fs.setFs ffs).mem = fs.mem := by
  simp [FastState.setFs, withForcedFastFs_eq, FastState.withFields_eq]

private theorem appendTrace_mem (fs : FastState) (evs : List TraceEvent) :
    (fs.appendTrace evs).mem = fs.mem := by
  simp [FastState.appendTrace, FastState.withFields_eq]

private theorem setStatus_mem (fs : FastState) (st : ExecStatus) :
    (fs.setStatus st).mem = fs.mem := by
  simp [FastState.setStatus, withForcedExecStatus_eq, FastState.withFields_eq]

private theorem setBrk_mem (fs : FastState) (b : BitVec 64) :
    (fastSetBrk fs b).mem = fs.mem := by
  simp [fastSetBrk, FastState.withFields_eq]

private theorem setPhysMemAvail_mem (fs : FastState) (p : Nat) :
    (fastSetPhysMemAvail fs p).mem = fs.mem := by
  simp [fastSetPhysMemAvail, FastState.withFields_eq]

private theorem setMem_fs' (fs : FastState) (fm : FastMem) : (fs.setMem fm).fs = fs.fs := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  rcases fm with ⟨_,_,_⟩; rfl

private theorem guardedStaticMapped_withFs {ps : PartialFastState} {fs' : FastState}
    (h : GuardedStaticMapped ps) (hmem : fs'.mem = ps.fs.mem) :
    GuardedStaticMapped { ps with fs := fs' } :=
  fun p hp => ⟨(h p hp).1, fun a ha => by dsimp only; rw [hmem]; exact (h p hp).2 a ha⟩

private theorem guardedStaticMapped_setFs {ps : PartialFastState}
    (h : GuardedStaticMapped ps) (ffs : FastFs) :
    GuardedStaticMapped { ps with fs := ps.fs.setFs ffs } :=
  guardedStaticMapped_withFs h (setFs_mem ps.fs ffs)

private theorem guardedStaticMapped_appendTrace {ps : PartialFastState}
    (h : GuardedStaticMapped ps) (evs : List TraceEvent) :
    GuardedStaticMapped { ps with fs := ps.fs.appendTrace evs } :=
  guardedStaticMapped_withFs h (appendTrace_mem ps.fs evs)

private theorem guardedStaticMapped_setBrk {ps : PartialFastState}
    (h : GuardedStaticMapped ps) (b : BitVec 64) :
    GuardedStaticMapped { ps with fs := fastSetBrk ps.fs b } :=
  guardedStaticMapped_withFs h (setBrk_mem ps.fs b)

private theorem guardedStaticMapped_setPhysMemAvail {ps : PartialFastState}
    (h : GuardedStaticMapped ps) (p : Nat) :
    GuardedStaticMapped { ps with fs := fastSetPhysMemAvail ps.fs p } :=
  guardedStaticMapped_withFs h (setPhysMemAvail_mem ps.fs p)

private theorem guardedStaticMapped_setStatus {ps : PartialFastState}
    (h : GuardedStaticMapped ps) (st : ExecStatus) :
    GuardedStaticMapped { ps with fs := ps.fs.setStatus st } :=
  guardedStaticMapped_withFs h (setStatus_mem ps.fs st)

private theorem canMap_left {m : Memory} {base : BitVec 64} {n1 n2 : Nat}
    (h : m.canMap base (n1 + n2) = true) : m.canMap base n1 = true :=
  allPerm_of_bytes fun k hk => allPerm_mem_byte (by omega) h

private theorem agrees_setGprTag_x0_conc_of_conc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (h0 : ps.getGprTag Reg.x0 = .conc) :
    (ps.setGprTag Reg.x0 .conc).Agrees ρ s := by
  have h31 : (0#5 == 31#5) = false := by decide
  have hfs_eq : (ps.setGprTag Reg.x0 .conc).fs = ps.fs := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hv_eq : (ps.setGprTag Reg.x0 .conc).vregTags = ps.vregTags := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hm_eq : (ps.setGprTag Reg.x0 .conc).memTags = ps.memTags := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hps_eq : (ps.setGprTag Reg.x0 .conc).pstatePoison = ps.pstatePoison := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hfp_eq : (ps.setGprTag Reg.x0 .conc).fpsrPoison = ps.fpsrPoison := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hmm_eq : (ps.setGprTag Reg.x0 .conc).mmaps = ps.mmaps := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hlo_eq : (ps.setGprTag Reg.x0 .conc).staticLoEnd = ps.staticLoEnd := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hhi_eq : (ps.setGprTag Reg.x0 .conc).staticHiStart = ps.staticHiStart := by
    simp only [setGprTag, h31, Bool.false_eq_true, ↓reduceIte, withForcedBinTree_eq]
  have hmem_ag : MemAgrees ρ (ps.setGprTag Reg.x0 .conc) s.mem :=
    memAgrees_congr_cellAt hag.mem (fun a => by rw [hfs_eq]) hmm_eq hm_eq hlo_eq hhi_eq
  refine
    { gprs := fun idx hlt => ?_
      vregs := fun idx => by
        have hvt : (ps.setGprTag Reg.x0 .conc).getVRegTag idx = ps.getVRegTag idx := by
          unfold getVRegTag; rw [hv_eq]
        rw [hfs_eq, hvt, hmm_eq]; exact hag.vregs idx
      sp := by rw [hfs_eq]; exact hag.sp
      pc := by rw [hfs_eq]; exact hag.pc
      pstate := by rw [hfs_eq, hps_eq]; exact hag.pstate
      fpsr := by rw [hfs_eq, hfp_eq]; exact hag.fpsr
      mem := hmem_ag
      tpidrEl0 := by rw [hfs_eq]; exact hag.tpidrEl0
      brkStart := by rw [hfs_eq]; exact hag.brkStart
      brk := by rw [hfs_eq]; exact hag.brk
      physMemAvail := by rw [hfs_eq]; exact hag.physMemAvail
      fs := by rw [hfs_eq]; exact hag.fs
      exclFails := by rw [hfs_eq]; exact hag.exclFails
      trace := by rw [hfs_eq]; exact hag.trace
      status := by rw [hfs_eq]; exact hag.status
      sigAltStack := by rw [hfs_eq]; exact hag.sigAltStack
      sigInv := hag.sigInv }
  rw [hfs_eq, hmm_eq]
  by_cases hidx : idx = 0#5
  · subst hidx
    rw [getGprTag_setGprTag_same ps Reg.x0 .conc (by decide)]
    have hg0 := hag.gprs 0#5 hlt
    rw [h0] at hg0; exact hg0
  · rw [getGprTag_setGprTag_ne ps (r1 := Reg.x0) (r2 := .gpr idx)
        (fun he => by cases he; exact hidx rfl) .conc]
    exact hag.gprs idx hlt

private theorem guardedStaticMapped_setGprTag {ps : PartialFastState} (r : Reg) (t : RegTag)
    (h : GuardedStaticMapped ps) : GuardedStaticMapped (ps.setGprTag r t) := by
  have hgs : (ps.setGprTag r t).guardedStatic = ps.guardedStatic := by
    cases r with
    | gpr idx =>
      unfold setGprTag
      by_cases h31 : (idx == 31#5) = true
      · simp only [h31, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
        cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
    | sp | xzr => rfl
  have hfs : (ps.setGprTag r t).fs = ps.fs := by
    cases r with
    | gpr idx =>
      unfold setGprTag
      by_cases h31 : (idx == 31#5) = true
      · simp only [h31, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
        cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
    | sp | xzr => rfl
  exact guardedStaticMapped_congr_perm hgs (fun _ _ hm => by rw [hfs]; exact hm) h

private theorem agrees_retX0_tag {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {vSh vRe : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees ρ ps.mmaps.length vSh vRe t) :
    ({ ps with fs := (ps.fs.writeReg64 Reg.x0 vSh).advancePC }.setGprTag Reg.x0 t).Agrees ρ
      ((s.writeReg64 Reg.x0 vRe).advancePC) := by
  have h1 := agrees_writeReg64_tag hag Reg.x0 ht (fun h => by cases h)
  have h2 := agrees_advancePC h1
  have h31 : (0#5 == 31#5) = false := by decide
  have hcomm :
      ({ ({ ps with fs := ps.fs.writeReg64 Reg.x0 vSh }.setGprTag Reg.x0 t) with
          fs := ({ ps with fs := ps.fs.writeReg64 Reg.x0 vSh }.setGprTag Reg.x0 t).fs.advancePC } :
        PartialFastState) =
      ({ ps with fs := (ps.fs.writeReg64 Reg.x0 vSh).advancePC }.setGprTag Reg.x0 t) := by
    cases t <;>
      simp only [setGprTag, Reg.x0, h31, Bool.false_eq_true, ↓reduceIte,
        withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
  rw [hcomm] at h2
  exact h2

private theorem agrees_retX0_all {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps) (v : BitVec 64) :
    ({ ps with fs := (ps.fs.writeReg64 Reg.x0 v).advancePC }.setGprTag Reg.x0 .conc).Agrees ρ
      ((s.writeReg64 Reg.x0 v).advancePC) ∧
    s.mem.KeepsFrozen ((s.writeReg64 Reg.x0 v).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem ((s.writeReg64 Reg.x0 v).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := (ps.fs.writeReg64 Reg.x0 v).advancePC }.setGprTag Reg.x0 .conc) ∧
    ((s.writeReg64 Reg.x0 v).advancePC).tpidrEl0 = s.tpidrEl0 := by
  refine ⟨agrees_retX0_tag hag (t := .conc) rfl, keepsFrozen_refl s.mem,
    guardedPreserved_refl _ _, ?_, rfl⟩
  apply guardedStaticMapped_setGprTag
  exact guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg64_mem])

private theorem resolved_realEa_bound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) :
    (ra.realEa ρ).toNat + len ≤ USER_VA_LIMIT := by
  cases ra with
  | static a => exact hv
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
    have hrb := hm.relBounds r hrmem
    have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
      have := user_va_limit_eq
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    dsimp only [ResolvedAddr.realEa]; rw [hadd]; omega

private theorem resolved_shadow_mod4_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) :
    ra.shadowEa.toNat % 4 = (ra.realEa ρ).toNat % 4 := by
  cases ra with
  | static _ => rfl
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, _, _⟩
    have hwf := hm.mmapsWf.2.1 r hrmem
    have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
    have hsh := (shadowBaseOfId_props hcnt).2.2.2
    have hre := (hm.relBounds r hrmem).2.1
    have h1 := bv64_add_mod_4096 (off := off) hsh
    have h2 := bv64_add_mod_4096 (off := off) hre
    dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa]
    rw [page_size_eq] at h1 h2
    omega

private theorem resolved_static_of_noActiveMmaps {ps : PartialFastState}
    (hno : ps.noActiveMmaps = true) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) :
    ∃ a : BitVec 64, ra = .static a ∧ a.toNat + len ≤ USER_VA_LIMIT := by
  cases ra with
  | static a => exact ⟨a, rfl, hv⟩
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, _, _, hact, _⟩
    have hf := noActiveMmaps_not_active hno r hrmem
    rw [hf] at hact; cases hact

private theorem canWrite_false_of_byte0 {m : Memory} {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (h0 : m.canWrite a 1 = false) :
    m.canWrite a n = false := by
  cases n with
  | zero => omega
  | succ k =>
    unfold Mem.canWrite at h0 ⊢
    dsimp only [Mem.allPerm] at h0 ⊢
    simp only [Bool.and_true] at h0
    rw [h0]; rfl

private theorem canRead_false_of_not_r0 {m : Memory} {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (h0 : m.allPerm (·.r) a 1 = false) :
    m.canRead a n = false := by
  cases n with
  | zero => omega
  | succ k =>
    unfold Mem.canRead
    dsimp only [Mem.allPerm] at h0 ⊢
    simp only [Bool.and_true] at h0
    rw [h0]; rfl

private def IsStaticSafe (ps : PartialFastState) : ResolvedAddr → Prop
  | .static a => staticUnmappedSafe ps a = true
  | .rel _ _ _ => True

private theorem resolved_perm_eq_at0 {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) (hlen : 0 < len) (hsafe : IsStaticSafe ps ra) :
    m.perm (ra.realEa ρ) = ps.fs.mem.perm ra.shadowEa := by
  cases ra with
  | static a =>
    simp only [resolvedAddrValid] at hv
    have hnot := staticUnmappedSafe_not_inActive hm hsafe
    exact (hm.staticCells a (by omega) hnot).1
  | rel id sz off =>
    have hcor := resolved_byte_corresp hm hv hlen trivial
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hcor.1

private theorem resolved_canWrite1_eq_safe {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) (hlen : 0 < len) (hsafe : IsStaticSafe ps ra) :
    m.canWrite (ra.realEa ρ) 1 = ps.fs.mem.canWrite ra.shadowEa 1 := by
  have hp := resolved_perm_eq_at0 hm hv hlen hsafe
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.canWrite_eq hag0]
  unfold Mem.canWrite
  dsimp only [Mem.allPerm]
  rw [← FastMem.perm_eq hag0, hp]

private theorem resolved_allPermR1_eq_safe {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) (hlen : 0 < len) (hsafe : IsStaticSafe ps ra) :
    m.allPerm (·.r) (ra.realEa ρ) 1 = ps.fs.mem.allPerm (·.r) ra.shadowEa 1 := by
  have hp := resolved_perm_eq_at0 hm hv hlen hsafe
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.allPerm_eq hag0]
  dsimp only [Mem.allPerm]
  rw [← FastMem.perm_eq hag0, hp]

private theorem resolvedAddrValid_mono {ps : PartialFastState} {ra : ResolvedAddr} {n1 n2 : Nat}
    (hle : n1 ≤ n2) (hv : resolvedAddrValid ps n2 ra) :
    resolvedAddrValid ps n1 ra := by
  cases ra with
  | static _ => exact Nat.le_trans (Nat.add_le_add_left hle _) hv
  | rel _ _ _ =>
    rcases hv with ⟨r, h1, h2, h3, h4, h5⟩
    exact ⟨r, h1, h2, h3, h4, by omega⟩

private theorem setMem_agrees_partial {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    {fm' : FastMem} {mt' : BinTree LineTag} {mmaps' : List MmapRegion} {lo' hi' : Nat}
    {m' : Memory}
    (hag : ps.Agrees ρ s)
    (hmmaps_len : mmaps'.length = ps.mmaps.length)
    (hm' : MemAgrees ρ { ps with fs := ps.fs.setMem fm', memTags := mt', mmaps := mmaps',
                                 staticLoEnd := lo', staticHiStart := hi' } m') :
    ({ ps with fs := ps.fs.setMem fm', memTags := mt', mmaps := mmaps',
               staticLoEnd := lo', staticHiStart := hi' }).Agrees ρ (s.setMem m') := by
  have hfs_fields :
      (∀ r, (ps.fs.setMem fm').readReg64 r = ps.fs.readReg64 r) ∧
      (∀ i, (ps.fs.setMem fm').readVReg128 i = ps.fs.readVReg128 i) ∧
      (ps.fs.setMem fm').sp = ps.fs.sp ∧
      (ps.fs.setMem fm').pc = ps.fs.pc ∧
      (ps.fs.setMem fm').pstate = ps.fs.pstate ∧
      (ps.fs.setMem fm').tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.setMem fm').fpsr = ps.fs.fpsr ∧
      (ps.fs.setMem fm').brkStart = ps.fs.brkStart ∧
      (ps.fs.setMem fm').brk = ps.fs.brk ∧
      (ps.fs.setMem fm').physMemAvail = ps.fs.physMemAvail ∧
      (ps.fs.setMem fm').fs = ps.fs.fs ∧
      (ps.fs.setMem fm').exclFails = ps.fs.exclFails ∧
      (ps.fs.setMem fm').trace = ps.fs.trace ∧
      (ps.fs.setMem fm').status = ps.fs.status ∧
      (ps.fs.setMem fm').sigAltStack = ps.fs.sigAltStack := by
    rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    rcases fm' with ⟨_,_,_⟩
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hfs_fields
  exact
    { gprs := fun idx hlt => by dsimp only; rw [h1, hmmaps_len]; exact hag.gprs idx hlt
      vregs := fun idx => by dsimp only; rw [h2, hmmaps_len]; exact hag.vregs idx
      sp := h3.trans hag.sp
      pc := h4.trans hag.pc
      pstate := by dsimp only; rw [h5]; exact hag.pstate
      fpsr := by dsimp only; rw [h7]; exact hag.fpsr
      mem := hm'
      tpidrEl0 := h6.trans hag.tpidrEl0
      brkStart := h8.trans hag.brkStart
      brk := h9.trans hag.brk
      physMemAvail := h10.trans hag.physMemAvail
      fs := by dsimp only; rw [h11]; exact hag.fs
      exclFails := h12.trans hag.exclFails
      trace := h13.trans hag.trace
      status := h14.trans hag.status
      sigAltStack := h15.trans hag.sigAltStack
      sigInv := hag.sigInv }

/-! ## 2. `fcntl`, `close`, `openat` Soundness -/

private theorem fastExecFcntlPartial_sound {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hx0 : regTagLowBytesConc (ps.getGprTag Reg.x0) 4 = true)
    (hx1 : regTagLowBytesConc (ps.getGprTag Reg.x1) 4 = true)
    (hx2 : (ps.fs.readReg32 Reg.x1 == F_SETFD_W32 && ps.getGprTag Reg.x2 != .conc) = false)
    (h : fastExecFcntl ps.fs = some fs') :
    ({ ps with fs := fs' }.setGprTag Reg.x0 .conc).Agrees ρ (execFcntl s) ∧
    s.mem.KeepsFrozen (execFcntl s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execFcntl s).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setGprTag Reg.x0 .conc) ∧
    (execFcntl s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecFcntl at h
  unfold execFcntl withOpenFd
  have hr0 := readReg32_eq_of_low4 hag hx0
  have hr1 := readReg32_eq_of_low4 hag hx1
  rw [hr0, hr1] at h
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact agrees_retX0_all hag hgm (-EBADF)
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    set fd := (s.readReg32 Reg.x0).zeroExtend 64
    cases hfds : s.fs.fds fd with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact agrees_retX0_all hag hgm (-EBADF)
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hget; simp only [hget, ↓reduceIte]; injection h with h; subst h
        exact agrees_retX0_all hag hgm (if desc.cloexec then 1#64 else 0#64)
      · rename_i hget; simp only [hget, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hset; simp only [hset, ↓reduceIte]; injection h with h; subst h
          have hx2c : ps.getGprTag Reg.x2 = .conc := by
            rw [hr1] at hx2
            simp only [hset, Bool.true_and, bne_eq_false_iff_eq] at hx2
            exact hx2
          have hr2 := readReg64_eq_of_conc hag hx2c
          rw [hr2]
          have hfs := agrees_setFs hag (FastFs.setFd_agrees hag.fs fd
            (some { desc with cloexec := (s.readReg64 Reg.x2 &&& 1#64) != 0#64 }))
          exact agrees_retX0_all hfs (guardedStaticMapped_setFs hgm _) 0#64
        · nomatch h

private theorem fastExecClosePartial_sound {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hx0 : regTagLowBytesConc (ps.getGprTag Reg.x0) 4 = true)
    (h : fastExecClose ps.fs = some fs') :
    ({ ps with fs := fs' }.setGprTag Reg.x0 .conc).Agrees ρ (execClose s) ∧
    s.mem.KeepsFrozen (execClose s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execClose s).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setGprTag Reg.x0 .conc) ∧
    (execClose s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecClose at h
  unfold execClose withOpenFd
  rw [readReg32_eq_of_low4 hag hx0] at h
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact agrees_retX0_all hag hgm (-EBADF)
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    set fd := (s.readReg32 Reg.x0).zeroExtend 64
    cases hfds : s.fs.fds fd with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact agrees_retX0_all hag hgm (-EBADF)
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      injection h with h; subst h
      have hfs := agrees_setFs hag (FastFs.setFd_agrees hag.fs fd none)
      exact agrees_retX0_all hfs (guardedStaticMapped_setFs hgm _) 0#64

private theorem fastCheckOpenFlags_agrees_p (flags : BitVec 32) :
    match fastCheckOpenFlags flags, checkOpenFlags flags with
    | none, none => True
    | some fv, some sv => OpenVerdictAgrees fv sv
    | _, _ => False := by
  unfold fastCheckOpenFlags checkOpenFlags
  by_cases hc1 : ((flags &&& ~~~OPENAT_KNOWN_MASK) != 0#32 || (flags &&& 3#32) == 3#32) = true
  · simp only [hc1, ↓reduceIte, OpenVerdictAgrees]
  · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : ((flags &&& O_CREAT_W32) != 0#32 && (flags &&& O_DIRECTORY_W32) != 0#32) = true
    · simp only [hc2, ↓reduceIte, OpenVerdictAgrees]
    · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]

private theorem fastApplyOpenVerdict_partial {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s : State} {fv : FastOpenVerdict} {sv : OpenVerdict}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hv : OpenVerdictAgrees fv sv)
    (h : fastApplyOpenVerdict ps.fs fv = some fs') :
    ({ ps with fs := fs' }.setGprTag Reg.x0 .conc).Agrees ρ (applyOpenVerdict s sv) ∧
    s.mem.KeepsFrozen (applyOpenVerdict s sv).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (applyOpenVerdict s sv).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setGprTag Reg.x0 .conc) ∧
    (applyOpenVerdict s sv).tpidrEl0 = s.tpidrEl0 := by
  cases fv with
  | opened fd1 ffs' cp1 =>
    cases sv with
    | opened fd2 sfs' cp2 =>
      rcases hv with ⟨rfl, hfs, rfl⟩
      cases cp1 with
      | none =>
        injection h with h; subst h
        have h1 := agrees_setFs hag hfs
        have hgm1 := guardedStaticMapped_setFs hgm ffs'
        exact agrees_retX0_all h1 hgm1 fd1
      | some p =>
        injection h with h; subst h
        have h1 := agrees_setFs hag hfs
        have hgm1 := guardedStaticMapped_setFs hgm ffs'
        have h2 := agrees_appendTrace h1 [.fileChanged p]
        have hgm2 := guardedStaticMapped_appendTrace hgm1 [.fileChanged p]
        exact agrees_retX0_all h2 hgm2 fd1
    | _ => nomatch hv
  | errno e1 =>
    cases sv with
    | errno e2 =>
      subst hv; injection h with h; subst h
      exact agrees_retX0_all hag hgm (-e1)
    | _ => nomatch hv
  | trap _ => nomatch h

private theorem fastOpenatPure_agrees_p {ffs : FastFs} {sfs : FsState} (hfs : ffs.Agrees sfs)
    (dfd : BitVec 32) (rawPath : String) (flags mode1 mode2 : BitVec 32)
    (hmode : ((flags &&& O_CREAT_W32) != 0#32) = true → mode1 = mode2) :
    OpenVerdictAgrees (fastOpenatPure ffs dfd rawPath flags mode1)
      (openatPure sfs dfd rawPath flags mode2) := by
  unfold fastOpenatPure openatPure
  have hcf := fastCheckOpenFlags_agrees_p flags
  cases h1 : fastCheckOpenFlags flags <;> cases h2 : checkOpenFlags flags
  · rw [h1, h2] at hcf; dsimp only
    cases resolveCwdPath dfd rawPath with
    | trap _ => exact rfl
    | errno _ =>
      dsimp only; rw [fastAllocFd_eq hfs]; cases sfs.allocFd <;> exact rfl
    | ok segs =>
      dsimp only; rw [fastAllocFd_eq hfs]
      cases sfs.allocFd with
      | none => exact rfl
      | some fd =>
        dsimp only; rw [fastStrictAncestorWalkErrno?_eq hfs rawPath]
        cases strictAncestorWalkErrno? sfs rawPath with
        | some _ => exact rfl
        | none =>
          dsimp only
          by_cases hct : (((flags &&& O_CREAT_W32) != 0#32) && trailingNormSlash rawPath) = true
          · simp only [hct, ↓reduceIte, OpenVerdictAgrees]
          · simp only [Bool.eq_false_iff.mpr hct, Bool.false_eq_true, ↓reduceIte]
            by_cases hnm : (((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX)) = true
            · simp only [hnm, ↓reduceIte, OpenVerdictAgrees]
            · simp only [Bool.eq_false_iff.mpr hnm, Bool.false_eq_true, ↓reduceIte]
              rw [FastFs.getEntry_eq hfs segs]
              cases sfs.getEntry segs with
              | some e =>
                cases e with
                | dir =>
                  dsimp only
                  by_cases hd1 : (((flags &&& O_CREAT_W32) != 0#32) && ((flags &&& O_EXCL_W32) != 0#32) && !trailingNormSlash rawPath) = true
                  · simp only [hd1, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hd1, Bool.false_eq_true, ↓reduceIte]
                    by_cases hd2 : (((if (flags &&& 3#32) == 0#32 then FdAccessMode.rdonly
                        else if (flags &&& 3#32) == 1#32 then FdAccessMode.wronly
                        else FdAccessMode.rdwr) != FdAccessMode.rdonly || ((flags &&& O_TRUNC_W32) != 0#32) ||
                        ((flags &&& O_CREAT_W32) != 0#32))) = true
                    · simp only [hd2, ↓reduceIte, OpenVerdictAgrees]
                    · simp only [Bool.eq_false_iff.mpr hd2, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees hfs fd _, rfl⟩
                | file oldBytes =>
                  dsimp only
                  by_cases hf2 : (trailingDir rawPath || ((flags &&& O_DIRECTORY_W32) != 0#32)) = true
                  · simp only [hf2, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte]
                    by_cases hf3 : (((flags &&& O_CREAT_W32) != 0#32) && ((flags &&& O_EXCL_W32) != 0#32)) = true
                    · simp only [hf3, ↓reduceIte, OpenVerdictAgrees]
                    · simp only [Bool.eq_false_iff.mpr hf3, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs segs _) fd _, rfl⟩
              | none =>
                dsimp only
                by_cases hcr : ((flags &&& O_CREAT_W32) != 0#32) = true
                · have hmeq := hmode hcr
                  subst hmeq
                  simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases hmd : ((mode1 &&& O_CREAT_OWNER_RW_MASK) != O_CREAT_OWNER_RW_MASK) = true
                  · simp only [hmd, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hmd, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs segs _) fd _, rfl⟩
                · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte, OpenVerdictAgrees]
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; exact hcf

private theorem baseValid_of_valid1 {ps : PartialFastState} {ra : ResolvedAddr} :
    resolvedAddrValid ps 1 ra →
    match ra with
    | .static a => a.toNat < USER_VA_LIMIT
    | .rel id sz off => ∃ r ∈ ps.mmaps, r.id = id ∧ r.size = sz ∧ r.active = true ∧ off.toNat ≤ sz := by
  cases ra with
  | static a => intro hv; simp only [resolvedAddrValid] at hv; omega
  | rel id sz off =>
    intro hv; rcases hv with ⟨r, h1, h2, h3, h4, h5⟩
    exact ⟨r, h1, h2, h3, h4, by omega⟩

private theorem fastExecOpenatPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecOpenatPartial ps = some ps') :
    ps'.Agrees ρ (execOpenat s) ∧
    s.mem.KeepsFrozen (execOpenat s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execOpenat s).mem ∧
    GuardedStaticMapped ps' ∧
    (execOpenat s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecOpenatPartial at h
  unfold execOpenat
  dsimp only
  by_cases hc02 : (regTagLowBytesConc (ps.getGprTag Reg.x0) 4 &&
      regTagLowBytesConc (ps.getGprTag Reg.x2) 4) = true
  · simp only [hc02, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hc02
    have hr0 := readReg32_eq_of_low4 hag hc02.1
    have hr2 := readReg32_eq_of_low4 hag hc02.2
    rw [hr0, hr2] at h
    by_cases hc3 : (((s.readReg32 Reg.x2 &&& O_CREAT_W32) != 0#32) &&
        !regTagLowBytesConc (ps.getGprTag Reg.x3) 4) = true
    · simp only [hc3, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hc3, Bool.false_eq_true, ↓reduceIte] at h
      have hmode : ((s.readReg32 Reg.x2 &&& O_CREAT_W32) != 0#32) = true →
          ps.fs.readReg32 Reg.x3 = s.readReg32 Reg.x3 := by
        intro hcr
        have hc3f := Bool.eq_false_iff.mpr hc3
        simp only [hcr, Bool.true_and, Bool.not_eq_false'] at hc3f
        exact readReg32_eq_of_low4 hag hc3f
      have hcf := fastCheckOpenFlags_agrees_p (s.readReg32 Reg.x2)
      cases h1 : fastCheckOpenFlags (s.readReg32 Reg.x2) <;>
        cases h2 : checkOpenFlags (s.readReg32 Reg.x2)
      · rw [h1, h2] at hcf; rw [h1] at h; dsimp only at h ⊢
        cases hres : ps.resolvePtr Reg.x1 1 with
        | none => rw [hres] at h; nomatch h
        | some ra =>
          rw [hres] at h; dsimp only at h
          obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
          cases hcs : readCStringAuxPartial ps ra 0 PATH_MAX [] with
          | none => rw [hcs] at h; nomatch h
          | some res =>
            rw [hcs] at h
            have hcs_eq := readCStringAuxPartial_sound hag.mem (baseValid_of_valid1 hv) PATH_MAX 0 [] res hcs
            simp only [BitVec.add_zero] at hcs_eq
            rw [hreal] at hcs_eq
            unfold readCString
            rw [hcs_eq]
            cases res with
            | trap _ => nomatch h
            | errno err =>
              dsimp only at h ⊢
              rw [fastAllocFd_eq hag.fs] at h
              cases hal : s.fs.allocFd with
              | none =>
                rw [hal] at h; dsimp only at h ⊢; injection h with h; subst h
                exact agrees_retX0_all hag hgm (-EMFILE)
              | some fd =>
                rw [hal] at h; dsimp only at h ⊢; injection h with h; subst h
                exact agrees_retX0_all hag hgm (-err)
            | ok rawPath =>
              dsimp only at h ⊢
              cases hap : fastApplyOpenVerdict ps.fs
                  (fastOpenatPure ps.fs.fs (s.readReg32 Reg.x0) rawPath (s.readReg32 Reg.x2)
                    (ps.fs.readReg32 Reg.x3)) with
              | none => rw [hap] at h; nomatch h
              | some fs' =>
                rw [hap] at h; injection h with h; subst h
                exact fastApplyOpenVerdict_partial hag hgm
                  (fastOpenatPure_agrees_p hag.fs _ _ _ _ _ hmode) hap
      · rw [h1, h2] at hcf; nomatch hcf
      · rw [h1, h2] at hcf; nomatch hcf
      · rw [h1, h2] at hcf; rw [h1] at h; dsimp only at h ⊢
        cases hap : fastApplyOpenVerdict ps.fs _ with
        | none => rw [hap] at h; nomatch h
        | some fs' =>
          rw [hap] at h; injection h with h; subst h
          exact fastApplyOpenVerdict_partial hag hgm hcf hap
  · simp only [Bool.eq_false_iff.mpr hc02, Bool.not_false, ↓reduceIte] at h; nomatch h

/-! ## 3. `read`, `write`, `fstat`, `futex` Soundness -/

private theorem fastExecReadPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecReadPartial ps = some ps') :
    ps'.Agrees ρ (execRead s) ∧
    s.mem.KeepsFrozen (execRead s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execRead s).mem ∧
    GuardedStaticMapped ps' ∧
    (execRead s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecReadPartial at h
  unfold execRead execReadCommon
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hc02 : (regTagLowBytesConc (ps.getGprTag Reg.x0) 4 && ps.getGprTag Reg.x2 == .conc) = true
  · simp only [hc02, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc02
    have hr0 := readReg32_eq_of_low4 hag hc02.1
    have hr2 := readReg64_eq_of_conc hag hc02.2
    rw [hr0, hr2] at h
    split at h
    · rename_i hneg; simp only [hneg, ↓reduceIte]; injection h with h; subst h
      exact agrees_retX0_all hag hgm (-EBADF)
    · rename_i hneg; simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      rw [FastFs.getFd_eq hag.fs] at h
      set fd := (s.readReg32 Reg.x0).zeroExtend 64
      cases hfds : s.fs.fds fd with
      | none =>
        rw [hfds] at h; dsimp only at h ⊢
        split at h; · nomatch h
        rename_i hge; simp only [hge, ↓reduceIte]; injection h with h; subst h
        exact agrees_retX0_all hag hgm (-EBADF)
      | some desc =>
        rw [hfds] at h; dsimp only at h ⊢
        by_cases hdir : (desc.kind == .localDir) = true
        · simp only [hdir, ↓reduceIte] at h ⊢
          by_cases hcr : (!desc.accMode.canRead) = true
          · simp only [hcr, ↓reduceIte] at h ⊢; injection h with h; subst h
            exact agrees_retX0_all hag hgm (-EBADF)
          · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hres : ps.resolvePtr Reg.x1 (s.readReg64 Reg.x2).toNat with
            | some ra =>
              rw [hres] at h; dsimp only at h
              obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
              have hle := resolved_realEa_bound hag.mem hv
              rw [hreal] at hle
              have hnotgt : ¬ ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT) := by
                omega
              simp only [hnotgt, ↓reduceIte]
              by_cases hlfs : decide (desc.offset + (s.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE) = true
              · simp only [hlfs, ↓reduceIte] at h ⊢; injection h with h; subst h
                exact agrees_retX0_all hag hgm (-EINVAL)
              · simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
                injection h with h; subst h
                exact agrees_retX0_all hag hgm (-EISDIR)
            | none =>
              rw [hres] at h; dsimp only at h
              by_cases hgt : (ps.getGprTag Reg.x1 == .conc &&
                  decide ((ps.fs.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT)) = true
              · simp only [hgt, ↓reduceIte] at h; injection h with h; subst h
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgt
                rw [readReg64_eq_of_conc hag hgt.1] at hgt
                simp only [hgt.2, ↓reduceIte]
                exact agrees_retX0_all hag hgm EFAULT_RET
              · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hk : (!(desc.kind == .localFile || desc.kind == .stdio)) = true
          · simp only [hk, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hcr : (!desc.accMode.canRead) = true
            · simp only [hcr, ↓reduceIte] at h ⊢; injection h with h; subst h
              exact agrees_retX0_all hag hgm (-EBADF)
            · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hres : ps.resolvePtr Reg.x1 (s.readReg64 Reg.x2).toNat with
              | none =>
                rw [hres] at h; dsimp only at h
                by_cases hgt : (ps.getGprTag Reg.x1 == .conc &&
                    decide ((ps.fs.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT)) = true
                · simp only [hgt, ↓reduceIte] at h; injection h with h; subst h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgt
                  rw [readReg64_eq_of_conc hag hgt.1] at hgt
                  simp only [hgt.2]
                  exact agrees_retX0_all hag hgm EFAULT_RET
                · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
              | some ra =>
                rw [hres] at h; dsimp only at h
                obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
                have hle := resolved_realEa_bound hag.mem hv
                rw [hreal] at hle
                have hnotgt : ¬ ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT) := by
                  omega
                simp only [hnotgt]
                by_cases hlfs : (desc.kind == .localFile &&
                    decide (desc.offset + (s.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE)) = true
                · simp only [hlfs, ↓reduceIte] at h ⊢; injection h with h; subst h
                  exact agrees_retX0_all hag hgm (-EINVAL)
                · simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  rw [fastFdBytes_eq hag.fs desc] at h
                  set count' := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
                  set chunk := ((s.fs.fdBytes desc).drop desc.offset).take count'
                  have hchunk_le : chunk.length ≤ (s.readReg64 Reg.x2).toNat := by
                    dsimp only [chunk, count']
                    have h1 : (((s.fs.fdBytes desc).drop desc.offset).take
                        (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length ≤
                        min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT := List.length_take_le _ _
                    omega
                  have hv_ch := resolvedAddrValid_mono hchunk_le hv
                  by_cases hcw : ps.fs.mem.canWrite ra.shadowEa chunk.length = true
                  · simp only [hcw, ↓reduceIte] at h
                    by_cases hgd : resolvedOverlapsGuarded ps ra chunk.length = true
                    · simp only [hgd, ↓reduceIte] at h; nomatch h
                    · have hgdF : resolvedOverlapsGuarded ps ra chunk.length = false :=
                        Bool.eq_false_iff.mpr hgd
                      simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
                      injection h with h; subst h
                      have hcw_m : s.mem.canWrite (s.readReg64 Reg.x1) chunk.length = true := by
                        rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv_ch hcw
                      simp only [hcw_m, ↓reduceIte]
                      obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                        resolved_writeBytes_memAgrees hag.mem hgm chunk hv_ch hcw hgdF
                      rw [hreal] at hm1 hkf1 hgp1
                      set ps1 : PartialFastState :=
                        { ps with fs := ps.fs.setMem (ps.fs.mem.writeBytes ra.shadowEa chunk),
                                  memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat chunk.length }
                      have hag1 : ps1.Agrees ρ (s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) chunk)) :=
                        setMem_agrees_partial (lo' := ps.staticLoEnd) (hi' := ps.staticHiStart) hag rfl hm1
                      have hfs1 : ps1.fs.fs = ps.fs.fs := setMem_fs' _ _
                      have hfd_ag : (ps1.fs.fs.setFd fd
                          (some { desc with offset := desc.offset + chunk.length })).Agrees
                          (s.fs.setFd fd (some { desc with offset := desc.offset + chunk.length })) := by
                        rw [hfs1]
                        exact FastFs.setFd_agrees hag.fs fd
                          (some { desc with offset := desc.offset + chunk.length })
                      have hag2 := agrees_setFs hag1 hfd_ag
                      obtain ⟨hag3, _, _, hgm3, _⟩ :=
                        agrees_retX0_all hag2 (guardedStaticMapped_setFs hgm1 _) (BitVec.ofNat 64 chunk.length)
                      exact ⟨hag3, hkf1, hgp1, hgm3, rfl⟩
                  · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte] at h
                    have hchunk_pos : 0 < chunk.length := by
                      cases hlen : chunk.length with
                      | zero =>
                        exfalso; apply hcw
                        have hag0 := fastMem_agrees_toMemory ps.fs.mem
                        rw [FastMem.canWrite_eq hag0, hlen]; rfl
                      | succ _ => omega
                    by_cases hcw1 : (!ps.fs.mem.canWrite ra.shadowEa 1) = true
                    · simp only [hcw1, ↓reduceIte] at h
                      have hcw1F : ps.fs.mem.canWrite ra.shadowEa 1 = false := by
                        cases h0 : ps.fs.mem.canWrite ra.shadowEa 1 with
                        | false => rfl
                        | true => rw [h0] at hcw1; cases hcw1
                      have hsafe : IsStaticSafe ps ra := by
                        cases ra with
                        | static a =>
                          dsimp only [IsStaticSafe] at h ⊢
                          by_cases hs : staticUnmappedSafe ps a = true
                          · exact hs
                          · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at h
                            nomatch h
                        | rel _ _ _ => trivial
                      have hcw1_m : s.mem.canWrite (s.readReg64 Reg.x1) 1 = false := by
                        rw [← hreal, resolved_canWrite1_eq_safe hag.mem hv (by omega) hsafe, hcw1F]
                      have hcw_m : s.mem.canWrite (s.readReg64 Reg.x1) chunk.length = false :=
                        canWrite_false_of_byte0 hchunk_pos hcw1_m
                      simp only [hcw_m, hcw1_m, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                      cases ra with
                      | static a =>
                        dsimp only [IsStaticSafe] at h hsafe
                        simp only [hsafe, ↓reduceIte] at h; injection h with h; subst h
                        exact agrees_retX0_all hag hgm EFAULT_RET
                      | rel _ _ _ =>
                        dsimp only at h; injection h with h; subst h
                        exact agrees_retX0_all hag hgm EFAULT_RET
                    · simp only [Bool.eq_false_iff.mpr hcw1, Bool.false_eq_true, ↓reduceIte] at h
                      nomatch h
  · simp only [Bool.eq_false_iff.mpr hc02, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem fastExecWritePartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecWritePartial ps = some ps') :
    ps'.Agrees ρ (execWrite s) ∧
    s.mem.KeepsFrozen (execWrite s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execWrite s).mem ∧
    GuardedStaticMapped ps' ∧
    (execWrite s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecWritePartial at h
  unfold execWrite
  by_cases hc02 : (regTagLowBytesConc (ps.getGprTag Reg.x0) 4 && ps.getGprTag Reg.x2 == .conc) = true
  · simp only [hc02, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc02
    have hr0 := readReg32_eq_of_low4 hag hc02.1
    have hr2 := readReg64_eq_of_conc hag hc02.2
    rw [hr0, hr2] at h
    dsimp only at h ⊢
    set rawFd := s.readReg32 Reg.x0
    set count := s.readReg64 Reg.x2
    by_cases hneg : rawFd.slt 0#32 = true
    · simp only [hneg, ↓reduceIte] at h ⊢; injection h with h; subst h
      exact agrees_retX0_all hag hgm (-EBADF)
    · simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set fd32 := rawFd.zeroExtend 64
      by_cases hstd : (fd32 == 1#64 || fd32 == 2#64) = true
      · simp only [hstd, ↓reduceIte] at h ⊢
        cases hres : ps.resolvePtr Reg.x1 count.toNat with
        | none =>
          rw [hres] at h; dsimp only at h
          by_cases hgt : (ps.getGprTag Reg.x1 == .conc &&
              decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT)) = true
          · simp only [hgt, ↓reduceIte] at h; injection h with h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgt
            rw [readReg64_eq_of_conc hag hgt.1] at hgt
            simp only [decide_eq_true hgt.2, ↓reduceIte]
            exact agrees_retX0_all hag hgm EFAULT_RET
          · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
        | some ra =>
          rw [hres] at h; dsimp only at h
          obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
          have hle := resolved_realEa_bound hag.mem hv
          rw [hreal] at hle
          have hnotgt : ¬ ((s.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) := by omega
          simp only [decide_eq_false hnotgt, Bool.false_eq_true, ↓reduceIte]
          by_cases hc0 : (count == 0#64) = true
          · simp only [hc0, ↓reduceIte] at h ⊢; injection h with h; subst h
            exact agrees_retX0_all hag hgm 0#64
          · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hc_pos : 0 < count.toNat := by
              have hne : count ≠ 0#64 := fun he => hc0 (beq_iff_eq.mpr he)
              cases hn : count.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq hn) hne
              | succ _ => omega
            set count' := min count.toNat MAX_RW_COUNT
            have hc'_pos : 0 < count' := by
              dsimp only [count']; unfold MAX_RW_COUNT; omega
            have hv' := resolvedAddrValid_mono (Nat.min_le_left count.toNat MAX_RW_COUNT) hv
            by_cases hcr : ps.fs.mem.canRead ra.shadowEa count' = true
            · simp only [hcr, ↓reduceIte] at h
              by_cases hconc : memRangeAllConc ps.memTags ra.shadowEa count' = true
              · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                injection h with h; subst h
                have hcr_m : s.mem.canRead (s.readReg64 Reg.x1) count' = true := by
                  rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv' hcr
                have hrb := resolved_readBytes_eq hag.mem hv' hcr hconc
                rw [hreal] at hrb
                simp only [hcr_m, ↓reduceIte]
                rw [hrb]
                have hag1 := agrees_appendTrace hag
                  (TraceEvent.ofBytes (OutputStream.ofFd fd32) (s.mem.readBytes (s.readReg64 Reg.x1) count'))
                exact agrees_retX0_all hag1 (guardedStaticMapped_appendTrace hgm _) (BitVec.ofNat 64 count')
              · simp only [Bool.eq_false_iff.mpr hconc, Bool.not_false, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hp1 : (!ps.fs.mem.allPerm (·.r) ra.shadowEa 1) = true
              · simp only [hp1, ↓reduceIte] at h
                have hp1F : ps.fs.mem.allPerm (·.r) ra.shadowEa 1 = false := by
                  cases h0 : ps.fs.mem.allPerm (·.r) ra.shadowEa 1 with
                  | false => rfl
                  | true => rw [h0] at hp1; cases hp1
                have hsafe : IsStaticSafe ps ra := by
                  cases ra with
                  | static a =>
                    dsimp only [IsStaticSafe] at h ⊢
                    by_cases hs : staticUnmappedSafe ps a = true
                    · exact hs
                    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
                  | rel _ _ _ => trivial
                have hp1_m : s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 1 = false := by
                  rw [← hreal, resolved_allPermR1_eq_safe hag.mem hv hc_pos hsafe, hp1F]
                have hcr_m : s.mem.canRead (s.readReg64 Reg.x1) count' = false :=
                  canRead_false_of_not_r0 hc'_pos hp1_m
                simp only [hcr_m, hp1_m, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                cases ra with
                | static a =>
                  dsimp only [IsStaticSafe] at h hsafe
                  simp only [hsafe, ↓reduceIte] at h; injection h with h; subst h
                  exact agrees_retX0_all hag hgm EFAULT_RET
                | rel _ _ _ =>
                  dsimp only at h; injection h with h; subst h
                  exact agrees_retX0_all hag hgm EFAULT_RET
              · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr hstd, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [FastFs.getFd_eq hag.fs] at h
        cases hfds : s.fs.fds fd32 with
        | none =>
          rw [hfds] at h; dsimp only at h ⊢
          split at h; · nomatch h
          rename_i hge; simp only [hge, ↓reduceIte]; injection h with h; subst h
          exact agrees_retX0_all hag hgm (-EBADF)
        | some desc =>
          rw [hfds] at h; dsimp only at h ⊢
          by_cases hdir : (desc.kind == .localDir) = true
          · simp only [hdir, ↓reduceIte] at h ⊢; injection h with h; subst h
            exact agrees_retX0_all hag hgm (-EBADF)
          · simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hk : (desc.kind != .localFile) = true
            · simp only [hk, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hcw_acc : (!desc.accMode.canWrite) = true
              · simp only [hcw_acc, ↓reduceIte] at h ⊢; injection h with h; subst h
                exact agrees_retX0_all hag hgm (-EBADF)
              · simp only [Bool.eq_false_iff.mpr hcw_acc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hres : ps.resolvePtr Reg.x1 count.toNat with
                | none =>
                  rw [hres] at h; dsimp only at h
                  by_cases hgt : (ps.getGprTag Reg.x1 == .conc &&
                      decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT)) = true
                  · simp only [hgt, ↓reduceIte] at h; injection h with h; subst h
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgt
                    rw [readReg64_eq_of_conc hag hgt.1] at hgt
                    simp only [decide_eq_true hgt.2, ↓reduceIte]
                    exact agrees_retX0_all hag hgm EFAULT_RET
                  · simp only [Bool.eq_false_iff.mpr hgt, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
                | some ra =>
                  rw [hres] at h; dsimp only at h
                  obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
                  have hle := resolved_realEa_bound hag.mem hv
                  rw [hreal] at hle
                  have hnotgt : ¬ ((s.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) := by omega
                  simp only [decide_eq_false hnotgt, Bool.false_eq_true, ↓reduceIte]
                  by_cases hlfs : desc.offset + count.toNat > MAX_LFS_FILESIZE
                  · simp only [decide_eq_true hlfs, ↓reduceIte] at h
                    simp only [hlfs, ↓reduceIte]
                    injection h with h; subst h
                    exact agrees_retX0_all hag hgm (-EINVAL)
                  · simp only [decide_eq_false hlfs, Bool.false_eq_true, ↓reduceIte] at h
                    simp only [hlfs, ↓reduceIte]
                    by_cases hc0 : (count == 0#64) = true
                    · simp only [hc0, ↓reduceIte] at h ⊢; injection h with h; subst h
                      exact agrees_retX0_all hag hgm 0#64
                    · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      have hc_pos : 0 < count.toNat := by
                        have hne : count ≠ 0#64 := fun he => hc0 (beq_iff_eq.mpr he)
                        cases hn : count.toNat with
                        | zero => exact absurd (BitVec.eq_of_toNat_eq hn) hne
                        | succ _ => omega
                      set count' := min count.toNat MAX_RW_COUNT
                      have hc'_pos : 0 < count' := by
                        dsimp only [count']; unfold MAX_RW_COUNT; omega
                      have hv' := resolvedAddrValid_mono (Nat.min_le_left count.toNat MAX_RW_COUNT) hv
                      rw [fastFileBytes_eq hag.fs desc.path, fastWritePos_eq hag.fs desc] at h
                      set pos := s.fs.writePos desc
                      by_cases hpos_lfs : pos + count' > MAX_LFS_FILESIZE
                      · simp only [decide_eq_true hpos_lfs, Bool.true_or, ↓reduceIte] at h; nomatch h
                      · simp only [decide_eq_false hpos_lfs, Bool.false_or] at h
                        simp only [hpos_lfs, ↓reduceIte]
                        by_cases hpos_safe : decide (pos + count' > FS_SAFE_MAX_FILESIZE) = true
                        · simp only [hpos_safe, ↓reduceIte] at h; nomatch h
                        · simp only [Bool.eq_false_iff.mpr hpos_safe, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          by_cases hcr : ps.fs.mem.canRead ra.shadowEa count' = true
                          · simp only [hcr, ↓reduceIte] at h
                            by_cases hconc : memRangeAllConc ps.memTags ra.shadowEa count' = true
                            · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                              injection h with h; subst h
                              have hcr_m : s.mem.canRead (s.readReg64 Reg.x1) count' = true := by
                                rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv' hcr
                              have hrb := resolved_readBytes_eq hag.mem hv' hcr hconc
                              rw [hreal] at hrb
                              simp only [hcr_m, ↓reduceIte]
                              rw [hrb]
                              set data := s.mem.readBytes (s.readReg64 Reg.x1) count'
                              set newBytes := writeFileBytes (s.fs.fileBytes desc.path) pos data
                              have hag1 := agrees_setFs hag
                                (FastFs.setFd_agrees
                                  (FastFs.setFile_agrees hag.fs desc.path (some (.file newBytes)))
                                  fd32 (some { desc with offset := pos + count' }))
                              have hag2 := agrees_appendTrace hag1
                                (TraceEvent.ofBytes (OutputStream.ofFd fd32) data)
                              exact agrees_retX0_all hag2
                                (guardedStaticMapped_appendTrace (guardedStaticMapped_setFs hgm _) _)
                                (BitVec.ofNat 64 count')
                            · simp only [Bool.eq_false_iff.mpr hconc, Bool.not_false, ↓reduceIte] at h
                              nomatch h
                          · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases hp1 : (!ps.fs.mem.allPerm (·.r) ra.shadowEa 1) = true
                            · simp only [hp1, ↓reduceIte] at h
                              have hp1F : ps.fs.mem.allPerm (·.r) ra.shadowEa 1 = false := by
                                cases h0 : ps.fs.mem.allPerm (·.r) ra.shadowEa 1 with
                                | false => rfl
                                | true => rw [h0] at hp1; cases hp1
                              have hsafe : IsStaticSafe ps ra := by
                                cases ra with
                                | static a =>
                                  dsimp only [IsStaticSafe] at h ⊢
                                  by_cases hs : staticUnmappedSafe ps a = true
                                  · exact hs
                                  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at h
                                    nomatch h
                                | rel _ _ _ => trivial
                              have hp1_m : s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 1 = false := by
                                rw [← hreal, resolved_allPermR1_eq_safe hag.mem hv hc_pos hsafe, hp1F]
                              have hcr_m : s.mem.canRead (s.readReg64 Reg.x1) count' = false :=
                                canRead_false_of_not_r0 hc'_pos hp1_m
                              simp only [hcr_m, hp1_m, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                              cases ra with
                              | static a =>
                                dsimp only [IsStaticSafe] at h hsafe
                                simp only [hsafe, ↓reduceIte] at h; injection h with h; subst h
                                exact agrees_retX0_all hag hgm EFAULT_RET
                              | rel _ _ _ =>
                                dsimp only at h; injection h with h; subst h
                                exact agrees_retX0_all hag hgm EFAULT_RET
                            · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte] at h
                              nomatch h
  · simp only [Bool.eq_false_iff.mpr hc02, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem fastExecFstatPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecFstatPartial ps = some ps') :
    ps'.Agrees ρ (execFstat s) ∧
    s.mem.KeepsFrozen (execFstat s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execFstat s).mem ∧
    GuardedStaticMapped ps' ∧
    (execFstat s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecFstatPartial at h
  unfold execFstat withOpenFd
  by_cases hc0 : regTagLowBytesConc (ps.getGprTag Reg.x0) 4 = true
  · simp only [hc0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [readReg32_eq_of_low4 hag hc0] at h
    dsimp only at h ⊢
    split at h
    · rename_i hneg; simp only [hneg, ↓reduceIte]; injection h with h; subst h
      exact agrees_retX0_all hag hgm (-EBADF)
    · rename_i hneg; simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      rw [FastFs.getFd_eq hag.fs] at h
      cases hfds : s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) with
      | none =>
        rw [hfds] at h; dsimp only at h ⊢
        split at h; · nomatch h
        rename_i hge; simp only [hge, ↓reduceIte]; injection h with h; subst h
        exact agrees_retX0_all hag hgm (-EBADF)
      | some desc =>
        rw [hfds] at h; dsimp only at h ⊢
        split at h; · nomatch h
        rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rw [FastFs.files_eq hag.fs desc.path] at h
        cases hres : ps.resolvePtr Reg.x1 128 with
        | none => rw [hres] at h; nomatch h
        | some ra =>
          rw [hres] at h; dsimp only at h
          obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
          by_cases hcw : ps.fs.mem.canWrite ra.shadowEa 128 = true
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgd : resolvedOverlapsGuarded ps ra 128 = true
            · simp only [hgd, ↓reduceIte] at h; nomatch h
            · have hgdF : resolvedOverlapsGuarded ps ra 128 = false := Bool.eq_false_iff.mpr hgd
              simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
              injection h with h; subst h
              have hcw_m : s.mem.canWrite (s.readReg64 Reg.x1) 128 = true := by
                rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
              simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              set entry := if desc.kind == .localDir then FsEntry.dir
                else (s.fs.files desc.path).getD (.file [])
              have hbs_len : (encodeLinuxStat entry).length = 128 := by
                dsimp only [entry]
                rcases desc.kind == .localDir <;>
                  (rcases (s.fs.files desc.path).getD (.file []) with _ | _ <;> rfl)
              generalize encodeLinuxStat entry = bs at hbs_len ⊢
              obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                resolved_writeBytes_memAgrees hag.mem hgm bs
                  (hbs_len.symm ▸ hv) (hbs_len.symm ▸ hcw) (hbs_len.symm ▸ hgdF)
              rw [hreal] at hm1 hkf1 hgp1
              rw [hbs_len] at hm1 hgm1
              have hag1 := setMem_agrees_partial (lo' := ps.staticLoEnd)
                (hi' := ps.staticHiStart) hag rfl hm1
              obtain ⟨hag2, _, _, hgm2, _⟩ := agrees_retX0_all hag1 hgm1 0#64
              exact ⟨hag2, hkf1, hgp1, hgm2, rfl⟩
          · have hcwF : ps.fs.mem.canWrite ra.shadowEa 128 = false := Bool.eq_false_iff.mpr hcw
            simp only [hcwF, Bool.not_false, ↓reduceIte] at h
            by_cases hno : ps.noActiveMmaps = true
            · simp only [hno, ↓reduceIte] at h; injection h with h; subst h
              obtain ⟨a, rfl, halim⟩ := resolved_static_of_noActiveMmaps hno hv
              dsimp only [ResolvedAddr.realEa] at hreal; dsimp only [ResolvedAddr.shadowEa] at hcwF
              have hcw_m : s.mem.canWrite (s.readReg64 Reg.x1) 128 = false := by
                rw [← hreal, ← noActiveMmaps_canWrite_eq hag.mem hno halim, hcwF]
              simp only [hcw_m, Bool.not_false, ↓reduceIte]
              exact agrees_retX0_all hag hgm EFAULT_RET
            · simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hc0, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem fastExecFutexPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecFutexPartial ps = some ps') :
    ps'.Agrees ρ (execFutex s) ∧
    s.mem.KeepsFrozen (execFutex s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execFutex s).mem ∧
    GuardedStaticMapped ps' ∧
    (execFutex s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecFutexPartial at h
  unfold execFutex
  by_cases hc1 : regTagLowBytesConc (ps.getGprTag Reg.x1) 4 = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [readReg32_eq_of_low4 hag hc1] at h
    dsimp only at h ⊢
    by_cases hwake : ((s.readReg32 Reg.x1 &&& 0xffffff7f#32) != FUTEX_WAKE) = true
    · simp only [hwake, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hwake, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hres : ps.resolvePtr Reg.x0 4 with
      | some ra =>
        rw [hres] at h; dsimp only at h
        obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
        have hmod := resolved_shadow_mod4_eq hag.mem hv
        have hle := resolved_realEa_bound hag.mem hv
        rw [hreal] at hmod hle
        rw [hmod] at h
        by_cases hal : ((s.readReg64 Reg.x0).toNat % 4 != 0) = true
        · simp only [hal, ↓reduceIte] at h ⊢; injection h with h; subst h
          exact agrees_retX0_all hag hgm (-EINVAL)
        · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [decide_eq_true hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hpriv_cw : ((s.readReg32 Reg.x1 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
              ps.fs.mem.canWrite ra.shadowEa 4) = true
          · simp only [hpriv_cw, ↓reduceIte] at h; injection h with h; subst h
            have hpriv_cw_m : ((s.readReg32 Reg.x1 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
                s.mem.canWrite (s.readReg64 Reg.x0) 4) = true := by
              simp only [Bool.or_eq_true] at hpriv_cw ⊢
              rcases hpriv_cw with hL | hR
              · exact Or.inl hL
              · rw [← hreal]; exact Or.inr (resolved_canWrite_of_shadow hag.mem hv hR)
            simp only [hpriv_cw_m, ↓reduceIte]
            exact agrees_retX0_all hag hgm 0#64
          · simp only [Bool.eq_false_iff.mpr hpriv_cw, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hrf : (!ps.fs.mem.allPerm (·.r) ra.shadowEa 4 && ps.noActiveMmaps) = true
            · simp only [hrf, ↓reduceIte] at h; injection h with h; subst h
              simp only [Bool.and_eq_true] at hrf
              obtain ⟨a, rfl, halim⟩ := resolved_static_of_noActiveMmaps hrf.2 hv
              dsimp only [ResolvedAddr.realEa] at hreal; dsimp only [ResolvedAddr.shadowEa] at hpriv_cw hrf
              have hcw_eq := noActiveMmaps_canWrite_eq hag.mem hrf.2 halim
              have hap_eq := noActiveMmaps_allPerm_eq hag.mem hrf.2 (·.r) 4 a halim
              rw [hreal] at hpriv_cw hrf hcw_eq hap_eq
              rw [hcw_eq] at hpriv_cw
              rw [hap_eq] at hrf
              simp only [Bool.eq_false_iff.mpr hpriv_cw, Bool.false_eq_true, hrf.1, ↓reduceIte]
              exact agrees_retX0_all hag hgm EFAULT_RET
            · simp only [Bool.eq_false_iff.mpr hrf, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      | none =>
        rw [hres] at h; dsimp only at h
        by_cases hcn : (ps.getGprTag Reg.x0 == .conc && ps.noActiveMmaps) = true
        · simp only [hcn, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcn
          have hx0_eq := readReg64_eq_of_conc hag hcn.1
          have hnotle : ¬ ((s.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT) := by
            unfold resolvePtr resolvePtrVal at hres
            rw [hcn.1] at hres; dsimp only at hres
            by_cases hle : (ps.fs.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT
            · simp only [decide_eq_true hle, ↓reduceIte] at hres; cases hres
            · rw [hx0_eq] at hle; exact hle
          cases hff : fastExecFutex ps.fs with
          | none => rw [hff] at h; nomatch h
          | some fs' =>
            rw [hff] at h; injection h with h; subst h
            unfold fastExecFutex at hff
            rw [hx0_eq, readReg32_eq_of_low4 hag hc1] at hff
            simp only [Bool.eq_false_iff.mpr hwake, Bool.false_eq_true, ↓reduceIte] at hff
            by_cases hal : ((s.readReg64 Reg.x0).toNat % 4 != 0) = true
            · simp only [hal, ↓reduceIte] at hff ⊢; injection hff with hff; subst hff
              exact agrees_retX0_all hag hgm (-EINVAL)
            · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at hff ⊢
              simp only [decide_eq_false hnotle, Bool.not_false, ↓reduceIte] at hff ⊢
              injection hff with hff; subst hff
              exact agrees_retX0_all hag hgm EFAULT_RET
        · simp only [Bool.eq_false_iff.mpr hcn, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hc1, Bool.not_false, ↓reduceIte] at h; nomatch h

/-! ## 4. Virtual-Memory Syscalls: `brk`, `munmap`, `mprotect`, `mmap` -/

private theorem fastExecBrkPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecBrkPartial ps = some ps') :
    ps'.Agrees ρ (execBrk s) ∧
    s.mem.KeepsFrozen (execBrk s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execBrk s).mem ∧
    GuardedStaticMapped ps' ∧
    (execBrk s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecBrkPartial at h
  unfold execBrk
  by_cases hc0 : (ps.getGprTag Reg.x0 != .conc) = true
  · simp only [hc0, ↓reduceIte] at h; nomatch h
  · have hc0' : ps.getGprTag Reg.x0 = .conc := by
      have := Bool.eq_false_iff.mpr hc0; simp only [bne_eq_false_iff_eq] at this; exact this
    simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
    rw [readReg64_eq_of_conc hag hc0', hag.brkStart, hag.brk, hag.physMemAvail] at h
    set addr := s.readReg64 Reg.x0
    by_cases hq : (addr == 0#64 || addr.ult s.brkStart) = true
    · simp only [hq, ↓reduceIte] at h ⊢; injection h with h; subst h
      exact agrees_retX0_all hag hgm s.brk
    · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set oldPage := Arm64.pageAlignUp s.brk.toNat
      set newPage := Arm64.pageAlignUp addr.toNat
      by_cases hsame : (newPage == oldPage) = true
      · simp only [hsame, ↓reduceIte] at h ⊢; injection h with h; subst h
        have h1 := agrees_setBrk hag addr
        have hgm1 := guardedStaticMapped_setBrk hgm addr
        exact agrees_retX0_all h1 hgm1 addr
      · simp only [Bool.eq_false_iff.mpr hsame, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hno : (!ps.noActiveMmaps) = true
        · simp only [hno, ↓reduceIte] at h; nomatch h
        · have hnoT : ps.noActiveMmaps = true := by
            have := Bool.eq_false_iff.mpr hno; simp only [Bool.not_eq_false'] at this; exact this
          simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsh : newPage < oldPage
          · simp only [decide_eq_true hsh, ↓reduceIte] at h
            simp only [hsh, ↓reduceIte]
            by_cases hlim : (!decide (oldPage ≤ USER_VA_LIMIT)) = true
            · simp only [hlim, ↓reduceIte] at h; nomatch h
            · have holdLim : oldPage ≤ USER_VA_LIMIT := by
                have := Bool.eq_false_iff.mpr hlim
                simp only [Bool.not_eq_false', decide_eq_true_eq] at this; exact this
              simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at h
              set shrinkBase := BitVec.ofNat 64 newPage
              set shrinkBytes := oldPage - newPage
              have hsb_toNat : shrinkBase.toNat = newPage := by
                dsimp only [shrinkBase]; have := user_va_limit_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hsb_lim : shrinkBase.toNat + shrinkBytes ≤ USER_VA_LIMIT := by omega
              rw [← FastMem.canMap_eq_batched, ← FastMem.allPerm_eq_batched,
                  ← FastMem.countRw_eq_batched, ← FastMem.unmapNonFrozen_eq_batched] at h
              have hcm_eq := noActiveMmaps_canMap_eq hag.mem hnoT hsb_lim
              by_cases hcm : ps.fs.mem.canMap shrinkBase shrinkBytes = true
              · simp only [hcm, ↓reduceIte] at h; injection h with h; subst h
                rw [← hcm_eq]; simp only [hcm, ↓reduceIte]
                exact agrees_retX0_all hag hgm s.brk
              · have hcmF : ps.fs.mem.canMap shrinkBase shrinkBytes = false := Bool.eq_false_iff.mpr hcm
                simp only [hcmF, Bool.false_eq_true, ↓reduceIte] at h
                rw [← hcm_eq]; simp only [hcmF, Bool.false_eq_true, ↓reduceIte]
                by_cases hnf : (!ps.fs.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes) = true
                · simp only [hnf, ↓reduceIte] at h; nomatch h
                · have hnfT : ps.fs.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes = true := by
                    have := Bool.eq_false_iff.mpr hnf; simp only [Bool.not_eq_false'] at this; exact this
                  simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte] at h
                  have hnf_m : s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes = true := by
                    rw [← noActiveMmaps_allPerm_eq hag.mem hnoT _ shrinkBytes shrinkBase hsb_lim]; exact hnfT
                  simp only [hnf_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases hgd : overlapsGuarded ps.guardedStatic shrinkBase shrinkBytes = true
                  · simp only [hgd, ↓reduceIte] at h; nomatch h
                  · have hgdF : overlapsGuarded ps.guardedStatic shrinkBase shrinkBytes = false :=
                      Bool.eq_false_iff.mpr hgd
                    simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
                    injection h with h; subst h
                    have hcnt_eq := noActiveMmaps_countRw_eq hag.mem hnoT hsb_lim
                    obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                      memAgrees_static_unmapNonFrozen hag.mem hgm hnoT hsb_lim hnfT hgdF
                    rw [hsb_toNat] at hm1 hgm1
                    have hag1 := setMem_agrees_partial (lo' := ps.staticLoEnd)
                      (hi' := ps.staticHiStart) hag rfl hm1
                    have hag2 := agrees_setBrk hag1 addr
                    have hgm2 := guardedStaticMapped_setBrk hgm1 addr
                    have hag3 := agrees_setPhysMemAvail hag2 (s.physMemAvail + s.mem.countRw shrinkBase shrinkBytes)
                    obtain ⟨hag4, _, _, hgm4, _⟩ := agrees_retX0_all hag3
                      (guardedStaticMapped_setPhysMemAvail hgm2 _) addr
                    have hcomm_mem : ∀ (fm : FastMem),
                        (fastSetBrk ps.fs addr).setMem fm = fastSetBrk (ps.fs.setMem fm) addr := by
                      intro fm; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
                      rcases fm with ⟨_,_,_⟩
                      simp only [fastSetBrk, withForcedBV_eq, FastState.withFields_eq]; rfl
                    have hcomm_s : ∀ (m' : Memory),
                        (s.setBrk addr).setMem m' = (s.setMem m').setBrk addr := fun _ => rfl
                    rw [hcomm_mem, hcnt_eq, hcomm_s]
                    exact ⟨hag4, hkf1, hgp1, hgm4, rfl⟩
          · simp only [decide_eq_false hsh, Bool.false_eq_true, ↓reduceIte] at h
            simp only [hsh, ↓reduceIte]
            have hlt : oldPage < newPage := by
              have hne : newPage ≠ oldPage := fun he => hsame (beq_iff_eq.mpr he)
              omega
            set growBytes := newPage - oldPage
            by_cases hguard_va : (!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) = true
            · simp only [hguard_va, Bool.true_or, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact agrees_retX0_all hag hgm s.brk
            · have hlim_va : newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT := by
                have := Bool.eq_false_iff.mpr hguard_va
                simp only [Bool.not_eq_false', decide_eq_true_eq] at this; exact this
              simp only [Bool.eq_false_iff.mpr hguard_va, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
              have hold_toNat : (BitVec.ofNat 64 oldPage).toNat = oldPage := by
                have := user_va_limit_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hcm_lim : (BitVec.ofNat 64 oldPage).toNat + (growBytes + BRK_GUARD_GAP) ≤ USER_VA_LIMIT := by
                omega
              rw [← FastMem.canMap_eq_batched, ← FastMem.mapZero_eq_batched] at h
              have hcm_eq := noActiveMmaps_canMap_eq hag.mem hnoT hcm_lim
              by_cases hcm : ps.fs.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = true
              · simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                rw [← hcm_eq]; simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases hoom : (!decide (growBytes ≤ s.physMemAvail)) = true
                · simp only [hoom, ↓reduceIte] at h ⊢; injection h with h; subst h
                  exact ⟨agrees_setStatus hag .OutOfMemory, keepsFrozen_refl s.mem,
                    guardedPreserved_refl _ _,
                    guardedStaticMapped_setStatus hgm .OutOfMemory, rfl⟩
                · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hhi : (!decide (newPage ≤ ps.staticHiStart)) = true
                  · simp only [hhi, ↓reduceIte] at h; nomatch h
                  · have hhi_le : newPage ≤ ps.staticHiStart := by
                      have := Bool.eq_false_iff.mpr hhi
                      simp only [Bool.not_eq_false', decide_eq_true_eq] at this; exact this
                    simp only [Bool.eq_false_iff.mpr hhi, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hgd : overlapsGuarded ps.guardedStatic (BitVec.ofNat 64 oldPage) growBytes = true
                    · simp only [hgd, ↓reduceIte] at h; nomatch h
                    · have hgdF : overlapsGuarded ps.guardedStatic (BitVec.ofNat 64 oldPage) growBytes = false :=
                        Bool.eq_false_iff.mpr hgd
                      simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
                      injection h with h; subst h
                      have hcm_grow : ps.fs.mem.canMap (BitVec.ofNat 64 oldPage) growBytes = true := by
                        have hag0 := fastMem_agrees_toMemory ps.fs.mem
                        rw [FastMem.canMap_eq hag0] at hcm ⊢
                        exact canMap_left hcm
                      have hgapB : max ps.staticLoEnd newPage ≤ ps.staticHiStart ∧
                          ps.staticHiStart ≤ USER_VA_LIMIT :=
                        ⟨Nat.max_le.mpr ⟨hag.mem.staticGapBounds.1, hhi_le⟩, hag.mem.staticGapBounds.2⟩
                      obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                        memAgrees_static_mapZero hag.mem hgm hnoT
                          (lo' := max ps.staticLoEnd newPage) (hi' := ps.staticHiStart)
                          (by omega) hcm_grow hgdF hgapB (Nat.le_max_left _ _) (Nat.le_refl _)
                          (Or.inl (by rw [hold_toNat]; dsimp only [growBytes]; omega))
                      rw [hold_toNat] at hm1 hgm1
                      have hag1 := setMem_agrees_partial hag rfl hm1
                      have hag2 := agrees_setBrk hag1 addr
                      have hgm2 := guardedStaticMapped_setBrk hgm1 addr
                      have hag3 := agrees_setPhysMemAvail hag2 (s.physMemAvail - growBytes)
                      obtain ⟨hag4, _, _, hgm4, _⟩ := agrees_retX0_all hag3
                        (guardedStaticMapped_setPhysMemAvail hgm2 _) addr
                      have hcomm_mem : ∀ (fm : FastMem),
                          (fastSetBrk ps.fs addr).setMem fm = fastSetBrk (ps.fs.setMem fm) addr := by
                        intro fm; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
                        rcases fm with ⟨_,_,_⟩
                        simp only [fastSetBrk, withForcedBV_eq, FastState.withFields_eq]; rfl
                      have hcomm_s : ∀ (m' : Memory),
                          (s.setBrk addr).setMem m' = (s.setMem m').setBrk addr := fun _ => rfl
                      rw [hcomm_mem, hcomm_s]
                      exact ⟨hag4, hkf1, hgp1, hgm4, rfl⟩
              · have hcmF : ps.fs.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = false :=
                  Bool.eq_false_iff.mpr hcm
                simp only [hcmF, Bool.not_false, ↓reduceIte] at h; injection h with h; subst h
                rw [← hcm_eq]; simp only [hcmF, Bool.not_false, ↓reduceIte]
                exact agrees_retX0_all hag hgm s.brk

private theorem fastExecMunmapPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecMunmapPartial ps = some ps') :
    ps'.Agrees ρ (execMunmap s) ∧
    s.mem.KeepsFrozen (execMunmap s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execMunmap s).mem ∧
    GuardedStaticMapped ps' ∧
    (execMunmap s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecMunmapPartial at h
  unfold execMunmap
  by_cases hc1 : (ps.getGprTag Reg.x1 != .conc) = true
  · simp only [hc1, ↓reduceIte] at h; nomatch h
  · have hc1' : ps.getGprTag Reg.x1 = .conc := by
      have := Bool.eq_false_iff.mpr hc1; simp only [bne_eq_false_iff_eq] at this; exact this
    simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte] at h
    rw [readReg64_eq_of_conc hag hc1'] at h
    set len := (s.readReg64 Reg.x1).toNat
    set size := Arm64.pageAlignUp len
    cases ht0 : ps.getGprTag Reg.x0 with
    | unknown | bytes _ => rw [ht0] at h; nomatch h
    | relPtr id off =>
      rw [ht0] at h; dsimp only at h
      cases hfm : findMmap ps.mmaps id with
      | none => rw [hfm] at h; nomatch h
      | some r =>
        rw [hfm] at h; dsimp only at h
        by_cases hcond : (r.active && off == 0#64 && decide (0 < len) && size == r.size) = true
        · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hact, hoff0⟩, hlenPos⟩, hsizeEq⟩ := hcond
          subst hoff0
          obtain ⟨hrmem, hrid⟩ := findMmap_mem hfm
          subst hrid
          have hx0_ag := readReg64_agrees hag Reg.x0
          rw [ht0] at hx0_ag
          rcases hx0_ag with ⟨_, _, hx0_re⟩
          rw [BitVec.add_zero] at hx0_re
          obtain ⟨huntag, hall_nfrz, hcount, hm1, hkf1, hgp1, hgm1⟩ :=
            memAgrees_munmap_rel hag.mem hgm hrmem hact
          have hrb := hag.mem.relBounds r hrmem
          have hbadF : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
              len == 0 || !decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat + size ≤ 2 ^ 48)) = false := by
            rw [hx0_re, huntag, hsizeEq]
            have h1 : ((ρ r.id).toNat % PAGE_SIZE != 0) = false := by
              rw [bne_eq_false_iff_eq]; exact hrb.2.1
            have h2 : (len == 0) = false := beq_false_of_ne (by omega)
            have h3 : (!decide ((ρ r.id).toNat + r.size ≤ 2 ^ 48)) = false := by
              have := user_va_limit_eq; simp only [Bool.not_eq_false', decide_eq_true_eq]; omega
            simp only [h1, h2, h3, Bool.or_self]
          dsimp only
          have hsizeEq' : Arm64.pageAlignUp len = r.size := hsizeEq
          rw [hx0_re, huntag, hsizeEq']
          have hbadF' : ((ρ r.id).toNat % PAGE_SIZE != 0 || len == 0 ||
              !decide ((ρ r.id).toNat + r.size ≤ 2 ^ 48)) = false := by
            rw [hx0_re, huntag, hsizeEq] at hbadF; exact hbadF
          simp only [hbadF', hall_nfrz, hcount, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [← FastMem.unmapNonFrozen_eq_batched]
          have hlen_deact : (deactivateMmap ps.mmaps r.id).length = ps.mmaps.length := by
            unfold deactivateMmap; exact List.length_map _
          have hag1 := setMem_agrees_partial (lo' := ps.staticLoEnd) (hi' := ps.staticHiStart)
            hag hlen_deact hm1
          have hag2 := agrees_setPhysMemAvail hag1 (s.physMemAvail + if r.protRw then r.size else 0)
          obtain ⟨hag3, _, _, hgm3, _⟩ := agrees_retX0_all hag2
            (guardedStaticMapped_setPhysMemAvail hgm1 _) 0#64
          rw [hag.physMemAvail]
          exact ⟨hag3, hkf1, hgp1, hgm3, rfl⟩
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at h; nomatch h
    | conc =>
      rw [ht0] at h; dsimp only at h
      rw [readReg64_eq_of_conc hag ht0] at h
      set addr := untaggedAddr (s.readReg64 Reg.x0)
      dsimp only [size] at h ⊢
      by_cases hbad : (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + Arm64.pageAlignUp len ≤ 2 ^ 48)) = true
      · simp only [hbad, ↓reduceIte] at h ⊢; injection h with h; subst h
        exact agrees_retX0_all hag hgm (-EINVAL)
      · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hbadF := Bool.eq_false_iff.mpr hbad
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hbadF
        have hlim : addr.toNat + size ≤ USER_VA_LIMIT := by
          dsimp only [size]; have := user_va_limit_eq; omega
        by_cases hno : (!ps.noActiveMmaps) = true
        · simp only [hno, ↓reduceIte] at h; nomatch h
        · have hnoT : ps.noActiveMmaps = true := by
            have := Bool.eq_false_iff.mpr hno; simp only [Bool.not_eq_false'] at this; exact this
          simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgd : overlapsGuarded ps.guardedStatic addr (Arm64.pageAlignUp len) = true
          · simp only [hgd, ↓reduceIte] at h; nomatch h
          · have hgdF : overlapsGuarded ps.guardedStatic addr size = false := Bool.eq_false_iff.mpr hgd
            simp only [Bool.eq_false_iff.mpr hgd, Bool.false_eq_true, ↓reduceIte] at h
            cases hfm : fastExecMunmapB ps.fs with
            | none => rw [hfm] at h; nomatch h
            | some fs' =>
              rw [hfm] at h; injection h with h; subst h
              unfold fastExecMunmapB at hfm
              rw [readReg64_eq_of_conc hag ht0, readReg64_eq_of_conc hag hc1'] at hfm
              have hfm' : (if (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + Arm64.pageAlignUp len ≤ 2 ^ 48)) = true then
                  some ((ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
                else if (!ps.fs.mem.allPermB (fun p => !p.frozen) addr size) = true then none
                else some (((fastSetPhysMemAvail (ps.fs.setMem (ps.fs.mem.unmapNonFrozenB addr size))
                  (ps.fs.physMemAvail + ps.fs.mem.countRwB addr size)).writeReg64 Reg.x0 0#64).advancePC)) = some fs' := hfm
              simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at hfm'
              rw [← FastMem.allPerm_eq_batched, ← FastMem.countRw_eq_batched,
                  ← FastMem.unmapNonFrozen_eq_batched] at hfm'
              by_cases hnf : (!ps.fs.mem.allPerm (fun p => !p.frozen) addr size) = true
              · simp only [hnf, ↓reduceIte] at hfm'; nomatch hfm'
              · have hnfT : ps.fs.mem.allPerm (fun p => !p.frozen) addr size = true := by
                  have := Bool.eq_false_iff.mpr hnf; simp only [Bool.not_eq_false'] at this; exact this
                simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte] at hfm'
                injection hfm' with hfm'; subst hfm'
                have hnf_m : s.mem.allPerm (fun p => !p.frozen) addr (Arm64.pageAlignUp len) = true := by
                  rw [← noActiveMmaps_allPerm_eq hag.mem hnoT _ size addr hlim]; exact hnfT
                simp only [hnf_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hcnt_eq := noActiveMmaps_countRw_eq hag.mem hnoT hlim
                obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                  memAgrees_static_unmapNonFrozen hag.mem hgm hnoT hlim hnfT hgdF
                have hag1 := setMem_agrees_partial (lo' := ps.staticLoEnd) (hi' := ps.staticHiStart)
                  hag rfl hm1
                have hag2 := agrees_setPhysMemAvail hag1 (s.physMemAvail + s.mem.countRw addr size)
                obtain ⟨hag3, _, _, hgm3, _⟩ := agrees_retX0_all hag2
                  (guardedStaticMapped_setPhysMemAvail hgm1 _) 0#64
                rw [hcnt_eq, hag.physMemAvail]
                exact ⟨hag3, hkf1, hgp1, hgm3, rfl⟩

private theorem fastExecMprotectPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecMprotectPartial ps = some ps') :
    ps'.Agrees ρ (execMprotect s) ∧
    s.mem.KeepsFrozen (execMprotect s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execMprotect s).mem ∧
    GuardedStaticMapped ps' ∧
    (execMprotect s).tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecMprotectPartial at h
  unfold execMprotect
  by_cases hc : (ps.getGprTag Reg.x0 == .conc && ps.getGprTag Reg.x1 == .conc &&
      ps.getGprTag Reg.x2 == .conc) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
    have hr0 := readReg64_eq_of_conc hag hc0
    have hr1 := readReg64_eq_of_conc hag hc1
    have hr2 := readReg64_eq_of_conc hag hc2
    rw [hr0, hr1] at h
    by_cases hno : (!ps.noActiveMmaps) = true
    · simp only [hno, ↓reduceIte] at h; nomatch h
    · have hnoT : ps.noActiveMmaps = true := by
        have := Bool.eq_false_iff.mpr hno; simp only [Bool.not_eq_false'] at this; exact this
      simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgd : overlapsGuarded ps.guardedStatic (untaggedAddr (s.readReg64 Reg.x0))
          (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat) = true
      · simp only [hgd, ↓reduceIte] at h; nomatch h
      · have hgdF : overlapsGuarded ps.guardedStatic (untaggedAddr (s.readReg64 Reg.x0))
            (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat) = false := Bool.eq_false_iff.mpr hgd
        simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
        cases hmp : fastExecMprotectB ps.fs with
        | none => rw [hmp] at h; nomatch h
        | some fs' =>
          rw [hmp] at h; injection h with h; subst h
          unfold fastExecMprotectB at hmp
          rw [hr0, hr1, hr2, hag.physMemAvail] at hmp
          dsimp only at hmp ⊢
          set addr := untaggedAddr (s.readReg64 Reg.x0)
          set len := (s.readReg64 Reg.x1).toNat
          set prot := s.readReg64 Reg.x2
          set size := Arm64.pageAlignUp len
          by_cases hf1 : (prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW) = true
          · simp only [hf1, ↓reduceIte] at hmp; nomatch hmp
          · have hnotrx : (prot == MMAP_PROT_RX) = false := by
              have hf1' := Bool.eq_false_iff.mpr hf1
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hf1'
              rcases hf1' with hp | hp <;> rw [hp] <;> decide
            simp only [Bool.eq_false_iff.mpr hf1, Bool.false_and, Bool.false_eq_true, hnotrx, ↓reduceIte] at hmp ⊢
            by_cases hf2 : (addr.toNat % PAGE_SIZE != 0) = true
            · simp only [hf2, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
              exact agrees_retX0_all hag hgm (-EINVAL)
            · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
              by_cases hf3 : (len == 0) = true
              · simp only [hf3, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
                exact agrees_retX0_all hag hgm 0#64
              · simp only [Bool.eq_false_iff.mpr hf3, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                by_cases hwrap : (!decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
                    !decide (addr.toNat + size < 2 ^ 64)) = true
                · simp only [hwrap, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
                  exact agrees_retX0_all hag hgm (-ENOMEM)
                · simp only [Bool.eq_false_iff.mpr hwrap, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                  by_cases hf4 : (!decide (addr.toNat + size ≤ 2 ^ 48)) = true
                  · simp only [hf4, ↓reduceIte] at hmp; nomatch hmp
                  · have hlim : addr.toNat + size ≤ USER_VA_LIMIT := by
                      have := Bool.eq_false_iff.mpr hf4
                      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
                      have := user_va_limit_eq; omega
                    simp only [Bool.eq_false_iff.mpr hf4, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                    rw [← FastMem.allPerm_eq_batched, ← FastMem.allPerm_eq_batched,
                        ← FastMem.canMap_eq_batched, ← FastMem.setPermNonFrozen_eq_batched,
                        ← FastMem.countRw_eq_batched, ← FastMem.setPermNonFrozen_eq_batched] at hmp
                    rw [noActiveMmaps_allPerm_eq hag.mem hnoT (fun p => !p.frozen) size addr hlim,
                        noActiveMmaps_allPerm_eq hag.mem hnoT (·.mapped) size addr hlim,
                        noActiveMmaps_canMap_eq hag.mem hnoT hlim,
                        noActiveMmaps_countRw_eq hag.mem hnoT hlim] at hmp
                    by_cases hf5 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
                    · simp only [hf5, ↓reduceIte] at hmp; nomatch hmp
                    · simp only [Bool.eq_false_iff.mpr hf5, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                      by_cases hf6 : (!s.mem.allPerm (·.mapped) addr size) = true
                      · simp only [hf6, ↓reduceIte] at hmp ⊢
                        by_cases hcm : s.mem.canMap addr size = true
                        · simp only [hcm, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
                          exact agrees_retX0_all hag hgm (-ENOMEM)
                        · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at hmp
                          nomatch hmp
                      · simp only [Bool.eq_false_iff.mpr hf6, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                        by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
                        · simp only [hprot0, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
                          obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                            memAgrees_static_setPermNonFrozen hag.mem hgm hnoT Perm.protNone hlim hgdF
                          have hag1 := setMem_agrees_partial (mt' := ps.memTags)
                            (lo' := ps.staticLoEnd) (hi' := ps.staticHiStart) hag rfl hm1
                          obtain ⟨hag2, _, _, hgm2, _⟩ := agrees_retX0_all hag1 hgm1 0#64
                          exact ⟨hag2, hkf1, hgp1, hgm2, rfl⟩
                        · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                          by_cases hoom : (!decide (size - s.mem.countRw addr size ≤ s.physMemAvail)) = true
                          · simp only [hoom, ↓reduceIte] at hmp ⊢; injection hmp with hmp; subst hmp
                            have hag1 := agrees_setStatus hag .OutOfMemory
                            have hgm1 := guardedStaticMapped_setStatus hgm .OutOfMemory
                            exact ⟨agrees_setGprTag_x0_conc_of_conc hag1 hc0,
                              keepsFrozen_refl s.mem, guardedPreserved_refl _ _,
                              guardedStaticMapped_setGprTag _ _ hgm1, rfl⟩
                          · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at hmp ⊢
                            injection hmp with hmp; subst hmp
                            obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                              memAgrees_static_setPermNonFrozen hag.mem hgm hnoT Perm.rw hlim hgdF
                            have hag1 := setMem_agrees_partial (mt' := ps.memTags)
                              (lo' := ps.staticLoEnd) (hi' := ps.staticHiStart) hag rfl hm1
                            have hag2 := agrees_setPhysMemAvail hag1
                              (s.physMemAvail - (size - s.mem.countRw addr size))
                            obtain ⟨hag3, _, _, hgm3, _⟩ := agrees_retX0_all hag2
                              (guardedStaticMapped_setPhysMemAvail hgm1 _) 0#64
                            exact ⟨hag3, hkf1, hgp1, hgm3, rfl⟩
  · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem clearMemTagRange_idem (mt : BinTree LineTag) {base len : Nat}
    (hwrap : base + len ≤ 2 ^ 64) {a : Nat} (ha : a < 2 ^ 64) :
    getMemTagAt (clearMemTagRange (clearMemTagRange mt base len) base len) a =
      getMemTagAt (clearMemTagRange mt base len) a := by
  rw [getMemTagAt_clearMemTagRange _ hwrap ha, getMemTagAt_clearMemTagRange _ hwrap ha]
  split <;> rfl

private theorem canMap_after_unmapNonFrozen {fm : FastMem} {addr : BitVec 64} {size : Nat}
    (hwrap : addr.toNat + size ≤ 2 ^ 64)
    (hnfrz : fm.allPerm (fun p => !p.frozen) addr size = true) :
    (fm.unmapNonFrozen addr size).canMap addr size = true := by
  have hag0 := fastMem_agrees_toMemory fm
  have hag1 := FastMem.unmapNonFrozen_agrees hag0 addr size
  rw [FastMem.canMap_eq hag1]
  apply allPerm_of_bytes
  intro k hk
  unfold Mem.perm Mem.unmapNonFrozen; dsimp only
  have hsub : ((addr + BitVec.ofNat 64 k) - addr).toNat < size := by
    have h1 : addr + BitVec.ofNat 64 k - addr = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := addr.isLt; omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  rw [FastMem.allPerm_eq hag0] at hnfrz
  have hnf := allPerm_mem_byte hk hnfrz
  simp only [decide_eq_true hsub, hnf, Bool.and_self, ↓reduceIte]; rfl

private theorem execMmapAt_protNone_phys_eq (s : State) (m' : Memory) (reclaimed : Nat) :
    (if reclaimed == 0 then s.setMem m'
     else (s.setMem m').setPhysMemAvail (s.physMemAvail + reclaimed)) =
    (s.setMem m').setPhysMemAvail (s.physMemAvail + reclaimed) := by
  by_cases h0 : (reclaimed == 0) = true
  · have hr0 : reclaimed = 0 := eq_of_beq h0
    subst hr0; cases s; rfl
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]

private theorem agrees_extend_mmap_rel {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    {base : BitVec 64} {size : Nat} {protRw : Bool}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hcnt : ps.mmaps.length < MAX_MMAP_COUNT)
    (hszMax : size ≤ MAX_MMAP_SIZE)
    (hval : ValidMmapAddr s.mem base size) :
    let id := ps.mmaps.length
    let sBase := shadowBaseOfId id
    let ρ' : Nat → BitVec 64 := fun k => if k = id then base else ρ k
    let reg : MmapRegion := { id := id, size := size, protRw := protRw, active := true }
    let fm' : FastMem :=
      if protRw then ps.fs.mem.mapZero sBase size
      else (ps.fs.mem.mapZero sBase size).setPermNonFrozen sBase size Perm.protNone
    let m' : Memory :=
      if protRw then s.mem.mapZero base size
      else (s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone
    let ps1 : PartialFastState :=
      { ps with fs := ps.fs.setMem fm',
                memTags := clearMemTagRange ps.memTags sBase.toNat size,
                mmaps := ps.mmaps ++ [reg] }
    ps1.Agrees ρ' (s.setMem m') ∧
    s.mem.KeepsFrozen m' ∧
    GuardedPreserved ps.guardedStatic s.mem m' ∧
    GuardedStaticMapped ps1 := by
  obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
    memAgrees_mmap_rel hag.mem hgm protRw hszMax hcnt hval
  set id := ps.mmaps.length
  set sBase := shadowBaseOfId id
  set ρ' : Nat → BitVec 64 := fun k => if k = id then base else ρ k
  set reg : MmapRegion := { id := id, size := size, protRw := protRw, active := true }
  set fm' : FastMem :=
    if protRw then ps.fs.mem.mapZero sBase size
    else (ps.fs.mem.mapZero sBase size).setPermNonFrozen sBase size Perm.protNone
  set m' : Memory :=
    if protRw then s.mem.mapZero base size
    else (s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone
  set ps1 : PartialFastState :=
    { ps with fs := ps.fs.setMem fm',
              memTags := clearMemTagRange ps.memTags sBase.toNat size,
              mmaps := ps.mmaps ++ [reg] }
  have hfs_fields :
      (∀ r, (ps.fs.setMem fm').readReg64 r = ps.fs.readReg64 r) ∧
      (∀ i, (ps.fs.setMem fm').readVReg128 i = ps.fs.readVReg128 i) ∧
      (ps.fs.setMem fm').sp = ps.fs.sp ∧
      (ps.fs.setMem fm').pc = ps.fs.pc ∧
      (ps.fs.setMem fm').pstate = ps.fs.pstate ∧
      (ps.fs.setMem fm').tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.setMem fm').fpsr = ps.fs.fpsr ∧
      (ps.fs.setMem fm').brkStart = ps.fs.brkStart ∧
      (ps.fs.setMem fm').brk = ps.fs.brk ∧
      (ps.fs.setMem fm').physMemAvail = ps.fs.physMemAvail ∧
      (ps.fs.setMem fm').fs = ps.fs.fs ∧
      (ps.fs.setMem fm').exclFails = ps.fs.exclFails ∧
      (ps.fs.setMem fm').trace = ps.fs.trace ∧
      (ps.fs.setMem fm').status = ps.fs.status ∧
      (ps.fs.setMem fm').sigAltStack = ps.fs.sigAltStack := by
    rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    rcases fm' with ⟨_,_,_⟩
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hfs_fields
  have hlen_new : (ps.mmaps ++ [reg]).length = ps.mmaps.length + 1 := by simp
  refine ⟨?_, hkf1, hgp1, hgm1⟩
  exact
    { gprs := fun idx hlt => by
        dsimp only [ps1]; rw [h1, hlen_new]
        exact regTag_agrees_extend_rho (base := base) (hag.gprs idx hlt)
      vregs := fun idx => by
        dsimp only [ps1]; rw [h2, hlen_new]
        exact vregTag_agrees_extend_rho (base := base) (hag.vregs idx)
      sp := h3.trans hag.sp
      pc := h4.trans hag.pc
      pstate := by dsimp only [ps1]; rw [h5]; exact hag.pstate
      fpsr := by dsimp only [ps1]; rw [h7]; exact hag.fpsr
      mem := hm1
      tpidrEl0 := h6.trans hag.tpidrEl0
      brkStart := h8.trans hag.brkStart
      brk := h9.trans hag.brk
      physMemAvail := h10.trans hag.physMemAvail
      fs := by dsimp only [ps1]; rw [h11]; exact hag.fs
      exclFails := h12.trans hag.exclFails
      trace := h13.trans hag.trace
      status := h14.trans hag.status
      sigAltStack := h15.trans hag.sigAltStack
      sigInv := hag.sigInv }

private theorem fastExecMmapPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hx8 : (s.readReg64 Reg.x8 == 222#64) = true)
    (h : fastExecMmapPartial ps = some ps') :
    (∃ s', evalSvcRel Arm64.Syscall.standard s s') ∧
    (∀ s', evalSvcRel Arm64.Syscall.standard s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧
            s.mem.KeepsFrozen s'.mem ∧
            GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
            GuardedStaticMapped ps') := by
  have hsvc : ∀ s', Arm64.Syscall.standard s s' ↔ execMmapRel s s' :=
    fun s' => syscall_standard_mmap hx8
  unfold fastExecMmapPartial at h
  by_cases hc : (ps.getGprTag Reg.x1 == .conc && ps.getGprTag Reg.x2 == .conc &&
      ps.getGprTag Reg.x3 == .conc && ps.getGprTag Reg.x5 == .conc) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc5⟩ := hc
    have hr1 := readReg64_eq_of_conc hag hc1
    have hr2 := readReg64_eq_of_conc hag hc2
    have hr3 := readReg64_eq_of_conc hag hc3
    have hr5 := readReg64_eq_of_conc hag hc5
    rw [hr1, hr2, hr3, hr5] at h
    set len := (s.readReg64 Reg.x1).toNat
    set prot := s.readReg64 Reg.x2
    set flags := s.readReg64 Reg.x3
    by_cases hbad : ((prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
        (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        s.readReg64 Reg.x5 != 0#64) = true
    · simp only [hbad, ↓reduceIte] at h; nomatch h
    · have hbadF := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlen0 : (len == 0) = true
      · simp only [hlen0, ↓reduceIte] at h; injection h with h; subst h
        have hdet : ∀ sr, Arm64.Syscall.standard s sr ↔ sr = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC := by
          intro sr; rw [hsvc sr]; unfold execMmapRel; dsimp only
          have hbadF' : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
              (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON && s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
                s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
              s.readReg64 Reg.x5 != 0#64) = false := hbadF
          have hlen0' : ((s.readReg64 Reg.x1).toNat == 0) = true := hlen0
          simp only [hbadF', hlen0', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5⟩ := agrees_retX0_all hag hgm (-EINVAL)
        exact evalSvcRel_det_to_partial hdet h1 h2 h3 h4 h5
      · have hlen0F := Bool.eq_false_iff.mpr hlen0
        simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfix : (flags == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
        · -- MAP_FIXED branch
          simp only [hfix, ↓reduceIte] at h
          by_cases hc0n : (ps.getGprTag Reg.x0 == .conc && ps.noActiveMmaps) = true
          · simp only [hc0n, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc0n
            obtain ⟨hc0, hnoT⟩ := hc0n
            rw [readReg64_eq_of_conc hag hc0] at h
            set addr := s.readReg64 Reg.x0
            set size := Arm64.pageAlignUp len
            by_cases haddrBad : (addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
                !decide (addr.toNat + size ≤ 2 ^ 48)) = true
            · simp only [haddrBad, ↓reduceIte] at h; nomatch h
            · have haddrBadF := Bool.eq_false_iff.mpr haddrBad
              simp only [haddrBadF, Bool.false_eq_true, ↓reduceIte] at h
              have hlim : addr.toNat + size ≤ USER_VA_LIMIT := by
                have h0 := haddrBadF
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h0
                have := user_va_limit_eq; omega
              rw [← FastMem.allPerm_eq_batched, ← FastMem.countRw_eq_batched,
                  ← FastMem.unmapNonFrozen_eq_batched, ← FastMem.mapZero_eq_batched,
                  ← FastMem.setPermNonFrozen_eq_batched] at h
              by_cases hnf : (!ps.fs.mem.allPerm (fun p => !p.frozen) addr size) = true
              · simp only [hnf, ↓reduceIte] at h; nomatch h
              · have hnfT : ps.fs.mem.allPerm (fun p => !p.frozen) addr size = true := by
                  have := Bool.eq_false_iff.mpr hnf; simp only [Bool.not_eq_false'] at this; exact this
                simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hgd : overlapsGuarded ps.guardedStatic addr size = true
                · simp only [hgd, ↓reduceIte] at h; nomatch h
                · have hgdF : overlapsGuarded ps.guardedStatic addr size = false :=
                    Bool.eq_false_iff.mpr hgd
                  simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hgapOk : (decide (addr.toNat + size ≤ ps.staticHiStart) ||
                      decide (ps.staticLoEnd ≤ addr.toNat)) = true
                  · simp only [hgapOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    have hnf_m : s.mem.allPerm (fun p => !p.frozen) addr size = true := by
                      rw [← noActiveMmaps_allPerm_eq hag.mem hnoT _ size addr hlim]; exact hnfT
                    have hcnt_eq := noActiveMmaps_countRw_eq hag.mem hnoT hlim
                    set reclaimed := s.mem.countRw addr size
                    rw [hcnt_eq, hag.physMemAvail] at h
                    have hdet : ∀ sr, Arm64.Syscall.standard s sr ↔
                        sr = execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed := by
                      intro sr; rw [hsvc sr]; unfold execMmapRel; dsimp only
                      have h1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
                          (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON && s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
                            s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
                          s.readReg64 Reg.x5 != 0#64) = false := hbadF
                      have h2 : ((s.readReg64 Reg.x1).toNat == 0) = false := hlen0F
                      have h3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true := hfix
                      have h4 : ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
                          (s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR ||
                          !decide ((s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = false :=
                        haddrBadF
                      have h5 : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                          (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat) = true := hnf_m
                      simp only [h1, h2, h3, h4, h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact Iff.rfl
                    set lo' := if addr.toNat + size ≤ ps.staticHiStart then
                      max ps.staticLoEnd (addr.toNat + size) else ps.staticLoEnd
                    set hi' := if addr.toNat + size ≤ ps.staticHiStart then
                      ps.staticHiStart else min ps.staticHiStart addr.toNat
                    have hgap_props : (lo' ≤ hi' ∧ hi' ≤ USER_VA_LIMIT) ∧
                        ps.staticLoEnd ≤ lo' ∧ hi' ≤ ps.staticHiStart ∧
                        (addr.toNat + size ≤ lo' ∨ hi' ≤ addr.toNat) := by
                      have hsb := hag.mem.staticGapBounds
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hgapOk
                      by_cases hle : addr.toNat + size ≤ ps.staticHiStart
                      · dsimp only [lo', hi']; simp only [hle, ↓reduceIte]
                        exact ⟨⟨Nat.max_le.mpr ⟨hsb.1, hle⟩, hsb.2⟩,
                          Nat.le_max_left _ _, Nat.le_refl _, Or.inl (Nat.le_max_right _ _)⟩
                      · dsimp only [lo', hi']; simp only [hle, ↓reduceIte]
                        have hge : ps.staticLoEnd ≤ addr.toNat := hgapOk.resolve_left hle
                        exact ⟨⟨Nat.le_min.mpr ⟨hsb.1, hge⟩, Nat.le_trans (Nat.min_le_left _ _) hsb.2⟩,
                          Nat.le_refl _, Nat.min_le_left _ _, Or.inr (Nat.min_le_right _ _)⟩
                    obtain ⟨hgapB, hloM, hhiM, hnewOut⟩ := hgap_props
                    by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
                    · simp only [hprot0, ↓reduceIte] at h; injection h with h; subst h
                      obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                        memAgrees_static_unmapNonFrozen hag.mem hgm hnoT hlim hnfT hgdF
                      set ps1 : PartialFastState :=
                        { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen addr size),
                                  memTags := clearMemTagRange ps.memTags addr.toNat size }
                      have hcm1 : ps1.fs.mem.canMap addr size = true := by
                        dsimp only [ps1]; rw [setMem_mem]
                        exact canMap_after_unmapNonFrozen (by have := user_va_limit_eq; omega) hnfT
                      obtain ⟨hm2, hkf2, hgp2, hgm2⟩ :=
                        memAgrees_static_mapZero hm1 hgm1 hnoT (lo' := lo') (hi' := hi')
                          hlim hcm1 hgdF hgapB hloM hhiM hnewOut
                      set ps2 : PartialFastState :=
                        { ps1 with fs := ps1.fs.setMem (ps1.fs.mem.mapZero addr size),
                                   memTags := clearMemTagRange ps1.memTags addr.toNat size,
                                   staticLoEnd := lo', staticHiStart := hi' }
                      obtain ⟨hm3, hkf3, hgp3, hgm3⟩ :=
                        memAgrees_static_setPermNonFrozen hm2 hgm2 hnoT Perm.protNone hlim hgdF
                      have hset_idem : ∀ fm1 fm2 : FastMem, (ps.fs.setMem fm1).setMem fm2 = ps.fs.setMem fm2 := by
                        intro fm1 fm2; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
                        rcases fm1 with ⟨_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl
                      have hmt_idem : ∀ a : BitVec 64,
                          getMemTagAt (clearMemTagRange (clearMemTagRange ps.memTags addr.toNat size) addr.toNat size) a.toNat =
                          getMemTagAt (clearMemTagRange ps.memTags addr.toNat size) a.toNat := fun a =>
                        clearMemTagRange_idem ps.memTags (by have := user_va_limit_eq; omega) a.isLt
                      have hm3' : MemAgrees ρ
                          { ps with fs := ps.fs.setMem (((ps.fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone),
                                    memTags := clearMemTagRange ps.memTags addr.toNat size,
                                    staticLoEnd := lo', staticHiStart := hi' }
                          (((s.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone) := by
                        dsimp only [ps2, ps1] at hm3
                        rw [setMem_mem, setMem_mem, hset_idem, hset_idem] at hm3
                        exact
                          { mmapsWf := hm3.mmapsWf, relBounds := hm3.relBounds,
                            relDisjoint := hm3.relDisjoint, relDisjointStatic := hm3.relDisjointStatic,
                            staticGapBounds := hm3.staticGapBounds, staticGapUnmapped := hm3.staticGapUnmapped,
                            shadowFresh := hm3.shadowFresh, shadowPerm := hm3.shadowPerm,
                            userVa := hm3.userVa, noLazyFree := hm3.noLazyFree,
                            shadowNoLazyFree := hm3.shadowNoLazyFree,
                            staticCells := fun a ha hnot => by
                              obtain ⟨hp, han, hb⟩ := hm3.staticCells a ha hnot
                              refine ⟨hp, han, fun hmp => ?_⟩
                              have hb' := hb hmp; dsimp only [PartialFastState.getMemTag] at hb' ⊢
                              rw [hmt_idem a] at hb'; exact hb'
                            mmapCells := fun r hrmem hact =>
                              absurd hact (by rw [noActiveMmaps_not_active hnoT r hrmem]; decide) }
                      have hgm3' : GuardedStaticMapped
                          { ps with fs := ps.fs.setMem (((ps.fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone),
                                    memTags := clearMemTagRange ps.memTags addr.toNat size,
                                    staticLoEnd := lo', staticHiStart := hi' } := by
                        dsimp only [ps2, ps1] at hgm3
                        rw [setMem_mem, setMem_mem, hset_idem, hset_idem] at hgm3
                        exact hgm3
                      have hag1 := setMem_agrees_partial hag rfl hm3'
                      have hag2 := agrees_setPhysMemAvail hag1 (s.physMemAvail + reclaimed)
                      obtain ⟨hag3, _, _, hgm4, _⟩ := agrees_retX0_all hag2
                        (guardedStaticMapped_setPhysMemAvail hgm3' _) addr
                      have hkf_all := keepsFrozen_trans (keepsFrozen_trans hkf1 hkf2) hkf3
                      have hgp_all := guardedPreserved_trans (guardedPreserved_trans hgp1 hgp2) hgp3
                      apply evalSvcRel_det_to_partial hdet
                      · unfold execMmapAt; simp only [hprot0, ↓reduceIte]
                        rw [execMmapAt_protNone_phys_eq]; exact hag3
                      · unfold execMmapAt; simp only [hprot0, ↓reduceIte]
                        rw [execMmapAt_protNone_phys_eq]; exact hkf_all
                      · unfold execMmapAt; simp only [hprot0, ↓reduceIte]
                        rw [execMmapAt_protNone_phys_eq]; exact hgp_all
                      · exact hgm4
                      · unfold execMmapAt; simp only [hprot0, ↓reduceIte]
                        rw [execMmapAt_protNone_phys_eq]; rfl
                    · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hoom : (!decide (size ≤ s.physMemAvail + reclaimed)) = true
                      · simp only [hoom, ↓reduceIte] at h; injection h with h; subst h
                        apply evalSvcRel_det_to_partial hdet
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0, hoom,
                            Bool.false_eq_true, ↓reduceIte]
                          exact agrees_setStatus hag .OutOfMemory
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0, hoom,
                            Bool.false_eq_true, ↓reduceIte]
                          exact keepsFrozen_refl s.mem
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0, hoom,
                            Bool.false_eq_true, ↓reduceIte]
                          exact guardedPreserved_refl _ _
                        · exact guardedStaticMapped_setStatus hgm .OutOfMemory
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0, hoom,
                            Bool.false_eq_true, ↓reduceIte]; rfl
                      · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h
                        injection h with h; subst h
                        obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                          memAgrees_static_unmapNonFrozen hag.mem hgm hnoT hlim hnfT hgdF
                        set ps1 : PartialFastState :=
                          { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen addr size),
                                    memTags := clearMemTagRange ps.memTags addr.toNat size }
                        have hcm1 : ps1.fs.mem.canMap addr size = true := by
                          dsimp only [ps1]; rw [setMem_mem]
                          exact canMap_after_unmapNonFrozen (by have := user_va_limit_eq; omega) hnfT
                        obtain ⟨hm2, hkf2, hgp2, hgm2⟩ :=
                          memAgrees_static_mapZero hm1 hgm1 hnoT (lo' := lo') (hi' := hi')
                            hlim hcm1 hgdF hgapB hloM hhiM hnewOut
                        have hset_idem : ∀ fm1 fm2 : FastMem, (ps.fs.setMem fm1).setMem fm2 = ps.fs.setMem fm2 := by
                          intro fm1 fm2; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
                          rcases fm1 with ⟨_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl
                        have hmt_idem : ∀ a : BitVec 64,
                            getMemTagAt (clearMemTagRange (clearMemTagRange ps.memTags addr.toNat size) addr.toNat size) a.toNat =
                            getMemTagAt (clearMemTagRange ps.memTags addr.toNat size) a.toNat := fun a =>
                          clearMemTagRange_idem ps.memTags (by have := user_va_limit_eq; omega) a.isLt
                        have hm2' : MemAgrees ρ
                            { ps with fs := ps.fs.setMem ((ps.fs.mem.unmapNonFrozen addr size).mapZero addr size),
                                      memTags := clearMemTagRange ps.memTags addr.toNat size,
                                      staticLoEnd := lo', staticHiStart := hi' }
                            ((s.mem.unmapNonFrozen addr size).mapZero addr size) := by
                          dsimp only [ps1] at hm2; rw [setMem_mem, hset_idem] at hm2
                          exact
                            { mmapsWf := hm2.mmapsWf, relBounds := hm2.relBounds,
                              relDisjoint := hm2.relDisjoint, relDisjointStatic := hm2.relDisjointStatic,
                              staticGapBounds := hm2.staticGapBounds, staticGapUnmapped := hm2.staticGapUnmapped,
                              shadowFresh := hm2.shadowFresh, shadowPerm := hm2.shadowPerm,
                              userVa := hm2.userVa, noLazyFree := hm2.noLazyFree,
                              shadowNoLazyFree := hm2.shadowNoLazyFree,
                              staticCells := fun a ha hnot => by
                                obtain ⟨hp, han, hb⟩ := hm2.staticCells a ha hnot
                                refine ⟨hp, han, fun hmp => ?_⟩
                                have hb' := hb hmp; dsimp only [PartialFastState.getMemTag] at hb' ⊢
                                rw [hmt_idem a] at hb'; exact hb'
                              mmapCells := fun r hrmem hact =>
                                absurd hact (by rw [noActiveMmaps_not_active hnoT r hrmem]; decide) }
                        have hgm2' : GuardedStaticMapped
                            { ps with fs := ps.fs.setMem ((ps.fs.mem.unmapNonFrozen addr size).mapZero addr size),
                                      memTags := clearMemTagRange ps.memTags addr.toNat size,
                                      staticLoEnd := lo', staticHiStart := hi' } := by
                          dsimp only [ps1] at hgm2; rw [setMem_mem, hset_idem] at hgm2; exact hgm2
                        have hag1 := setMem_agrees_partial hag rfl hm2'
                        have hag2 := agrees_setPhysMemAvail hag1 (s.physMemAvail + reclaimed - size)
                        obtain ⟨hag3, _, _, hgm4, _⟩ := agrees_retX0_all hag2
                          (guardedStaticMapped_setPhysMemAvail hgm2' _) addr
                        apply evalSvcRel_det_to_partial hdet
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0,
                            Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte]
                          exact hag3
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0,
                            Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte]
                          exact keepsFrozen_trans hkf1 hkf2
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0,
                            Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte]
                          exact guardedPreserved_trans hgp1 hgp2
                        · exact hgm4
                        · unfold execMmapAt; simp only [Bool.eq_false_iff.mpr hprot0,
                            Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte]; rfl
                  · simp only [Bool.eq_false_iff.mpr hgapOk, Bool.not_false, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hc0n, Bool.not_false, ↓reduceIte] at h; nomatch h
        · -- Non-fixed relocatable `SYS_mmap` (demonic `execMmapRel`)
          have hfixF := Bool.eq_false_iff.mpr hfix
          simp only [hfixF, Bool.false_eq_true, ↓reduceIte] at h
          set size := Arm64.pageAlignUp len
          by_cases hpre : (decide (0 < len && size ≤ MAX_MMAP_SIZE && ps.mmaps.length < MAX_MMAP_COUNT) &&
              hasMmapPigeonholeGap ps size) = true
          · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
            obtain ⟨⟨⟨_, hszMax⟩, hcnt⟩, hpig⟩ := hpre
            have hszAlign : size % PAGE_SIZE = 0 := by
              dsimp only [size]; unfold Arm64.pageAlignUp; exact Nat.mul_mod_left _ PAGE_SIZE
            obtain ⟨base0, hval0⟩ :=
              PartialEvalSoundVm.exists_validMmapAddr_of_pigeonhole hag.mem hszAlign hpig
            have hrel_iff : ∀ sr, Arm64.Syscall.standard s sr ↔
                ∃ base, ValidMmapAddr s.mem base size ∧ sr = execMmapAt s base size prot := by
              intro sr; rw [hsvc sr]; unfold execMmapRel; dsimp only
              have h1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
                  (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON && s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
                    s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
                  s.readReg64 Reg.x5 != 0#64) = false := hbadF
              have h2 : ((s.readReg64 Reg.x1).toNat == 0) = false := hlen0F
              have h3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := hfixF
              simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
              constructor
              · rintro (hL | ⟨hno, _⟩)
                · exact hL
                · exact absurd ⟨base0, hval0⟩ hno
              · exact Or.inl
            have hprog : ∃ s', evalSvcRel Arm64.Syscall.standard s s' :=
              ⟨wrapSvcState s (execMmapAt s base0 size prot),
               execMmapAt s base0 size prot,
               (hrel_iff _).mpr ⟨base0, hval0, rfl⟩, rfl⟩
            refine ⟨hprog, ?_⟩
            rintro s' ⟨sr, hsr, rfl⟩
            obtain ⟨base, hval, rfl⟩ := (hrel_iff sr).mp hsr
            set id := ps.mmaps.length
            set sBase := shadowBaseOfId id
            set ρ' : Nat → BitVec 64 := fun k => if k = id then base else ρ k
            rw [← FastMem.mapZero_eq_batched, ← FastMem.setPermNonFrozen_eq_batched] at h
            by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
            · simp only [hprot0, ↓reduceIte] at h; injection h with h; subst h
              have hexec_eq : execMmapAt s base size prot =
                  ((s.setMem ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone)).writeReg64
                    Reg.x0 base).advancePC := by
                unfold execMmapAt; simp only [hprot0, beq_self_eq_true, ↓reduceIte]
              obtain ⟨hag1, hkf1, hgp1, hgm1⟩ :=
                agrees_extend_mmap_rel (protRw := false) hag hgm hcnt hszMax hval
              simp only [Bool.false_eq_true, ↓reduceIte] at hag1 hkf1 hgp1 hgm1
              have htag_ag : RegTag.Agrees ρ'
                  (ps.mmaps ++ [({ id := id, size := size, protRw := false, active := true } : MmapRegion)]).length
                  sBase base (.relPtr id 0#64) := by
                refine ⟨by simp [id], by simp [sBase], by dsimp only [ρ']; simp⟩
              have hag3 := agrees_retX0_tag hag1 htag_ag
              rw [hexec_eq]
              have hwrap : wrapSvcState s (((s.setMem ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone)).writeReg64 Reg.x0 base).advancePC) =
                  ((s.setMem ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone)).writeReg64 Reg.x0 base).advancePC :=
                wrapSvcState_eq_of_keepsFrozen hkf1 rfl
              rw [hwrap]
              exact ⟨ρ', hag3, hkf1, hgp1,
                guardedStaticMapped_setGprTag Reg.x0 (.relPtr id 0#64)
                  (fun p hp => ⟨(hgm1 p hp).1, fun a ha => by
                    dsimp only; rw [advancePC_mem, writeReg64_mem]; exact (hgm1 p hp).2 a ha⟩)⟩
            · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at h
              rw [hag.physMemAvail] at h
              by_cases hoom : (!decide (size ≤ s.physMemAvail)) = true
              · simp only [hoom, ↓reduceIte] at h; injection h with h; subst h
                have hexec_eq : execMmapAt s base size prot = s.setStatus .OutOfMemory := by
                  unfold execMmapAt
                  simp only [Bool.eq_false_iff.mpr hprot0, Nat.add_zero, hoom, Bool.false_eq_true, ↓reduceIte]
                rw [hexec_eq]
                have hwrap : wrapSvcState s (s.setStatus .OutOfMemory) = s.setStatus .OutOfMemory :=
                  wrapSvcState_eq_of_keepsFrozen (keepsFrozen_refl s.mem) rfl
                rw [hwrap]
                exact ⟨ρ, agrees_setStatus hag .OutOfMemory, keepsFrozen_refl s.mem,
                  guardedPreserved_refl _ _,
                  guardedStaticMapped_setStatus hgm .OutOfMemory⟩
              · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h
                injection h with h; subst h
                have hexec_eq : execMmapAt s base size prot =
                    (((s.setMem (s.mem.mapZero base size)).setPhysMemAvail
                      (s.physMemAvail - size)).writeReg64 Reg.x0 base).advancePC := by
                  unfold execMmapAt
                  simp only [Bool.eq_false_iff.mpr hprot0, Nat.add_zero,
                    Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hag1, hkf1, hgp1, hgm1⟩ :=
                  agrees_extend_mmap_rel (protRw := true) hag hgm hcnt hszMax hval
                simp only [↓reduceIte] at hag1 hkf1 hgp1 hgm1
                have hag1p := agrees_setPhysMemAvail hag1 (s.physMemAvail - size)
                have hgm1p := guardedStaticMapped_setPhysMemAvail hgm1 (s.physMemAvail - size)
                have htag_ag : RegTag.Agrees ρ'
                    (ps.mmaps ++ [({ id := id, size := size, protRw := true, active := true } : MmapRegion)]).length
                    sBase base (.relPtr id 0#64) := by
                  refine ⟨by simp [id], by simp [sBase], by dsimp only [ρ']; simp⟩
                have hag3 := agrees_retX0_tag hag1p htag_ag
                rw [hexec_eq]
                have hwrap : wrapSvcState s ((((s.setMem (s.mem.mapZero base size)).setPhysMemAvail (s.physMemAvail - size)).writeReg64 Reg.x0 base).advancePC) =
                    (((s.setMem (s.mem.mapZero base size)).setPhysMemAvail (s.physMemAvail - size)).writeReg64 Reg.x0 base).advancePC :=
                  wrapSvcState_eq_of_keepsFrozen hkf1 rfl
                rw [hwrap]
                exact ⟨ρ', hag3, hkf1, hgp1,
                  guardedStaticMapped_setGprTag Reg.x0 (.relPtr id 0#64)
                    (fun p hp => ⟨(hgm1p p hp).1, fun a ha => by
                      dsimp only; rw [advancePC_mem, writeReg64_mem]; exact (hgm1p p hp).2 a ha⟩)⟩
          · simp only [Bool.eq_false_iff.mpr hpre, Bool.not_false, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h

/-! ## 5. Top-Level `fastExecSyscallPartial_sound` -/

/-- Full relational soundness of `fastExecSyscallPartial` against `Arm64.evalSvcRel Arm64.Syscall.standard`:
progress (`∃ s', evalSvcRel ...`) and universal preservation over every post-state (including every
valid `ValidMmapAddr` placement chosen by demonic non-fixed `execMmapRel`). -/
theorem fastExecSyscallPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastExecSyscallPartial ps = some ps') :
    (∃ s', evalSvcRel Arm64.Syscall.standard s s') ∧
    (∀ s', evalSvcRel Arm64.Syscall.standard s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧
            s.mem.KeepsFrozen s'.mem ∧
            GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
            GuardedStaticMapped ps') := by
  unfold fastExecSyscallPartial at h
  by_cases hc8 : (ps.getGprTag Reg.x8 != .conc) = true
  · simp only [hc8, ↓reduceIte] at h; nomatch h
  · have hc8' : ps.getGprTag Reg.x8 = .conc := by
      have := Bool.eq_false_iff.mpr hc8; simp only [bne_eq_false_iff_eq] at this; exact this
    simp only [Bool.eq_false_iff.mpr hc8, Bool.false_eq_true, ↓reduceIte] at h
    rw [readReg64_eq_of_conc hag hc8'] at h
    by_cases h25 : (s.readReg64 Reg.x8 == 25#64) = true
    · simp only [h25, ↓reduceIte] at h
      by_cases hc01 : (regTagLowBytesConc (ps.getGprTag Reg.x0) 4 &&
          regTagLowBytesConc (ps.getGprTag Reg.x1) 4) = true
      · simp only [hc01, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hc01
        by_cases hc2 : (ps.fs.readReg32 Reg.x1 == F_SETFD_W32 && ps.getGprTag Reg.x2 != .conc) = true
        · simp only [hc2, ↓reduceIte] at h; nomatch h
        · have hc2F := Bool.eq_false_iff.mpr hc2
          simp only [hc2F, Bool.false_eq_true, ↓reduceIte] at h
          cases hfc : fastExecFcntl ps.fs with
          | none => rw [hfc] at h; nomatch h
          | some fs' =>
            rw [hfc] at h; injection h with h; subst h
            obtain ⟨h1, h2, h3, h4, h5⟩ :=
              fastExecFcntlPartial_sound hag hgm hc01.1 hc01.2 hc2F hfc
            exact evalSvcRel_det_to_partial (fun _ => syscall_standard_fcntl h25) h1 h2 h3 h4 h5
      · simp only [Bool.eq_false_iff.mpr hc01, Bool.not_false, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr h25, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h56 : (s.readReg64 Reg.x8 == 56#64) = true
      · simp only [h56, ↓reduceIte] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecOpenatPartial_sound hag hgm h
        exact evalSvcRel_det_to_partial (fun _ => syscall_standard_openat h56) h1 h2 h3 h4 h5
      · simp only [Bool.eq_false_iff.mpr h56, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h57 : (s.readReg64 Reg.x8 == 57#64) = true
        · simp only [h57, ↓reduceIte] at h
          by_cases hc0 : regTagLowBytesConc (ps.getGprTag Reg.x0) 4 = true
          · simp only [hc0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hcl : fastExecClose ps.fs with
            | none => rw [hcl] at h; nomatch h
            | some fs' =>
              rw [hcl] at h; injection h with h; subst h
              obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecClosePartial_sound hag hgm hc0 hcl
              exact evalSvcRel_det_to_partial (fun _ => syscall_standard_close h57) h1 h2 h3 h4 h5
          · simp only [Bool.eq_false_iff.mpr hc0, Bool.not_false, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr h57, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h63 : (s.readReg64 Reg.x8 == 63#64) = true
          · simp only [h63, ↓reduceIte] at h
            obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecReadPartial_sound hag hgm h
            exact evalSvcRel_det_to_partial (fun _ => syscall_standard_read h63) h1 h2 h3 h4 h5
          · simp only [Bool.eq_false_iff.mpr h63, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h64 : (s.readReg64 Reg.x8 == 64#64) = true
            · simp only [h64, ↓reduceIte] at h
              obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecWritePartial_sound hag hgm h
              exact evalSvcRel_det_to_partial (fun _ => syscall_standard_write h64) h1 h2 h3 h4 h5
            · simp only [Bool.eq_false_iff.mpr h64, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h80 : (s.readReg64 Reg.x8 == 80#64) = true
              · simp only [h80, ↓reduceIte] at h
                obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecFstatPartial_sound hag hgm h
                exact evalSvcRel_det_to_partial (fun _ => syscall_standard_fstat h80) h1 h2 h3 h4 h5
              · simp only [Bool.eq_false_iff.mpr h80, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h93 : (s.readReg64 Reg.x8 == 93#64 || s.readReg64 Reg.x8 == 94#64) = true
                · simp only [h93, ↓reduceIte] at h
                  by_cases hc0 : (ps.getGprTag Reg.x0 != .conc) = true
                  · simp only [hc0, ↓reduceIte] at h; nomatch h
                  · have hc0' : ps.getGprTag Reg.x0 = .conc := by
                      have := Bool.eq_false_iff.mpr hc0; simp only [bne_eq_false_iff_eq] at this; exact this
                    simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
                    injection h with h; subst h
                    rw [readReg64_eq_of_conc hag hc0']
                    have hsvc_exit : ∀ s', Arm64.Syscall.standard s s' ↔ s' = execExit s := by
                      intro s'; simp only [Bool.or_eq_true] at h93
                      rcases h93 with h93a | h94a
                      · exact syscall_standard_exit h93a
                      · exact syscall_standard_exitGroup h94a
                    exact evalSvcRel_det_to_partial hsvc_exit
                      (agrees_setStatus hag _) (keepsFrozen_refl s.mem)
                      (guardedPreserved_refl _ _)
                      (guardedStaticMapped_setStatus hgm _) rfl
                · simp only [Bool.eq_false_iff.mpr h93, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h96 : (s.readReg64 Reg.x8 == 96#64) = true
                  · simp only [h96, ↓reduceIte] at h; injection h with h; subst h
                    obtain ⟨h1, h2, h3, h4, h5⟩ := agrees_retX0_all hag hgm SIM_TID
                    exact evalSvcRel_det_to_partial (fun _ => syscall_standard_setTidAddress h96) h1 h2 h3 h4 h5
                  · simp only [Bool.eq_false_iff.mpr h96, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h98 : (s.readReg64 Reg.x8 == 98#64) = true
                    · simp only [h98, ↓reduceIte] at h
                      obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecFutexPartial_sound hag hgm h
                      exact evalSvcRel_det_to_partial (fun _ => syscall_standard_futex h98) h1 h2 h3 h4 h5
                    · simp only [Bool.eq_false_iff.mpr h98, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h172 : (s.readReg64 Reg.x8 == 172#64 || s.readReg64 Reg.x8 == 178#64) = true
                      · simp only [h172, ↓reduceIte] at h; injection h with h; subst h
                        have hsvc_pid : ∀ s', Arm64.Syscall.standard s s' ↔ s' = execGetpid s := by
                          intro s'; simp only [Bool.or_eq_true] at h172
                          rcases h172 with h172a | h178a
                          · exact syscall_standard_getpid h172a
                          · exact syscall_standard_gettid h178a
                        obtain ⟨h1, h2, h3, h4, h5⟩ := agrees_retX0_all hag hgm SIM_TID
                        exact evalSvcRel_det_to_partial hsvc_pid h1 h2 h3 h4 h5
                      · simp only [Bool.eq_false_iff.mpr h172, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h214 : (s.readReg64 Reg.x8 == 214#64) = true
                        · simp only [h214, ↓reduceIte] at h
                          obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecBrkPartial_sound hag hgm h
                          exact evalSvcRel_det_to_partial (fun _ => syscall_standard_brk h214) h1 h2 h3 h4 h5
                        · simp only [Bool.eq_false_iff.mpr h214, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases h215 : (s.readReg64 Reg.x8 == 215#64) = true
                          · simp only [h215, ↓reduceIte] at h
                            obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecMunmapPartial_sound hag hgm h
                            exact evalSvcRel_det_to_partial (fun _ => syscall_standard_munmap h215) h1 h2 h3 h4 h5
                          · simp only [Bool.eq_false_iff.mpr h215, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases h222 : (s.readReg64 Reg.x8 == 222#64) = true
                            · simp only [h222, ↓reduceIte] at h
                              exact fastExecMmapPartial_sound hag hgm h222 h
                            · simp only [Bool.eq_false_iff.mpr h222, Bool.false_eq_true, ↓reduceIte] at h
                              by_cases h226 : (s.readReg64 Reg.x8 == 226#64) = true
                              · simp only [h226, ↓reduceIte] at h
                                obtain ⟨h1, h2, h3, h4, h5⟩ := fastExecMprotectPartial_sound hag hgm h
                                exact evalSvcRel_det_to_partial (fun _ => syscall_standard_mprotect h226) h1 h2 h3 h4 h5
                              · simp only [Bool.eq_false_iff.mpr h226, Bool.false_eq_true, ↓reduceIte] at h
                                nomatch h

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundSyscall
