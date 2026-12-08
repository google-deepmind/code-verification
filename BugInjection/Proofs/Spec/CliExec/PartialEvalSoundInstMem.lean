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
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem

/-!
# Partial & Relocatable-`mmap` Memory-Instruction Soundness (`PartialEvalSoundInstMem`)

100% spec-free soundness proofs for all 19 GP, atomic, `DC ZVA`, and AdvSIMD memory instruction
evaluators in `PartialEvalCore` (`LDR`, `LDR (literal)`, `STR`, `LDP`, `STP`, `LDAR`/`STLR`/`LDXR`/
`LDAPR`, `STXR`, `CAS`, `AtomicRMW`/`SWP`, `DC ZVA`, `LDR`/`STR`/`LDP`/`STP` SIMD, `LDR (lit)` SIMD,
`LD1`/`ST1` single, `LD1`/`ST1` multi, `LD2..4`/`ST2..4` multi, and `LD1R`).
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInstMem

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem

/-! ## 1. Common Memory-Instruction Helpers -/

private theorem user_va_limit_eq : USER_VA_LIMIT = 2 ^ 48 := rfl
private theorem max_mmap_size_eq : MAX_MMAP_SIZE = 2 ^ 28 := rfl
private theorem mmap_min_addr_eq : MMAP_MIN_ADDR = 2 ^ 16 := rfl

private theorem writeReg64_mem (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  cases r with
  | gpr _ => simp only [FastState.writeReg64]; split <;> rfl
  | sp => simp only [FastState.writeReg64]; split <;> rfl
  | xzr => rfl

private theorem writeReg_mem (fs : FastState) (w : Width) (r : Reg) (v : BitVec 64) :
    (fs.writeReg w r v).mem = fs.mem := writeReg64_mem fs r _

private theorem writeVReg128_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 128) :
    (fs.writeVReg128 idx v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl

private theorem setPC_mem (fs : FastState) (pc : BitVec 64) :
    (fs.setPC pc).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [FastState.setPC]; split <;> rfl

private theorem advancePC_mem (fs : FastState) : fs.advancePC.mem = fs.mem :=
  setPC_mem fs _

private theorem stepExclOracle_mem (fs : FastState) : (fastStepExclOracle fs).mem = fs.mem := by
  simp [fastStepExclOracle, FastState.withFields_eq]

private theorem cpuState_writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r with
  | sp | xzr => rfl
  | gpr idx => unfold CpuState.writeReg64; split <;> rfl

private theorem cpuState_writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> exact cpuState_writeReg64_mem s r _

private theorem setGprTagChecked_sound {ps ps' : PartialFastState} {r : Reg} {tag : RegTag}
    (h : setGprTagChecked ps r tag = some ps') :
    ps' = ps.setGprTag r tag ∧ (r = .sp → tag = .conc) := by
  unfold setGprTagChecked at h
  by_cases hbad : (r == .sp && tag != .conc) = true
  · simp only [hbad, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at h
    injection h with h
    refine ⟨h.symm, fun hr => ?_⟩
    subst hr
    have h0 := Bool.eq_false_iff.mpr hbad
    have h1 : (tag != .conc) = false := by
      revert h0; cases (tag != .conc) <;> decide
    exact bne_eq_false_iff_eq.mp h1

private theorem guardedStaticMapped_withFs {ps : PartialFastState} {fs' : FastState}
    (h : GuardedStaticMapped ps) (hmem : fs'.mem = ps.fs.mem) :
    GuardedStaticMapped { ps with fs := fs' } :=
  fun p hp => ⟨(h p hp).1, fun a ha => by dsimp only; rw [hmem]; exact (h p hp).2 a ha⟩

private theorem guardedStaticMapped_setGprTag {ps : PartialFastState} (r : Reg) (t : RegTag)
    (h : GuardedStaticMapped ps) : GuardedStaticMapped (ps.setGprTag r t) := by
  have hgs : (ps.setGprTag r t).guardedStatic = ps.guardedStatic := by
    cases r with
    | gpr idx =>
      unfold PartialFastState.setGprTag
      by_cases h31 : (idx == 31#5) = true
      · simp only [h31, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
        cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
    | sp | xzr => rfl
  have hfs : (ps.setGprTag r t).fs = ps.fs := by
    cases r with
    | gpr idx =>
      unfold PartialFastState.setGprTag
      by_cases h31 : (idx == 31#5) = true
      · simp only [h31, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
        cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
    | sp | xzr => rfl
  exact guardedStaticMapped_congr_perm hgs (fun _ _ hm => by rw [hfs]; exact hm) h

private theorem guardedStaticMapped_setVRegTag {ps : PartialFastState} (idx : BitVec 5) (t : VRegTag)
    (h : GuardedStaticMapped ps) : GuardedStaticMapped (ps.setVRegTag idx t) := by
  have hgs : (ps.setVRegTag idx t).guardedStatic = ps.guardedStatic := by
    unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]
  have hfs : (ps.setVRegTag idx t).fs = ps.fs := by
    unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]
  exact guardedStaticMapped_congr_perm hgs (fun _ _ hm => by rw [hfs]; exact hm) h

private theorem guardedStaticMapped_applyWriteback {ps : PartialFastState} (wb : PartialWriteback)
    (h : GuardedStaticMapped ps) : GuardedStaticMapped (PartialEvalCore.applyPartialWriteback ps wb) := by
  cases wb with
  | none => exact h
  | some p =>
    rcases p with ⟨r, v, t⟩
    exact guardedStaticMapped_setGprTag r t (guardedStaticMapped_withFs h (writeReg64_mem _ _ _))

private theorem setGprTag_fs_eq (ps : PartialFastState) (r : Reg) (t : RegTag) :
    (ps.setGprTag r t).fs = ps.fs := by
  cases r with
  | gpr idx =>
    unfold PartialFastState.setGprTag
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
      cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
  | sp | xzr => rfl

private theorem setVRegTag_fs_eq (ps : PartialFastState) (idx : BitVec 5) (t : VRegTag) :
    (ps.setVRegTag idx t).fs = ps.fs := by
  unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]

private theorem setVRegTag_gprTags_eq (ps : PartialFastState) (idx : BitVec 5) (t : VRegTag) :
    (ps.setVRegTag idx t).gprTags = ps.gprTags := by
  unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]

private theorem setVRegTag_mmaps_eq (ps : PartialFastState) (idx : BitVec 5) (t : VRegTag) :
    (ps.setVRegTag idx t).mmaps = ps.mmaps := by
  unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]

private theorem setVRegTag_getGprTag (ps : PartialFastState) (idx : BitVec 5) (t : VRegTag) (r : Reg) :
    (ps.setVRegTag idx t).getGprTag r = ps.getGprTag r := by
  cases r <;> simp only [PartialFastState.getGprTag, setVRegTag_gprTags_eq]

private theorem agrees_writeReg_advancePC {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (w : Width) (r : Reg) {vSh vRe : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => (vSh.truncate 32).zeroExtend 64 | .W64 => vSh)
      (match w with | .W32 => (vRe.truncate 32).zeroExtend 64 | .W64 => vRe) t)
    (hsp : r = .sp → (match w with | .W32 => (vRe.truncate 32).zeroExtend 64 | .W64 => vRe) =
      (match w with | .W32 => (vSh.truncate 32).zeroExtend 64 | .W64 => vSh)) :
    ({ ps with fs := (ps.fs.writeReg w r vSh).advancePC }.setGprTag r t).Agrees ρ
      ((s.writeReg w r vRe).advancePC) := by
  have h1 := agrees_writeReg_tag hag w r ht hsp
  have h2 := agrees_advancePC h1
  have hcomm : ({ ({ ps with fs := ps.fs.writeReg w r vSh }.setGprTag r t) with
      fs := ({ ps with fs := ps.fs.writeReg w r vSh }.setGprTag r t).fs.advancePC } : PartialFastState) =
      ({ ps with fs := (ps.fs.writeReg w r vSh).advancePC }.setGprTag r t) := by
    cases r with
    | sp | xzr => rfl
    | gpr idx =>
      unfold PartialFastState.setGprTag
      by_cases h31 : (idx == 31#5) = true
      · simp only [h31, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
        cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
  rw [hcomm] at h2
  exact h2

private theorem agrees_writeReg_advancePC_checked {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (w : Width) (r : Reg) {vSh vRe : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => (vSh.truncate 32).zeroExtend 64 | .W64 => vSh)
      (match w with | .W32 => (vRe.truncate 32).zeroExtend 64 | .W64 => vRe) t)
    (hsp : r = .sp → t = .conc) :
    ({ ps with fs := (ps.fs.writeReg w r vSh).advancePC }.setGprTag r t).Agrees ρ
      ((s.writeReg w r vRe).advancePC) := by
  apply agrees_writeReg_advancePC hag w r ht
  intro hr
  cases w <;> (rw [hsp hr] at ht; exact ht)

private theorem ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with
  | true => nomatch h
  | false => exact ⟨rfl, h⟩

private theorem vregTag_conc_byteTag (k : Nat) : VRegTag.conc.byteTag k = .conc := by
  unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8 ByteTag8.allConc
  split
  · match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | k + 8 => rfl
  · match k - 8 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | k + 8 => rfl

private theorem stepBytes_ldp_eq (signed : Bool) (w : Width) :
    (if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64) =
    BitVec.ofNat 64 (if signed then 4 else match w with | .W32 => 4 | .W64 => 8) := by
  cases signed <;> cases w <;> rfl

private theorem stepBytes_stp_eq (w : Width) :
    (match w with | .W32 => 4#64 | .W64 => 8#64) =
    BitVec.ofNat 64 (match w with | .W32 => 4 | .W64 => 8) := by
  cases w <;> rfl

private theorem stepBytes_simd_eq (sz : SimdMemSize) :
    (match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64) =
    BitVec.ofNat 64 sz.bytes := by
  cases sz <;> rfl

private theorem agrees_writeVReg128_advancePC {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (idx : BitVec 5) {vSh vRe : BitVec 128} {t : VRegTag}
    (ht : VRegTag.Agrees ρ ps.mmaps.length vSh vRe t) :
    ({ ps with fs := (ps.fs.writeVReg128 idx vSh).advancePC }.setVRegTag idx t).Agrees ρ
      ((s.writeVReg128 idx vRe).advancePC) := by
  have h1 := agrees_writeVReg128_tag hag idx ht
  have h2 := agrees_advancePC h1
  have hcomm : ({ ({ ps with fs := ps.fs.writeVReg128 idx vSh }.setVRegTag idx t) with
      fs := ({ ps with fs := ps.fs.writeVReg128 idx vSh }.setVRegTag idx t).fs.advancePC } : PartialFastState) =
      ({ ps with fs := (ps.fs.writeVReg128 idx vSh).advancePC }.setVRegTag idx t) := by
    unfold PartialFastState.setVRegTag; cases t <;> simp only [withForcedBinTree_eq]
  rw [hcomm] at h2
  exact h2

private theorem fastCheckRegSPAligned_eq_partial {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (r : Reg) :
    fastCheckRegSPAligned ps.fs r = checkRegSPAligned s r := by
  cases r with
  | gpr _ | xzr => rfl
  | sp => simp only [fastCheckRegSPAligned, checkRegSPAligned, fastSpAligned, CpuState.spAligned, hag.sp]

private theorem fastCheckAddrSPAligned_eq_partial {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (addr : AddrMode) :
    fastCheckAddrSPAligned ps.fs addr = checkAddrSPAligned s addr := by
  cases addr <;> simp [fastCheckAddrSPAligned, checkAddrSPAligned, fastCheckRegSPAligned_eq_partial hag]

private theorem setMem_agrees_p {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    {fm' : FastMem} {mt' : BinTree LineTag} {m' : Memory}
    (hag : ps.Agrees ρ s)
    (hm' : MemAgrees ρ { ps with fs := ps.fs.setMem fm', memTags := mt' } m') :
    ({ ps with fs := ps.fs.setMem fm', memTags := mt' }).Agrees ρ (s.setMem m') := by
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
    { gprs := fun idx hlt => by dsimp only; rw [h1]; exact hag.gprs idx hlt
      vregs := fun idx => by dsimp only; rw [h2]; exact hag.vregs idx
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

private theorem memAgrees_swap_memTags {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    {mt1 mt2 : BinTree LineTag}
    (hm : MemAgrees ρ { ps with memTags := mt1 } m)
    (heq : ∀ a : BitVec 64, getMemTagAt mt2 a.toNat = getMemTagAt mt1 a.toNat) :
    MemAgrees ρ { ps with memTags := mt2 } m :=
  { mmapsWf := hm.mmapsWf
    relBounds := hm.relBounds
    relDisjoint := hm.relDisjoint
    relDisjointStatic := hm.relDisjointStatic
    staticGapBounds := hm.staticGapBounds
    staticGapUnmapped := hm.staticGapUnmapped
    shadowFresh := hm.shadowFresh
    shadowPerm := hm.shadowPerm
    userVa := hm.userVa
    noLazyFree := hm.noLazyFree
    shadowNoLazyFree := hm.shadowNoLazyFree
    staticCells := fun a ha hnot => by
      obtain ⟨hp, han, hb⟩ := hm.staticCells a ha hnot
      refine ⟨hp, han, fun hmp => ?_⟩
      dsimp only [PartialFastState.getMemTag] at hb ⊢
      rw [heq a]; exact hb hmp
    mmapCells := fun r hrmem hact off hoff => by
      obtain ⟨hp, han, hb⟩ := hm.mmapCells r hrmem hact off hoff
      refine ⟨hp, han, ?_⟩
      dsimp only [PartialFastState.getMemTag] at hb ⊢
      rw [heq]; exact hb }

private def shiftRA (ra : ResolvedAddr) (d : Nat) : ResolvedAddr :=
  match ra with
  | .static a => .static (a + BitVec.ofNat 64 d)
  | .rel id sz off => .rel id sz (off + BitVec.ofNat 64 d)

private theorem shiftRA_shadowEa (ra : ResolvedAddr) (d : Nat) :
    (shiftRA ra d).shadowEa = ra.shadowEa + BitVec.ofNat 64 d := by
  cases ra with
  | static _ => rfl
  | rel _ _ _ => dsimp only [shiftRA, ResolvedAddr.shadowEa]; rw [BitVec.add_assoc]

private theorem shiftRA_realEa (ρ : Nat → BitVec 64) (ra : ResolvedAddr) (d : Nat) :
    (shiftRA ra d).realEa ρ = ra.realEa ρ + BitVec.ofNat 64 d := by
  cases ra with
  | static _ => rfl
  | rel _ _ _ => dsimp only [shiftRA, ResolvedAddr.realEa]; rw [BitVec.add_assoc]

private theorem shiftRA_valid {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {d n total : Nat}
    (hsum : d + n ≤ total) (hv : resolvedAddrValid ps total ra) :
    resolvedAddrValid ps n (shiftRA ra d) := by
  cases ra with
  | static a =>
    simp only [resolvedAddrValid] at hv
    dsimp only [shiftRA, resolvedAddrValid]
    have := user_va_limit_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, hact, hle⟩
    have hwf := hm.mmapsWf.2.1 r hrmem
    have := max_mmap_size_eq
    refine ⟨r, hrmem, rfl, rfl, hact, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega

private theorem shiftRA_guarded {ps : PartialFastState} {ra : ResolvedAddr} {d n total : Nat}
    (hsum : d + n ≤ total) (hv : resolvedAddrValid ps total ra)
    (hg : resolvedOverlapsGuarded ps ra total = false) :
    resolvedOverlapsGuarded ps (shiftRA ra d) n = false := by
  cases ra with
  | rel _ _ _ => rfl
  | static a =>
    simp only [resolvedAddrValid] at hv
    unfold resolvedOverlapsGuarded at hg ⊢
    dsimp only [shiftRA]
    cases hgs : ps.guardedStatic with
    | nil => rfl
    | cons hd tl =>
      rw [hgs] at hg
      unfold overlapsGuarded at hg ⊢
      rw [List.any_eq_false] at hg ⊢
      intro p hp
      have h1 := hg p hp
      simp only [decide_eq_true_eq] at h1 ⊢
      have := user_va_limit_eq
      have ha : (a + BitVec.ofNat 64 d).toNat = a.toNat + d := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [ha]; omega

private theorem resolvedAddrValid_sub {ps : PartialFastState} {ra : ResolvedAddr} {n1 n2 : Nat}
    (hle : n1 ≤ n2) (hv : resolvedAddrValid ps n2 ra) :
    resolvedAddrValid ps n1 ra := by
  cases ra with
  | static _ => exact Nat.le_trans (Nat.add_le_add_left hle _) hv
  | rel _ _ _ =>
    rcases hv with ⟨r, h1, h2, h3, h4, h5⟩
    exact ⟨r, h1, h2, h3, h4, by omega⟩

private theorem resolvedOverlapsGuarded_sub {ps : PartialFastState} {ra : ResolvedAddr}
    {n1 n2 : Nat} (hle : n1 ≤ n2) (hg : resolvedOverlapsGuarded ps ra n2 = false) :
    resolvedOverlapsGuarded ps ra n1 = false := by
  cases ra with
  | rel _ _ _ => rfl
  | static a =>
    unfold resolvedOverlapsGuarded at hg ⊢
    cases hgs : ps.guardedStatic with
    | nil => rfl
    | cons hd tl =>
      rw [hgs] at hg
      unfold overlapsGuarded at hg ⊢
      rw [List.any_eq_false] at hg ⊢
      intro p hp; have h1 := hg p hp
      simp only [decide_eq_true_eq] at h1 ⊢; omega

private theorem setMem_setMem (fs : FastState) (fm1 fm2 : FastMem) :
    (fs.setMem fm1).setMem fm2 = fs.setMem fm2 := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  rcases fm1 with ⟨_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl

private theorem mem_write8_perm (m : Memory) (a : BitVec 64) (v : BitVec 8) (b : BitVec 64) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.write8 Mem.perm
  dsimp only
  by_cases h : b = a
  · subst h; simp only [↓reduceIte]
    cases hcell : m.cells b with
    | none => rfl
    | some p =>
      rcases p with ⟨pv, _⟩
      cases pv with
      | none => rfl
      | some q => rfl
  · simp only [h, ↓reduceIte]

private theorem mem_write8_canWrite_eq (m : Memory) (a : BitVec 64) (v : BitVec 8)
    (b : BitVec 64) (n : Nat) :
    (m.write8 a v).canWrite b n = m.canWrite b n := by
  have hall : ∀ k (x : BitVec 64),
      (m.write8 a v).allPerm (fun p => p.w && !p.x) x k = m.allPerm (fun p => p.w && !p.x) x k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; unfold Mem.allPerm
      simp only [mem_write8_perm, ih]
  unfold Mem.canWrite
  exact hall n b

private theorem mem_writeSized_canWrite_eq (m : Memory) (sz : MemWidth) (a : BitVec 64)
    (v : BitVec 64) (b : BitVec 64) (n : Nat) :
    (m.writeSized sz a v).canWrite b n = m.canWrite b n := by
  cases sz <;> simp [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, mem_write8_canWrite_eq]

private theorem mem_writeSimdSized_canWrite_eq (m : Memory) (sz : SimdMemSize) (a : BitVec 64)
    (v : BitVec 128) (b : BitVec 64) (n : Nat) :
    (m.writeSimdSized sz a v).canWrite b n = m.canWrite b n := by
  cases sz <;> simp [Mem.writeSimdSized, Mem.write16, Mem.write32, Mem.write64, Mem.write128, mem_write8_canWrite_eq]

private theorem fastMem_writeSized_canWrite_eq (fm : FastMem) (sz : MemWidth) (a : BitVec 64)
    (v : BitVec 64) (b : BitVec 64) (n : Nat) :
    (fm.writeSized sz a v).canWrite b n = fm.canWrite b n := by
  have hag0 := fastMem_agrees_toMemory fm
  have hag1 := FastMem.writeSized_agrees hag0 sz a v
  rw [FastMem.canWrite_eq hag1, FastMem.canWrite_eq hag0]
  exact mem_writeSized_canWrite_eq _ sz a v b n

private theorem fastMem_writeSimdSized_canWrite_eq (fm : FastMem) (sz : SimdMemSize) (a : BitVec 64)
    (v : BitVec 128) (b : BitVec 64) (n : Nat) :
    (fm.writeSimdSized sz a v).canWrite b n = fm.canWrite b n := by
  have hag0 := fastMem_agrees_toMemory fm
  have hag1 := FastMem.writeSimdSized_agrees hag0 sz a v
  rw [FastMem.canWrite_eq hag1, FastMem.canWrite_eq hag0]
  exact mem_writeSimdSized_canWrite_eq _ sz a v b n

private theorem canWrite_split_fastMem {fm : FastMem} {a : BitVec 64} {n1 n2 : Nat}
    (h : fm.canWrite a (n1 + n2) = true) :
    fm.canWrite a n1 = true ∧ fm.canWrite (a + BitVec.ofNat 64 n1) n2 = true := by
  have hag0 := fastMem_agrees_toMemory fm
  rw [FastMem.canWrite_eq hag0] at h ⊢
  rw [FastMem.canWrite_eq hag0]
  exact canWrite_split h

private theorem canRead_split_fastMem {fm : FastMem} {a : BitVec 64} {n1 n2 : Nat}
    (h : fm.canRead a (n1 + n2) = true) :
    fm.canRead a n1 = true ∧ fm.canRead (a + BitVec.ofNat 64 n1) n2 = true := by
  have hag0 := fastMem_agrees_toMemory fm
  rw [FastMem.canRead_eq hag0] at h ⊢
  rw [FastMem.canRead_eq hag0]
  have h1 : (fastMemToMemory fm).allPerm (·.r) a (n1 + n2) = true ∧
      (fastMemToMemory fm).allMetaReadable a (n1 + n2) = true := by
    unfold Mem.canRead at h; exact Bool.and_eq_true _ _ |>.mp h
  have hr1 : (fastMemToMemory fm).allPerm (·.r) a n1 = true :=
    allPerm_of_bytes fun k hk => allPerm_mem_byte (by omega) h1.1
  have hr2 : (fastMemToMemory fm).allPerm (·.r) (a + BitVec.ofNat 64 n1) n2 = true :=
    allPerm_of_bytes fun k hk => by
      have hadd : (a + BitVec.ofNat 64 n1) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (n1 + k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd]; exact allPerm_mem_byte (by omega) h1.1
  have hmr_split : ∀ (k1 k2 : Nat) (b : BitVec 64),
      (fastMemToMemory fm).allMetaReadable b (k1 + k2) = true →
      (fastMemToMemory fm).allMetaReadable b k1 = true ∧
      (fastMemToMemory fm).allMetaReadable (b + BitVec.ofNat 64 k1) k2 = true := by
    intro k1
    induction k1 with
    | zero =>
      intro k2 b h0
      simp only [Nat.zero_add, BitVec.add_zero] at h0 ⊢
      exact ⟨rfl, h0⟩
    | succ k1 ih =>
      intro k2 b h0
      have heq : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
      rw [heq] at h0
      dsimp only [Mem.allMetaReadable] at h0 ⊢
      simp only [Bool.and_eq_true] at h0
      obtain ⟨hl, hr⟩ := ih k2 (b + 1#64) h0.2
      have hadd : (b + 1#64) + BitVec.ofNat 64 k1 = b + BitVec.ofNat 64 (k1 + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [hadd] at hr
      exact ⟨by simp only [h0.1, hl, Bool.and_self], hr⟩
  obtain ⟨hl1, hl2⟩ := hmr_split n1 n2 a h1.2
  exact ⟨by unfold Mem.canRead; simp only [hr1, hl1, Bool.and_self],
         by unfold Mem.canRead; simp only [hr2, hl2, Bool.and_self]⟩

private theorem readMemByteTag8_get' {mt : BinTree LineTag} {shEa : BitVec 64} {len j : Nat}
    (hj : j < 8) :
    (readMemByteTag8 mt shEa len).get j =
      if j < len then getMemTagAt mt (shEa + BitVec.ofNat 64 j).toNat else .conc := by
  unfold readMemByteTag8
  cases mt with
  | empty =>
    have hgt : getMemTagAt .empty (shEa + BitVec.ofNat 64 j).toNat = .conc := by
      rw [getMemTagAt_eq, btGet_empty]
    rw [hgt]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [ByteTag8.get, ByteTag8.allConc]
    | j + 8 => omega
  | twig _ _ | branch _ _ =>
    match j with
    | 0 => simp only [ByteTag8.get, BitVec.add_zero]
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [ByteTag8.get]
    | j + 8 => omega

private theorem extractLsb'_readSized_unsigned_eq (m : Memory) (sz : MemWidth) (a : BitVec 64)
    {j : Nat} (hj : j < 8) :
    (m.readSized sz false a).extractLsb' (8 * j) 8 =
      if j < sz.bytes then m.read8 (a + BitVec.ofNat 64 j) else 0#8 := by
  have hbits_eq : ∀ (x y : BitVec 8), (∀ i < 8, x.getLsbD i = y.getLsbD i) → x = y :=
    fun _ _ h => BitVec.eq_of_getLsbD_eq h
  have hze : ∀ {n : Nat} (x : BitVec n) (k : Nat), k < 64 → (x.zeroExtend 64).getLsbD k = x.getLsbD k := by
    intro n x k hk
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  have happ : ∀ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (k : Nat),
      (hi ++ lo).getLsbD k = if k < 8 then lo.getLsbD k else hi.getLsbD (k - 8) :=
    fun hi lo k => BitVec.getLsbD_append
  cases sz with
  | B8 =>
    simp only [Mem.readSized, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
    apply hbits_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hze _ _ (by omega)]
    match j with
    | 0 => simp only [Nat.lt_one_iff, ↓reduceIte, Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    | j + 1 =>
      have hge : ¬ (j + 1 < 1) := by omega
      simp only [hge, ↓reduceIte, BitVec.getLsbD_zero]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  | H16 =>
    simp only [Mem.readSized, Mem.read16, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
    apply hbits_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hze _ _ (by omega)]
    match j with
    | 0 =>
      simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
        BitVec.add_zero, happ, hi]
    | 1 =>
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, happ,
        show ¬ (8 * 1 + i < 8) by omega, show 8 * 1 + i - 8 = i by omega]
    | j + 2 =>
      have hge : ¬ (j + 2 < 2) := by omega
      simp only [hge, ↓reduceIte, BitVec.getLsbD_zero]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  | W32 =>
    simp only [Mem.readSized, Mem.read32, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
    apply hbits_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hze _ _ (by omega)]
    match j with
    | 0 =>
      simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
        BitVec.add_zero, happ, hi]
    | 1 =>
      simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, happ,
        show ¬ (8 * 1 + i < 8) by omega, show 8 * 1 + i - 8 = i by omega, hi]
    | 2 =>
      simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, happ,
        show ¬ (8 * 2 + i < 8) by omega, show ¬ (8 * 2 + i - 8 < 8) by omega,
        show 8 * 2 + i - 8 - 8 = i by omega, hi]
    | 3 =>
      simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, happ,
        show ¬ (8 * 3 + i < 8) by omega, show ¬ (8 * 3 + i - 8 < 8) by omega,
        show ¬ (8 * 3 + i - 8 - 8 < 8) by omega, show 8 * 3 + i - 8 - 8 - 8 = i by omega]
    | j + 4 =>
      have hge : ¬ (j + 4 < 4) := by omega
      simp only [hge, ↓reduceIte, BitVec.getLsbD_zero]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  | X64 =>
    simp only [Mem.readSized, Mem.read64, MemWidth.bytes, hj, ↓reduceIte]
    apply hbits_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    match j with
    | 0 => simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero, happ, hi, ↓reduceIte]
    | 1 =>
      simp only [happ, show ¬ (8 * 1 + i < 8) by omega, show 8 * 1 + i - 8 = i by omega, hi, ↓reduceIte]
    | 2 =>
      simp only [happ, show ¬ (8 * 2 + i < 8) by omega, show ¬ (8 * 2 + i - 8 < 8) by omega,
        show 8 * 2 + i - 8 - 8 = i by omega, hi, ↓reduceIte]
    | 3 =>
      simp only [happ, show ¬ (8 * 3 + i < 8) by omega, show ¬ (8 * 3 + i - 8 < 8) by omega,
        show ¬ (8 * 3 + i - 8 - 8 < 8) by omega, show 8 * 3 + i - 8 - 8 - 8 = i by omega, hi, ↓reduceIte]
    | 4 =>
      simp only [happ, show ¬ (8 * 4 + i < 8) by omega, show ¬ (8 * 4 + i - 8 < 8) by omega,
        show ¬ (8 * 4 + i - 8 - 8 < 8) by omega, show ¬ (8 * 4 + i - 8 - 8 - 8 < 8) by omega,
        show 8 * 4 + i - 8 - 8 - 8 - 8 = i by omega, hi, ↓reduceIte]
    | 5 =>
      simp only [happ, show ¬ (8 * 5 + i < 8) by omega, show ¬ (8 * 5 + i - 8 < 8) by omega,
        show ¬ (8 * 5 + i - 8 - 8 < 8) by omega, show ¬ (8 * 5 + i - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 5 + i - 8 - 8 - 8 - 8 < 8) by omega,
        show 8 * 5 + i - 8 - 8 - 8 - 8 - 8 = i by omega, hi, ↓reduceIte]
    | 6 =>
      simp only [happ, show ¬ (8 * 6 + i < 8) by omega, show ¬ (8 * 6 + i - 8 < 8) by omega,
        show ¬ (8 * 6 + i - 8 - 8 < 8) by omega, show ¬ (8 * 6 + i - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 6 + i - 8 - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 6 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show 8 * 6 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega, hi, ↓reduceIte]
    | 7 =>
      simp only [happ, show ¬ (8 * 7 + i < 8) by omega, show ¬ (8 * 7 + i - 8 < 8) by omega,
        show ¬ (8 * 7 + i - 8 - 8 < 8) by omega, show ¬ (8 * 7 + i - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show 8 * 7 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega, ↓reduceIte]
    | j + 8 => omega

private def atomicWidth : MemWidth → Width
  | .X64 => .W64
  | _ => .W32

private theorem readSized_unsigned_eq_of_lowBytesConc {ρ : Nat → BitVec 64}
    {ps : PartialFastState} {m : Memory} {ra : ResolvedAddr} {sz : MemWidth}
    (hm : MemAgrees ρ ps m) (hv : resolvedAddrValid ps sz.bytes ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true)
    (hlow : regTagLowBytesConc (readMemRegTag ps.memTags (atomicWidth sz) sz false ra.shadowEa) sz.bytes = true) :
    ps.fs.mem.readSized sz false ra.shadowEa = m.readSized sz false (ra.realEa ρ) := by
  have hread := resolved_readSized_agrees hm (atomicWidth sz) sz false hv hcr
  have hsz8 : sz.bytes ≤ 8 := by cases sz <;> decide
  have heq_low := regTagLowBytesConc_eq hread hsz8 hlow
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.readSized_eq hagSh]
  apply bv64_eq_of_bytes_eq; intro j hj
  by_cases hjsz : j < sz.bytes
  · have h1 := heq_low j hjsz
    cases sz with
    | B8 | H16 | W32 =>
      dsimp only [atomicWidth] at h1
      have htr : ∀ (v : BitVec 64),
          ((v.truncate 32).zeroExtend 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := by
        intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
        have hlt32 : 8 * j + i < 32 := by simp only [MemWidth.bytes] at hjsz; omega
        have hlt64 : 8 * j + i < 64 := by omega
        simp only [hlt32, hlt64, decide_true, Bool.true_and]
      rw [htr, htr, FastMem.readSized_eq hagSh] at h1
      exact h1
    | X64 =>
      dsimp only [atomicWidth] at h1; rw [FastMem.readSized_eq hagSh] at h1; exact h1
  · rw [extractLsb'_readSized_unsigned_eq _ sz _ hj, extractLsb'_readSized_unsigned_eq _ sz _ hj]
    simp only [hjsz, ↓reduceIte]

private theorem applySimdPostIdx_sound {ρ : Nat → BitVec 64} {ps ps1 ps' : PartialFastState}
    {s s1 : State}
    (hag : ps.Agrees ρ s) (hag1 : ps1.Agrees ρ s1) (hgm1 : GuardedStaticMapped ps1)
    {rn : Reg} {ra : ResolvedAddr} {postIdx : Bool} {rm : BitVec 5} {total : Nat}
    (hrm_eq : ps1.getGprTag (Reg.fromZRBits rm) = ps.getGprTag (Reg.fromZRBits rm))
    (hrm_val : ps1.fs.readReg64 (Reg.fromZRBits rm) = ps.fs.readReg64 (Reg.fromZRBits rm))
    (hreal : ra.realEa ρ = s.readReg64 rn)
    (hv : resolvedAddrValid ps total ra)
    (hmmaps : ps1.mmaps.length = ps.mmaps.length)
    (h : applySimdPostIdx ps1 rn ra postIdx rm total = some ps') :
    let ea := s.readReg64 rn
    let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
    let s' := if postIdx then (s1.writeReg64 rn (ea + inc)).advancePC else s1.advancePC
    ps'.Agrees ρ s' ∧ s'.mem = s1.mem ∧ GuardedStaticMapped ps' := by
  unfold applySimdPostIdx at h
  by_cases hpi : postIdx = true
  · subst hpi
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hrm_bad : (rm != 31#5 && ps1.getGprTag (Reg.fromZRBits rm) != .conc) = true
    · simp only [hrm_bad, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hrm_bad, Bool.false_eq_true, ↓reduceIte] at h
      have hinc_eq : (if rm == 31#5 then BitVec.ofNat 64 total else ps1.fs.readReg64 (Reg.fromZRBits rm)) =
          (if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)) := by
        by_cases h31 : (rm == 31#5) = true
        · simp only [h31, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
          have hne : (rm != 31#5) = true := by
            simp only [bne_iff_ne]; intro he; exact h31 (beq_iff_eq.mpr he)
          have hc : ps1.getGprTag (Reg.fromZRBits rm) = .conc := by
            have h0 := Bool.eq_false_iff.mpr hrm_bad
            simp only [hne, Bool.true_and, bne_eq_false_iff_eq] at h0; exact h0
          rw [hrm_val]; exact readReg64_eq_of_conc hag (hrm_eq.symm.trans hc)
      set inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
      rw [hinc_eq] at h
      cases ra with
      | static ea =>
        dsimp only [ResolvedAddr.realEa] at hreal
        dsimp only at h; injection h with h; subst h
        rw [← hreal]
        have hag' := agrees_writeReg_advancePC hag1 .W64 rn (vSh := ea + inc) (vRe := ea + inc)
          (t := .conc) rfl (fun _ => rfl)
        exact ⟨hag', rfl,
          guardedStaticMapped_setGprTag rn .conc
            (guardedStaticMapped_withFs hgm1 (by rw [advancePC_mem, writeReg64_mem]))⟩
      | rel id sz off =>
        dsimp only [ResolvedAddr.realEa] at hreal
        dsimp only at h
        by_cases hsp : (rn == .sp) = true
        · simp only [hsp, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          rcases hv with ⟨r, hrmem, rfl, _, _, _⟩
          have hid_lt : r.id < ps1.mmaps.length := by
            rw [hmmaps]; exact (hag.mem.mmapsWf.2.1 r hrmem).1
          have htag : RegTag.Agrees ρ ps1.mmaps.length
              (shadowBaseOfId r.id + (off + inc)) (s.readReg64 rn + inc) (.relPtr r.id (off + inc)) :=
            ⟨hid_lt, rfl, by rw [← hreal, BitVec.add_assoc]⟩
          have hnotsp : rn = .sp → s.readReg64 rn + inc = shadowBaseOfId r.id + (off + inc) := by
            intro he; subst he; exact absurd (show (Reg.sp == Reg.sp) = true by rfl) hsp
          have hag' := agrees_writeReg_advancePC hag1 .W64 rn htag hnotsp
          exact ⟨hag', rfl,
            guardedStaticMapped_setGprTag rn (.relPtr r.id (off + inc))
              (guardedStaticMapped_withFs hgm1 (by rw [advancePC_mem, writeReg64_mem]))⟩
  · have hpiF : postIdx = false := Bool.eq_false_iff.mpr hpi
    subst hpiF
    simp only [Bool.not_false, ↓reduceIte] at h ⊢
    injection h with h; subst h
    exact ⟨agrees_advancePC hag1, rfl, guardedStaticMapped_withFs hgm1 (advancePC_mem _)⟩

private theorem applyPartialWriteback_of_resolve {ρ : Nat → BitVec 64} {ps ps1 : PartialFastState}
    {s s1 : State} {addr : AddrMode} {n : Nat} {ra : ResolvedAddr} {wb : PartialWriteback}
    (hag : ps.Agrees ρ s) (hag1 : ps1.Agrees ρ s1) (hmmaps : ps1.mmaps.length = ps.mmaps.length)
    (hres : ps.resolveAddrMode addr n = some (ra, wb)) :
    (PartialEvalCore.applyPartialWriteback ps1 wb).Agrees ρ
      (match (evalAddrMode s addr).2 with | some (base, newBase) => s1.writeReg64 base newBase | none => s1) := by
  obtain ⟨_, _, hwb⟩ := resolveAddrMode_sound hag hres
  cases wb with
  | none =>
    cases h2 : (evalAddrMode s addr).2 with
    | none => exact hag1
    | some _ => rw [h2] at hwb; exact False.elim hwb
  | some p =>
    rcases p with ⟨r1, sh1, t1⟩
    cases h2 : (evalAddrMode s addr).2 with
    | none => rw [h2] at hwb; exact False.elim hwb
    | some q =>
      rcases q with ⟨r2, re2⟩
      rw [h2] at hwb
      rcases hwb with ⟨rfl, hsp, ht⟩
      exact agrees_writeReg64_tag hag1 r1 (hmmaps ▸ ht) (fun hr => by
        have hc := hsp hr; rw [hc] at ht; exact ht)

private theorem writeVReg128_readReg64 (fs : FastState) (vt : BitVec 5) (v : BitVec 128) (r : Reg) :
    (fs.writeVReg128 vt v).readReg64 r = fs.readReg64 r := by
  have h0 := fastStateToState_agrees fs
  have h1 := FastState.writeVReg128_agrees h0 vt v
  rw [FastState.readReg64_eq h1, FastState.readReg64_eq h0]
  cases r <;> rfl

/-! ## 2. GP Load, Store, Pair, Atomic, and `DC ZVA` Soundness -/

theorem fastExecLdrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {sz : MemWidth} {signed : Bool} {rt : Reg} {addr : AddrMode}
    (h : fastExecLdrPartial w sz signed rt addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldr w sz signed rt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldr w sz signed rt addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldr w sz signed rt addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdrPartial at h
  dsimp only [execInstPure, execLdr]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolveAddrMode addr sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      by_cases hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hps', hrt_sp⟩ := setGprTagChecked_sound h
        subst hps'
        have hcr_m : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true := by
          rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
        simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hread := resolved_readSized_agrees hag.mem w sz signed hv hcr
        rw [hreal] at hread
        have hwb_ag := applyPartialWriteback_of_resolve hag hag rfl hres
        have hgm1 := guardedStaticMapped_applyWriteback wb hgm
        have hmmaps1 : (PartialEvalCore.applyPartialWriteback ps wb).mmaps.length = ps.mmaps.length := by
          cases wb with
          | none => rfl
          | some p =>
            rcases p with ⟨r, v, t⟩
            dsimp only [PartialEvalCore.applyPartialWriteback]
            cases r with
            | sp | xzr => rfl
            | gpr idx =>
              unfold PartialFastState.setGprTag
              by_cases h31 : (idx == 31#5) = true
              · simp only [h31, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
                cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
        rw [← hmmaps1] at hread
        have hag' := agrees_writeReg_advancePC_checked hwb_ag w rt hread hrt_sp
        refine ⟨hag', ?_, ?_, ?_⟩
        · cases (evalAddrMode s addr).2 <;> exact keepsFrozen_refl _
        · cases (evalAddrMode s addr).2 <;> exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag rt _
            (guardedStaticMapped_withFs hgm1 (by rw [advancePC_mem, writeReg_mem]))
      · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecLdrLitPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {signed : Bool} {rt : Reg} {offset : BitVec 64}
    (h : fastExecLdrLitPartial w signed rt offset ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldrLit w signed rt offset) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrLit w signed rt offset) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldrLit w signed rt offset) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdrLitPartial at h
  dsimp only [execInstPure, execLdrLit]
  set sz : MemWidth := if signed then .W32 else (w : MemWidth)
  set ea := ps.fs.pc + offset
  have hea_eq : s.pc + offset = ea := by rw [← hag.pc]
  by_cases hlim : (!decide (ea.toNat + sz.bytes ≤ USER_VA_LIMIT)) = true
  · simp only [hlim, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at h
    have hv : resolvedAddrValid ps sz.bytes (.static ea) := by
      have h0 := Bool.eq_false_iff.mpr hlim
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    by_cases hcr : ps.fs.mem.canRead ea sz.bytes = true
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hps', hrt_sp⟩ := setGprTagChecked_sound h
      subst hps'
      have hcr_m : s.mem.canRead ea sz.bytes = true :=
        resolved_canRead_of_shadow hag.mem hv hcr
      rw [hea_eq]
      simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hread := resolved_readSized_agrees hag.mem w sz signed hv hcr
      dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hread
      refine ⟨agrees_writeReg_advancePC_checked hag w rt hread hrt_sp, keepsFrozen_refl _,
        guardedPreserved_refl _ _,
        guardedStaticMapped_setGprTag rt _
          (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecStrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (h : fastExecStrPartial sz rt addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.str sz rt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.str sz rt addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.str sz rt addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecStrPartial at h
  dsimp only [execInstPure, execStr]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolveAddrMode addr sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      by_cases hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
        · simp only [hgd, ↓reduceIte] at h; nomatch h
        · have hgdF := Bool.eq_false_iff.mpr hgd
          simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          have hcw_m : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true := by
            rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
          simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
              ((ps.fs.readReg64 rt).extractLsb' (8 * j) 8)
              ((s.readReg64 rt).extractLsb' (8 * j) 8)
              ((ps.getGprTag rt).toByteTag8.get j) := by
            intro j hj
            exact regTag_toByteTag8_agrees (readReg64_agrees hag rt) j
              (Nat.lt_of_lt_of_le hj (by cases sz <;> decide))
          obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv hcw hgdF hbs
          rw [hreal] at hm' hkf hgp
          have hag1 := setMem_agrees_p hag hm'
          have hwb_ag := applyPartialWriteback_of_resolve hag hag1 rfl hres
          refine ⟨agrees_advancePC hwb_ag, ?_, ?_, ?_⟩
          · cases (evalAddrMode s addr).2 <;> exact hkf
          · cases (evalAddrMode s addr).2 <;> exact hgp
          · exact guardedStaticMapped_withFs (guardedStaticMapped_applyWriteback wb hgm1) (advancePC_mem _)
      · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem setGprTag_mmaps_length (q : PartialFastState) (r : Reg) (t : RegTag) :
    (q.setGprTag r t).mmaps.length = q.mmaps.length := by
  cases r with
  | sp | xzr => rfl
  | gpr idx =>
    unfold PartialFastState.setGprTag
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
      cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]

private theorem applyPartialWriteback_mmaps_length (ps : PartialFastState)
    (wb : Option (Reg × BitVec 64 × RegTag)) :
    (PartialEvalCore.applyPartialWriteback ps wb).mmaps.length = ps.mmaps.length := by
  cases wb with
  | none => rfl
  | some p => rcases p with ⟨r, v, t⟩; exact setGprTag_mmaps_length _ r t

private theorem fastExecLdpPartial_body_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (outW : Width) (sz : MemWidth) (signed0 : Bool) (stepNat : Nat)
    (hsz_bytes : sz.bytes = stepNat)
    (rt1 rt2 : Reg) (addr : AddrMode)
    (h : (match ps.resolveAddrMode addr (2 * stepNat) with
      | none => none
      | some (ra, wb) =>
        let stepBytes := BitVec.ofNat 64 stepNat
        if !(ps.fs.mem.canRead ra.shadowEa sz.bytes &&
             ps.fs.mem.canRead (ra.shadowEa + stepBytes) sz.bytes) then none
        else
          let v1 := ps.fs.mem.readSized sz signed0 ra.shadowEa
          let v2 := ps.fs.mem.readSized sz signed0 (ra.shadowEa + stepBytes)
          let t1 := readMemRegTag ps.memTags outW sz signed0 ra.shadowEa
          let t2 := readMemRegTag ps.memTags outW sz signed0 (ra.shadowEa + stepBytes)
          if (rt1 == .sp && t1 != .conc) || (rt2 == .sp && t2 != .conc) then none
          else
            let ps1 := PartialEvalCore.applyPartialWriteback ps wb
            let ps2 := ({ ps1 with fs := ps1.fs.writeReg outW rt1 v1 }).setGprTag rt1 t1
            let ps3 := ({ ps2 with fs := (ps2.fs.writeReg outW rt2 v2).advancePC }).setGprTag rt2 t2
            some ps3) = some ps') :
    let stepBytes := BitVec.ofNat 64 stepNat
    let (realEa, realWb) := evalAddrMode s addr
    let sRes :=
      if !(s.mem.canRead realEa sz.bytes && s.mem.canRead (realEa + stepBytes) sz.bytes) then
        s.setStatus (.Exception "permission fault")
      else
        let v1 := s.mem.readSized sz signed0 realEa
        let v2 := s.mem.readSized sz signed0 (realEa + stepBytes)
        let s1 := match realWb with | some (r, v) => s.writeReg64 r v | none => s
        let s2 := s1.writeReg outW rt1 v1
        let s3 := s2.writeReg outW rt2 v2
        s3.advancePC
    ps'.Agrees ρ sRes ∧
    s.mem.KeepsFrozen sRes.mem ∧
    GuardedPreserved ps.guardedStatic s.mem sRes.mem ∧
    GuardedStaticMapped ps' := by
  let stepBytes : BitVec 64 := BitVec.ofNat 64 stepNat
  rcases hev : evalAddrMode s addr with ⟨realEa, realWb⟩
  dsimp only
  cases hres : ps.resolveAddrMode addr (2 * stepNat) with
  | none => rw [hres] at h; nomatch h
  | some p =>
    rcases p with ⟨ra, wb⟩
    rw [hres] at h; dsimp only at h
    obtain ⟨hv, hreal, _⟩ := resolveAddrMode_sound hag hres
    rw [hev] at hreal; dsimp only at hreal
    obtain ⟨hcrF, h⟩ := ite_none_eq_some h
    have hcr : (ps.fs.mem.canRead ra.shadowEa sz.bytes &&
        ps.fs.mem.canRead (ra.shadowEa + stepBytes) sz.bytes) = true := by
      simp only [Bool.not_eq_false'] at hcrF; exact hcrF
    obtain ⟨hcr1, hcr2⟩ := Bool.and_eq_true _ _ |>.mp hcr
    obtain ⟨hsp_bad', h⟩ := ite_none_eq_some h
    injection h with h; subst h
    have hv1 : resolvedAddrValid ps sz.bytes ra :=
      resolvedAddrValid_sub (by omega) hv
    have hv2 : resolvedAddrValid ps sz.bytes (shiftRA ra stepNat) :=
      shiftRA_valid hag.mem (by omega) hv
    have hcr_m1 : s.mem.canRead realEa sz.bytes = true := by
      rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv1 hcr1
    have hcr_m2 : s.mem.canRead (realEa + stepBytes) sz.bytes = true := by
      rw [← hreal, ← shiftRA_realEa ρ ra stepNat]
      exact resolved_canRead_of_shadow hag.mem hv2 (by rw [shiftRA_shadowEa]; exact hcr2)
    have hcr_both : (s.mem.canRead realEa sz.bytes &&
        s.mem.canRead (realEa + stepBytes) sz.bytes) = true := by
      rw [hcr_m1, hcr_m2]; rfl
    rw [show (s.mem.canRead realEa sz.bytes && s.mem.canRead (realEa + BitVec.ofNat 64 stepNat) sz.bytes) = true from hcr_both]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hread1 := resolved_readSized_agrees hag.mem outW sz signed0 hv1 hcr1
    rw [hreal] at hread1
    have hread2 := resolved_readSized_agrees hag.mem outW sz signed0 hv2
      (by rw [shiftRA_shadowEa]; exact hcr2)
    rw [shiftRA_shadowEa, shiftRA_realEa, hreal] at hread2
    have hsp_pair : (rt1 = .sp → readMemRegTag ps.memTags outW sz signed0 ra.shadowEa = .conc) ∧
        (rt2 = .sp → readMemRegTag ps.memTags outW sz signed0 (ra.shadowEa + stepBytes) = .conc) := by
      simp only [Bool.or_eq_false_iff] at hsp_bad'
      refine ⟨fun hr1 => ?_, fun hr2 => ?_⟩
      · subst hr1; have h1 := hsp_bad'.1
        have hsp_eq : (Reg.sp == Reg.sp) = true := rfl
        simp only [hsp_eq, Bool.true_and, bne_eq_false_iff_eq] at h1; exact h1
      · subst hr2; have h2 := hsp_bad'.2
        have hsp_eq : (Reg.sp == Reg.sp) = true := rfl
        simp only [hsp_eq, Bool.true_and, bne_eq_false_iff_eq] at h2; exact h2
    have hmmaps1 := applyPartialWriteback_mmaps_length ps wb
    have hwb_ag := applyPartialWriteback_of_resolve hag hag rfl hres
    rw [hev] at hwb_ag; dsimp only at hwb_ag
    have hread1' := hmmaps1 ▸ hread1
    have hag2 := agrees_writeReg_tag hwb_ag outW rt1 hread1' (fun hr1 => by
      have hc := hsp_pair.1 hr1; rw [hc] at hread1'
      cases outW <;> exact hread1')
    have hmmaps2 : (({ PartialEvalCore.applyPartialWriteback ps wb with
        fs := (PartialEvalCore.applyPartialWriteback ps wb).fs.writeReg outW rt1
          (ps.fs.mem.readSized sz signed0 ra.shadowEa) }.setGprTag rt1
            (readMemRegTag ps.memTags outW sz signed0 ra.shadowEa))).mmaps.length =
        ps.mmaps.length := by
      rw [setGprTag_mmaps_length]; exact hmmaps1
    have hread2' := hmmaps2 ▸ hread2
    have hag3 := agrees_writeReg_advancePC hag2 outW rt2 hread2' (fun hr2 => by
      have hc := hsp_pair.2 hr2; rw [hc] at hread2'
      cases outW <;> exact hread2')
    have hgm1 := guardedStaticMapped_applyWriteback wb hgm
    have hgm2 := guardedStaticMapped_setGprTag rt1 (readMemRegTag ps.memTags outW sz signed0 ra.shadowEa)
      (guardedStaticMapped_withFs hgm1 (writeReg_mem _ outW rt1 (ps.fs.mem.readSized sz signed0 ra.shadowEa)))
    refine ⟨hag3, ?_, ?_, ?_⟩
    · cases realWb with
      | none =>
        dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem, cpuState_writeReg_mem]
        exact keepsFrozen_refl _
      | some p =>
        dsimp only [CpuState.advancePC]
        rw [cpuState_writeReg_mem, cpuState_writeReg_mem, cpuState_writeReg64_mem]
        exact keepsFrozen_refl _
    · cases realWb with
      | none =>
        dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem, cpuState_writeReg_mem]
        exact guardedPreserved_refl _ _
      | some p =>
        dsimp only [CpuState.advancePC]
        rw [cpuState_writeReg_mem, cpuState_writeReg_mem, cpuState_writeReg64_mem]
        exact guardedPreserved_refl _ _
    · apply guardedStaticMapped_setGprTag
      apply guardedStaticMapped_withFs hgm2
      rw [advancePC_mem, writeReg_mem]

theorem fastExecLdpPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    (h : fastExecLdpPartial w signed rt1 rt2 addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldp w signed rt1 rt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldp w signed rt1 rt2 addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldp w signed rt1 rt2 addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdpPartial at h
  dsimp only [execInstPure, execLdp]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases signed <;> cases w
    · exact fastExecLdpPartial_body_sound hag hgm .W32 .W32 false 4 rfl rt1 rt2 addr h
    · exact fastExecLdpPartial_body_sound hag hgm .W64 .X64 false 8 rfl rt1 rt2 addr h
    · exact fastExecLdpPartial_body_sound hag hgm .W64 .W32 true 4 rfl rt1 rt2 addr h
    · exact fastExecLdpPartial_body_sound hag hgm .W64 .W32 true 4 rfl rt1 rt2 addr h

theorem fastExecStpPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    (h : fastExecStpPartial w rt1 rt2 addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.stp w rt1 rt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stp w rt1 rt2 addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.stp w rt1 rt2 addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecStpPartial at h
  dsimp only [execInstPure, execStp]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let stepNat : Nat := match w with | .W32 => 4 | .W64 => 8
    let stepBytes : BitVec 64 := BitVec.ofNat 64 stepNat
    let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
    cases w <;> (
    have hsz_bytes : sz.bytes = stepNat := rfl
    rcases hev : evalAddrMode s addr with ⟨realEa, realWb⟩
    dsimp only at h ⊢
    cases hres : ps.resolveAddrMode addr (2 * stepNat) with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      rw [hev] at hreal; dsimp only at hreal
      by_cases hcw : (ps.fs.mem.canWrite ra.shadowEa sz.bytes &&
          ps.fs.mem.canWrite (ra.shadowEa + stepBytes) sz.bytes) = true
      · dsimp only [sz, stepBytes, stepNat] at hcw
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hcw1, hcw2⟩ := Bool.and_eq_true _ _ |>.mp hcw
        by_cases hgd : resolvedOverlapsGuarded ps ra (2 * stepNat) = true
        · dsimp only [stepNat] at hgd; simp only [hgd, ↓reduceIte] at h; nomatch h
        · have hgdF := Bool.eq_false_iff.mpr hgd
          dsimp only [stepNat] at hgdF
          simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          have hv1 : resolvedAddrValid ps sz.bytes ra := resolvedAddrValid_sub (by dsimp only [sz, stepNat, MemWidth.bytes]; omega) hv
          have hv2 : resolvedAddrValid ps sz.bytes (shiftRA ra stepNat) := shiftRA_valid hag.mem (by dsimp only [sz, stepNat, MemWidth.bytes]; omega) hv
          have hgd1 : resolvedOverlapsGuarded ps ra sz.bytes = false := resolvedOverlapsGuarded_sub (by dsimp only [sz, stepNat, MemWidth.bytes]; omega) hgdF
          have hgd2 : resolvedOverlapsGuarded ps (shiftRA ra stepNat) sz.bytes = false := shiftRA_guarded (by dsimp only [sz, stepNat, MemWidth.bytes]; omega) hv hgdF
          have hcw_m1 : s.mem.canWrite realEa sz.bytes = true := by
            rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv1 hcw1
          have hcw_m2 : s.mem.canWrite (realEa + stepBytes) sz.bytes = true := by
            rw [← hreal, ← shiftRA_realEa ρ ra stepNat]
            exact resolved_canWrite_of_shadow hag.mem hv2 (by rw [shiftRA_shadowEa]; exact hcw2)
          dsimp only [sz, stepBytes, stepNat] at hcw_m1 hcw_m2
          try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hcw_m2
          try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hcw_m2
          simp only [hcw_m1, hcw_m2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbs1 : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
              ((ps.fs.readReg64 rt1).extractLsb' (8 * j) 8)
              ((s.readReg64 rt1).extractLsb' (8 * j) 8)
              ((ps.getGprTag rt1).toByteTag8.get j) := fun j hj =>
            regTag_toByteTag8_agrees (readReg64_agrees hag rt1) j (Nat.lt_of_lt_of_le hj (by dsimp only [sz]; decide))
          obtain ⟨hm1, hkf1, hgp1, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv1 hcw1 hgd1 hbs1
          set psM1 : PartialFastState :=
            { ps with fs := ps.fs.setMem (ps.fs.mem.writeSized sz ra.shadowEa (ps.fs.readReg64 rt1)),
                      memTags := writeMemByteTag8 ps.memTags ra.shadowEa sz.bytes (ps.getGprTag rt1).toByteTag8 }
          have hcw2' : psM1.fs.mem.canWrite (shiftRA ra stepNat).shadowEa sz.bytes = true := by
            dsimp only [psM1]; rw [setMem_mem, shiftRA_shadowEa, fastMem_writeSized_canWrite_eq]; exact hcw2
          have hbs2 : ∀ j < sz.bytes, ByteTag.Agrees ρ psM1.mmaps.length
              ((ps.fs.readReg64 rt2).extractLsb' (8 * j) 8)
              ((s.readReg64 rt2).extractLsb' (8 * j) 8)
              ((ps.getGprTag rt2).toByteTag8.get j) := fun j hj =>
            regTag_toByteTag8_agrees (readReg64_agrees hag rt2) j (Nat.lt_of_lt_of_le hj (by dsimp only [sz]; decide))
          obtain ⟨hm2, hkf2, hgp2, hgm2⟩ := resolved_writeSized_memAgrees hm1 hgm1 sz hv2 hcw2' hgd2 hbs2
          simp only [psM1, setMem_mem, setMem_setMem, shiftRA_shadowEa, shiftRA_realEa, hreal] at hm2 hkf2 hgp2 hgm2
          rw [hreal] at hkf1 hgp1
          dsimp only [sz, stepNat] at hkf1 hkf2 hgp1 hgp2
          try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hkf2 hgp2
          try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hkf2 hgp2
          have hag2 := setMem_agrees_p hag hm2
          have hwb_ag := applyPartialWriteback_of_resolve hag hag2 rfl hres
          rw [hev] at hwb_ag; dsimp only at hwb_ag
          refine ⟨agrees_advancePC hwb_ag, ?_, ?_, ?_⟩
          · cases realWb with
            | none => exact keepsFrozen_trans hkf1 hkf2
            | some p =>
              dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]
              exact keepsFrozen_trans hkf1 hkf2
          · cases realWb with
            | none => exact guardedPreserved_trans hgp1 hgp2
            | some p =>
              dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]
              exact guardedPreserved_trans hgp1 hgp2
          · exact guardedStaticMapped_withFs (guardedStaticMapped_applyWriteback wb hgm2) (advancePC_mem _)
      · have hcwF := Bool.eq_false_iff.mpr hcw
        dsimp only [sz, stepBytes, stepNat] at hcwF
        simp only [hcwF, Bool.not_false, ↓reduceIte] at h; nomatch h)

private theorem agrees_read_atomic_load {ρ : Nat → BitVec 64} {ps ps1 : PartialFastState} {s s1 : State}
    (hagM : MemAgrees ρ ps s.mem) (hag1 : ps1.Agrees ρ s1)
    (hmmaps : ps1.mmaps.length = ps.mmaps.length)
    (sz : MemWidth) (rt : Reg) {ra : ResolvedAddr} {realEa : BitVec 64}
    (hv : resolvedAddrValid ps sz.bytes ra) (hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true)
    (hreal : ra.realEa ρ = realEa)
    (hrt : rt = .sp → readMemRegTag ps.memTags (atomicWidth sz) sz false ra.shadowEa = .conc) :
    ({ ps1 with fs := (ps1.fs.writeReg (atomicWidth sz) rt (ps.fs.mem.readSized sz false ra.shadowEa)).advancePC }.setGprTag
      rt (readMemRegTag ps.memTags (atomicWidth sz) sz false ra.shadowEa)).Agrees ρ
      ((s1.writeReg (atomicWidth sz) rt (s.mem.readSized sz false realEa)).advancePC) := by
  have hread := resolved_readSized_agrees hagM (atomicWidth sz) sz false hv hcr
  rw [hreal] at hread
  exact agrees_writeReg_advancePC_checked hag1 (atomicWidth sz) rt (hmmaps ▸ hread) hrt

theorem fastExecLdarStlrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {isLoad : Bool} {rn rt : Reg}
    (h : fastExecLdarStlrPartial sz isLoad rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldarStlr sz isLoad rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldarStlr sz isLoad rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldarStlr sz isLoad rn rt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdarStlrPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolvePtr rn sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      have halign := resolved_isAligned_eq hag.mem hv sz
      rw [hreal] at halign
      by_cases hal : (!sz.isAligned ra.shadowEa) = true
      · simp only [hal, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h
        rw [← halign]; simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte]
        cases isLoad with
        | true =>
          simp only [↓reduceIte] at h ⊢
          by_cases hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true
          · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hps', hrt_sp⟩ := setGprTagChecked_sound h
            subst hps'
            have hcr_m : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
            simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases sz with
            | B8 =>
              exact ⟨agrees_read_atomic_load hag.mem hag rfl .B8 rt hv hcr hreal hrt_sp,
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rt _
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩
            | H16 =>
              exact ⟨agrees_read_atomic_load hag.mem hag rfl .H16 rt hv hcr hreal hrt_sp,
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rt _
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩
            | W32 =>
              exact ⟨agrees_read_atomic_load hag.mem hag rfl .W32 rt hv hcr hreal hrt_sp,
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rt _
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩
            | X64 =>
              exact ⟨agrees_read_atomic_load hag.mem hag rfl .X64 rt hv hcr hreal hrt_sp,
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rt _
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩
          · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
            · simp only [hgd, ↓reduceIte] at h; nomatch h
            · have hgdF := Bool.eq_false_iff.mpr hgd
              simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
              injection h with h; subst h
              have hcw_m : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
                rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
              simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  ((ps.fs.readReg64 rt).extractLsb' (8 * j) 8)
                  ((s.readReg64 rt).extractLsb' (8 * j) 8)
                  ((ps.getGprTag rt).toByteTag8.get j) := fun j hj =>
                regTag_toByteTag8_agrees (readReg64_agrees hag rt) j (Nat.lt_of_lt_of_le hj (by cases sz <;> decide))
              obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              exact ⟨agrees_advancePC (setMem_agrees_p hag hm'), hkf, hgp,
                by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                   dsimp only at hm ⊢; rw [advancePC_mem]; exact hm⟩
          · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecLdxrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    (h : fastExecLdarStlrPartial sz true rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldxr sz acq rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldxr sz acq rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldxr sz acq rn rt) s).mem ∧
    GuardedStaticMapped ps' :=
  fastExecLdarStlrPartial_sound hag hgm h

theorem fastExecLdaprPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {rn rt : Reg}
    (h : fastExecLdarStlrPartial sz true rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldapr sz rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldapr sz rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldapr sz rn rt) s).mem ∧
    GuardedStaticMapped ps' :=
  fastExecLdarStlrPartial_sound hag hgm h

theorem fastExecStxrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (h : fastExecStxrPartial sz rs rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.stxr sz rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stxr sz rel rs rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.stxr sz rel rs rn rt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecStxrPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolvePtr rn sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      have halign := resolved_isAligned_eq hag.mem hv sz
      rw [hreal] at halign
      by_cases hal : (!sz.isAligned ra.shadowEa) = true
      · simp only [hal, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h
        rw [← halign]; simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte]
        by_cases hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
          · simp only [hgd, ↓reduceIte] at h; nomatch h
          · have hgdF := Bool.eq_false_iff.mpr hgd
            simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
            have hcw_m : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
            simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hexcl_eq : ps.fs.exclFails.headD false = s.exclWillFail := by
              unfold CpuState.exclWillFail; rw [hag.exclFails]
            have hag1 := agrees_stepExclOracle hag
            have hgm1 := guardedStaticMapped_withFs hgm (stepExclOracle_mem _)
            rw [hexcl_eq] at h
            by_cases hf : s.exclWillFail = true
            · simp only [hf, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact ⟨agrees_writeReg_advancePC hag1 .W32 rs (vSh := 1#64) (vRe := 1#64) (t := .conc) rfl (fun _ => rfl),
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rs .conc
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem, stepExclOracle_mem]))⟩
            · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              injection h with h; subst h
              have hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  ((ps.fs.readReg64 rt).extractLsb' (8 * j) 8)
                  ((s.readReg64 rt).extractLsb' (8 * j) 8)
                  ((ps.getGprTag rt).toByteTag8.get j) := fun j hj =>
                regTag_toByteTag8_agrees (readReg64_agrees hag rt) j (Nat.lt_of_lt_of_le hj (by cases sz <;> decide))
              obtain ⟨hm', hkf, hgp, hgmW⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              have hm1 : MemAgrees ρ { ({ ps with fs := fastStepExclOracle ps.fs }) with
                  fs := (fastStepExclOracle ps.fs).setMem (ps.fs.mem.writeSized sz ra.shadowEa (ps.fs.readReg64 rt)),
                  memTags := writeMemByteTag8 ps.memTags ra.shadowEa sz.bytes (ps.getGprTag rt).toByteTag8 }
                  (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)) :=
                memAgrees_congr_cellAt hm' (fun _ => by rw [setMem_mem, setMem_mem]) rfl rfl rfl rfl
              have hag2 := setMem_agrees_p hag1 hm1
              have hag3 := agrees_writeReg_advancePC hag2 .W32 rs (vSh := 0#64) (vRe := 0#64) (t := .conc) rfl (fun _ => rfl)
              exact ⟨hag3, hkf, hgp,
                guardedStaticMapped_setGprTag rs .conc
                  (by apply guardedStaticMapped_congr_perm _ _ hgmW; rfl; intro _ _ hm
                      dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem, setMem_mem]
                      rw [setMem_mem] at hm; exact hm)⟩
        · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

private def casExpected (sz : MemWidth) (v : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8 => (v.truncate 8).zeroExtend 64
  | .H16 => (v.truncate 16).zeroExtend 64
  | .W32 => (v.truncate 32).zeroExtend 64
  | .X64 => v

private theorem casExpected_eq_of_lowBytesConc {ρ : Nat → BitVec 64} {n : Nat}
    {vSh vRe : BitVec 64} {t : RegTag} (sz : MemWidth)
    (hag : RegTag.Agrees ρ n vSh vRe t) (hc : regTagLowBytesConc t sz.bytes = true) :
    casExpected sz vSh = casExpected sz vRe := by
  have hlow := regTagLowBytesConc_eq hag (by cases sz <;> decide) hc
  cases sz with
  | B8 =>
    dsimp only [casExpected]
    have hb0 := hlow 0 (by decide)
    have htr : ∀ v : BitVec 64, v.truncate 8 = v.extractLsb' 0 8 := by
      intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    rw [htr, htr, hb0]
  | H16 =>
    dsimp only [casExpected]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hj : i / 8 < 2 := by omega
    have hbj := hlow (i / 8) hj
    have hbit := congrArg (fun b => b.getLsbD (i % 8)) hbj
    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
      Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at hbit
    simp [hi, hbit]
  | W32 =>
    dsimp only [casExpected]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hj : i / 8 < 4 := by omega
    have hbj := hlow (i / 8) hj
    have hbit := congrArg (fun b => b.getLsbD (i % 8)) hbj
    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
      Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at hbit
    simp [hi, hbit]
  | X64 =>
    exact bv64_eq_of_bytes_eq (fun j hj => hlow j hj)

theorem fastExecCasPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (h : fastExecCasPartial sz rs rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.cas sz acq rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.cas sz acq rel rs rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.cas sz acq rel rs rn rt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecCasPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolvePtr rn sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      have halign := resolved_isAligned_eq hag.mem hv sz
      rw [hreal] at halign
      by_cases hal : (!sz.isAligned ra.shadowEa) = true
      · simp only [hal, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h
        rw [← halign]; simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte]
        by_cases hcrw : (ps.fs.mem.canRead ra.shadowEa sz.bytes && ps.fs.mem.canWrite ra.shadowEa sz.bytes) = true
        · simp only [hcrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hcr, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcrw
          by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
          · simp only [hgd, ↓reduceIte] at h; nomatch h
          · have hgdF := Bool.eq_false_iff.mpr hgd
            simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
            have hcr_m : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
            have hcw_m : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
            simp only [hcr_m, hcw_m, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let sz0 := sz
            cases sz <;> (
            dsimp only at h ⊢
            obtain ⟨hbad, h⟩ := ite_none_eq_some h
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
            have hrs_sp : rs = .sp → readMemRegTag ps.memTags (atomicWidth sz0) sz0 false ra.shadowEa = .conc := by
              intro hrs; subst hrs; have h2 := hbad.2
              have hsp_eq : (Reg.sp == Reg.sp) = true := rfl
              simp only [hsp_eq, Bool.true_and, bne_eq_false_iff_eq] at h2
              exact h2
            have hread := resolved_readSized_agrees hag.mem (atomicWidth sz0) sz0 false hv hcr
            rw [hreal] at hread
            have hrs_ag := readReg64_agrees hag rs
            have hcmp_eq :
                (ps.fs.mem.readSized sz0 false ra.shadowEa == casExpected sz0 (ps.fs.readReg64 rs)) =
                (s.mem.readSized sz0 false (s.readReg64 rn) == casExpected sz0 (s.readReg64 rs)) := by
              have hcmpS := hbad.1
              by_cases hcc : (regTagLowBytesConc (readMemRegTag ps.memTags (atomicWidth sz0) sz0 false ra.shadowEa) sz0.bytes &&
                  regTagLowBytesConc (ps.getGprTag rs) sz0.bytes) = true
              · obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hcc
                have hold_eq : ps.fs.mem.readSized sz0 false ra.shadowEa = s.mem.readSized sz0 false (s.readReg64 rn) := by
                  have h1 := readSized_unsigned_eq_of_lowBytesConc hag.mem hv hcr hc1
                  rw [hreal] at h1; exact h1
                have hexp_eq := casExpected_eq_of_lowBytesConc sz0 hrs_ag hc2
                rw [hold_eq, hexp_eq]
              · have hccF := Bool.eq_false_iff.mpr hcc
                dsimp only [sz0, atomicWidth] at hccF
                simp only [hccF, Bool.false_eq_true, ↓reduceIte] at hcmpS
                first
                | (change false = true at hcmpS; cases hcmpS)
                | (simp only [show (MemWidth.X64 == MemWidth.X64) = true from rfl, ↓reduceIte] at hcmpS
                   dsimp only [sz0, atomicWidth] at hread
                   generalize hot : readMemRegTag ps.memTags .W64 .X64 false ra.shadowEa = ot at hcmpS hread
                   generalize hrt0 : ps.getGprTag rs = rt0 at hcmpS hrs_ag
                   cases ot <;> cases rt0
                   all_goals try exact absurd hcmpS Bool.false_ne_true
                   · -- conc, relPtr
                     dsimp only [RegTag.Agrees] at hread
                     obtain ⟨hoff, hz⟩ := Bool.and_eq_true _ _ |>.mp hcmpS
                     have hsh0 : ps.fs.mem.readSized .X64 false ra.shadowEa = 0#64 := beq_iff_eq.mp hz
                     have hre0 : s.mem.readSized .X64 false (s.readReg64 rn) = 0#64 := hread.trans hsh0
                     obtain ⟨hid, hsh_r, hre_r⟩ := hrs_ag
                     obtain ⟨hsh_lo, _, hre_lo, _, _, _⟩ := relPtr_in_safe_interval hag.mem hid hoff
                     rw [mmap_min_addr_eq] at hsh_lo hre_lo
                     have hne_sh : casExpected sz0 (ps.fs.readReg64 rs) ≠ 0#64 := by
                       intro heq; dsimp only [casExpected, sz0] at heq; rw [hsh_r] at heq
                       have := congrArg BitVec.toNat heq; rw [BitVec.toNat_zero] at this; omega
                     have hne_re : casExpected sz0 (s.readReg64 rs) ≠ 0#64 := by
                       intro heq; dsimp only [casExpected, sz0] at heq; rw [hre_r] at heq
                       have := congrArg BitVec.toNat heq; rw [BitVec.toNat_zero] at this; omega
                     dsimp only [sz0]
                     rw [hsh0, hre0, beq_eq_false_iff_ne.mpr (Ne.symm hne_sh), beq_eq_false_iff_ne.mpr (Ne.symm hne_re)]
                   · -- relPtr, conc
                     dsimp only [RegTag.Agrees] at hrs_ag
                     obtain ⟨hoff, hz⟩ := Bool.and_eq_true _ _ |>.mp hcmpS
                     have hsh0 : casExpected sz0 (ps.fs.readReg64 rs) = 0#64 := beq_iff_eq.mp hz
                     have hre0 : casExpected sz0 (s.readReg64 rs) = 0#64 := hrs_ag.trans hsh0
                     obtain ⟨hid, hsh_o, hre_o⟩ := hread
                     obtain ⟨hsh_lo, _, hre_lo, _, _, _⟩ := relPtr_in_safe_interval hag.mem hid hoff
                     rw [mmap_min_addr_eq] at hsh_lo hre_lo
                     have hne_sh : ps.fs.mem.readSized .X64 false ra.shadowEa ≠ 0#64 := by
                       intro heq; rw [hsh_o] at heq
                       have := congrArg BitVec.toNat heq; rw [BitVec.toNat_zero] at this; omega
                     have hne_re : s.mem.readSized .X64 false (s.readReg64 rn) ≠ 0#64 := by
                       intro heq; rw [hre_o] at heq
                       have := congrArg BitVec.toNat heq; rw [BitVec.toNat_zero] at this; omega
                     dsimp only [sz0]
                     rw [hsh0, hre0, beq_eq_false_iff_ne.mpr hne_sh, beq_eq_false_iff_ne.mpr hne_re]
                   · -- relPtr id1 off1, relPtr id2 off2
                     have hid_eq : _ = _ := beq_iff_eq.mp hcmpS
                     subst hid_eq
                     obtain ⟨_, hsh_o, hre_o⟩ := hread
                     obtain ⟨_, hsh_r, hre_r⟩ := hrs_ag
                     dsimp only [casExpected, sz0]
                     rw [hsh_o, hre_o, hsh_r, hre_r]
                     have hcan : ∀ (B x y : BitVec 64), (B + x == B + y) = (x == y) := fun B x y => by
                       by_cases hxy : x = y
                       · subst hxy; simp
                       · have hne : B + x ≠ B + y := fun heq => hxy (by
                           apply BitVec.eq_of_toNat_eq
                           have h1 := congrArg BitVec.toNat heq
                           rw [BitVec.toNat_add, BitVec.toNat_add] at h1
                           have := B.isLt; have := x.isLt; have := y.isLt; omega)
                         rw [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hne]
                     rw [hcan, hcan])
            change (if (ps.fs.mem.readSized sz0 false ra.shadowEa == casExpected sz0 (ps.fs.readReg64 rs)) = true then _ else _) = some ps' at h
            rw [hcmp_eq] at h
            by_cases hceq : (s.mem.readSized sz0 false (s.readReg64 rn) == casExpected sz0 (s.readReg64 rs)) = true
            · have hceq' := hceq; dsimp only [sz0, casExpected] at hceq'
              simp only [hceq, ↓reduceIte] at h
              simp only [hceq', ↓reduceIte]
              injection h with h; subst h
              have hbs : ∀ j < sz0.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  ((ps.fs.readReg64 rt).extractLsb' (8 * j) 8)
                  ((s.readReg64 rt).extractLsb' (8 * j) 8)
                  ((ps.getGprTag rt).toByteTag8.get j) := fun j hj =>
                regTag_toByteTag8_agrees (readReg64_agrees hag rt) j (Nat.lt_of_lt_of_le hj (by dsimp only [sz0]; decide))
              obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz0 hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              have hag1 := setMem_agrees_p hag hm'
              exact ⟨agrees_read_atomic_load hag.mem hag1 rfl sz0 rs hv hcr hreal hrs_sp, hkf, hgp,
                guardedStaticMapped_setGprTag rs _
                  (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                      dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
            · have hceqF := Bool.eq_false_iff.mpr hceq
              have hceqF' := hceqF; dsimp only [sz0, casExpected] at hceqF'
              simp only [hceqF, Bool.false_eq_true, ↓reduceIte] at h
              simp only [hceqF', Bool.false_eq_true, ↓reduceIte]
              injection h with h; subst h
              exact ⟨agrees_read_atomic_load hag.mem hag rfl sz0 rs hv hcr hreal hrs_sp,
                keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_setGprTag rs _
                  (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeReg_mem]))⟩)
        · simp only [Bool.eq_false_iff.mpr hcrw, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecAtomicRmwPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (h : fastExecAtomicRmwPartial op sz rs rn rt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.atomicRmw op sz acq rel rs rn rt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.atomicRmw op sz acq rel rs rn rt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecAtomicRmwPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolvePtr rn sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      have halign := resolved_isAligned_eq hag.mem hv sz
      rw [hreal] at halign
      by_cases hal : (!sz.isAligned ra.shadowEa) = true
      · simp only [hal, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h
        rw [← halign]; simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte]
        by_cases hcrw : (ps.fs.mem.canRead ra.shadowEa sz.bytes && ps.fs.mem.canWrite ra.shadowEa sz.bytes) = true
        · simp only [hcrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hcr, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcrw
          by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
          · simp only [hgd, ↓reduceIte] at h; nomatch h
          · have hgdF := Bool.eq_false_iff.mpr hgd
            simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
            have hcr_m : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
            have hcw_m : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
              rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
            simp only [hcr_m, hcw_m, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set w : Width := match sz with | .X64 => .W64 | _ => .W32
            set oldTag := readMemRegTag ps.memTags w sz false ra.shadowEa
            have hread := resolved_readSized_agrees hag.mem w sz false hv hcr
            rw [hreal] at hread
            by_cases hswp : (op == .SWP) = true
            · simp only [hswp, ↓reduceIte] at h
              have hop : op = .SWP := by cases op <;> first | rfl | exact absurd hswp Bool.false_ne_true
              subst hop
              obtain ⟨hps', hrt_sp⟩ := setGprTagChecked_sound h
              subst hps'
              have hswp_byte : ∀ (x y : BitVec 64) {j : Nat}, j < sz.bytes →
                  (evalAtomicOp .SWP sz x y).extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8 := by
                intro x y j hj
                unfold evalAtomicOp
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                cases sz with
                | B8 =>
                  simp only [MemWidth.bytes] at hj ⊢
                  have hlt : 8 * j + i < 8 := by omega
                  have hm : (1#64 <<< 8 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
                  simp only [show ¬ (1 * 8 ≥ 64) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
                    hi, decide_true, Bool.true_and, BitVec.getLsbD_and, hm, BitVec.getLsbD_ofNat,
                    show 8 * j + i < 64 by omega, Nat.testBit_two_pow_sub_one, hlt, Bool.and_true]
                | H16 =>
                  simp only [MemWidth.bytes] at hj ⊢
                  have hlt : 8 * j + i < 16 := by omega
                  have hm : (1#64 <<< 16 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
                  simp only [show ¬ (2 * 8 ≥ 64) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
                    hi, decide_true, Bool.true_and, BitVec.getLsbD_and, hm, BitVec.getLsbD_ofNat,
                    show 8 * j + i < 64 by omega, Nat.testBit_two_pow_sub_one, hlt, Bool.and_true]
                | W32 =>
                  simp only [MemWidth.bytes] at hj ⊢
                  have hlt : 8 * j + i < 32 := by omega
                  have hm : (1#64 <<< 32 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
                  simp only [show ¬ (4 * 8 ≥ 64) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
                    hi, decide_true, Bool.true_and, BitVec.getLsbD_and, hm, BitVec.getLsbD_ofNat,
                    show 8 * j + i < 64 by omega, Nat.testBit_two_pow_sub_one, hlt, Bool.and_true]
                | X64 =>
                  simp only [MemWidth.bytes] at hj ⊢
                  simp only [show 8 * 8 ≥ 64 by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
                    hi, decide_true, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
                    show 8 * j + i < 64 by omega, Bool.and_true]
              have hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  ((ps.fs.readReg64 rs).extractLsb' (8 * j) 8)
                  ((evalAtomicOp .SWP sz (s.mem.readSized sz false (s.readReg64 rn)) (s.readReg64 rs)).extractLsb' (8 * j) 8)
                  ((ps.getGprTag rs).toByteTag8.get j) := fun j hj => by
                rw [hswp_byte _ _ hj]
                exact regTag_toByteTag8_agrees (readReg64_agrees hag rs) j (Nat.lt_of_lt_of_le hj (by cases sz <;> decide))
              obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              have hag1 := setMem_agrees_p hag hm'
              cases sz with
              | B8 =>
                exact ⟨agrees_read_atomic_load hag.mem hag1 rfl .B8 rt hv hcr hreal hrt_sp, hkf, hgp,
                  guardedStaticMapped_setGprTag rt _
                    (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                        dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
              | H16 =>
                exact ⟨agrees_read_atomic_load hag.mem hag1 rfl .H16 rt hv hcr hreal hrt_sp, hkf, hgp,
                  guardedStaticMapped_setGprTag rt _
                    (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                        dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
              | W32 =>
                exact ⟨agrees_read_atomic_load hag.mem hag1 rfl .W32 rt hv hcr hreal hrt_sp, hkf, hgp,
                  guardedStaticMapped_setGprTag rt _
                    (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                        dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
              | X64 =>
                exact ⟨agrees_read_atomic_load hag.mem hag1 rfl .X64 rt hv hcr hreal hrt_sp, hkf, hgp,
                  guardedStaticMapped_setGprTag rt _
                    (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                        dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
            · simp only [Bool.eq_false_iff.mpr hswp, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨hconcF, h⟩ := ite_none_eq_some h
              injection h with h; subst h
              simp only [Bool.not_eq_false', Bool.and_eq_true] at hconcF
              obtain ⟨hc1, hc2⟩ := hconcF
              have hc1' : regTagLowBytesConc (readMemRegTag ps.memTags (atomicWidth sz) sz false ra.shadowEa) sz.bytes = true := by
                cases sz <;> exact hc1
              have hold_eq : ps.fs.mem.readSized sz false ra.shadowEa = s.mem.readSized sz false (s.readReg64 rn) := by
                have h1 := readSized_unsigned_eq_of_lowBytesConc hag.mem hv hcr hc1'
                rw [hreal] at h1; exact h1
              have hrs_low := regTagLowBytesConc_eq (readReg64_agrees hag rs) (by cases sz <;> decide) hc2
              have hnew_eq : evalAtomicOp op sz (ps.fs.mem.readSized sz false ra.shadowEa) (ps.fs.readReg64 rs) =
                  evalAtomicOp op sz (s.mem.readSized sz false (s.readReg64 rn)) (s.readReg64 rs) := by
                rw [hold_eq]
                unfold evalAtomicOp
                have hmask_eq : (ps.fs.readReg64 rs &&&
                    (if sz.bytes * 8 ≥ 64 then BitVec.allOnes 64 else (1#64 <<< (sz.bytes * 8)) - 1#64)) =
                    (s.readReg64 rs &&&
                    (if sz.bytes * 8 ≥ 64 then BitVec.allOnes 64 else (1#64 <<< (sz.bytes * 8)) - 1#64)) := by
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp only [BitVec.getLsbD_and]
                  by_cases hlt : i < sz.bytes * 8
                  · have hj : i / 8 < sz.bytes := by omega
                    have hbj := hrs_low (i / 8) hj
                    have hbit := congrArg (fun b => b.getLsbD (i % 8)) hbj
                    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
                      Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at hbit
                    rw [hbit]
                  · have hmask0 : (if sz.bytes * 8 ≥ 64 then BitVec.allOnes 64 else (1#64 <<< (sz.bytes * 8)) - 1#64).getLsbD i = false := by
                      cases sz with
                      | X64 => simp only [MemWidth.bytes] at hlt; omega
                      | B8 =>
                        simp only [MemWidth.bytes] at hlt ⊢
                        have hm : (1#64 <<< 8 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
                        simp only [show ¬ (1 * 8 ≥ 64) by omega, ↓reduceIte,
                          hm, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
                          Nat.testBit_two_pow_sub_one, show ¬ (i < 8) by omega, decide_false]
                      | H16 =>
                        simp only [MemWidth.bytes] at hlt ⊢
                        have hm : (1#64 <<< 16 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
                        simp only [show ¬ (2 * 8 ≥ 64) by omega, ↓reduceIte,
                          hm, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
                          Nat.testBit_two_pow_sub_one, show ¬ (i < 16) by omega, decide_false]
                      | W32 =>
                        simp only [MemWidth.bytes] at hlt ⊢
                        have hm : (1#64 <<< 32 - 1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
                        simp only [show ¬ (4 * 8 ≥ 64) by omega, ↓reduceIte,
                          hm, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
                          Nat.testBit_two_pow_sub_one, show ¬ (i < 32) by omega, decide_false]
                    rw [hmask0]; simp only [Bool.and_false]
                simp only [hmask_eq]
              have hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  ((evalAtomicOp op sz (ps.fs.mem.readSized sz false ra.shadowEa) (ps.fs.readReg64 rs)).extractLsb' (8 * j) 8)
                  ((evalAtomicOp op sz (s.mem.readSized sz false (s.readReg64 rn)) (s.readReg64 rs)).extractLsb' (8 * j) 8)
                  (ByteTag8.allConc.get j) := fun j hj => by
                have hgc : ByteTag8.allConc.get j = .conc := by
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
                  | j + 8 =>
                    have : sz.bytes ≤ 8 := by cases sz <;> decide
                    omega
                rw [hgc, hnew_eq]; rfl
              obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm sz hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              have hag1 := setMem_agrees_p hag hm'
              cases sz <;>
                exact ⟨agrees_writeReg_advancePC_checked hag1 _ rt
                    (by dsimp only [RegTag.Agrees]; rw [hold_eq]) (fun _ => rfl),
                  hkf, hgp,
                  guardedStaticMapped_setGprTag rt .conc
                    (by apply guardedStaticMapped_congr_perm _ _ hgm1; rfl; intro _ _ hm
                        dsimp only at hm ⊢; rw [advancePC_mem, writeReg_mem]; exact hm)⟩
        · simp only [Bool.eq_false_iff.mpr hcrw, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecDcZvaPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {rn : Reg}
    (h : fastExecDcZvaPartial rn ps = some ps') :
    ps'.Agrees ρ (execInstPure (.dcZva rn) s) ∧
    s.mem.KeepsFrozen (execInstPure (.dcZva rn) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.dcZva rn) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecDcZvaPartial at h
  dsimp only [execInstPure]
  by_cases hsp : (!fastCheckRegSPAligned ps.fs rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h
    have hrv_ex : ∃ ra : ResolvedAddr,
        (match ps.getGprTag rn with
         | .conc =>
           let base := ps.fs.readReg64 rn &&& ~~~63#64
           if decide (base.toNat + 64 ≤ USER_VA_LIMIT) then some (ResolvedAddr.static base) else none
         | .relPtr id off =>
           let off' := off &&& ~~~63#64
           ps.resolvePtrVal (shadowBaseOfId id + off') (.relPtr id off') 64
         | _ => none) = some ra ∧
        resolvedAddrValid ps 64 ra ∧
        ra.realEa ρ = s.readReg64 rn &&& ~~~63#64 ∧
        (if !ps.fs.mem.canWrite ra.shadowEa 64 then none
         else if resolvedOverlapsGuarded ps ra 64 then none
         else
           let base := ra.shadowEa
           let m4 := (((ps.fs.mem.writeSimdSized .Q128 base 0#128).writeSimdSized
             .Q128 (base + 16#64) 0#128).writeSimdSized
             .Q128 (base + 32#64) 0#128).writeSimdSized
             .Q128 (base + 48#64) 0#128
           let mt' := clearMemTagRange ps.memTags base.toNat 64
           some { ps with fs := (ps.fs.setMem m4).advancePC, memTags := mt' }) = some ps' := by
      have hreg := readReg64_agrees hag rn
      cases htag : ps.getGprTag rn with
      | conc =>
        rw [htag] at h hreg; dsimp only at h
        by_cases hlim : decide ((ps.fs.readReg64 rn &&& ~~~63#64).toNat + 64 ≤ USER_VA_LIMIT) = true
        · simp only [hlim, ↓reduceIte] at h
          refine ⟨.static (ps.fs.readReg64 rn &&& ~~~63#64), by simp only [hlim, ↓reduceIte],
            show (ps.fs.readReg64 rn &&& ~~~63#64).toNat + 64 ≤ USER_VA_LIMIT from of_decide_eq_true hlim,
            by dsimp only [ResolvedAddr.realEa]; rw [hreg], h⟩
        · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      | relPtr id off =>
        rw [htag] at h hreg; dsimp only at h
        obtain ⟨hid, _, hre_rn⟩ := hreg
        obtain ⟨_, halign, _, _⟩ := mmap_bounds_of_lt hag.mem hid
        cases hra : ps.resolvePtrVal (shadowBaseOfId id + (off &&& ~~~63#64)) (.relPtr id (off &&& ~~~63#64)) 64 with
        | none => rw [hra] at h; nomatch h
        | some ra =>
          rw [hra] at h
          have htag' : RegTag.Agrees ρ ps.mmaps.length (shadowBaseOfId id + (off &&& ~~~63#64))
              (ρ id + (off &&& ~~~63#64)) (.relPtr id (off &&& ~~~63#64)) :=
            ⟨hid, rfl, rfl⟩
          obtain ⟨hv, _, hre⟩ := resolvePtrVal_sound hag.mem htag' hra
          have hhi : (~~~63#64 ||| 0xfff#64 : BitVec 64) = ~~~0#64 := by decide
          have hmask := bv64_add_and_hi52 halign hhi (off := off)
          exact ⟨ra, hra, hv, by rw [hre, hre_rn, hmask], h⟩
      | unknown => rw [htag] at h; nomatch h
      | bytes _ => rw [htag] at h; nomatch h
    obtain ⟨ra, _, hv, hreal, h⟩ := hrv_ex
    by_cases hcw : ps.fs.mem.canWrite ra.shadowEa 64 = true
    · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgd : resolvedOverlapsGuarded ps ra 64 = true
      · simp only [hgd, ↓reduceIte] at h; nomatch h
      · have hgdF := Bool.eq_false_iff.mpr hgd
        simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
        injection h with h; subst h
        have hcw_m : s.mem.canWrite (s.readReg64 rn &&& ~~~63#64) 64 = true := by
          rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
        simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- Split 64 = 16 + 16 + 16 + 16
        obtain ⟨hcw0, hcw123⟩ := canWrite_split_fastMem (n1 := 16) (n2 := 48) hcw
        obtain ⟨hcw1, hcw23⟩ := canWrite_split_fastMem (n1 := 16) (n2 := 32) hcw123
        obtain ⟨hcw2, hcw3⟩ := canWrite_split_fastMem (n1 := 16) (n2 := 16) hcw23
        have hadd32 : ra.shadowEa + 16#64 + 16#64 = ra.shadowEa + 32#64 := by
          rw [BitVec.add_assoc]; rfl
        have hadd48 : ra.shadowEa + 16#64 + 16#64 + 16#64 = ra.shadowEa + 48#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hadd32] at hcw2 hcw3; rw [BitVec.add_assoc] at hcw3
        have h1632 : (32#64 + 16#64 : BitVec 64) = 48#64 := by decide
        rw [h1632] at hcw3
        -- Step 0: [0, 16)
        have hv0 : resolvedAddrValid ps 16 ra := resolvedAddrValid_sub (by omega) hv
        have hgd0 : resolvedOverlapsGuarded ps ra 16 = false := resolvedOverlapsGuarded_sub (by omega) hgdF
        obtain ⟨hm0, hkf0, hgp0, hgm0⟩ :=
          resolved_writeSimdSized_memAgrees hag.mem hgm .Q128 hv0 hcw0 hgd0 (vt := .conc) rfl
        set ps0 : PartialFastState :=
          { ps with fs := ps.fs.setMem (ps.fs.mem.writeSimdSized .Q128 ra.shadowEa 0#128),
                    memTags := writeMemVRegTag ps.memTags ra.shadowEa 16 .conc }
        -- Step 1: [16, 32)
        have hv1 : resolvedAddrValid ps0 16 (shiftRA ra 16) := shiftRA_valid hag.mem (by omega) hv
        have hgd1 : resolvedOverlapsGuarded ps0 (shiftRA ra 16) 16 = false := shiftRA_guarded (by omega) hv hgdF
        have hcw1' : ps0.fs.mem.canWrite (shiftRA ra 16).shadowEa 16 = true := by
          dsimp only [ps0]; rw [setMem_mem, shiftRA_shadowEa, fastMem_writeSimdSized_canWrite_eq]; exact hcw1
        obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
          resolved_writeSimdSized_memAgrees hm0 hgm0 .Q128 hv1 hcw1' hgd1 (vt := .conc) rfl
        set ps1 : PartialFastState :=
          { ps0 with fs := ps0.fs.setMem (ps0.fs.mem.writeSimdSized .Q128 (shiftRA ra 16).shadowEa 0#128),
                     memTags := writeMemVRegTag ps0.memTags (shiftRA ra 16).shadowEa 16 .conc }
        -- Step 2: [32, 48)
        have hv2 : resolvedAddrValid ps1 16 (shiftRA ra 32) := shiftRA_valid hag.mem (by omega) hv
        have hgd2 : resolvedOverlapsGuarded ps1 (shiftRA ra 32) 16 = false := shiftRA_guarded (by omega) hv hgdF
        have hcw2' : ps1.fs.mem.canWrite (shiftRA ra 32).shadowEa 16 = true := by
          dsimp only [ps1, ps0]; rw [setMem_mem, setMem_mem,
            fastMem_writeSimdSized_canWrite_eq, fastMem_writeSimdSized_canWrite_eq, shiftRA_shadowEa]; exact hcw2
        obtain ⟨hm2, hkf2, hgp2, hgm2⟩ :=
          resolved_writeSimdSized_memAgrees hm1 hgm1 .Q128 hv2 hcw2' hgd2 (vt := .conc) rfl
        set ps2 : PartialFastState :=
          { ps1 with fs := ps1.fs.setMem (ps1.fs.mem.writeSimdSized .Q128 (shiftRA ra 32).shadowEa 0#128),
                     memTags := writeMemVRegTag ps1.memTags (shiftRA ra 32).shadowEa 16 .conc }
        -- Step 3: [48, 64)
        have hv3 : resolvedAddrValid ps2 16 (shiftRA ra 48) := shiftRA_valid hag.mem (by omega) hv
        have hgd3 : resolvedOverlapsGuarded ps2 (shiftRA ra 48) 16 = false := shiftRA_guarded (by omega) hv hgdF
        have hcw3' : ps2.fs.mem.canWrite (shiftRA ra 48).shadowEa 16 = true := by
          dsimp only [ps2, ps1, ps0]; rw [setMem_mem, setMem_mem, setMem_mem,
            fastMem_writeSimdSized_canWrite_eq, fastMem_writeSimdSized_canWrite_eq,
            fastMem_writeSimdSized_canWrite_eq, shiftRA_shadowEa]; exact hcw3
        obtain ⟨hm3, hkf3, hgp3, hgm3⟩ :=
          resolved_writeSimdSized_memAgrees hm2 hgm2 .Q128 hv3 hcw3' hgd3
            (by rfl : VRegTag.Agrees ρ ps2.mmaps.length 0#128 0#128 .conc)
        -- Align memory expressions and swap 4× writeMemVRegTag .conc to clearMemTagRange
        have hwrap : ra.shadowEa.toNat + 64 ≤ 2 ^ 64 := by
          cases ra with
          | static a => simp only [resolvedAddrValid, user_va_limit_eq] at hv; dsimp only [ResolvedAddr.shadowEa]; omega
          | rel id sz' off =>
            rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
            have hwf := hag.mem.mmapsWf.2.1 r hrmem
            have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hag.mem.mmapsWf.1
            have hprops := shadowBaseOfId_props hcnt
            have hoff : (shadowBaseOfId r.id + off).toNat = (shadowBaseOfId r.id).toNat + off.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega)]
            dsimp only [ResolvedAddr.shadowEa]; rw [hoff]
            unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
        have hmt_eq : ∀ a : BitVec 64,
            getMemTagAt (clearMemTagRange ps.memTags ra.shadowEa.toNat 64) a.toNat =
            getMemTagAt (writeMemVRegTag (writeMemVRegTag (writeMemVRegTag
              (writeMemVRegTag ps.memTags ra.shadowEa 16 .conc)
              (ra.shadowEa + 16#64) 16 .conc) (ra.shadowEa + 32#64) 16 .conc)
              (ra.shadowEa + 48#64) 16 .conc) a.toNat := by
          intro a
          have ha64 := a.isLt
          have hadd16 : (ra.shadowEa + 16#64).toNat = ra.shadowEa.toNat + 16 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hadd32n : (ra.shadowEa + 32#64).toNat = ra.shadowEa.toNat + 32 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hadd48n : (ra.shadowEa + 48#64).toNat = ra.shadowEa.toNat + 48 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have h16 : (16 : Nat) = 1 ∨ 16 = 2 ∨ 16 = 4 ∨ 16 = 8 ∨ 16 = 16 :=
            Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rw [getMemTagAt_clearMemTagRange ps.memTags hwrap ha64]
          rw [getMemTagAt_writeMemVRegTag _ (ra.shadowEa + 48#64) h16 (by omega) .conc a]
          rw [getMemTagAt_writeMemVRegTag _ (ra.shadowEa + 32#64) h16 (by omega) .conc a]
          rw [getMemTagAt_writeMemVRegTag _ (ra.shadowEa + 16#64) h16 (by omega) .conc a]
          rw [getMemTagAt_writeMemVRegTag _ ra.shadowEa h16 (by omega) .conc a]
          rw [hadd16, hadd32n, hadd48n]
          simp only [vregTag_conc_byteTag]
          repeat (first | rfl | omega | split)
        have hsimd4_m : simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 (s.readReg64 rn &&& ~~~63#64) s.mem =
            (((s.mem.writeSimdSized .Q128 (ra.realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 16).realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 32).realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 48).realEa ρ) 0#128 := by
          have h32 : (ra.realEa ρ + 16#64) + 16#64 = ra.realEa ρ + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          have h48 : (ra.realEa ρ + 32#64) + 16#64 = ra.realEa ρ + 48#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [shiftRA_realEa, shiftRA_realEa, shiftRA_realEa, ← hreal]
          change (((s.mem.writeSimdSized .Q128 (ra.realEa ρ) 0#128).writeSimdSized
              .Q128 (ra.realEa ρ + 16#64) 0#128).writeSimdSized
              .Q128 ((ra.realEa ρ + 16#64) + 16#64) 0#128).writeSimdSized
              .Q128 (((ra.realEa ρ + 16#64) + 16#64) + 16#64) 0#128 = _
          rw [h32, h48]
        simp only [ps2, ps1, ps0, setMem_mem, setMem_setMem, shiftRA_shadowEa] at hm3 hgm3
        rw [hsimd4_m]
        set fm4 := (((ps.fs.mem.writeSimdSized .Q128 ra.shadowEa 0#128).writeSimdSized
            .Q128 (ra.shadowEa + 16#64) 0#128).writeSimdSized
            .Q128 (ra.shadowEa + 32#64) 0#128).writeSimdSized
            .Q128 (ra.shadowEa + 48#64) 0#128
        have hm_final : MemAgrees ρ
            { ps with fs := ps.fs.setMem fm4, memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat 64 }
            ((((s.mem.writeSimdSized .Q128 (ra.realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 16).realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 32).realEa ρ) 0#128).writeSimdSized
              .Q128 ((shiftRA ra 48).realEa ρ) 0#128) :=
          memAgrees_swap_memTags (ps := { ps with fs := ps.fs.setMem fm4 }) hm3 hmt_eq
        have hgm_final : GuardedStaticMapped
            { ps with fs := ps.fs.setMem fm4, memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat 64 } := by
          apply guardedStaticMapped_congr_perm _ _ hgm3; rfl; intro _ _ hm; exact hm
        exact ⟨agrees_advancePC (setMem_agrees_p hag hm_final),
          keepsFrozen_trans hkf0 (keepsFrozen_trans hkf1 (keepsFrozen_trans hkf2 hkf3)),
          guardedPreserved_trans hgp0 (guardedPreserved_trans hgp1 (guardedPreserved_trans hgp2 hgp3)),
          by apply guardedStaticMapped_congr_perm _ _ hgm_final; rfl; intro _ _ hm
             dsimp only at hm ⊢; rw [advancePC_mem]; exact hm⟩
    · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

/-! ## 3. AdvSIMD Single/Pair/Literal Load & Store Soundness -/

theorem fastExecLdrSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (h : fastExecLdrSimdPartial sz vt addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldrSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrSimd sz vt addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldrSimd sz vt addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdrSimdPartial at h
  dsimp only [execInstPure]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolveAddrMode addr sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      by_cases hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        injection h with h; subst h
        have hcr_m : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true := by
          rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
        simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hread := resolved_readSimdSized_agrees hag.mem sz hv hcr
        rw [hreal] at hread
        have hmmaps1 : (PartialEvalCore.applyPartialWriteback ps wb).mmaps.length = ps.mmaps.length := by
          cases wb with
          | none => rfl
          | some p =>
            rcases p with ⟨r, v, t⟩
            dsimp only [PartialEvalCore.applyPartialWriteback]
            cases r with
            | sp | xzr => rfl
            | gpr idx =>
              unfold PartialFastState.setGprTag
              by_cases h31 : (idx == 31#5) = true
              · simp only [h31, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
                cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
        rw [← hmmaps1] at hread
        have hwb_ag := applyPartialWriteback_of_resolve hag hag rfl hres
        have hgm1 := guardedStaticMapped_applyWriteback wb hgm
        refine ⟨agrees_writeVReg128_advancePC hwb_ag vt hread, ?_, ?_, ?_⟩
        · cases (evalAddrMode s addr).2 <;> exact keepsFrozen_refl _
        · cases (evalAddrMode s addr).2 <;> exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setVRegTag vt _
            (guardedStaticMapped_withFs hgm1 (by rw [advancePC_mem, writeVReg128_mem]))
      · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecLdrSimdLitPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : SimdMemSize} {vt : BitVec 5} {offset : BitVec 64}
    (h : fastExecLdrSimdLitPartial sz vt offset ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldrSimdLit sz vt offset) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrSimdLit sz vt offset) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldrSimdLit sz vt offset) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdrSimdLitPartial at h
  dsimp only [execInstPure]
  set ea := ps.fs.pc + offset
  have hea_eq : s.pc + offset = ea := by rw [← hag.pc]
  by_cases hlim : (!decide (ea.toNat + sz.bytes ≤ USER_VA_LIMIT)) = true
  · simp only [hlim, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at h
    have hv : resolvedAddrValid ps sz.bytes (.static ea) := by
      have h0 := Bool.eq_false_iff.mpr hlim
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h0; exact h0
    by_cases hcr : ps.fs.mem.canRead ea sz.bytes = true
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      injection h with h; subst h
      have hcr_m : s.mem.canRead ea sz.bytes = true := resolved_canRead_of_shadow hag.mem hv hcr
      rw [hea_eq]; simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hread := resolved_readSimdSized_agrees hag.mem sz hv hcr
      dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hread
      exact ⟨agrees_writeVReg128_advancePC hag vt hread, keepsFrozen_refl _,
        guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag vt _
          (guardedStaticMapped_withFs hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecStrSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (h : fastExecStrSimdPartial sz vt addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.strSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.strSimd sz vt addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.strSimd sz vt addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecStrSimdPartial at h
  dsimp only [execInstPure]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hres : ps.resolveAddrMode addr sz.bytes with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      by_cases hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hgd : resolvedOverlapsGuarded ps ra sz.bytes = true
        · simp only [hgd, ↓reduceIte] at h; nomatch h
        · have hgdF := Bool.eq_false_iff.mpr hgd
          simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          have hcw_m : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true := by
            rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
          simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hm', hkf, hgp, hgm1⟩ :=
            resolved_writeSimdSized_memAgrees hag.mem hgm sz hv hcw hgdF (hag.vregs vt)
          rw [hreal] at hm' hkf hgp
          have hag1 := setMem_agrees_p hag hm'
          have hwb_ag := applyPartialWriteback_of_resolve hag hag1 rfl hres
          refine ⟨agrees_advancePC hwb_ag, ?_, ?_, ?_⟩
          · cases (evalAddrMode s addr).2 <;> exact hkf
          · cases (evalAddrMode s addr).2 <;> exact hgp
          · exact guardedStaticMapped_withFs (guardedStaticMapped_applyWriteback wb hgm1) (advancePC_mem _)
      · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecLdpSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (h : fastExecLdpSimdPartial sz vt1 vt2 addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.ldpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldpSimd sz vt1 vt2 addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.ldpSimd sz vt1 vt2 addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecLdpSimdPartial at h
  dsimp only [execInstPure]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let sz0 := sz
    cases sz <;> (
    rcases hev : evalAddrMode s addr with ⟨realEa, realWb⟩
    dsimp only at h ⊢
    cases hres : ps.resolveAddrMode addr (2 * sz0.bytes) with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      rw [hev] at hreal; dsimp only at hreal
      by_cases hcr : (ps.fs.mem.canRead ra.shadowEa sz0.bytes &&
          ps.fs.mem.canRead (ra.shadowEa + BitVec.ofNat 64 sz0.bytes) sz0.bytes) = true
      · dsimp only [sz0] at hcr
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        injection h with h; subst h
        obtain ⟨hcr1, hcr2⟩ := Bool.and_eq_true _ _ |>.mp hcr
        have hv1 : resolvedAddrValid ps sz0.bytes ra := resolvedAddrValid_sub (by omega) hv
        have hv2 : resolvedAddrValid ps sz0.bytes (shiftRA ra sz0.bytes) := shiftRA_valid hag.mem (by omega) hv
        have hcr_m1 : s.mem.canRead realEa sz0.bytes = true := by
          rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv1 hcr1
        have hcr_m2 : s.mem.canRead (realEa + BitVec.ofNat 64 sz0.bytes) sz0.bytes = true := by
          rw [← hreal, ← shiftRA_realEa ρ ra sz0.bytes]
          exact resolved_canRead_of_shadow hag.mem hv2 (by rw [shiftRA_shadowEa]; exact hcr2)
        dsimp only [sz0] at hcr_m1 hcr_m2
        simp only [hcr_m1, hcr_m2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hread1 := resolved_readSimdSized_agrees hag.mem sz0 hv1 hcr1
        rw [hreal] at hread1
        have hread2 := resolved_readSimdSized_agrees hag.mem sz0 hv2 (by rw [shiftRA_shadowEa]; exact hcr2)
        rw [shiftRA_shadowEa, shiftRA_realEa, hreal] at hread2
        have hmmaps1 : (PartialEvalCore.applyPartialWriteback ps wb).mmaps.length = ps.mmaps.length := by
          cases wb with
          | none => rfl
          | some p =>
            rcases p with ⟨r, v, t⟩
            dsimp only [PartialEvalCore.applyPartialWriteback]
            cases r with
            | sp | xzr => rfl
            | gpr idx =>
              unfold PartialFastState.setGprTag
              by_cases h31 : (idx == 31#5) = true
              · simp only [h31, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte]
                cases t <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq]
        have hwb_ag := applyPartialWriteback_of_resolve hag hag rfl hres
        rw [hev] at hwb_ag; dsimp only at hwb_ag
        have hag2 := agrees_writeVReg128_tag hwb_ag vt1 (hmmaps1 ▸ hread1)
        have hmmaps2 : (({ PartialEvalCore.applyPartialWriteback ps wb with
            fs := (PartialEvalCore.applyPartialWriteback ps wb).fs.writeVReg128 vt1 (ps.fs.mem.readSimdSized sz0 ra.shadowEa) }.setVRegTag
              vt1 (readMemVRegTag ps.memTags ra.shadowEa sz0.bytes))).mmaps.length = ps.mmaps.length := by
          rw [setVRegTag_mmaps_eq]; exact hmmaps1
        have hag3 := agrees_writeVReg128_advancePC hag2 vt2 (hmmaps2 ▸ hread2)
        have hgm1 := guardedStaticMapped_applyWriteback wb hgm
        have hgm2 := guardedStaticMapped_setVRegTag vt1 (readMemVRegTag ps.memTags ra.shadowEa sz0.bytes)
          (guardedStaticMapped_withFs hgm1 (writeVReg128_mem _ vt1 (ps.fs.mem.readSimdSized sz0 ra.shadowEa)))
        refine ⟨hag3, ?_, ?_, ?_⟩
        · cases realWb with
          | none => exact keepsFrozen_refl _
          | some p =>
            dsimp only [CpuState.advancePC, CpuState.writeVReg128]; rw [cpuState_writeReg64_mem]
            exact keepsFrozen_refl _
        · cases realWb with
          | none => exact guardedPreserved_refl _ _
          | some p =>
            dsimp only [CpuState.advancePC, CpuState.writeVReg128]; rw [cpuState_writeReg64_mem]
            exact guardedPreserved_refl _ _
        · apply guardedStaticMapped_setVRegTag
          apply guardedStaticMapped_withFs hgm2
          rw [advancePC_mem, writeVReg128_mem]
      · have hcrF := Bool.eq_false_iff.mpr hcr
        dsimp only [sz0] at hcrF
        simp only [hcrF, Bool.not_false, ↓reduceIte] at h; nomatch h)

theorem fastExecStpSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (h : fastExecStpSimdPartial sz vt1 vt2 addr ps = some ps') :
    ps'.Agrees ρ (execInstPure (.stpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stpSimd sz vt1 vt2 addr) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.stpSimd sz vt1 vt2 addr) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecStpSimdPartial at h
  dsimp only [execInstPure]
  rw [fastCheckAddrSPAligned_eq_partial hag addr] at h
  by_cases hsp : (!checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let sz0 := sz
    cases sz <;> (
    rcases hev : evalAddrMode s addr with ⟨realEa, realWb⟩
    dsimp only at h ⊢
    cases hres : ps.resolveAddrMode addr (2 * sz0.bytes) with
    | none => rw [hres] at h; nomatch h
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, hreal, hwb⟩ := resolveAddrMode_sound hag hres
      rw [hev] at hreal; dsimp only at hreal
      by_cases hcw : (ps.fs.mem.canWrite ra.shadowEa sz0.bytes &&
          ps.fs.mem.canWrite (ra.shadowEa + BitVec.ofNat 64 sz0.bytes) sz0.bytes) = true
      · dsimp only [sz0] at hcw
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hcw1, hcw2⟩ := Bool.and_eq_true _ _ |>.mp hcw
        by_cases hgd : resolvedOverlapsGuarded ps ra (2 * sz0.bytes) = true
        · dsimp only [sz0] at hgd; simp only [hgd, ↓reduceIte] at h; nomatch h
        · have hgdF := Bool.eq_false_iff.mpr hgd
          dsimp only [sz0] at hgdF
          simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
          injection h with h; subst h
          have hv1 : resolvedAddrValid ps sz0.bytes ra := resolvedAddrValid_sub (by dsimp only [sz0]; omega) hv
          have hv2 : resolvedAddrValid ps sz0.bytes (shiftRA ra sz0.bytes) := shiftRA_valid hag.mem (by dsimp only [sz0]; omega) hv
          have hgd1 : resolvedOverlapsGuarded ps ra sz0.bytes = false := resolvedOverlapsGuarded_sub (by dsimp only [sz0]; omega) hgdF
          have hgd2 : resolvedOverlapsGuarded ps (shiftRA ra sz0.bytes) sz0.bytes = false := shiftRA_guarded (by dsimp only [sz0]; omega) hv hgdF
          have hcw_m1 : s.mem.canWrite realEa sz0.bytes = true := by
            rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv1 hcw1
          have hcw_m2 : s.mem.canWrite (realEa + BitVec.ofNat 64 sz0.bytes) sz0.bytes = true := by
            rw [← hreal, ← shiftRA_realEa ρ ra sz0.bytes]
            exact resolved_canWrite_of_shadow hag.mem hv2 (by rw [shiftRA_shadowEa]; exact hcw2)
          dsimp only [sz0] at hcw_m1 hcw_m2
          simp only [hcw_m1, hcw_m2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
            resolved_writeSimdSized_memAgrees hag.mem hgm sz0 hv1 hcw1 hgd1 (hag.vregs vt1)
          set psM1 : PartialFastState :=
            { ps with fs := ps.fs.setMem (ps.fs.mem.writeSimdSized sz0 ra.shadowEa (ps.fs.readVReg128 vt1)),
                      memTags := writeMemVRegTag ps.memTags ra.shadowEa sz0.bytes (ps.getVRegTag vt1) }
          have hcw2' : psM1.fs.mem.canWrite (shiftRA ra sz0.bytes).shadowEa sz0.bytes = true := by
            dsimp only [psM1]; rw [setMem_mem, shiftRA_shadowEa, fastMem_writeSimdSized_canWrite_eq]; exact hcw2
          obtain ⟨hm2, hkf2, hgp2, hgm2⟩ :=
            resolved_writeSimdSized_memAgrees hm1 hgm1 sz0 hv2 hcw2' hgd2 (hag.vregs vt2)
          simp only [psM1, setMem_mem, setMem_setMem, shiftRA_shadowEa, shiftRA_realEa, hreal] at hm2 hkf2 hgp2 hgm2
          rw [hreal] at hkf1 hgp1
          dsimp only [sz0, SimdMemSize.bytes] at hkf1 hkf2 hgp1 hgp2
          try rw [show BitVec.ofNat 64 1 = 1#64 from rfl] at hkf2 hgp2
          try rw [show BitVec.ofNat 64 2 = 2#64 from rfl] at hkf2 hgp2
          try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hkf2 hgp2
          try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hkf2 hgp2
          try rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at hkf2 hgp2
          have hag2 := setMem_agrees_p hag hm2
          have hwb_ag := applyPartialWriteback_of_resolve hag hag2 rfl hres
          rw [hev] at hwb_ag; dsimp only at hwb_ag
          refine ⟨agrees_advancePC hwb_ag, ?_, ?_, ?_⟩
          · cases realWb with
            | none => exact keepsFrozen_trans hkf1 hkf2
            | some p =>
              dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]
              exact keepsFrozen_trans hkf1 hkf2
          · cases realWb with
            | none => exact guardedPreserved_trans hgp1 hgp2
            | some p =>
              dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]
              exact guardedPreserved_trans hgp1 hgp2
          · exact guardedStaticMapped_withFs (guardedStaticMapped_applyWriteback wb hgm2) (advancePC_mem _)
      · have hcwF := Bool.eq_false_iff.mpr hcw
        dsimp only [sz0] at hcwF
        simp only [hcwF, Bool.not_false, ↓reduceIte] at h; nomatch h)

/-! ## 4. AdvSIMD Structure Load/Store Soundness (`LD1`/`ST1`, `LD2..4`/`ST2..4`, `LD1R`) -/

private theorem mask128_getLsbD {esize : Nat} (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    {k : Nat} (hk : k < 128) :
    (((1#128 <<< esize) - 1#128 : BitVec 128).getLsbD k) = decide (k < esize) := by
  have hval : (1#128 <<< esize - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ esize - 1) := by
    rcases he with rfl | rfl | rfl | rfl <;> decide
  rw [hval, BitVec.getLsbD_ofNat]
  simp only [hk, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem extractByte_setSimdLane (v elem : BitVec 128) (msz : MemWidth) (idx j : Nat)
    (hj : j < 16) :
    (setSimdLane v (msz.bytes * 8) idx elem).extractLsb' (8 * j) 8 =
      if idx * msz.bytes ≤ j ∧ j < idx * msz.bytes + msz.bytes then
        elem.extractLsb' (8 * (j - idx * msz.bytes)) 8
      else
        v.extractLsb' (8 * j) 8 := by
  have he : msz.bytes * 8 = 8 ∨ msz.bytes * 8 = 16 ∨ msz.bytes * 8 = 32 ∨ msz.bytes * 8 = 64 := by
    cases msz <;> simp [MemWidth.bytes]
  unfold setSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have hk128 : 8 * j + i < 128 := by omega
  have hsh : idx * (msz.bytes * 8) = 8 * (idx * msz.bytes) := by
    have h1 := Nat.mul_comm msz.bytes 8; rw [h1, ← Nat.mul_assoc, Nat.mul_comm idx 8, Nat.mul_assoc]
  rw [hsh]
  simp only [hk128, decide_true, Bool.true_and]
  by_cases hin : idx * msz.bytes ≤ j ∧ j < idx * msz.bytes + msz.bytes
  · obtain ⟨hlo, hhi⟩ := hin
    have hge : ¬ (8 * j + i < 8 * (idx * msz.bytes)) := by omega
    have hlt_sub : 8 * j + i - 8 * (idx * msz.bytes) < 128 := by omega
    have hlt_es : 8 * j + i - 8 * (idx * msz.bytes) < msz.bytes * 8 := by omega
    rw [mask128_getLsbD he hlt_sub]
    simp only [hlo, hhi, and_self, ↓reduceIte, hge, decide_false, Bool.not_false, Bool.true_and, hlt_es, decide_true,
      Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true, BitVec.getLsbD_extractLsb', hi]
    congr 1; omega
  · simp only [hin, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases hlt : 8 * j + i < 8 * (idx * msz.bytes)
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_false]
    · have hsub_lt : 8 * j + i - 8 * (idx * msz.bytes) < 128 := by omega
      have hge_es : ¬ (8 * j + i - 8 * (idx * msz.bytes) < msz.bytes * 8) := by omega
      rw [mask128_getLsbD he hsub_lt]
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hge_es, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.or_false]

private theorem extractByte_getSimdLane (v : BitVec 128) (msz : MemWidth) (idx k : Nat)
    (hk : k < msz.bytes) :
    ((getSimdLane v (msz.bytes * 8) idx).truncate 64).extractLsb' (8 * k) 8 =
      if idx * msz.bytes + k < 16 then
        v.extractLsb' (8 * (idx * msz.bytes + k)) 8
      else 0#8 := by
  have he : msz.bytes * 8 = 8 ∨ msz.bytes * 8 = 16 ∨ msz.bytes * 8 = 32 ∨ msz.bytes * 8 = 64 := by
    cases msz <;> simp [MemWidth.bytes]
  have hk8 : k < 8 := Nat.lt_of_lt_of_le hk (by cases msz <;> decide)
  unfold getSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have hlt64 : 8 * k + i < 64 := by omega
  have hlt128 : 8 * k + i < 128 := by omega
  have hlt_es : 8 * k + i < msz.bytes * 8 := by omega
  rw [mask128_getLsbD he hlt128]
  simp only [hlt64, hlt_es, decide_true, Bool.true_and, Bool.and_true]
  have hidx_eq : idx * (msz.bytes * 8) + (8 * k + i) = 8 * (idx * msz.bytes + k) + i := by
    have : idx * (msz.bytes * 8) = 8 * (idx * msz.bytes) := by
      have h1 := Nat.mul_comm msz.bytes 8; rw [h1, ← Nat.mul_assoc, Nat.mul_comm idx 8, Nat.mul_assoc]
    omega
  rw [hidx_eq]
  by_cases hin : idx * msz.bytes + k < 16
  · simp only [hin, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  · simp only [hin, ↓reduceIte, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge v _ (by omega)

theorem fastExecSimdLdSt1SinglePartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {isLoad q postIdx : Bool} {rm : BitVec 5} {opcode : BitVec 3} {sBit : Bool} {size : BitVec 2}
    {rn : Reg} {vt : BitVec 5}
    (h : fastExecSimdLdSt1SinglePartial isLoad q postIdx rm opcode sBit size rn vt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdLdSt1SinglePartial at h
  dsimp only [execInstPure]
  by_cases hval : (!validSimdLdSt1Single opcode sBit size) = true
  · simp only [hval, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hval, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [fastCheckRegSPAligned_eq_partial hag rn] at h
    by_cases hsp : (!checkRegSPAligned s rn) = true
    · simp only [hsp, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set msz : MemWidth :=
        let opcHi := opcode.extractLsb' 1 2
        if opcHi == 0#2 then .B8
        else if opcHi == 1#2 then .H16
        else if size.extractLsb' 0 1 == 0#1 then .W32
        else .X64
      set idx := simdLdSt1SingleLaneIdx q opcode sBit size
      cases hres : ps.resolvePtr rn msz.bytes with
      | none => rw [hres] at h; nomatch h
      | some ra =>
        rw [hres] at h; dsimp only at h
        obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
        cases isLoad with
        | true =>
          simp only [↓reduceIte] at h ⊢
          by_cases hcr : ps.fs.mem.canRead ra.shadowEa msz.bytes = true
          · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hcr_m : s.mem.canRead (s.readReg64 rn) msz.bytes = true := by
              rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
            simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hvt_ag : VRegTag.Agrees ρ ps.mmaps.length
                (setSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx ((ps.fs.mem.readSized msz false ra.shadowEa).zeroExtend 128))
                (setSimdLane (s.readVReg128 vt) (msz.bytes * 8) idx ((s.mem.readSized msz false (s.readReg64 rn)).zeroExtend 128))
                (vregTagOfFn fun i =>
                  if idx * msz.bytes ≤ i && i < idx * msz.bytes + msz.bytes then
                    (readMemByteTag8 ps.memTags ra.shadowEa msz.bytes).get (i - idx * msz.bytes)
                  else (ps.getVRegTag vt).byteTag i) := by
              apply vregTagOfFn_agrees; intro j hj
              rw [extractByte_setSimdLane _ _ msz idx j hj, extractByte_setSimdLane _ _ msz idx j hj]
              by_cases hin : idx * msz.bytes ≤ j ∧ j < idx * msz.bytes + msz.bytes
              · have hcond : (decide (idx * msz.bytes ≤ j) && decide (j < idx * msz.bytes + msz.bytes)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin
                simp only [hin, and_self, ↓reduceIte]
                set k := j - idx * msz.bytes
                have hk : k < msz.bytes := by omega
                have hk8 : k < 8 := Nat.lt_of_lt_of_le hk (by cases msz <;> decide)
                rw [readMemByteTag8_get' hk8]
                simp only [hk, ↓reduceIte]
                have hex_ze : ∀ (x : BitVec 64), (x.zeroExtend 128).extractLsb' (8 * k) 8 = x.extractLsb' (8 * k) 8 := by
                  intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
                    hi, decide_true, Bool.true_and, show 8 * k + i < 128 by omega]
                have hagSh := fastMem_agrees_toMemory ps.fs.mem
                rw [hex_ze, hex_ze, FastMem.readSized_eq hagSh,
                    extractLsb'_readSized_unsigned_eq _ msz _ hk8,
                    extractLsb'_readSized_unsigned_eq _ msz _ hk8]
                simp only [hk, ↓reduceIte]
                rw [← FastMem.read8_eq hagSh, ← hreal]
                exact resolved_read8_agrees hag.mem hv hk hcr
              · have hcond : (decide (idx * msz.bytes ≤ j) && decide (j < idx * msz.bytes + msz.bytes)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp only [hin, hcond, Bool.false_eq_true, ↓reduceIte]
                exact vregTag_byteTag_agrees (hag.vregs vt) j hj
            have hag1 := agrees_writeVReg128_tag hag vt hvt_ag
            set vSh1 := setSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx
              ((ps.fs.mem.readSized msz false ra.shadowEa).zeroExtend 128)
            set tag1 := vregTagOfFn fun i =>
              if idx * msz.bytes ≤ i && i < idx * msz.bytes + msz.bytes then
                (readMemByteTag8 ps.memTags ra.shadowEa msz.bytes).get (i - idx * msz.bytes)
              else (ps.getVRegTag vt).byteTag i
            have hgm1 := guardedStaticMapped_setVRegTag vt tag1
              (guardedStaticMapped_withFs hgm (writeVReg128_mem ps.fs vt vSh1))
            have hrm_val : ({ ps with fs := ps.fs.writeVReg128 vt vSh1 }.setVRegTag vt tag1).fs.readReg64 (Reg.fromZRBits rm) =
                ps.fs.readReg64 (Reg.fromZRBits rm) := by
              rw [setVRegTag_fs_eq]; exact writeVReg128_readReg64 ps.fs vt vSh1 _
            obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm1
              (setVRegTag_getGprTag _ _ _ _) hrm_val hreal hv
              (congrArg List.length (setVRegTag_mmaps_eq _ _ _)) h
            refine ⟨hag', ?_, ?_, hgm'⟩
            · rw [hmem']; exact keepsFrozen_refl _
            · rw [hmem']; exact guardedPreserved_refl _ _
          · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hcw : ps.fs.mem.canWrite ra.shadowEa msz.bytes = true
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgd : resolvedOverlapsGuarded ps ra msz.bytes = true
            · simp only [hgd, ↓reduceIte] at h; nomatch h
            · have hgdF := Bool.eq_false_iff.mpr hgd
              simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
              have hcw_m : s.mem.canWrite (s.readReg64 rn) msz.bytes = true := by
                rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
              simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let outBs : ByteTag8 :=
                ⟨if idx * msz.bytes + 0 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 0) else .conc,
                 if idx * msz.bytes + 1 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 1) else .conc,
                 if idx * msz.bytes + 2 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 2) else .conc,
                 if idx * msz.bytes + 3 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 3) else .conc,
                 if idx * msz.bytes + 4 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 4) else .conc,
                 if idx * msz.bytes + 5 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 5) else .conc,
                 if idx * msz.bytes + 6 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 6) else .conc,
                 if idx * msz.bytes + 7 < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + 7) else .conc⟩
              have hbs : ∀ j < msz.bytes, ByteTag.Agrees ρ ps.mmaps.length
                  (((getSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx).truncate 64).extractLsb' (8 * j) 8)
                  (((getSimdLane (s.readVReg128 vt) (msz.bytes * 8) idx).truncate 64).extractLsb' (8 * j) 8)
                  (outBs.get j) := by
                intro j hj
                rw [extractByte_getSimdLane _ msz idx j hj, extractByte_getSimdLane _ msz idx j hj]
                have hout : outBs.get j = if idx * msz.bytes + j < 16 then (ps.getVRegTag vt).byteTag (idx * msz.bytes + j) else .conc := by
                  have hj8 : j < 8 := Nat.lt_of_lt_of_le hj (by cases msz <;> decide)
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
                  | j + 8 => omega
                rw [hout]
                by_cases hin : idx * msz.bytes + j < 16
                · simp only [hin, ↓reduceIte]
                  exact vregTag_byteTag_agrees (hag.vregs vt) (idx * msz.bytes + j) hin
                · simp only [hin, ↓reduceIte]; rfl
              obtain ⟨hm', hkf, hgp, hgm1⟩ := resolved_writeSized_memAgrees hag.mem hgm msz hv hcw hgdF hbs
              rw [hreal] at hm' hkf hgp
              have hag1 := setMem_agrees_p hag hm'
              have hrm_val : (ps.fs.setMem (ps.fs.mem.writeSized msz ra.shadowEa
                  ((getSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx).truncate 64))).readReg64 (Reg.fromZRBits rm) =
                  ps.fs.readReg64 (Reg.fromZRBits rm) := by
                rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl
              obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm1 rfl hrm_val hreal hv rfl h
              refine ⟨hag', ?_, ?_, hgm'⟩
              · rw [hmem']; exact hkf
              · rw [hmem']; exact hgp
          · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem simdLoadRegs_partial_agrees {ρ : Nat → BitVec 64} (sz : SimdMemSize)
    (ps0 : PartialFastState) (m0 : Memory) (hm0 : MemAgrees ρ ps0 m0) :
    ∀ (k : Nat) (vt : BitVec 5) (ra : ResolvedAddr) (psCur : PartialFastState) (sCur : State),
      psCur.Agrees ρ sCur →
      GuardedStaticMapped psCur →
      psCur.fs.mem = ps0.fs.mem →
      psCur.memTags = ps0.memTags →
      psCur.mmaps = ps0.mmaps →
      resolvedAddrValid ps0 (k * sz.bytes) ra →
      ps0.fs.mem.canRead ra.shadowEa (k * sz.bytes) = true →
      let fs' := fastSimdLoadRegs sz ps0.fs.mem k vt ra.shadowEa psCur.fs
      let ps' := simdLoadRegTags sz ps0.memTags k vt ra.shadowEa { psCur with fs := fs' }
      let s' := simdLoadRegs sz m0 k vt (ra.realEa ρ) sCur
      ps'.Agrees ρ s' ∧ s'.mem = sCur.mem ∧ GuardedStaticMapped ps' ∧
      ps'.getGprTag = psCur.getGprTag ∧ ps'.fs.readReg64 = psCur.fs.readReg64 ∧
      ps'.mmaps.length = psCur.mmaps.length := by
  intro k
  induction k with
  | zero =>
    intro vt ra psCur sCur hag hgm _ _ _ _ _
    exact ⟨hag, rfl, hgm, rfl, rfl, rfl⟩
  | succ k ih =>
    intro vt ra psCur sCur hag hgm hmem_eq hmt_eq hmm_eq hv hcr
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul] at hv hcr
    obtain ⟨hcr1, hcr_rest⟩ := canRead_split_fastMem hcr
    have hv1 : resolvedAddrValid ps0 sz.bytes ra := resolvedAddrValid_sub (by omega) hv
    have hv_rest : resolvedAddrValid ps0 (k * sz.bytes) (shiftRA ra sz.bytes) :=
      shiftRA_valid hm0 (by omega) hv
    have hread := resolved_readSimdSized_agrees hm0 sz hv1 hcr1
    rw [← hmm_eq] at hread
    have hag1 := agrees_writeVReg128_tag hag vt hread
    set vSh1 := ps0.fs.mem.readSimdSized sz ra.shadowEa
    set tag1 := readMemVRegTag ps0.memTags ra.shadowEa sz.bytes
    have hgm1 := guardedStaticMapped_setVRegTag vt tag1
      (guardedStaticMapped_withFs hgm (writeVReg128_mem psCur.fs vt vSh1))
    set ps1 := ({ psCur with fs := psCur.fs.writeVReg128 vt vSh1 }.setVRegTag vt tag1)
    have hps1_fs : ps1.fs = psCur.fs.writeVReg128 vt (ps0.fs.mem.readSimdSized sz ra.shadowEa) :=
      setVRegTag_fs_eq _ _ _
    have hps1_mem : ps1.fs.mem = ps0.fs.mem := by rw [hps1_fs, writeVReg128_mem, hmem_eq]
    have hps1_mt : ps1.memTags = ps0.memTags := by
      dsimp only [ps1, tag1]; unfold PartialFastState.setVRegTag; cases readMemVRegTag ps0.memTags ra.shadowEa sz.bytes <;>
        simp only [withForcedBinTree_eq, hmt_eq]
    have hps1_mm : ps1.mmaps = ps0.mmaps := by rw [setVRegTag_mmaps_eq]; exact hmm_eq
    have hstep := ih (vt + 1#5) (shiftRA ra sz.bytes) ps1
      (sCur.writeVReg128 vt (m0.readSimdSized sz (ra.realEa ρ))) hag1 hgm1
      hps1_mem hps1_mt hps1_mm hv_rest (by rw [shiftRA_shadowEa]; exact hcr_rest)
    -- Commute `simdLoadRegTags` past `fastSimdLoadRegs`
    have hcomm : simdLoadRegTags sz ps0.memTags k (vt + 1#5) (ra.shadowEa + BitVec.ofNat 64 sz.bytes)
        { ps1 with fs := fastSimdLoadRegs sz ps0.fs.mem k (vt + 1#5) (ra.shadowEa + BitVec.ofNat 64 sz.bytes) ps1.fs } =
        simdLoadRegTags sz ps0.memTags (k + 1) vt ra.shadowEa
          { psCur with fs := fastSimdLoadRegs sz ps0.fs.mem (k + 1) vt ra.shadowEa psCur.fs } := by
      dsimp only [simdLoadRegTags, fastSimdLoadRegs]
      rw [hps1_fs]
      congr 1
      dsimp only [ps1, vSh1, tag1]
      unfold PartialFastState.setVRegTag; cases readMemVRegTag ps0.memTags ra.shadowEa sz.bytes <;>
        simp only [withForcedBinTree_eq]
    rw [shiftRA_shadowEa, shiftRA_realEa] at hstep
    dsimp only at hstep ⊢
    rw [hcomm] at hstep
    obtain ⟨ha, hm, hg, hgt, hrg, hmm⟩ := hstep
    refine ⟨ha, hm, hg, ?_, ?_, ?_⟩
    · rw [hgt]; funext r; exact setVRegTag_getGprTag _ _ _ r
    · rw [hrg, hps1_fs]; funext r; exact writeVReg128_readReg64 psCur.fs vt vSh1 r
    · rw [hmm, setVRegTag_mmaps_eq]

private theorem simdStoreRegs_partial_agrees {ρ : Nat → BitVec 64} (sz : SimdMemSize)
    (getTag : BitVec 5 → VRegTag) (rdF rdS : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ra : ResolvedAddr) (psCur : PartialFastState) (mCur : Memory),
      (∀ r, VRegTag.Agrees ρ psCur.mmaps.length (rdF r) (rdS r) (getTag r)) →
      MemAgrees ρ psCur mCur →
      GuardedStaticMapped psCur →
      resolvedAddrValid psCur (k * sz.bytes) ra →
      psCur.fs.mem.canWrite ra.shadowEa (k * sz.bytes) = true →
      resolvedOverlapsGuarded psCur ra (k * sz.bytes) = false →
      let ps' : PartialFastState :=
        { psCur with fs := psCur.fs.setMem (fastSimdStoreRegs sz rdF k vt ra.shadowEa psCur.fs.mem),
                     memTags := simdStoreRegTags sz getTag k vt ra.shadowEa psCur.memTags }
      let m' := simdStoreRegs sz rdS k vt (ra.realEa ρ) mCur
      MemAgrees ρ ps' m' ∧ mCur.KeepsFrozen m' ∧
      GuardedPreserved psCur.guardedStatic mCur m' ∧ GuardedStaticMapped ps' := by
  intro k
  induction k with
  | zero =>
    intro vt ra psCur mCur _ hm hgm _ _ _
    have hset : psCur.fs.setMem psCur.fs.mem = psCur.fs := by
      rcases psCur.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl
    dsimp only [fastSimdStoreRegs, simdStoreRegTags, simdStoreRegs]
    rw [hset]
    exact ⟨hm, keepsFrozen_refl _, guardedPreserved_refl _ _, hgm⟩
  | succ k ih =>
    intro vt ra psCur mCur hrd hm hgm hv hcw hgd
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul] at hv hcw hgd
    obtain ⟨hcw1, hcw_rest⟩ := canWrite_split_fastMem hcw
    have hv1 : resolvedAddrValid psCur sz.bytes ra := resolvedAddrValid_sub (by omega) hv
    have hgd1 : resolvedOverlapsGuarded psCur ra sz.bytes = false := resolvedOverlapsGuarded_sub (by omega) hgd
    obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
      resolved_writeSimdSized_memAgrees hm hgm sz hv1 hcw1 hgd1 (hrd vt)
    set ps1 : PartialFastState :=
      { psCur with fs := psCur.fs.setMem (psCur.fs.mem.writeSimdSized sz ra.shadowEa (rdF vt)),
                   memTags := writeMemVRegTag psCur.memTags ra.shadowEa sz.bytes (getTag vt) }
    have hv_rest : resolvedAddrValid ps1 (k * sz.bytes) (shiftRA ra sz.bytes) :=
      shiftRA_valid hm (by omega) hv
    have hgd_rest : resolvedOverlapsGuarded ps1 (shiftRA ra sz.bytes) (k * sz.bytes) = false :=
      shiftRA_guarded (by omega) hv hgd
    have hcw_rest' : ps1.fs.mem.canWrite (shiftRA ra sz.bytes).shadowEa (k * sz.bytes) = true := by
      dsimp only [ps1]; rw [setMem_mem, shiftRA_shadowEa, fastMem_writeSimdSized_canWrite_eq]; exact hcw_rest
    obtain ⟨hm2, hkf2, hgp2, hgm2⟩ :=
      ih (vt + 1#5) (shiftRA ra sz.bytes) ps1 (mCur.writeSimdSized sz (ra.realEa ρ) (rdS vt))
        hrd hm1 hgm1 hv_rest hcw_rest' hgd_rest
    simp only [ps1, setMem_mem, setMem_setMem, shiftRA_shadowEa, shiftRA_realEa] at hm2 hkf2 hgp2 hgm2
    exact ⟨hm2, keepsFrozen_trans hkf1 hkf2, guardedPreserved_trans hgp1 hgp2, hgm2⟩

theorem fastExecSimdLdSt1MultiPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {isLoad q : Bool} {size : BitVec 2} {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (h : fastExecSimdLdSt1MultiPartial isLoad q nregs rn postIdx rm vt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdLdSt1MultiPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set sz := SimdMemSize.ofQ q
    set total := nregs * sz.bytes
    cases hres : ps.resolvePtr rn total with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      cases isLoad with
      | true =>
        simp only [↓reduceIte] at h ⊢
        by_cases hcr : ps.fs.mem.canRead ra.shadowEa total = true
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hcr_m : s.mem.canRead (s.readReg64 rn) total = true := by
            rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
          simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hag1, hmem1, hgm1, hgt1, hrg1, hmm1⟩ :=
            simdLoadRegs_partial_agrees sz ps s.mem hag.mem nregs vt ra ps s hag hgm rfl rfl rfl hv hcr
          rw [hreal] at hag1 hmem1
          obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm1
            (congrFun hgt1 _) (congrFun hrg1 _) hreal hv hmm1 h
          refine ⟨hag', ?_, ?_, hgm'⟩
          · rw [hmem', hmem1]; exact keepsFrozen_refl _
          · rw [hmem', hmem1]; exact guardedPreserved_refl _ _
        · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hcw : ps.fs.mem.canWrite ra.shadowEa total = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgd : resolvedOverlapsGuarded ps ra total = true
          · simp only [hgd, ↓reduceIte] at h; nomatch h
          · have hgdF := Bool.eq_false_iff.mpr hgd
            simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
            have hcw_m : s.mem.canWrite (s.readReg64 rn) total = true := by
              rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
            simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
              simdStoreRegs_partial_agrees sz ps.getVRegTag ps.fs.readVReg128 s.readVReg128
                nregs vt ra ps s.mem hag.vregs hag.mem hgm hv hcw hgdF
            rw [hreal] at hm1 hkf1 hgp1
            have hag1 := setMem_agrees_p hag hm1
            have hrm_val : (ps.fs.setMem (fastSimdStoreRegs sz ps.fs.readVReg128 nregs vt ra.shadowEa ps.fs.mem)).readReg64 (Reg.fromZRBits rm) =
                ps.fs.readReg64 (Reg.fromZRBits rm) := by
              rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl
            obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm1 rfl hrm_val hreal hv rfl h
            refine ⟨hag', ?_, ?_, hgm'⟩
            · rw [hmem']; exact hkf1
            · rw [hmem']; exact hgp1
        · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem resolved_readSimdSized_eq_of_allConc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {m : Memory} {ra : ResolvedAddr} (sz : SimdMemSize)
    (hm : MemAgrees ρ ps m) (hv : resolvedAddrValid ps sz.bytes ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true)
    (hconc : ∀ j < sz.bytes, getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat = .conc) :
    ps.fs.mem.readSimdSized sz ra.shadowEa = m.readSimdSized sz (ra.realEa ρ) := by
  have hread := resolved_readSimdSized_agrees hm sz hv hcr
  have htag_eq : readMemVRegTag ps.memTags ra.shadowEa sz.bytes = .conc := by
    have hof_conc : ∀ lo hi : ByteTag8, (∀ i < 8, lo.get i = .conc) → (∀ i < 8, hi.get i = .conc) →
        VRegTag.ofByteTag8s lo hi = .conc := by
      intro lo hi hlo hhi
      unfold VRegTag.ofByteTag8s
      rw [(byteTag8_isAllConc_iff hi).mpr hhi, (byteTag8_isAllConc_iff lo).mpr hlo]; rfl
    unfold readMemVRegTag
    cases hmt : ps.memTags with
    | empty => rfl
    | twig _ _ | branch _ _ =>
      dsimp only
      by_cases hle8 : sz.bytes ≤ 8
      · simp only [hle8, ↓reduceIte]
        apply hof_conc
        · intro i hi; rw [readMemByteTag8_get' hi]; split
          · rw [← hmt]; exact hconc i ‹_›
          · rfl
        · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | i + 8 => omega
      · simp only [hle8, ↓reduceIte]
        apply hof_conc
        · intro i hi; rw [readMemByteTag8_get' hi]
          simp only [hi, ↓reduceIte, ← hmt]; exact hconc i (by omega)
        · intro i hi; rw [readMemByteTag8_get' hi]
          split
          · rw [← hmt, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hconc (8 + i) (by omega)
          · rfl
  rw [htag_eq] at hread
  exact hread.symm

private theorem simdInterleaveChunk_eq_of_lowBytesConc {q : Bool} {size : BitVec 2} {selem : Nat}
    {vt : BitVec 5} {rdF rdS : BitVec 5 → BitVec 128}
    (hsize : !(size == 3#2 && !q) = true)
    (hselem : selem = 2 ∨ selem = 3 ∨ selem = 4)
    (hrd : ∀ sIdx < selem, ∀ j < (SimdMemSize.ofQ q).bytes,
      (rdF (vt + BitVec.ofNat 5 sIdx)).extractLsb' (8 * j) 8 =
      (rdS (vt + BitVec.ofNat 5 sIdx)).extractLsb' (8 * j) 8) :
    ∀ k < selem,
      simdInterleaveChunk q size selem vt rdF (vt + BitVec.ofNat 5 k) =
      simdInterleaveChunk q size selem vt rdS (vt + BitVec.ofNat 5 k) := by
  intro k hk
  unfold simdInterleaveChunk
  have hsub : (vt + BitVec.ofNat 5 k - vt).toNat = k := by
    have h1 : vt + BitVec.ofNat 5 k - vt = BitVec.ofNat 5 k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  set datasize := if q then 128 else 64
  set esize := 8 <<< size.toNat
  set elements := datasize / esize
  have hes_cases : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64 := by
    have hsn : size.toNat < 4 := size.isLt
    dsimp only [esize]
    match h : size.toNat with
    | 0 | 1 | 2 | 3 => simp
    | n + 4 => omega
  have hfold : ∀ (l : List Nat) (acc : BitVec 128), (∀ j ∈ l, j < elements) →
      l.foldl (fun acc j =>
        let idx := k * elements + j
        let e := idx / selem
        let sIdx := idx % selem
        let regVal := rdF (vt + BitVec.ofNat 5 sIdx)
        let lane := getSimdLane regVal esize e
        acc ||| (lane <<< (j * esize))) acc =
      l.foldl (fun acc j =>
        let idx := k * elements + j
        let e := idx / selem
        let sIdx := idx % selem
        let regVal := rdS (vt + BitVec.ofNat 5 sIdx)
        let lane := getSimdLane regVal esize e
        acc ||| (lane <<< (j * esize))) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j tl ih =>
      intro acc hmem
      dsimp only [List.foldl]
      have hj : j < elements := hmem j (List.mem_cons_self ..)
      have hidx_lt : k * elements + j < selem * elements := by
        have h1 : k * elements + elements = (k + 1) * elements := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : (k + 1) * elements ≤ selem * elements := Nat.mul_le_mul_right elements (by omega)
        omega
      have he_lt : (k * elements + j) / selem < elements := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm elements selem]; exact hidx_lt
      have hs_lt : (k * elements + j) % selem < selem := Nat.mod_lt _ (by omega)
      have hlane : getSimdLane (rdF (vt + BitVec.ofNat 5 ((k * elements + j) % selem))) esize ((k * elements + j) / selem) =
          getSimdLane (rdS (vt + BitVec.ofNat 5 ((k * elements + j) % selem))) esize ((k * elements + j) / selem) := by
        unfold getSimdLane
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
        by_cases hies : i < esize
        · have hbit_lt : ((k * elements + j) / selem) * esize + i < datasize := by
            have h1 : ((k * elements + j) / selem + 1) * esize ≤ elements * esize :=
              Nat.mul_le_mul_right esize (by omega)
            have h2 : elements * esize ≤ datasize := Nat.div_mul_le_self datasize esize
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hies _) (Nat.le_trans h1 h2)
          have hbyte_lt : (((k * elements + j) / selem) * esize + i) / 8 < (SimdMemSize.ofQ q).bytes := by
            cases q <;> simp only [datasize, SimdMemSize.ofQ, SimdMemSize.bytes, ↓reduceIte, Bool.false_eq_true] at hbit_lt ⊢ <;> omega
          have hbe := hrd _ hs_lt _ hbyte_lt
          set bitPos := ((k * elements + j) / selem) * esize + i
          have hmod8 : bitPos % 8 < 8 := Nat.mod_lt bitPos (by omega)
          have hbit := congrArg (fun b => b.getLsbD (bitPos % 8)) hbe
          simp only [BitVec.getLsbD_extractLsb', hmod8, decide_true, Bool.true_and, Nat.div_add_mod] at hbit
          dsimp only [bitPos] at hbit
          rw [hbit]
        · have hmask0 : ((1#128 <<< esize) - 1#128 : BitVec 128).getLsbD i = false := by
            rw [mask128_getLsbD hes_cases hi]
            exact decide_eq_false hies
          rw [hmask0]; simp only [Bool.and_false]
      rw [hlane]
      exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem j hx))
  exact hfold (List.range elements) 0#128 (fun j hj => List.mem_range.mp hj)

private theorem simdStoreRegTags_allConc_eq_clear (sz : SimdMemSize) :
    ∀ (k : Nat) (mt : BinTree LineTag) (vt : BitVec 5) (base : BitVec 64),
      base.toNat + k * sz.bytes ≤ 2 ^ 64 →
      ∀ a : BitVec 64,
        getMemTagAt (clearMemTagRange mt base.toNat (k * sz.bytes)) a.toNat =
        getMemTagAt (simdStoreRegTags sz (fun _ => .conc) k vt base mt) a.toNat := by
  intro k
  induction k with
  | zero =>
    intro mt vt base hwrap a
    simp only [Nat.zero_mul, simdStoreRegTags]
    rw [getMemTagAt_clearMemTagRange mt (by omega) a.isLt]
    simp only [Nat.add_zero, show ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat) by omega, ↓reduceIte]
  | succ k ih =>
    intro mt vt base hwrap a
    have hsz16 : sz.bytes ≤ 16 := by cases sz <;> decide
    have hszLen : sz.bytes = 1 ∨ sz.bytes = 2 ∨ sz.bytes = 4 ∨ sz.bytes = 8 ∨ sz.bytes = 16 := by
      cases sz <;> simp [SimdMemSize.bytes]
    have hszPos : 0 < sz.bytes := by cases sz <;> decide
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, simdStoreRegTags]
      rw [getMemTagAt_clearMemTagRange mt (by omega) a.isLt,
          getMemTagAt_writeMemVRegTag mt base hszLen (by omega) .conc a,
          vregTag_conc_byteTag]
    | succ k' =>
      have hmul : (k' + 1 + 1) * sz.bytes = sz.bytes + (k' + 1) * sz.bytes := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hwrap' : base.toNat + (sz.bytes + (k' + 1) * sz.bytes) ≤ 2 ^ 64 := hmul ▸ hwrap
      have hlt64 : base.toNat + sz.bytes < 2 ^ 64 := by
        have hpos2 : 0 < (k' + 1) * sz.bytes := Nat.mul_pos (by omega) hszPos
        omega
      have hadd_toNat : (base + BitVec.ofNat 64 sz.bytes).toNat = base.toNat + sz.bytes := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show sz.bytes < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt64]
      have hih := ih (writeMemVRegTag mt base sz.bytes .conc) (vt + 1#5)
        (base + BitVec.ofNat 64 sz.bytes) (by rw [hadd_toNat]; omega) a
      have hstep_rhs : simdStoreRegTags sz (fun _ => .conc) (k' + 1 + 1) vt base mt =
          simdStoreRegTags sz (fun _ => .conc) (k' + 1) (vt + 1#5) (base + BitVec.ofNat 64 sz.bytes)
            (writeMemVRegTag mt base sz.bytes .conc) := rfl
      rw [hstep_rhs, ← hih]
      rw [getMemTagAt_clearMemTagRange mt hwrap a.isLt,
          getMemTagAt_clearMemTagRange _ (by rw [hadd_toNat]; omega) a.isLt,
          getMemTagAt_writeMemVRegTag mt base hszLen (by omega) .conc a,
          hadd_toNat, vregTag_conc_byteTag]
      by_cases h1 : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (k' + 1 + 1) * sz.bytes
      · have h1' : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (sz.bytes + (k' + 1) * sz.bytes) := hmul ▸ h1
        simp only [h1.1, h1.2, and_self, ↓reduceIte]
        by_cases h2 : base.toNat + sz.bytes ≤ a.toNat ∧ a.toNat < base.toNat + sz.bytes + (k' + 1) * sz.bytes
        · simp only [h2.1, h2.2, and_self, ↓reduceIte]
        · have h3 : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + sz.bytes := by omega
          simp only [h2, h3.2, and_self, ↓reduceIte]
      · have h1' : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (sz.bytes + (k' + 1) * sz.bytes)) := by
          intro hx; exact h1 (hmul.symm ▸ hx)
        have h2 : ¬ (base.toNat + sz.bytes ≤ a.toNat ∧ a.toNat < base.toNat + sz.bytes + (k' + 1) * sz.bytes) := by omega
        have h3 : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + sz.bytes) := by omega
        simp only [h1, h2, h3, ↓reduceIte]

theorem fastExecSimdLdStMultiPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (h : fastExecSimdLdStMultiPartial isLoad q size selem rn postIdx rm vt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdLdStMultiPartial at h
  dsimp only [execInstPure]
  by_cases hval : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
  · simp only [hval, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hval, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hval0 := Bool.eq_false_iff.mpr hval
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hval0
    have hsize_ok : !(size == 3#2 && !q) = true := by rw [hval0.1]; rfl
    have hselem_ok : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      have h2 := hval0.2
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (h2 | h3) | h4
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    rw [fastCheckRegSPAligned_eq_partial hag rn] at h
    by_cases hsp : (!checkRegSPAligned s rn) = true
    · simp only [hsp, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set sz := SimdMemSize.ofQ q
      set step := BitVec.ofNat 64 sz.bytes
      set total := selem * sz.bytes
      cases hres : ps.resolvePtr rn total with
      | none => rw [hres] at h; nomatch h
      | some ra =>
        rw [hres] at h; dsimp only at h
        obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
        have hwrap_ra : ra.shadowEa.toNat + total ≤ 2 ^ 64 := by
          cases ra with
          | static a => simp only [resolvedAddrValid, user_va_limit_eq] at hv; dsimp only [ResolvedAddr.shadowEa]; omega
          | rel id sz' off =>
            rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
            have hwf := hag.mem.mmapsWf.2.1 r hrmem
            have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hag.mem.mmapsWf.1
            have hprops := shadowBaseOfId_props hcnt
            have hoff : (shadowBaseOfId r.id + off).toNat = (shadowBaseOfId r.id).toNat + off.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega)]
            dsimp only [ResolvedAddr.shadowEa]; rw [hoff]
            unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
        cases isLoad with
        | true =>
          simp only [↓reduceIte] at h ⊢
          by_cases hcr : ps.fs.mem.canRead ra.shadowEa total = true
          · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hmc : (!memRangeAllConc ps.memTags ra.shadowEa total) = true
            · simp only [hmc, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr hmc, Bool.false_eq_true, ↓reduceIte] at h
              have hallc : ∀ k < total, getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 k).toNat = .conc := by
                have hmct : memRangeAllConc ps.memTags ra.shadowEa total = true := by
                  have h0 := Bool.eq_false_iff.mpr hmc
                  simp only [Bool.not_eq_false'] at h0; exact h0
                exact fun k hk => memRangeAllConc_sound hmct k hk
              have hcr_m : s.mem.canRead (s.readReg64 rn) total = true := by
                rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
              simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hchunk_eq : ∀ d, d + sz.bytes ≤ total →
                  ps.fs.mem.readSimdSized sz (ra.shadowEa + BitVec.ofNat 64 d) =
                  s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 d) := by
                intro d hd
                have hvd : resolvedAddrValid ps sz.bytes (shiftRA ra d) := shiftRA_valid hag.mem hd hv
                have hcrd : ps.fs.mem.canRead (shiftRA ra d).shadowEa sz.bytes = true := by
                  rw [shiftRA_shadowEa]
                  have hcr_sub : ps.fs.mem.canRead ra.shadowEa (d + sz.bytes) = true := by
                    have hsp1 := canRead_split_fastMem (n1 := d + sz.bytes) (n2 := total - (d + sz.bytes))
                      (by rw [Nat.add_sub_cancel' hd]; exact hcr)
                    exact hsp1.1
                  exact (canRead_split_fastMem hcr_sub).2
                have hcd : ∀ j < sz.bytes, getMemTagAt ps.memTags ((shiftRA ra d).shadowEa + BitVec.ofNat 64 j).toNat = .conc := by
                  intro j hj
                  rw [shiftRA_shadowEa, BitVec.add_assoc, ← BitVec.ofNat_add]
                  exact hallc (d + j) (by omega)
                have heq := resolved_readSimdSized_eq_of_allConc sz hag.mem hvd hcrd hcd
                rw [shiftRA_shadowEa, shiftRA_realEa, hreal] at heq; exact heq
              have hc0 : ps.fs.mem.readSimdSized sz ra.shadowEa = s.mem.readSimdSized sz (s.readReg64 rn) := by
                have := hchunk_eq 0 (by rcases hselem_ok with rfl | rfl | rfl <;> omega)
                simp only [BitVec.add_zero] at this; exact this
              have hc1 : ps.fs.mem.readSimdSized sz (ra.shadowEa + step) = s.mem.readSimdSized sz (s.readReg64 rn + step) :=
                hchunk_eq sz.bytes (by rcases hselem_ok with rfl | rfl | rfl <;> omega)
              have hc2 : (if selem >= 3 then ps.fs.mem.readSimdSized sz (ra.shadowEa + step + step) else 0#128) =
                  (if selem >= 3 then s.mem.readSimdSized sz (s.readReg64 rn + step + step) else 0#128) := by
                split
                · rename_i hge3
                  have hadd2 : ∀ x : BitVec 64, x + step + step = x + BitVec.ofNat 64 (2 * sz.bytes) := by
                    intro x; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
                  rw [hadd2, hadd2]; exact hchunk_eq (2 * sz.bytes) (by rcases hselem_ok with rfl | rfl | rfl <;> omega)
                · rfl
              have hc3 : (if selem >= 4 then ps.fs.mem.readSimdSized sz (ra.shadowEa + step + step + step) else 0#128) =
                  (if selem >= 4 then s.mem.readSimdSized sz (s.readReg64 rn + step + step + step) else 0#128) := by
                split
                · rename_i hge4
                  have hadd3 : ∀ x : BitVec 64, x + step + step + step = x + BitVec.ofNat 64 (3 * sz.bytes) := by
                    intro x; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
                  rw [hadd3, hadd3]; exact hchunk_eq (3 * sz.bytes) (by rcases hselem_ok with rfl | rfl | rfl <;> omega)
                · rfl
              rw [hc0, hc1, hc2, hc3] at h
              set c0 := s.mem.readSimdSized sz (s.readReg64 rn)
              set c1 := s.mem.readSimdSized sz (s.readReg64 rn + step)
              set c2 := if selem >= 3 then s.mem.readSimdSized sz (s.readReg64 rn + step + step) else 0#128
              set c3 := if selem >= 4 then s.mem.readSimdSized sz (s.readReg64 rn + step + step + step) else 0#128
              -- Apply 2, 3, or 4 concrete VReg writes cleanly
              have hwrite_comm : ∀ (q0 : PartialFastState) (idx : BitVec 5) (v : BitVec 128) (idx2 : BitVec 5),
                  ({ q0 with fs := q0.fs.writeVReg128 idx v }.setVRegTag idx2 .conc).fs =
                  q0.fs.writeVReg128 idx v := fun _ _ _ _ => setVRegTag_fs_eq _ _ _
              have hag_step1 := agrees_writeVReg128_conc hag vt (simdDeinterleaveReg q size selem 0 c0 c1 c2 c3)
              have hag_step2 := agrees_writeVReg128_conc hag_step1 (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0 c1 c2 c3)
              have hgm_step1 := guardedStaticMapped_setVRegTag vt .conc
                (guardedStaticMapped_withFs hgm (writeVReg128_mem ps.fs vt (simdDeinterleaveReg q size selem 0 c0 c1 c2 c3)))
              have hgm_step2 := guardedStaticMapped_setVRegTag (vt + 1#5) .conc
                (guardedStaticMapped_withFs hgm_step1 (writeVReg128_mem _ (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0 c1 c2 c3)))
              -- Normalize ps1 / ps2 / ps3 cleanly via `set` so layout indentation never splits `{ ... }`
              rcases hselem_ok with rfl | rfl | rfl
              · simp only [show ¬ (2 ≥ 3) by omega, show ¬ (2 ≥ 4) by omega, ↓reduceIte] at h ⊢
                set r0 := simdDeinterleaveReg q size 2 0 c0 c1 c2 c3
                set r1 := simdDeinterleaveReg q size 2 1 c0 c1 c2 c3
                set psA := ({ ps with fs := ps.fs.writeVReg128 vt r0 }.setVRegTag vt .conc)
                set psB := ({ psA with fs := psA.fs.writeVReg128 (vt + 1#5) r1 }.setVRegTag (vt + 1#5) .conc)
                have hps_eq : (({ ps with fs := (ps.fs.writeVReg128 vt r0).writeVReg128 (vt + 1#5) r1 }.setVRegTag
                    vt .conc).setVRegTag (vt + 1#5) .conc) = psB := by
                  simp only [psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq]
                rw [hps_eq] at h
                have hrm_val : psB.fs.readReg64 (Reg.fromZRBits rm) = ps.fs.readReg64 (Reg.fromZRBits rm) := by
                  simp only [psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq, writeVReg128_readReg64]
                obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag_step2 hgm_step2
                  (by simp only [psB, psA, PartialFastState.getGprTag, setVRegTag_gprTags_eq]) hrm_val hreal hv
                  (congrArg List.length (by simp only [psB, psA, setVRegTag_mmaps_eq])) h
                exact ⟨hag', by rw [hmem']; exact keepsFrozen_refl _, by rw [hmem']; exact guardedPreserved_refl _ _, hgm'⟩
              · simp only [show (3 ≥ 3) by omega, show ¬ (3 ≥ 4) by omega, ↓reduceIte] at h ⊢
                set r0 := simdDeinterleaveReg q size 3 0 c0 c1 c2 c3
                set r1 := simdDeinterleaveReg q size 3 1 c0 c1 c2 c3
                set r2 := simdDeinterleaveReg q size 3 2 c0 c1 c2 c3
                have hag_step3 := agrees_writeVReg128_conc hag_step2 (vt + 2#5) r2
                have hgm_step3 := guardedStaticMapped_setVRegTag (vt + 2#5) .conc
                  (guardedStaticMapped_withFs hgm_step2 (writeVReg128_mem _ (vt + 2#5) r2))
                set psA := ({ ps with fs := ps.fs.writeVReg128 vt r0 }.setVRegTag vt .conc)
                set psB := ({ psA with fs := psA.fs.writeVReg128 (vt + 1#5) r1 }.setVRegTag (vt + 1#5) .conc)
                set psC := ({ psB with fs := psB.fs.writeVReg128 (vt + 2#5) r2 }.setVRegTag (vt + 2#5) .conc)
                have hps_eq : (((({ ps with fs := ((ps.fs.writeVReg128 vt r0).writeVReg128
                    (vt + 1#5) r1).writeVReg128 (vt + 2#5) r2 }.setVRegTag vt .conc).setVRegTag
                    (vt + 1#5) .conc).setVRegTag (vt + 2#5) .conc)) = psC := by
                  simp only [psC, psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq]
                rw [hps_eq] at h
                have hrm_val : psC.fs.readReg64 (Reg.fromZRBits rm) = ps.fs.readReg64 (Reg.fromZRBits rm) := by
                  simp only [psC, psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq, writeVReg128_readReg64]
                obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag_step3 hgm_step3
                  (by simp only [psC, psB, psA, PartialFastState.getGprTag, setVRegTag_gprTags_eq]) hrm_val hreal hv
                  (congrArg List.length (by simp only [psC, psB, psA, setVRegTag_mmaps_eq])) h
                exact ⟨hag', by rw [hmem']; exact keepsFrozen_refl _, by rw [hmem']; exact guardedPreserved_refl _ _, hgm'⟩
              · simp only [show (4 ≥ 3) by omega, show (4 ≥ 4) by omega, ↓reduceIte] at h ⊢
                set r0 := simdDeinterleaveReg q size 4 0 c0 c1 c2 c3
                set r1 := simdDeinterleaveReg q size 4 1 c0 c1 c2 c3
                set r2 := simdDeinterleaveReg q size 4 2 c0 c1 c2 c3
                set r3 := simdDeinterleaveReg q size 4 3 c0 c1 c2 c3
                have hag_step3 := agrees_writeVReg128_conc hag_step2 (vt + 2#5) r2
                have hag_step4 := agrees_writeVReg128_conc hag_step3 (vt + 3#5) r3
                have hgm_step3 := guardedStaticMapped_setVRegTag (vt + 2#5) .conc
                  (guardedStaticMapped_withFs hgm_step2 (writeVReg128_mem _ (vt + 2#5) r2))
                have hgm_step4 := guardedStaticMapped_setVRegTag (vt + 3#5) .conc
                  (guardedStaticMapped_withFs hgm_step3 (writeVReg128_mem _ (vt + 3#5) r3))
                set psA := ({ ps with fs := ps.fs.writeVReg128 vt r0 }.setVRegTag vt .conc)
                set psB := ({ psA with fs := psA.fs.writeVReg128 (vt + 1#5) r1 }.setVRegTag (vt + 1#5) .conc)
                set psC := ({ psB with fs := psB.fs.writeVReg128 (vt + 2#5) r2 }.setVRegTag (vt + 2#5) .conc)
                set psD := ({ psC with fs := psC.fs.writeVReg128 (vt + 3#5) r3 }.setVRegTag (vt + 3#5) .conc)
                have hps_eq : ((((({ ps with fs := (((ps.fs.writeVReg128 vt r0).writeVReg128
                    (vt + 1#5) r1).writeVReg128 (vt + 2#5) r2).writeVReg128 (vt + 3#5) r3 }.setVRegTag
                    vt .conc).setVRegTag (vt + 1#5) .conc).setVRegTag (vt + 2#5) .conc).setVRegTag
                    (vt + 3#5) .conc)) = psD := by
                  simp only [psD, psC, psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq]
                rw [hps_eq] at h
                have hrm_val : psD.fs.readReg64 (Reg.fromZRBits rm) = ps.fs.readReg64 (Reg.fromZRBits rm) := by
                  simp only [psD, psC, psB, psA, PartialFastState.setVRegTag, withForcedBinTree_eq, writeVReg128_readReg64]
                obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag_step4 hgm_step4
                  (by simp only [psD, psC, psB, psA, PartialFastState.getGprTag, setVRegTag_gprTags_eq]) hrm_val hreal hv
                  (congrArg List.length (by simp only [psD, psC, psB, psA, setVRegTag_mmaps_eq])) h
                exact ⟨hag', by rw [hmem']; exact keepsFrozen_refl _, by rw [hmem']; exact guardedPreserved_refl _ _, hgm'⟩
          · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          set regsConc : Bool :=
            vregTagLowBytesConc (ps.getVRegTag vt) sz.bytes &&
            vregTagLowBytesConc (ps.getVRegTag (vt + 1#5)) sz.bytes &&
            (if selem >= 3 then vregTagLowBytesConc (ps.getVRegTag (vt + 2#5)) sz.bytes else true) &&
            (if selem >= 4 then vregTagLowBytesConc (ps.getVRegTag (vt + 3#5)) sz.bytes else true)
          by_cases hrc : (!regsConc) = true
          · simp only [hrc, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hrc, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hcw : ps.fs.mem.canWrite ra.shadowEa total = true
            · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hgd : resolvedOverlapsGuarded ps ra total = true
              · simp only [hgd, ↓reduceIte] at h; nomatch h
              · have hgdF := Bool.eq_false_iff.mpr hgd
                simp only [hgdF, Bool.false_eq_true, ↓reduceIte] at h
                have hcw_m : s.mem.canWrite (s.readReg64 rn) total = true := by
                  rw [← hreal]; exact resolved_canWrite_of_shadow hag.mem hv hcw
                simp only [hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hrcT : regsConc = true := by
                  have h0 := Bool.eq_false_iff.mpr hrc
                  simp only [Bool.not_eq_false'] at h0; exact h0
                have hsz16 : sz.bytes ≤ 16 := by cases q <;> decide
                have hrd_low : ∀ sIdx < selem, ∀ j < sz.bytes,
                    (ps.fs.readVReg128 (vt + BitVec.ofNat 5 sIdx)).extractLsb' (8 * j) 8 =
                    (s.readVReg128 (vt + BitVec.ofNat 5 sIdx)).extractLsb' (8 * j) 8 := by
                  intro sIdx hsIdx j hj
                  dsimp only [regsConc] at hrcT
                  simp only [Bool.and_eq_true] at hrcT
                  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hrcT
                  match sIdx with
                  | 0 =>
                    simp only [BitVec.add_zero]
                    exact vregTagLowBytesConc_eq (hag.vregs vt) hsz16 hc0 j hj
                  | 1 => exact vregTagLowBytesConc_eq (hag.vregs (vt + 1#5)) hsz16 hc1 j hj
                  | 2 =>
                    have hge3 : selem ≥ 3 := by omega
                    simp only [hge3, ↓reduceIte] at hc2
                    exact vregTagLowBytesConc_eq (hag.vregs (vt + 2#5)) hsz16 hc2 j hj
                  | 3 =>
                    have hge4 : selem ≥ 4 := by omega
                    simp only [hge4, ↓reduceIte] at hc3
                    exact vregTagLowBytesConc_eq (hag.vregs (vt + 3#5)) hsz16 hc3 j hj
                  | sIdx + 4 => rcases hselem_ok with rfl | rfl | rfl <;> omega
                have hchunk_eq_k := simdInterleaveChunk_eq_of_lowBytesConc hsize_ok hselem_ok hrd_low
                -- Restrict chunk equality to the `selem` calls actually made by `fastSimdStoreRegs`
                have hstore_eq : fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt ps.fs.readVReg128)
                    selem vt ra.shadowEa ps.fs.mem =
                    fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt s.readVReg128)
                      selem vt ra.shadowEa ps.fs.mem := by
                  have hstep : ∀ (rem off : Nat) (ea : BitVec 64) (fm : FastMem),
                      off + rem = selem →
                      fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt ps.fs.readVReg128)
                        rem (vt + BitVec.ofNat 5 off) ea fm =
                      fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt s.readVReg128)
                        rem (vt + BitVec.ofNat 5 off) ea fm := by
                    intro rem
                    induction rem with
                    | zero => intro _ _ _ _; rfl
                    | succ rem ih =>
                      intro off ea fm hsum
                      dsimp only [fastSimdStoreRegs]
                      rw [hchunk_eq_k off (by omega)]
                      have hadd : (vt + BitVec.ofNat 5 off) + 1#5 = vt + BitVec.ofNat 5 (off + 1) := by
                        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                      rw [hadd]
                      exact ih (off + 1) _ _ (by omega)
                  have h0 := hstep selem 0 ra.shadowEa ps.fs.mem (by omega)
                  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0
                obtain ⟨hm1, hkf1, hgp1, hgm1⟩ :=
                  simdStoreRegs_partial_agrees sz (fun _ => .conc)
                    (simdInterleaveChunk q size selem vt s.readVReg128)
                    (simdInterleaveChunk q size selem vt s.readVReg128)
                    selem vt ra ps s.mem (fun _ => rfl) hag.mem hgm hv hcw hgdF
                rw [hreal] at hm1 hkf1 hgp1
                set fmS := fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt ps.fs.readVReg128)
                  selem vt ra.shadowEa ps.fs.mem
                have hm2 : MemAgrees ρ
                    { ps with fs := ps.fs.setMem fmS, memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat total }
                    (simdStoreRegs sz (simdInterleaveChunk q size selem vt s.readVReg128) selem vt (s.readReg64 rn) s.mem) := by
                  rw [hstore_eq]
                  exact memAgrees_swap_memTags
                    (ps := { ps with fs := ps.fs.setMem (fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt s.readVReg128) selem vt ra.shadowEa ps.fs.mem) })
                    hm1 (simdStoreRegTags_allConc_eq_clear sz selem ps.memTags vt ra.shadowEa hwrap_ra)
                have hgm2 : GuardedStaticMapped
                    { ps with fs := ps.fs.setMem fmS, memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat total } := by
                  rw [hstore_eq]
                  exact guardedStaticMapped_congr_perm rfl (fun _ _ hm => hm) hgm1
                have hag1 := setMem_agrees_p hag hm2
                have hrm_val : (ps.fs.setMem fmS).readReg64 (Reg.fromZRBits rm) =
                    ps.fs.readReg64 (Reg.fromZRBits rm) := by
                  rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl
                obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm2 rfl hrm_val hreal hv rfl h
                refine ⟨hag', ?_, ?_, hgm'⟩
                · rw [hmem']; exact hkf1
                · rw [hmem']; exact hgp1
            · simp only [Bool.eq_false_iff.mpr hcw, Bool.not_false, ↓reduceIte] at h; nomatch h

private theorem extractByte_mapSimdLanes_const (q : Bool) (msz : MemWidth) (elem : BitVec 128)
    {j : Nat} (hj : j < 16) :
    (fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)).extractLsb' (8 * j) 8 =
      if j < (if q then 16 else 8) then elem.extractLsb' (8 * (j % msz.bytes)) 8 else 0#8 := by
  set esize := msz.bytes * 8
  set numLanes := (if q then 128 else 64) / esize
  have he_cases : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64 := by
    dsimp only [esize]; cases msz <;> simp [MemWidth.bytes]
  have hnl : numLanes * msz.bytes = (if q then 16 else 8) := by
    dsimp only [numLanes, esize]; cases q <;> cases msz <;> decide
  have hrem : ∀ (rem idx : Nat) (acc : BitVec 128), idx + rem = numLanes →
      (∀ r < 16, acc.extractLsb' (8 * r) 8 =
        if r < idx * msz.bytes then elem.extractLsb' (8 * (r % msz.bytes)) 8 else 0#8) →
      ((List.range' idx rem 1).foldl (fun acc i =>
        acc ||| ((elem &&& ((1#128 <<< esize) - 1#128)) <<< (i * esize))) acc).extractLsb' (8 * j) 8 =
      if j < (if q then 16 else 8) then elem.extractLsb' (8 * (j % msz.bytes)) 8 else 0#8 := by
    intro rem
    induction rem with
    | zero =>
      intro idx acc hsum hacc
      have hidx_eq : idx = numLanes := by omega
      subst hidx_eq
      simp only [List.range'_zero, List.foldl_nil]
      rw [hacc j hj, hnl]
    | succ rem ih =>
      intro idx acc hsum hacc
      simp only [List.range'_succ, List.foldl_cons]
      apply ih (idx + 1) _ (by omega)
      intro r hr
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
      have hlt128 : 8 * r + i < 128 := by omega
      have hsh : idx * esize = 8 * (idx * msz.bytes) := by
        dsimp only [esize]
        have h1 := Nat.mul_comm msz.bytes 8; rw [h1, ← Nat.mul_assoc, Nat.mul_comm idx 8, Nat.mul_assoc]
      rw [hsh]
      have hacc_r := congrArg (fun b => b.getLsbD i) (hacc r hr)
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at hacc_r
      rw [hacc_r]
      by_cases hr1 : r < idx * msz.bytes
      · have hr2 : r < (idx + 1) * msz.bytes := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hlt_sh : 8 * r + i < 8 * (idx * msz.bytes) := by omega
        simp only [hr1, hr2, ↓reduceIte, hlt128, hlt_sh, decide_true, Bool.not_true,
          Bool.false_and, Bool.or_false, BitVec.getLsbD_extractLsb', hi, Bool.true_and]
      · by_cases hr2 : r < (idx + 1) * msz.bytes
        · have hge_sh : ¬ (8 * r + i < 8 * (idx * msz.bytes)) := by omega
          have hsub_lt128 : 8 * r + i - 8 * (idx * msz.bytes) < 128 := by omega
          have hsub_lt_es : 8 * r + i - 8 * (idx * msz.bytes) < esize := by
            dsimp only [esize]; rw [Nat.add_mul, Nat.one_mul] at hr2; omega
          rw [mask128_getLsbD he_cases hsub_lt128]
          simp only [hr1, hr2, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_or, hlt128, decide_true,
            hge_sh, decide_false, Bool.not_false, Bool.true_and, hsub_lt_es, Bool.and_true,
            BitVec.getLsbD_extractLsb', hi]
          have hmod : r % msz.bytes = r - idx * msz.bytes := by
            rw [Nat.add_mul, Nat.one_mul] at hr2
            have hdiv : idx * msz.bytes + (r - idx * msz.bytes) = r := by omega
            have hmod1 : (idx * msz.bytes + (r - idx * msz.bytes)) % msz.bytes = r - idx * msz.bytes := by
              have hlt_sub : r - idx * msz.bytes < msz.bytes := by omega
              rw [show idx * msz.bytes = msz.bytes * idx from Nat.mul_comm _ _]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt_sub)]
            rw [hdiv] at hmod1; exact hmod1
          rw [hmod]
          congr 1; omega
        · have hge_sh : ¬ (8 * r + i < 8 * (idx * msz.bytes)) := by omega
          have hsub_lt128 : 8 * r + i - 8 * (idx * msz.bytes) < 128 := by omega
          have hsub_ge_es : ¬ (8 * r + i - 8 * (idx * msz.bytes) < esize) := by
            dsimp only [esize]; rw [Nat.add_mul, Nat.one_mul] at hr2; omega
          rw [mask128_getLsbD he_cases hsub_lt128]
          simp only [hr1, hr2, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_or, hlt128, decide_true,
            hge_sh, decide_false, Bool.not_false, Bool.true_and, hsub_ge_es, decide_false, Bool.and_false]
  unfold fastMapSimdLanes fastRangeLoop
  dsimp only
  simp only [Nat.sub_zero]
  apply hrem numLanes 0 0#128 (by omega)
  intro r hr
  simp only [Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, Bool.and_false]

theorem fastExecSimdLd1rPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {q : Bool} {size : BitVec 2} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (h : fastExecSimdLd1rPartial q size rn postIdx rm vt ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdLd1r q size rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLd1r q size rn postIdx rm vt) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      (execInstPure (.simdLd1r q size rn postIdx rm vt) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdLd1rPartial at h
  dsimp only [execInstPure]
  rw [fastCheckRegSPAligned_eq_partial hag rn] at h
  by_cases hsp : (!checkRegSPAligned s rn) = true
  · simp only [hsp, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set msz := MemWidth.ofBits size
    cases hres : ps.resolvePtr rn msz.bytes with
    | none => rw [hres] at h; nomatch h
    | some ra =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hv, _, hreal⟩ := resolvePtr_sound hag hres
      by_cases hcr : ps.fs.mem.canRead ra.shadowEa msz.bytes = true
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hcr_m : s.mem.canRead (s.readReg64 rn) msz.bytes = true := by
          rw [← hreal]; exact resolved_canRead_of_shadow hag.mem hv hcr
        simp only [hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hvt_ag : VRegTag.Agrees ρ ps.mmaps.length
            (fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => (ps.fs.mem.readSized msz false ra.shadowEa).zeroExtend 128))
            (mapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => (s.mem.readSized msz false (s.readReg64 rn)).zeroExtend 128))
            (vregTagOfFn fun i =>
              if i < (if q then 16 else 8) then
                (readMemByteTag8 ps.memTags ra.shadowEa msz.bytes).get (i % msz.bytes)
              else .conc) := by
          rw [← fastMapSimdLanes_eq]
          apply vregTagOfFn_agrees; intro j hj
          rw [extractByte_mapSimdLanes_const q msz _ hj, extractByte_mapSimdLanes_const q msz _ hj]
          by_cases hin : j < (if q then 16 else 8)
          · simp only [hin, ↓reduceIte]
            have hpos : 0 < msz.bytes := by cases msz <;> decide
            have hk : j % msz.bytes < msz.bytes := Nat.mod_lt j hpos
            have hk8 : j % msz.bytes < 8 := Nat.lt_of_lt_of_le hk (by cases msz <;> decide)
            rw [readMemByteTag8_get' hk8]
            simp only [hk, ↓reduceIte]
            have hex_ze : ∀ (x : BitVec 64), (x.zeroExtend 128).extractLsb' (8 * (j % msz.bytes)) 8 =
                x.extractLsb' (8 * (j % msz.bytes)) 8 := by
              intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
                hi, decide_true, Bool.true_and, show 8 * (j % msz.bytes) + i < 128 by omega]
            have hagSh := fastMem_agrees_toMemory ps.fs.mem
            rw [hex_ze, hex_ze, FastMem.readSized_eq hagSh,
                extractLsb'_readSized_unsigned_eq _ msz _ hk8,
                extractLsb'_readSized_unsigned_eq _ msz _ hk8]
            simp only [hk, ↓reduceIte]
            rw [← FastMem.read8_eq hagSh, ← hreal]
            exact resolved_read8_agrees hag.mem hv hk hcr
          · simp only [hin, ↓reduceIte]; rfl
        have hag1 := agrees_writeVReg128_tag hag vt hvt_ag
        set vSh1 := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => (ps.fs.mem.readSized msz false ra.shadowEa).zeroExtend 128)
        set tag1 := vregTagOfFn fun i =>
          if i < (if q then 16 else 8) then
            (readMemByteTag8 ps.memTags ra.shadowEa msz.bytes).get (i % msz.bytes)
          else .conc
        have hgm1 := guardedStaticMapped_setVRegTag vt tag1
          (guardedStaticMapped_withFs hgm (writeVReg128_mem ps.fs vt vSh1))
        have hrm_val : ({ ps with fs := ps.fs.writeVReg128 vt vSh1 }.setVRegTag vt tag1).fs.readReg64 (Reg.fromZRBits rm) =
            ps.fs.readReg64 (Reg.fromZRBits rm) := by
          rw [setVRegTag_fs_eq]; exact writeVReg128_readReg64 ps.fs vt vSh1 _
        obtain ⟨hag', hmem', hgm'⟩ := applySimdPostIdx_sound hag hag1 hgm1
          (setVRegTag_getGprTag _ _ _ _) hrm_val hreal hv
          (congrArg List.length (setVRegTag_mmaps_eq _ _ _)) h
        refine ⟨hag', ?_, ?_, hgm'⟩
        · rw [hmem']; exact keepsFrozen_refl _
        · rw [hmem']; exact guardedPreserved_refl _ _
      · simp only [Bool.eq_false_iff.mpr hcr, Bool.not_false, ↓reduceIte] at h; nomatch h

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInstMem
