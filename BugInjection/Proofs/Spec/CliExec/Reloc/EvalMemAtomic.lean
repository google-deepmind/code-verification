/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

set_option autoImplicit false

/-!
# Relocation-Aware Atomic, Exclusive & Cache-Line Memory Evaluators (`Reloc.EvalMemAtomic`)

Implements and proves soundness for `ldarStlr`, `ldapr`, `ldxr`, `stxr`, `cas`,
`atomicRmw`, and `dcZva`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.FastEval (fastSimdStoreRegs)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_refl)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd

public section

private theorem relocStepExclOracle_agrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) :
    RelocAgrees { st with fs := { st.fs with exclFails := st.fs.exclFails.tail } } env s.stepExclOracle := by
  rcases st with ⟨⟨rg, sp, pc, ps, fm, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
  cases s
  exact { hag with exclFails := congrArg List.tail hag.exclFails }

private theorem checkAccessLoc_region_info {rm : RelocMeta} {r : Nat} {off ea : BitVec 64} {n : Nat}
    {loc : AddrLoc} (h : checkAccessLoc rm (some (r, off)) ea n = some loc) :
    ∃ hr : r < rm.regions.length, off.toNat + n ≤ rm.regions[r].size := by
  unfold checkAccessLoc at h; dsimp only at h
  cases hg : rm.regions[r]? with
  | none => simp [hg] at h
  | some reg =>
    obtain ⟨hr, hreg⟩ := lt_length_of_getElem?_some hg
    rw [hg] at h; dsimp only at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hr, hreg ▸ hc.2⟩
    · cases h

@[expose] def atomicRegWidth : MemWidth → Width
  | .X64 => .W64
  | _ => .W32

@[expose] def casExpected (sz : MemWidth) (rsv : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8 => (rsv.truncate 8).zeroExtend 64
  | .H16 => (rsv.truncate 16).zeroExtend 64
  | .W32 => (rsv.truncate 32).zeroExtend 64
  | .X64 => rsv

/-! ## `ldarStlr`, `ldapr`, `ldxr` -/

@[expose] def relocExecLdarStlr (sz : MemWidth) (isLoad : Bool) (rn rt : Reg)
    (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn then none
  else match relocRegPtr st rn with
  | none => none
  | some (ea, bp) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !sz.isAligned ea then none
      else if isLoad then
        if !st.fs.mem.canRead ea sz.bytes then none
        else
          let val := st.fs.mem.readSized sz false ea
          let tag := readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes val
          match relocWriteReg st (atomicRegWidth sz) rt val tag with
          | none => none
          | some st1 => some (relocAdvancePC st1)
      else
        if !st.fs.mem.canWrite ea sz.bytes then none
        else
          let val := st.fs.readReg64 rt
          let tag := getGprTag st.rm rt
          some (relocAdvancePC
            { fs := st.fs.setMem (st.fs.mem.writeSized sz ea val)
              rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes tag } })

theorem relocExecLdarStlr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {isLoad : Bool} {rn rt : Reg}
    (heval : relocExecLdarStlr sz isLoad rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.ldarStlr sz isLoad rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldarStlr sz isLoad rn rt) s).mem := by
  unfold relocExecLdarStlr at heval; rw [checkRnSP_eq hag rn] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hrp : relocRegPtr st rn with
    | none => simp [hrp] at heval
    | some res =>
      rcases res with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hrp
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) (by cases bp <;> exact hbp) hloc
        have hal_eq := isAligned_real_eq_canon hag.regionsValid hag.envValid hval sz
        rw [hca, hra] at hal_eq
        cases hal : sz.isAligned ea
        · rw [hal] at heval; cases heval
        · rw [hal] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hal_s : sz.isAligned (s.readReg64 rn) = true := hal_eq.trans hal
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at heval
            cases hcr : st.fs.mem.canRead ea sz.bytes
            · rw [hcr] at heval; cases heval
            · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
              have htag := readSized_unsigned_agrees_of_loc hag.envValid hag.memAgrees sz hval (hca.symm ▸ hcr)
              rw [hra] at hcr_m; rw [hca, hra] at htag
              cases hw : relocWriteReg st (atomicRegWidth sz) rt (st.fs.mem.readSized sz false ea)
                  (readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz false ea)) with
              | none => rw [hw] at heval; cases heval
              | some st1 =>
                rw [hw] at heval; simp only [Option.some.injEq] at heval; subst heval
                have hst1 := relocWriteReg_agrees hag (atomicRegWidth sz) rt htag hw
                simp only [execInstPure, hsp, hal_s, hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases sz <;>
                  exact ⟨relocAdvancePC_agrees hst1, by rw [advancePC_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at heval
            cases hcw : st.fs.mem.canWrite ea sz.bytes
            · rw [hcw] at heval; cases heval
            · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
              subst heval
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
              have hw := writeSized_agrees_of_loc hag sz hval (hca.symm ▸ hcw) (readReg64_agrees hag rt)
              rw [hra] at hcw_m; rw [hca, hra] at hw
              simp only [execInstPure, hsp, hal_s, hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨relocAdvancePC_agrees hw.1, by rw [advancePC_mem]; exact hw.2.1⟩

theorem relocExecLdapr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {rn rt : Reg}
    (heval : relocExecLdarStlr sz true rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.ldapr sz rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldapr sz rn rt) s).mem := by
  have h := relocExecLdarStlr_sound hag heval
  simpa only [execInstPure, ↓reduceIte] using h

theorem relocExecLdxr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    (heval : relocExecLdarStlr sz true rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.ldxr sz acq rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldxr sz acq rn rt) s).mem := by
  have h := relocExecLdarStlr_sound hag heval
  simpa only [execInstPure, ↓reduceIte] using h

/-! ## `stxr`, `cas`, `atomicRmw`, `dcZva` -/

@[expose] def relocExecStxr (sz : MemWidth) (rs rn rt : Reg) (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn then none
  else match relocRegPtr st rn with
  | none => none
  | some (ea, bp) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !sz.isAligned ea then none
      else if !st.fs.mem.canWrite ea sz.bytes then none
      else
        let st1 : RelocState := { st with fs := { st.fs with exclFails := st.fs.exclFails.tail } }
        if st.fs.exclFails.headD false then
          match relocWriteReg st1 .W32 rs 1#64 .concrete with
          | none => none
          | some st2 => some (relocAdvancePC st2)
        else
          let val := st.fs.readReg64 rt
          let tag := getGprTag st.rm rt
          let st2 : RelocState :=
            { fs := st1.fs.setMem (st.fs.mem.writeSized sz ea val)
              rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes tag } }
          match relocWriteReg st2 .W32 rs 0#64 .concrete with
          | none => none
          | some st3 => some (relocAdvancePC st3)

theorem relocExecStxr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (heval : relocExecStxr sz rs rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.stxr sz rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stxr sz rel rs rn rt) s).mem := by
  unfold relocExecStxr at heval; rw [checkRnSP_eq hag rn] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hrp : relocRegPtr st rn with
    | none => simp [hrp] at heval
    | some res =>
      rcases res with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hrp
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) (by cases bp <;> exact hbp) hloc
        have hal_eq := isAligned_real_eq_canon hag.regionsValid hag.envValid hval sz
        rw [hca, hra] at hal_eq
        cases hal : sz.isAligned ea
        · rw [hal] at heval; cases heval
        · rw [hal] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hal_s : sz.isAligned (s.readReg64 rn) = true := hal_eq.trans hal
          cases hcw : st.fs.mem.canWrite ea sz.bytes
          · rw [hcw] at heval; cases heval
          · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
            have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
            rw [hra] at hcw_m
            have hst1 := relocStepExclOracle_agrees hag
            have hex_eq : st.fs.exclFails.headD false = s.exclWillFail := by
              simp only [CpuState.exclWillFail, hag.exclFails]
            rw [hex_eq] at heval
            cases hex : s.exclWillFail with
            | true =>
              rw [hex] at heval; simp only [↓reduceIte] at heval
              cases hw : relocWriteReg { st with fs := { st.fs with exclFails := st.fs.exclFails.tail } } .W32 rs 1#64 .concrete with
              | none => rw [hw] at heval; cases heval
              | some st2 =>
                rw [hw] at heval; simp only [Option.some.injEq] at heval; subst heval
                have hst2 := relocWriteReg_agrees hst1 .W32 rs (regTag_agrees_concrete_iff.mpr rfl) hw
                simp only [execInstPure, hsp, hal_s, hcw_m, hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact ⟨relocAdvancePC_agrees hst2, by rw [advancePC_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩
            | false =>
              rw [hex] at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval
              have hw_mem := writeSized_agrees_of_loc hst1 sz hval (hca.symm ▸ hcw) (readReg64_agrees hag rt)
              rw [hca, hra] at hw_mem
              dsimp only at hw_mem
              cases hw : relocWriteReg
                  { fs := ({ st.fs with exclFails := st.fs.exclFails.tail }).setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt)),
                    rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } }
                  .W32 rs 0#64 .concrete with
              | none => rw [hw] at heval; cases heval
              | some st3 =>
                rw [hw] at heval; simp only [Option.some.injEq] at heval; subst heval
                have hst3 := relocWriteReg_agrees hw_mem.1 .W32 rs (regTag_agrees_concrete_iff.mpr rfl) hw
                simp only [execInstPure, hsp, hal_s, hcw_m, hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact ⟨relocAdvancePC_agrees hst3, by rw [advancePC_mem, writeReg_mem]; exact hw_mem.2.1⟩

@[expose] def relocExecCas (sz : MemWidth) (rs rn rt : Reg) (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn then none
  else match relocRegPtr st rn with
  | none => none
  | some (ea, bp) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !sz.isAligned ea then none
      else if !(st.fs.mem.canRead ea sz.bytes && st.fs.mem.canWrite ea sz.bytes) then none
      else if !(allConcreteMemTags st.rm.memTags ea sz.bytes && (getGprTag st.rm rs == .concrete)) then none
      else
        let old := st.fs.mem.readSized sz false ea
        let expected := casExpected sz (st.fs.readReg64 rs)
        let st1 : RelocState :=
          if old == expected then
            { fs := st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt))
              rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } }
          else st
        match relocWriteReg st1 (atomicRegWidth sz) rs old .concrete with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecCas_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : relocExecCas sz rs rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.cas sz acq rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.cas sz acq rel rs rn rt) s).mem := by
  unfold relocExecCas at heval; rw [checkRnSP_eq hag rn] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hrp : relocRegPtr st rn with
    | none => simp [hrp] at heval
    | some res =>
      rcases res with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hrp
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) (by cases bp <;> exact hbp) hloc
        have hal_eq := isAligned_real_eq_canon hag.regionsValid hag.envValid hval sz
        rw [hca, hra] at hal_eq
        cases hal : sz.isAligned ea
        · rw [hal] at heval; cases heval
        · rw [hal] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hal_s : sz.isAligned (s.readReg64 rn) = true := hal_eq.trans hal
          cases hrw : (st.fs.mem.canRead ea sz.bytes && st.fs.mem.canWrite ea sz.bytes)
          · rw [hrw] at heval; cases heval
          · rw [hrw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
            obtain ⟨hcr, hcw⟩ := Bool.and_eq_true _ _ |>.mp hrw
            cases hconc : (allConcreteMemTags st.rm.memTags ea sz.bytes && (getGprTag st.rm rs == .concrete))
            · rw [hconc] at heval; cases heval
            · rw [hconc] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              obtain ⟨hcm, hcrs⟩ := Bool.and_eq_true _ _ |>.mp hconc
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
              have hold := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz false hval (hca.symm ▸ hcr) (hca.symm ▸ hcm)
              rw [hra] at hcr_m hcw_m; rw [hca, hra] at hold
              have hrs : s.readReg64 rs = st.fs.readReg64 rs := readReg64_eq_of_concrete hag (beq_iff_eq.mp hcrs)
              have hw_mem := writeSized_agrees_of_loc hag sz hval (hca.symm ▸ hcw) (readReg64_agrees hag rt)
              rw [hca, hra] at hw_mem
              dsimp only at hw_mem
              cases hcmp : (st.fs.mem.readSized sz false ea == casExpected sz (st.fs.readReg64 rs)) with
              | true =>
                rw [hcmp] at heval; simp only [↓reduceIte] at heval
                cases hwr : relocWriteReg
                    { fs := st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt)),
                      rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } }
                    (atomicRegWidth sz) rs (st.fs.mem.readSized sz false ea) .concrete with
                | none => rw [hwr] at heval; cases heval
                | some st2 =>
                  rw [hwr] at heval; simp only [Option.some.injEq] at heval; subst heval
                  have hst2 := relocWriteReg_agrees hw_mem.1 (atomicRegWidth sz) rs (regTag_agrees_concrete_iff.mpr hold) hwr
                  dsimp only [execInstPure]; rw [hsp, hal_s, hcr_m, hcw_m, hold, hrs]
                  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases sz <;> (
                    dsimp only [casExpected, atomicRegWidth] at hcmp hst2 ⊢
                    rw [hcmp]; simp only [↓reduceIte]
                    exact ⟨by rw [← hold]; exact relocAdvancePC_agrees hst2,
                      by rw [advancePC_mem, writeReg_mem]; exact hw_mem.2.1⟩)
              | false =>
                rw [hcmp] at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval
                cases hwr : relocWriteReg st (atomicRegWidth sz) rs (st.fs.mem.readSized sz false ea) .concrete with
                | none => rw [hwr] at heval; cases heval
                | some st2 =>
                  rw [hwr] at heval; simp only [Option.some.injEq] at heval; subst heval
                  have hst2 := relocWriteReg_agrees hag (atomicRegWidth sz) rs (regTag_agrees_concrete_iff.mpr hold) hwr
                  dsimp only [execInstPure]; rw [hsp, hal_s, hcr_m, hcw_m, hold, hrs]
                  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases sz <;> (
                    dsimp only [casExpected, atomicRegWidth] at hcmp hst2 ⊢
                    rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by rw [← hold]; exact relocAdvancePC_agrees hst2,
                      by rw [advancePC_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩)

@[expose] def relocExecAtomicRmw (op : AtomicOp) (sz : MemWidth) (rs rn rt : Reg)
    (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn then none
  else match relocRegPtr st rn with
  | none => none
  | some (ea, bp) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !sz.isAligned ea then none
      else if !(st.fs.mem.canRead ea sz.bytes && st.fs.mem.canWrite ea sz.bytes) then none
      else if !(allConcreteMemTags st.rm.memTags ea sz.bytes && (getGprTag st.rm rs == .concrete)) then none
      else
        let old := st.fs.mem.readSized sz false ea
        let newVal := evalAtomicOp op sz old (st.fs.readReg64 rs)
        let st1 : RelocState :=
          { fs := st.fs.setMem (st.fs.mem.writeSized sz ea newVal)
            rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes .concrete } }
        match relocWriteReg st1 (atomicRegWidth sz) rt old .concrete with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecAtomicRmw_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : relocExecAtomicRmw op sz rs rn rt st = some st') :
    RelocAgrees st' env (execInstPure (.atomicRmw op sz acq rel rs rn rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.atomicRmw op sz acq rel rs rn rt) s).mem := by
  unfold relocExecAtomicRmw at heval; rw [checkRnSP_eq hag rn] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hrp : relocRegPtr st rn with
    | none => simp [hrp] at heval
    | some res =>
      rcases res with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hrp
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) (by cases bp <;> exact hbp) hloc
        have hal_eq := isAligned_real_eq_canon hag.regionsValid hag.envValid hval sz
        rw [hca, hra] at hal_eq
        cases hal : sz.isAligned ea
        · rw [hal] at heval; cases heval
        · rw [hal] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hal_s : sz.isAligned (s.readReg64 rn) = true := hal_eq.trans hal
          cases hrw : (st.fs.mem.canRead ea sz.bytes && st.fs.mem.canWrite ea sz.bytes)
          · rw [hrw] at heval; cases heval
          · rw [hrw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
            obtain ⟨hcr, hcw⟩ := Bool.and_eq_true _ _ |>.mp hrw
            cases hconc : (allConcreteMemTags st.rm.memTags ea sz.bytes && (getGprTag st.rm rs == .concrete))
            · rw [hconc] at heval; cases heval
            · rw [hconc] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              obtain ⟨hcm, hcrs⟩ := Bool.and_eq_true _ _ |>.mp hconc
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
              have hold := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz false hval (hca.symm ▸ hcr) (hca.symm ▸ hcm)
              rw [hra] at hcr_m hcw_m; rw [hca, hra] at hold
              have hrs : s.readReg64 rs = st.fs.readReg64 rs := readReg64_eq_of_concrete hag (beq_iff_eq.mp hcrs)
              have hnew : evalAtomicOp op sz (s.mem.readSized sz false (s.readReg64 rn)) (s.readReg64 rs) =
                  evalAtomicOp op sz (st.fs.mem.readSized sz false ea) (st.fs.readReg64 rs) := by
                rw [hold, hrs]
              have hw_mem := writeSized_agrees_of_loc hag sz hval (hca.symm ▸ hcw) (regTag_agrees_concrete_iff.mpr hnew)
              rw [hca, hra] at hw_mem; dsimp only at hw_mem
              cases hwr : relocWriteReg
                  { fs := st.fs.setMem (st.fs.mem.writeSized sz ea (evalAtomicOp op sz (st.fs.mem.readSized sz false ea) (st.fs.readReg64 rs))),
                    rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes .concrete } }
                  (atomicRegWidth sz) rt (st.fs.mem.readSized sz false ea) .concrete with
              | none => rw [hwr] at heval; cases heval
              | some st2 =>
                rw [hwr] at heval; simp only [Option.some.injEq] at heval; subst heval
                have hst2 := relocWriteReg_agrees hw_mem.1 (atomicRegWidth sz) rt (regTag_agrees_concrete_iff.mpr hold) hwr
                simp only [execInstPure, hsp, hal_s, hcr_m, hcw_m, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases sz <;>
                  exact ⟨relocAdvancePC_agrees hst2, by rw [advancePC_mem, writeReg_mem]; exact hw_mem.2.1⟩

@[expose] def relocExecDcZva (rt : Reg) (st : RelocState) : Option RelocState :=
  match relocRegPtr st rt with
  | none => none
  | some (rnVal, bp) =>
    let ea := rnVal &&& ~~~63#64
    let bp' := match bp with
      | none => none
      | some (r, ptrOff) => some (r, ptrOff &&& ~~~63#64)
    match checkAccessLoc st.rm bp' ea 64 with
    | none => none
    | some _ =>
      if !st.fs.mem.canWrite ea 64 then none
      else
        let fm4 := fastSimdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 ea st.fs.mem
        let mt' := clearMemTagLine64 st.rm.memTags (ea.toNat / 64)
        some (relocAdvancePC { fs := st.fs.setMem fm4, rm := { st.rm with memTags := mt' } })

theorem relocExecDcZva_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {rt : Reg} (heval : relocExecDcZva rt st = some st') :
    RelocAgrees st' env (execInstPure (.dcZva rt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.dcZva rt) s).mem := by
  unfold relocExecDcZva at heval
  cases hrp : relocRegPtr st rt with
  | none => simp [hrp] at heval
  | some res =>
    rcases res with ⟨rnVal, bp⟩; rw [hrp] at heval; dsimp only at heval
    obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hrp
    let ea := rnVal &&& ~~~63#64
    have hfinish : ∀ (loc : AddrLoc),
        loc.canonAddr = ea → loc.realAddr env = s.readReg64 rt &&& ~~~63#64 →
        loc.Valid st.rm.regions 64 →
        (if !st.fs.mem.canWrite ea 64 then none else
          some (relocAdvancePC
            { fs := st.fs.setMem (fastSimdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 ea st.fs.mem)
              rm := { st.rm with memTags := clearMemTagLine64 st.rm.memTags (ea.toNat / 64) } })) = some st' →
        RelocAgrees st' env (execInstPure (.dcZva rt) s) ∧
        s.mem.KeepsFrozen (execInstPure (.dcZva rt) s).mem := by
      intro loc hca hra hval hfin
      cases hcw : st.fs.mem.canWrite ea 64
      · rw [hcw] at hfin; cases hfin
      · rw [hcw] at hfin; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin
        subst hfin
        have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
        have halign : loc.canonAddr.toNat % 64 = 0 := by
          rw [hca]; dsimp only [ea]; rw [bv64_and_not63_toNat]; omega
        have hw := writeZero64_agrees_of_loc hag hval halign (hca.symm ▸ hcw)
        rw [hra] at hcw_m; rw [hca, hra] at hw
        simp only [execInstPure, hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨relocAdvancePC_agrees hw.1, by rw [advancePC_mem]; exact hw.2⟩
    cases bp with
    | none =>
      dsimp only at heval
      cases hloc : checkAccessLoc st.rm none ea 64 with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        have hbp' : s.readReg64 rt &&& ~~~63#64 = ea := by dsimp only [ea]; rw [hbp]
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rt &&& ~~~63#64) hbp' hloc
        exact hfinish loc hca hra hval heval
    | some ro =>
      rcases ro with ⟨r, ptrOff⟩; dsimp only at heval
      cases hloc : checkAccessLoc st.rm (some (r, ptrOff &&& ~~~63#64)) ea 64 with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hr, hsz⟩ := checkAccessLoc_region_info hloc
        obtain ⟨_, h4096, hle⟩ := hag.envValid.bounds r hr
        have hpg : Arm64.PAGE_SIZE = 4096 := rfl
        rw [hpg] at h4096
        have hul : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
        have hmod : (env r).toNat % 64 = 0 := by omega
        have hmask := bv64_and_not63_toNat ptrOff
        have hsum : (env r).toNat + ptrOff.toNat < 2 ^ 64 := by omega
        have hbp' : s.readReg64 rt &&& ~~~63#64 = env r + (ptrOff &&& ~~~63#64) := by
          rw [hbp, bv64_add_and_not63 hmod hsum]
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rt &&& ~~~63#64) hbp' hloc
        exact hfinish loc hca hra hval heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic
