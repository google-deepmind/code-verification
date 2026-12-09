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
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

set_option autoImplicit false

/-!
# Relocation-Aware Memory Evaluator (`Reloc.EvalMem`)

Defines `@[expose] def relocEvalMem` covering all 18 AArch64 memory instruction
families (`ldr`, `str`, `ldp`, `stp`, `ldrSimd`, `strSimd`, `ldpSimd`, `stpSimd`,
`ldarStlr`, `ldapr`, `ldxr`, `stxr`, `cas`, `atomicRmw`, `dcZva`, `ldrLit`,
`ldrSimdLit`, and NEON structure ops `simdLdSt1Single`, `simdLdSt1Multi`,
`simdLdStMulti`, `simdLd1r`) and proves `relocEvalMem_sound`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_refl keepsFrozen_trans)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic

public section

/-! ## GPR Loads, Stores, Pairs, and Literal Loads -/

@[expose] def relocExecLdr (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (addr : AddrMode) (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !st.fs.mem.canRead ea sz.bytes then none
      else if signed && !allConcreteMemTags st.rm.memTags ea sz.bytes then none
      else
        let val := st.fs.mem.readSized sz signed ea
        let tag := if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes val
        match relocApplyWriteback st wb with
        | none => none
        | some st1 =>
          match relocWriteReg st1 w rt val tag with
          | none => none
          | some st2 => some (relocAdvancePC st2)

theorem relocExecLdr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {w : Width} {sz : MemWidth} {signed : Bool} {rt : Reg}
    {addr : AddrMode} (heval : relocExecLdr w sz signed rt addr st = some st') :
    RelocAgrees st' env (execInstPure (.ldr w sz signed rt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldr w sz signed rt addr) s).mem := by
  unfold relocExecLdr at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcr : st.fs.mem.canRead ea sz.bytes
        · rw [hcr] at heval; cases heval
        · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
          rw [hra] at hcr_m
          have htag_body : (if signed && !allConcreteMemTags st.rm.memTags ea sz.bytes then none
              else match relocApplyWriteback st wb with
              | none => none
              | some st1 => match relocWriteReg st1 w rt (st.fs.mem.readSized sz signed ea)
                  (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) with
                | none => none | some st2 => some (relocAdvancePC st2)) = some st' := heval
          have hval_ag : RegTag.Agrees env (st.fs.mem.readSized sz signed ea)
              (s.mem.readSized sz signed (evalAddrMode s addr).1)
              (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) ∧
              (match relocApplyWriteback st wb with
              | none => none
              | some st1 => match relocWriteReg st1 w rt (st.fs.mem.readSized sz signed ea)
                  (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) with
                | none => none | some st2 => some (relocAdvancePC st2)) = some st' := by
            cases signed with
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htag_body ⊢
              have ht := readSized_unsigned_agrees_of_loc hag.envValid hag.memAgrees sz hval (hca.symm ▸ hcr)
              rw [hca, hra] at ht; exact ⟨ht, htag_body⟩
            | true =>
              cases hconc : allConcreteMemTags st.rm.memTags ea sz.bytes
              · simp [hconc] at htag_body
              · simp only [hconc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at htag_body ⊢
                have heq := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz true hval (hca.symm ▸ hcr) (hca.symm ▸ hconc)
                rw [hca, hra] at heq; exact ⟨regTag_agrees_concrete_iff.mpr heq, htag_body⟩
          obtain ⟨htag, heval'⟩ := hval_ag
          cases haw : relocApplyWriteback st wb with
          | none => rw [haw] at heval'; cases heval'
          | some st1 =>
            rw [haw] at heval'; dsimp only at heval'
            cases hwr : relocWriteReg st1 w rt (st.fs.mem.readSized sz signed ea)
                (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) with
            | none => rw [hwr] at heval'; cases heval'
            | some st2 =>
              rw [hwr] at heval'; simp only [Option.some.injEq] at heval'; subst heval'
              simp only [execInstPure, execLdr, hsp, hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hwbS : (evalAddrMode s addr).2 with
              | none =>
                rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocWriteReg_agrees (relocApplyWriteback_none hag hwb haw) w rt htag hwr),
                  by rw [advancePC_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩
              | some p =>
                rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocWriteReg_agrees (relocApplyWriteback_some hag hwb haw) w rt htag hwr),
                  by rw [advancePC_mem, writeReg_mem, writeReg64_mem]; exact keepsFrozen_refl s.mem⟩

@[expose] def relocExecStr (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !st.fs.mem.canWrite ea sz.bytes then none
      else
        let val := st.fs.readReg64 rt
        let tag := getGprTag st.rm rt
        let st1 : RelocState :=
          { fs := st.fs.setMem (st.fs.mem.writeSized sz ea val)
            rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes tag } }
        match relocApplyWriteback st1 wb with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecStr_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (heval : relocExecStr sz rt addr st = some st') :
    RelocAgrees st' env (execInstPure (.str sz rt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.str sz rt addr) s).mem := by
  unfold relocExecStr at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcw : st.fs.mem.canWrite ea sz.bytes
        · rw [hcw] at heval; cases heval
        · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
          have hw := writeSized_agrees_of_loc hag sz hval (hca.symm ▸ hcw) (readReg64_agrees hag rt)
          rw [hra] at hcw_m; rw [hca, hra] at hw
          cases haw : relocApplyWriteback
              { fs := st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt)),
                rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } } wb with
          | none => rw [haw] at heval; cases heval
          | some st2 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            simp only [execInstPure, execStr, hsp, hcw_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hwbS : (evalAddrMode s addr).2 with
            | none =>
              rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocApplyWriteback_none hw.1 hwb haw),
                by rw [advancePC_mem]; exact hw.2.1⟩
            | some p =>
              rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocApplyWriteback_some hw.1 hwb haw),
                by rw [advancePC_mem, writeReg64_mem]; exact hw.2.1⟩

@[expose] def ldpMemWidth (w : Width) (signed : Bool) : MemWidth :=
  if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
@[expose] def ldpStepBytes (w : Width) (signed : Bool) : BitVec 64 :=
  if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
@[expose] def ldpOutWidth (w : Width) (signed : Bool) : Width :=
  if signed then .W64 else w

private theorem ldpStepBytes_eq_ofNat (w : Width) (signed : Bool) :
    ldpStepBytes w signed = BitVec.ofNat 64 (ldpMemWidth w signed).bytes := by
  cases signed <;> cases w <;> rfl

@[expose] def relocExecLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    let sz := ldpMemWidth w signed
    let step := ldpStepBytes w signed
    let outW := ldpOutWidth w signed
    match checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
    | none => none
    | some _ =>
      if !(st.fs.mem.canRead ea sz.bytes && st.fs.mem.canRead (ea + step) sz.bytes) then none
      else if signed && !(allConcreteMemTags st.rm.memTags ea sz.bytes &&
          allConcreteMemTags st.rm.memTags (ea + step) sz.bytes) then none
      else
        let v1 := st.fs.mem.readSized sz signed ea
        let v2 := st.fs.mem.readSized sz signed (ea + step)
        let t1 := if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes v1
        let t2 := if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags (ea + step) sz.bytes v2
        match relocApplyWriteback st wb with
        | none => none
        | some st1 =>
          match relocWriteReg st1 outW rt1 v1 t1 with
          | none => none
          | some st2 =>
            match relocWriteReg st2 outW rt2 v2 t2 with
            | none => none
            | some st3 => some (relocAdvancePC st3)

theorem relocExecLdp_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {w : Width} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    (heval : relocExecLdp w signed rt1 rt2 addr st = some st') :
    RelocAgrees st' env (execInstPure (.ldp w signed rt1 rt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldp w signed rt1 rt2 addr) s).mem := by
  unfold relocExecLdp at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      let sz := ldpMemWidth w signed
      let step := ldpStepBytes w signed
      let outW := ldpOutWidth w signed
      cases hloc : checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcr : (st.fs.mem.canRead ea sz.bytes && st.fs.mem.canRead (ea + step) sz.bytes)
        · rw [hcr] at heval; cases heval
        · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          obtain ⟨hcr1, hcr2⟩ := Bool.and_eq_true _ _ |>.mp hcr
          have hval1 : loc.Valid st.rm.regions sz.bytes := hval.mono (by omega)
          have hval2 : (loc.shift sz.bytes).Valid st.rm.regions sz.bytes := hval.shift_valid
          have hcr1_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval1 (hca.symm ▸ hcr1)).1
          have hcr2' : st.fs.mem.canRead (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [AddrLoc.canonAddr_shift, hca, ← ldpStepBytes_eq_ofNat]; exact hcr2
          have hcr2_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval2 hcr2').1
          rw [AddrLoc.realAddr_shift, ← ldpStepBytes_eq_ofNat, hra] at hcr2_m
          rw [hra] at hcr1_m
          have htags : RegTag.Agrees env (st.fs.mem.readSized sz signed ea)
                (s.mem.readSized sz signed (evalAddrMode s addr).1)
                (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) ∧
              RegTag.Agrees env (st.fs.mem.readSized sz signed (ea + step))
                (s.mem.readSized sz signed ((evalAddrMode s addr).1 + step))
                (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags (ea + step) sz.bytes (st.fs.mem.readSized sz signed (ea + step))) ∧
              (match relocApplyWriteback st wb with
              | none => none
              | some st1 => match relocWriteReg st1 outW rt1 (st.fs.mem.readSized sz signed ea)
                  (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) with
                | none => none
                | some st2 => match relocWriteReg st2 outW rt2 (st.fs.mem.readSized sz signed (ea + step))
                    (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags (ea + step) sz.bytes (st.fs.mem.readSized sz signed (ea + step))) with
                  | none => none | some st3 => some (relocAdvancePC st3)) = some st' := by
            cases signed with
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              have ht1 := readSized_unsigned_agrees_of_loc hag.envValid hag.memAgrees sz hval1 (hca.symm ▸ hcr1)
              have ht2 := readSized_unsigned_agrees_of_loc hag.envValid hag.memAgrees sz hval2 hcr2'
              rw [hca, hra] at ht1
              rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, ← ldpStepBytes_eq_ofNat, hca, hra] at ht2
              exact ⟨ht1, ht2, heval⟩
            | true =>
              cases hconc : (allConcreteMemTags st.rm.memTags ea sz.bytes && allConcreteMemTags st.rm.memTags (ea + step) sz.bytes)
              · rw [hconc] at heval; cases heval
              · rw [hconc] at heval; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hconc
                have he1 := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz true hval1 (hca.symm ▸ hcr1) (hca.symm ▸ hc1)
                have hc2' : allConcreteMemTags st.rm.memTags (loc.shift sz.bytes).canonAddr sz.bytes = true := by
                  rw [AddrLoc.canonAddr_shift, hca, ← ldpStepBytes_eq_ofNat]; exact hc2
                have he2 := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz true hval2 hcr2' hc2'
                rw [hca, hra] at he1
                rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, ← ldpStepBytes_eq_ofNat, hca, hra] at he2
                exact ⟨regTag_agrees_concrete_iff.mpr he1, regTag_agrees_concrete_iff.mpr he2, heval⟩
          obtain ⟨ht1, ht2, heval'⟩ := htags
          cases haw : relocApplyWriteback st wb with
          | none => rw [haw] at heval'; cases heval'
          | some st1 =>
            rw [haw] at heval'; dsimp only at heval'
            cases hwr1 : relocWriteReg st1 outW rt1 (st.fs.mem.readSized sz signed ea) _ with
            | none => rw [hwr1] at heval'; cases heval'
            | some st2 =>
              rw [hwr1] at heval'; dsimp only at heval'
              cases hwr2 : relocWriteReg st2 outW rt2 (st.fs.mem.readSized sz signed (ea + step)) _ with
              | none => rw [hwr2] at heval'; cases heval'
              | some st3 =>
                rw [hwr2] at heval'; simp only [Option.some.injEq] at heval'; subst heval'
                dsimp only [execInstPure, execLdp]; rw [hsp]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases signed <;> cases w <;> (
                  dsimp only [sz, step, outW, ldpMemWidth, ldpStepBytes, ldpOutWidth] at hcr1_m hcr2_m ht1 ht2 hwr1 hwr2 ⊢
                  rw [hcr1_m, hcr2_m]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hwbS : (evalAddrMode s addr).2 with
                  | none =>
                    rw [hwbS] at hwb
                    exact ⟨relocAdvancePC_agrees (relocWriteReg_agrees (relocWriteReg_agrees (relocApplyWriteback_none hag hwb haw) _ rt1 ht1 hwr1) _ rt2 ht2 hwr2),
                      by rw [advancePC_mem, writeReg_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩
                  | some p =>
                    rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
                    exact ⟨relocAdvancePC_agrees (relocWriteReg_agrees (relocWriteReg_agrees (relocApplyWriteback_some hag hwb haw) _ rt1 ht1 hwr1) _ rt2 ht2 hwr2),
                      by rw [advancePC_mem, writeReg_mem, writeReg_mem, writeReg64_mem]; exact keepsFrozen_refl s.mem⟩)

@[expose] def relocExecStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    let sz := ldpMemWidth w false
    let step := ldpStepBytes w false
    match checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
    | none => none
    | some _ =>
      if !(st.fs.mem.canWrite ea sz.bytes && st.fs.mem.canWrite (ea + step) sz.bytes) then none
      else
        let v1 := st.fs.readReg64 rt1
        let t1 := getGprTag st.rm rt1
        let v2 := st.fs.readReg64 rt2
        let t2 := getGprTag st.rm rt2
        let fm1 := st.fs.mem.writeSized sz ea v1
        let mt1 := writeMemRegTag st.rm.memTags ea sz.bytes t1
        let fm2 := fm1.writeSized sz (ea + step) v2
        let mt2 := writeMemRegTag mt1 (ea + step) sz.bytes t2
        let st1 : RelocState := { fs := st.fs.setMem fm2, rm := { st.rm with memTags := mt2 } }
        match relocApplyWriteback st1 wb with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecStp_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    (heval : relocExecStp w rt1 rt2 addr st = some st') :
    RelocAgrees st' env (execInstPure (.stp w rt1 rt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stp w rt1 rt2 addr) s).mem := by
  unfold relocExecStp at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      let sz := ldpMemWidth w false
      let step := ldpStepBytes w false
      cases hloc : checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcw : (st.fs.mem.canWrite ea sz.bytes && st.fs.mem.canWrite (ea + step) sz.bytes)
        · rw [hcw] at heval; cases heval
        · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          obtain ⟨hcw1, hcw2⟩ := Bool.and_eq_true _ _ |>.mp hcw
          have hval1 : loc.Valid st.rm.regions sz.bytes := hval.mono (by omega)
          have hval2 : (loc.shift sz.bytes).Valid st.rm.regions sz.bytes := hval.shift_valid
          have hcw1_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval1 (hca.symm ▸ hcw1)
          have hcw2' : st.fs.mem.canWrite (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [AddrLoc.canonAddr_shift, hca, ← ldpStepBytes_eq_ofNat]; exact hcw2
          have hcw2_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval2 hcw2'
          rw [AddrLoc.realAddr_shift, ← ldpStepBytes_eq_ofNat, hra] at hcw2_m
          rw [hra] at hcw1_m
          have hw1 := writeSized_agrees_of_loc hag sz hval1 (hca.symm ▸ hcw1) (readReg64_agrees hag rt1)
          dsimp only at hw1
          have hcw2_1 : (st.fs.mem.writeSized sz loc.canonAddr (st.fs.readReg64 rt1)).canWrite
              (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [canWrite_step_of_perm hw1.2.2]; exact hcw2'
          have hw2 := writeSized_agrees_of_loc hw1.1 sz hval2 hcw2_1 (readReg64_agrees hag rt2)
          dsimp only at hw2
          rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, ← ldpStepBytes_eq_ofNat,
            hca, hra, setMem_setMem] at hw2
          rw [hca, hra] at hw1
          let st1 : RelocState :=
            { fs := st.fs.setMem ((st.fs.mem.writeSized sz ea (st.fs.readReg64 rt1)).writeSized sz (ea + step) (st.fs.readReg64 rt2))
              rm := { st.rm with memTags := writeMemRegTag (writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt1)) (ea + step) sz.bytes (getGprTag st.rm rt2) } }
          cases haw : relocApplyWriteback st1 wb with
          | none => rw [haw] at heval; cases heval
          | some st2 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            dsimp only [execInstPure, execStp]; rw [hsp]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases w <;> (
              dsimp only [sz, step, ldpMemWidth, ldpStepBytes] at hcw1_m hcw2_m hw1 hw2 haw ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hcw1_m hcw2_m hw1 hw2
              rw [hcw1_m, hcw2_m]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hwbS : (evalAddrMode s addr).2 with
              | none =>
                rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocApplyWriteback_none hw2.1 hwb haw),
                  by rw [advancePC_mem]; exact keepsFrozen_trans hw1.2.1 hw2.2.1⟩
              | some p =>
                rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocApplyWriteback_some hw2.1 hwb haw),
                  by rw [advancePC_mem, writeReg64_mem]; exact keepsFrozen_trans hw1.2.1 hw2.2.1⟩)

@[expose] def relocExecLdrLit (w : Width) (signed : Bool) (rt : Reg) (offset : BitVec 64)
    (st : RelocState) : Option RelocState :=
  let sz : MemWidth := if signed then .W32 else (w : MemWidth)
  let ea := st.fs.pc + offset
  match checkAccessLoc st.rm none ea sz.bytes with
  | none => none
  | some _ =>
    if !st.fs.mem.canRead ea sz.bytes then none
    else if signed && !allConcreteMemTags st.rm.memTags ea sz.bytes then none
    else
      let val := st.fs.mem.readSized sz signed ea
      let tag := if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes val
      match relocWriteReg st w rt val tag with
      | none => none
      | some st1 => some (relocAdvancePC st1)

theorem relocExecLdrLit_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {w : Width} {signed : Bool} {rt : Reg} {offset : BitVec 64}
    (heval : relocExecLdrLit w signed rt offset st = some st') :
    RelocAgrees st' env (execInstPure (.ldrLit w signed rt offset) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrLit w signed rt offset) s).mem := by
  unfold relocExecLdrLit at heval; dsimp only at heval
  let sz : MemWidth := if signed then .W32 else (w : MemWidth)
  cases hloc : checkAccessLoc st.rm none (st.fs.pc + offset) sz.bytes with
  | none => rw [hloc] at heval; cases heval
  | some loc =>
    rw [hloc] at heval; dsimp only at heval
    obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.pc + offset) (by rw [hag.pc]) hloc
    cases hcr : st.fs.mem.canRead (st.fs.pc + offset) sz.bytes
    · rw [hcr] at heval; cases heval
    · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
      rw [hra] at hcr_m
      have hval_ag : RegTag.Agrees env (st.fs.mem.readSized sz signed (st.fs.pc + offset))
            (s.mem.readSized sz signed (s.pc + offset))
            (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags (st.fs.pc + offset) sz.bytes
              (st.fs.mem.readSized sz signed (st.fs.pc + offset))) ∧
          (match relocWriteReg st w rt (st.fs.mem.readSized sz signed (st.fs.pc + offset))
              (if signed then .concrete else readMemRegTagChecked st.rm.regions st.rm.memTags (st.fs.pc + offset) sz.bytes
                (st.fs.mem.readSized sz signed (st.fs.pc + offset))) with
            | none => none | some st1 => some (relocAdvancePC st1)) = some st' := by
        cases signed with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          have ht := readSized_unsigned_agrees_of_loc hag.envValid hag.memAgrees sz hval (hca.symm ▸ hcr)
          rw [hca, hra] at ht; exact ⟨ht, heval⟩
        | true =>
          cases hconc : allConcreteMemTags st.rm.memTags (st.fs.pc + offset) sz.bytes
          · rw [hconc] at heval; cases heval
          · rw [hconc] at heval; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            have heq := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz true hval (hca.symm ▸ hcr) (hca.symm ▸ hconc)
            rw [hca, hra] at heq; exact ⟨regTag_agrees_concrete_iff.mpr heq, heval⟩
      obtain ⟨htag, heval'⟩ := hval_ag
      cases hwr : relocWriteReg st w rt (st.fs.mem.readSized sz signed (st.fs.pc + offset)) _ with
      | none => rw [hwr] at heval'; cases heval'
      | some st1 =>
        rw [hwr] at heval'; simp only [Option.some.injEq] at heval'; subst heval'
        have hst1 := relocWriteReg_agrees hag w rt htag hwr
        dsimp only [sz] at hcr_m hst1
        simp only [execInstPure, execLdrLit, hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨relocAdvancePC_agrees hst1, by rw [advancePC_mem, writeReg_mem]; exact keepsFrozen_refl s.mem⟩

/-! ## Top-Level Memory Evaluator Dispatch & Soundness -/

@[expose] def relocEvalMem (inst : Arm64.Instr) (st : RelocState) : Option RelocState :=
  match inst with
  | .ldr w sz signed rt addr => relocExecLdr w sz signed rt addr st
  | .str sz rt addr => relocExecStr sz rt addr st
  | .ldp w signed rt1 rt2 addr => relocExecLdp w signed rt1 rt2 addr st
  | .stp w rt1 rt2 addr => relocExecStp w rt1 rt2 addr st
  | .ldrSimd sz vt addr => relocExecLdrSimd sz vt addr st
  | .strSimd sz vt addr => relocExecStrSimd sz vt addr st
  | .ldpSimd sz vt1 vt2 addr => relocExecLdpSimd sz vt1 vt2 addr st
  | .stpSimd sz vt1 vt2 addr => relocExecStpSimd sz vt1 vt2 addr st
  | .ldarStlr sz isLoad rn rt => relocExecLdarStlr sz isLoad rn rt st
  | .ldapr sz rn rt => relocExecLdarStlr sz true rn rt st
  | .ldxr sz _acq rn rt => relocExecLdarStlr sz true rn rt st
  | .stxr sz _rel rs rn rt => relocExecStxr sz rs rn rt st
  | .cas sz _acq _rel rs rn rt => relocExecCas sz rs rn rt st
  | .atomicRmw op sz _acq _rel rs rn rt => relocExecAtomicRmw op sz rs rn rt st
  | .dcZva rn => relocExecDcZva rn st
  | .ldrLit w signed rt offset => relocExecLdrLit w signed rt offset st
  | .ldrSimdLit sz vt offset => relocExecLdrSimdLit sz vt offset st
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    relocExecSimdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt st
  | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    relocExecSimdLdSt1Multi isLoad q nregs rn postIdx rm vt st
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    relocExecSimdLdStMulti isLoad q size selem rn postIdx rm vt st
  | .simdLd1r q size rn postIdx rm vt =>
    relocExecSimdLd1r q size rn postIdx rm vt st
  | _ => none

theorem relocEvalMem_sound
    {inst : Arm64.Instr} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : Arm64.State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalMem inst st = some st') :
    inst ≠ .system false 0#16 ∧
    RelocAgrees st' env (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem := by
  cases inst with
  | ldr w sz signed rt addr => exact ⟨by nofun, relocExecLdr_sound hag heval⟩
  | str sz rt addr => exact ⟨by nofun, relocExecStr_sound hag heval⟩
  | ldp w signed rt1 rt2 addr => exact ⟨by nofun, relocExecLdp_sound hag heval⟩
  | stp w rt1 rt2 addr => exact ⟨by nofun, relocExecStp_sound hag heval⟩
  | ldrSimd sz vt addr => exact ⟨by nofun, relocExecLdrSimd_sound hag heval⟩
  | strSimd sz vt addr => exact ⟨by nofun, relocExecStrSimd_sound hag heval⟩
  | ldpSimd sz vt1 vt2 addr => exact ⟨by nofun, relocExecLdpSimd_sound hag heval⟩
  | stpSimd sz vt1 vt2 addr => exact ⟨by nofun, relocExecStpSimd_sound hag heval⟩
  | ldarStlr sz isLoad rn rt => exact ⟨by nofun, relocExecLdarStlr_sound hag heval⟩
  | ldapr sz rn rt => exact ⟨by nofun, relocExecLdapr_sound hag heval⟩
  | ldxr sz acq rn rt => exact ⟨by nofun, relocExecLdxr_sound hag heval⟩
  | stxr sz rel rs rn rt => exact ⟨by nofun, relocExecStxr_sound hag heval⟩
  | cas sz acq rel rs rn rt => exact ⟨by nofun, relocExecCas_sound hag heval⟩
  | atomicRmw op sz acq rel rs rn rt => exact ⟨by nofun, relocExecAtomicRmw_sound hag heval⟩
  | dcZva rn => exact ⟨by nofun, relocExecDcZva_sound hag heval⟩
  | ldrLit w signed rt offset => exact ⟨by nofun, relocExecLdrLit_sound hag heval⟩
  | ldrSimdLit sz vt offset => exact ⟨by nofun, relocExecLdrSimdLit_sound hag heval⟩
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact ⟨by nofun, relocExecSimdLdSt1Single_sound hag heval⟩
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact ⟨by nofun, relocExecSimdLdSt1Multi_sound hag heval⟩
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact ⟨by nofun, relocExecSimdLdStMulti_sound hag heval⟩
  | simdLd1r q size rn postIdx rm vt =>
    exact ⟨by nofun, relocExecSimdLd1r_sound hag heval⟩
  | _ => cases heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem
