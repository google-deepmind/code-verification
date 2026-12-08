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
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

set_option autoImplicit false

/-!
# Relocation-Aware Scalar SIMD Memory Evaluators (`Reloc.EvalMemSimd`)

Implements and proves soundness for `ldrSimd`, `strSimd`, `ldpSimd`, `stpSimd`,
and `ldrSimdLit`, plus shared SP-alignment and memory-preservation helpers.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_refl keepsFrozen_trans)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite

public section

theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl
theorem writeVReg128_mem (s : State) (vt : BitVec 5) (v : BitVec 128) : (s.writeVReg128 vt v).mem = s.mem := rfl
theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem wb_mem (s : State) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (b, nb) => s.writeReg64 b nb | none => s).mem = s.mem := by
  cases wb with | none => rfl | some p => exact writeReg64_mem s p.1 p.2

theorem relocApplyWriteback_none {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {wb : Option (Reg × BitVec 64 × RegTag)}
    (hwb : WbAgrees env wb none) (happ : relocApplyWriteback st wb = some st') :
    RelocAgrees st' env s :=
  relocApplyWriteback_agrees hag hwb happ

theorem relocApplyWriteback_some {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {wb : Option (Reg × BitVec 64 × RegTag)}
    {b : Reg} {nb : BitVec 64} (hwb : WbAgrees env wb (some (b, nb)))
    (happ : relocApplyWriteback st wb = some st') :
    RelocAgrees st' env (s.writeReg64 b nb) :=
  relocApplyWriteback_agrees hag hwb happ

@[expose] def checkBaseSP (st : RelocState) (addr : AddrMode) : Bool :=
  match addr.baseReg with | .sp => (st.fs.sp &&& 0b1111#64) == 0#64 | _ => true
@[expose] def checkRnSP (st : RelocState) (rn : Reg) : Bool :=
  match rn with | .sp => (st.fs.sp &&& 0b1111#64) == 0#64 | _ => true
theorem checkBaseSP_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (addr : AddrMode) :
    checkBaseSP st addr = Arm64.checkAddrSPAligned s addr := checkAddrSPAligned_eq hag addr
theorem checkRnSP_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (rn : Reg) :
    checkRnSP st rn = Arm64.checkRegSPAligned s rn := checkRegSPAligned_eq hag rn
@[expose] def simdStepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64
private theorem simdStepBytes_eq_ofNat (sz : SimdMemSize) :
    simdStepBytes sz = BitVec.ofNat 64 sz.bytes := by cases sz <;> rfl

/-! ## `ldrSimd`, `strSimd`, `ldpSimd`, `stpSimd`, `ldrSimdLit` -/

@[expose] def relocExecLdrSimd (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    match checkAccessLoc st.rm bp ea sz.bytes with
    | none => none
    | some _ =>
      if !st.fs.mem.canRead ea sz.bytes then none
      else
        let val := st.fs.mem.readSimdSized sz ea
        let tag := readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz val
        match relocApplyWriteback st wb with
        | none => none
        | some st1 => some (relocAdvancePC (relocWriteVReg128 st1 vt val tag))

theorem relocExecLdrSimd_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (heval : relocExecLdrSimd sz vt addr st = some st') :
    RelocAgrees st' env (execInstPure (.ldrSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrSimd sz vt addr) s).mem := by
  unfold relocExecLdrSimd at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => simp [hloc] at heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcr : st.fs.mem.canRead ea sz.bytes
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
          have htag := readSimdSized_agrees_of_loc hag.envValid hag.memAgrees sz hval (hca.symm ▸ hcr)
          rw [hra] at hcr_m; rw [hca, hra] at htag
          cases haw : relocApplyWriteback st wb with
          | none => simp [haw] at heval
          | some st1 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            simp only [execInstPure, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr_m]
            cases hwbS : (evalAddrMode s addr).2 with
            | none =>
              rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocWriteVReg128_agrees (relocApplyWriteback_none hag hwb haw) vt htag),
                by rw [advancePC_mem, writeVReg128_mem]; exact keepsFrozen_refl s.mem⟩
            | some p =>
              rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocWriteVReg128_agrees (relocApplyWriteback_some hag hwb haw) vt htag),
                by rw [advancePC_mem, writeVReg128_mem, writeReg64_mem]; exact keepsFrozen_refl s.mem⟩

@[expose] def relocExecStrSimd (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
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
        let val := st.fs.readVReg128 vt
        let tag := getVRegTag st.rm vt
        let st1 : RelocState :=
          { fs := st.fs.setMem (st.fs.mem.writeSimdSized sz ea val)
            rm := { st.rm with memTags := writeSimdMemVRegTag st.rm.memTags ea sz tag } }
        match relocApplyWriteback st1 wb with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecStrSimd_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode}
    (heval : relocExecStrSimd sz vt addr st = some st') :
    RelocAgrees st' env (execInstPure (.strSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.strSimd sz vt addr) s).mem := by
  unfold relocExecStrSimd at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => simp [hloc] at heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcw : st.fs.mem.canWrite ea sz.bytes
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
          have hw := writeSimdSized_agrees_of_loc hag sz hval (hca.symm ▸ hcw) (hag.vregAgrees vt)
          rw [hra] at hcw_m; rw [hca, hra] at hw
          cases haw : relocApplyWriteback
              { fs := st.fs.setMem (st.fs.mem.writeSimdSized sz ea (st.fs.readVReg128 vt)),
                rm := { st.rm with memTags := writeSimdMemVRegTag st.rm.memTags ea sz (getVRegTag st.rm vt) } } wb with
          | none => simp [haw] at heval
          | some st2 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            simp only [execInstPure, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw_m]
            cases hwbS : (evalAddrMode s addr).2 with
            | none =>
              rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocApplyWriteback_none hw.1 hwb haw),
                by rw [advancePC_mem]; exact hw.2.1⟩
            | some p =>
              rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
              exact ⟨relocAdvancePC_agrees (relocApplyWriteback_some hw.1 hwb haw),
                by rw [advancePC_mem, writeReg64_mem]; exact hw.2.1⟩

@[expose] def relocExecLdpSimd (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    let step := simdStepBytes sz
    match checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
    | none => none
    | some _ =>
      if !(st.fs.mem.canRead ea sz.bytes && st.fs.mem.canRead (ea + step) sz.bytes) then none
      else
        let v1 := st.fs.mem.readSimdSized sz ea
        let t1 := readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz v1
        let v2 := st.fs.mem.readSimdSized sz (ea + step)
        let t2 := readSimdMemVRegTagChecked st.rm.regions st.rm.memTags (ea + step) sz v2
        match relocApplyWriteback st wb with
        | none => none
        | some st1 =>
          some (relocAdvancePC (relocWriteVReg128 (relocWriteVReg128 st1 vt1 v1 t1) vt2 v2 t2))

theorem relocExecLdpSimd_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (heval : relocExecLdpSimd sz vt1 vt2 addr st = some st') :
    RelocAgrees st' env (execInstPure (.ldpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldpSimd sz vt1 vt2 addr) s).mem := by
  unfold relocExecLdpSimd at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
      | none => simp [hloc] at heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcr : (st.fs.mem.canRead ea sz.bytes && st.fs.mem.canRead (ea + simdStepBytes sz) sz.bytes)
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          obtain ⟨hcr1, hcr2⟩ := Bool.and_eq_true _ _ |>.mp hcr
          have hval1 : loc.Valid st.rm.regions sz.bytes := hval.mono (by omega)
          have hval2 : (loc.shift sz.bytes).Valid st.rm.regions sz.bytes := hval.shift_valid
          have hcr1_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval1 (hca.symm ▸ hcr1)).1
          have ht1 := readSimdSized_agrees_of_loc hag.envValid hag.memAgrees sz hval1 (hca.symm ▸ hcr1)
          have hcr2' : st.fs.mem.canRead (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [AddrLoc.canonAddr_shift, hca, ← simdStepBytes_eq_ofNat]; exact hcr2
          have hcr2_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval2 hcr2').1
          have ht2 := readSimdSized_agrees_of_loc hag.envValid hag.memAgrees sz hval2 hcr2'
          rw [AddrLoc.realAddr_shift, ← simdStepBytes_eq_ofNat, hra] at hcr2_m
          rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, ← simdStepBytes_eq_ofNat, hca, hra] at ht2
          rw [hra] at hcr1_m; rw [hca, hra] at ht1
          cases haw : relocApplyWriteback st wb with
          | none => simp [haw] at heval
          | some st1 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            dsimp only [execInstPure]; rw [hsp]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases sz <;> (
              dsimp only [simdStepBytes] at hcr2_m ht2 ⊢
              rw [hcr1_m, hcr2_m]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hwbS : (evalAddrMode s addr).2 with
              | none =>
                rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocWriteVReg128_agrees (relocWriteVReg128_agrees (relocApplyWriteback_none hag hwb haw) vt1 ht1) vt2 ht2),
                  by rw [advancePC_mem, writeVReg128_mem, writeVReg128_mem]; exact keepsFrozen_refl s.mem⟩
              | some p =>
                rcases p with ⟨b, nb⟩; rw [hwbS] at hwb
                exact ⟨relocAdvancePC_agrees (relocWriteVReg128_agrees (relocWriteVReg128_agrees (relocApplyWriteback_some hag hwb haw) vt1 ht1) vt2 ht2),
                  by rw [advancePC_mem, writeVReg128_mem, writeVReg128_mem, writeReg64_mem]; exact keepsFrozen_refl s.mem⟩)

@[expose] def relocExecStpSimd (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (st : RelocState) : Option RelocState :=
  if !checkBaseSP st addr then none
  else match relocEvalAddrMode st addr with
  | none => none
  | some (ea, bp, wb) =>
    let step := simdStepBytes sz
    match checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
    | none => none
    | some _ =>
      if !(st.fs.mem.canWrite ea sz.bytes && st.fs.mem.canWrite (ea + step) sz.bytes) then none
      else
        let v1 := st.fs.readVReg128 vt1
        let t1 := getVRegTag st.rm vt1
        let v2 := st.fs.readVReg128 vt2
        let t2 := getVRegTag st.rm vt2
        let fm1 := st.fs.mem.writeSimdSized sz ea v1
        let mt1 := writeSimdMemVRegTag st.rm.memTags ea sz t1
        let fm2 := fm1.writeSimdSized sz (ea + step) v2
        let mt2 := writeSimdMemVRegTag mt1 (ea + step) sz t2
        let st1 : RelocState := { fs := st.fs.setMem fm2, rm := { st.rm with memTags := mt2 } }
        match relocApplyWriteback st1 wb with
        | none => none
        | some st2 => some (relocAdvancePC st2)

theorem relocExecStpSimd_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode}
    (heval : relocExecStpSimd sz vt1 vt2 addr st = some st') :
    RelocAgrees st' env (execInstPure (.stpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (execInstPure (.stpSimd sz vt1 vt2 addr) s).mem := by
  unfold relocExecStpSimd at heval; rw [checkBaseSP_eq hag addr] at heval
  cases hsp : checkAddrSPAligned s addr
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases ham : relocEvalAddrMode st addr with
    | none => simp [ham] at heval
    | some res =>
      rcases res with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      obtain ⟨hbp, hwb⟩ := relocEvalAddrMode_sound hag ham
      cases hloc : checkAccessLoc st.rm bp ea (sz.bytes + sz.bytes) with
      | none => simp [hloc] at heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := (evalAddrMode s addr).1) (by cases bp <;> exact hbp) hloc
        cases hcw : (st.fs.mem.canWrite ea sz.bytes && st.fs.mem.canWrite (ea + simdStepBytes sz) sz.bytes)
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          obtain ⟨hcw1, hcw2⟩ := Bool.and_eq_true _ _ |>.mp hcw
          have hval1 : loc.Valid st.rm.regions sz.bytes := hval.mono (by omega)
          have hval2 : (loc.shift sz.bytes).Valid st.rm.regions sz.bytes := hval.shift_valid
          have hcw1_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval1 (hca.symm ▸ hcw1)
          have hcw2' : st.fs.mem.canWrite (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [AddrLoc.canonAddr_shift, hca, ← simdStepBytes_eq_ofNat]; exact hcw2
          have hcw2_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval2 hcw2'
          rw [AddrLoc.realAddr_shift, ← simdStepBytes_eq_ofNat, hra] at hcw2_m
          rw [hra] at hcw1_m
          have hw1 := writeSimdSized_agrees_of_loc hag sz hval1 (hca.symm ▸ hcw1) (hag.vregAgrees vt1)
          dsimp only at hw1
          have hcw2_1 : (st.fs.mem.writeSimdSized sz loc.canonAddr (st.fs.regs.readVReg vt1)).canWrite
              (loc.shift sz.bytes).canonAddr sz.bytes = true := by
            rw [canWrite_step_of_perm hw1.2.2]; exact hcw2'
          have hw2 := writeSimdSized_agrees_of_loc hw1.1 sz hval2 hcw2_1 (hag.vregAgrees vt2)
          dsimp only at hw2
          rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, ← simdStepBytes_eq_ofNat,
            hca, hra, setMem_setMem] at hw2
          rw [hca, hra] at hw1
          cases haw : relocApplyWriteback
              { fs := st.fs.setMem ((st.fs.mem.writeSimdSized sz ea (st.fs.readVReg128 vt1)).writeSimdSized
                  sz (ea + simdStepBytes sz) (st.fs.readVReg128 vt2)),
                rm := { st.rm with memTags := writeSimdMemVRegTag (writeSimdMemVRegTag st.rm.memTags ea sz
                  (getVRegTag st.rm vt1)) (ea + simdStepBytes sz) sz (getVRegTag st.rm vt2) } } wb with
          | none => simp [haw] at heval
          | some st2 =>
            rw [haw] at heval; simp only [Option.some.injEq] at heval; subst heval
            dsimp only [execInstPure]; rw [hsp]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases sz <;> (
              dsimp only [simdStepBytes] at hcw2_m hw2 haw ⊢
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

@[expose] def relocExecLdrSimdLit (sz : SimdMemSize) (vt : BitVec 5) (offset : BitVec 64)
    (st : RelocState) : Option RelocState :=
  let ea := st.fs.pc + offset
  match checkAccessLoc st.rm none ea sz.bytes with
  | none => none
  | some _ =>
    if !st.fs.mem.canRead ea sz.bytes then none
    else
      let val := st.fs.mem.readSimdSized sz ea
      let tag := readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz val
      some (relocAdvancePC (relocWriteVReg128 st vt val tag))

theorem relocExecLdrSimdLit_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {sz : SimdMemSize} {vt : BitVec 5} {offset : BitVec 64}
    (heval : relocExecLdrSimdLit sz vt offset st = some st') :
    RelocAgrees st' env (execInstPure (.ldrSimdLit sz vt offset) s) ∧
    s.mem.KeepsFrozen (execInstPure (.ldrSimdLit sz vt offset) s).mem := by
  unfold relocExecLdrSimdLit at heval; dsimp only at heval
  cases hloc : checkAccessLoc st.rm none (st.fs.pc + offset) sz.bytes with
  | none => simp [hloc] at heval
  | some loc =>
    rw [hloc] at heval; dsimp only at heval
    obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.pc + offset) (by rw [hag.pc]) hloc
    cases hcr : st.fs.mem.canRead (st.fs.pc + offset) sz.bytes
    · simp [hcr] at heval
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
      have htag := readSimdSized_agrees_of_loc hag.envValid hag.memAgrees sz hval (hca.symm ▸ hcr)
      rw [hra] at hcr_m; rw [hca, hra] at htag
      simp only [execInstPure, hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨relocAdvancePC_agrees (relocWriteVReg128_agrees hag vt htag), keepsFrozen_refl s.mem⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd
