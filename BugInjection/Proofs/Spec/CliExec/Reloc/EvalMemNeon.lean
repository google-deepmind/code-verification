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
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

set_option autoImplicit false

/-!
# Relocation-Aware NEON Structure Memory Evaluators (`Reloc.EvalMemNeon`)

Implements and proves soundness for `simdLdSt1Single`, `simdLdSt1Multi`,
`simdLdStMulti`, and `simdLd1r` (requiring `.concrete` base/index/stored registers
and `allConcreteMemTags` on loads, clearing memory tags on stores).
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastEval
  (fastMapSimdLanes fastMapSimdLanes_eq fastSimdStoreRegs)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_refl keepsFrozen_trans)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd

public section

@[expose] def relocPostIdxFinish (st0 st1 : RelocState) (rn : Reg) (postIdx : Bool)
    (rm : BitVec 5) (ea : BitVec 64) (total : Nat) : Option RelocState :=
  if postIdx then
    let inc := if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)
    match relocWriteReg64 st1 rn (ea + inc) .concrete with
    | some st2 => some (relocAdvancePC st2)
    | none => none
  else some (relocAdvancePC st1)

private theorem relocPostIdxFinish_agrees {st0 st1 st' : RelocState} {env : Nat → BitVec 64}
    {s0 s1 : State} (hag0 : RelocAgrees st0 env s0) (hag1 : RelocAgrees st1 env s1)
    {rn : Reg} {postIdx : Bool} {rm : BitVec 5} {ea : BitVec 64} {total : Nat}
    (hea : s0.readReg64 rn = ea)
    (hrm : postIdx = true → rm ≠ 31#5 → getGprTag st0.rm (Reg.fromZRBits rm) = .concrete)
    (hfin : relocPostIdxFinish st0 st1 rn postIdx rm ea total = some st') :
    let incS := if rm == 31#5 then BitVec.ofNat 64 total else s0.readReg64 (Reg.fromZRBits rm)
    let s' := if postIdx then (s1.writeReg64 rn (s0.readReg64 rn + incS)).advancePC else s1.advancePC
    RelocAgrees st' env s' ∧ s'.mem = s1.mem := by
  unfold relocPostIdxFinish at hfin
  cases postIdx with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin ⊢
    subst hfin; exact ⟨relocAdvancePC_agrees hag1, rfl⟩
  | true =>
    simp only [↓reduceIte] at hfin ⊢
    have hinc : (if rm == 31#5 then BitVec.ofNat 64 total else s0.readReg64 (Reg.fromZRBits rm)) =
        (if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)) := by
      by_cases h31 : rm = 31#5
      · simp [h31]
      · simp only [beq_iff_eq, h31, ↓reduceIte]
        exact readReg64_eq_of_concrete hag0 (hrm rfl h31)
    rw [hea, hinc]
    cases hw : relocWriteReg64 st1 rn
        (ea + if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)) .concrete with
    | none => rw [hw] at hfin; cases hfin
    | some st2 =>
      rw [hw] at hfin; simp only [Option.some.injEq] at hfin; subst hfin
      exact ⟨relocAdvancePC_agrees (relocWriteReg64_agrees hag1 rn (regTag_agrees_concrete_iff.mpr rfl) hw),
        by rw [advancePC_mem, writeReg64_mem]⟩

@[expose] def postIdxRmConcrete (st : RelocState) (postIdx : Bool) (rm : BitVec 5) : Bool :=
  if postIdx && rm != 31#5 then getGprTag st.rm (Reg.fromZRBits rm) == .concrete else true

private theorem postIdxRmConcrete_sound {st : RelocState} {postIdx : Bool} {rm : BitVec 5}
    (h : postIdxRmConcrete st postIdx rm = true) (hp : postIdx = true) (hne : rm ≠ 31#5) :
    getGprTag st.rm (Reg.fromZRBits rm) = .concrete := by
  unfold postIdxRmConcrete at h
  have hne' : (rm != 31#5) = true := bne_iff_ne.mpr hne
  rw [hp, hne'] at h; exact beq_iff_eq.mp h

@[expose] def relocExecSimdLdSt1Single (isLoad q postIdx : Bool) (rm : BitVec 5) (opcode : BitVec 3)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : BitVec 5) (st : RelocState) : Option RelocState :=
  if !validSimdLdSt1Single opcode sBit size || !checkRnSP st rn then none
  else if !(getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm &&
            getVRegTag st.rm vt == .concrete) then none
  else
    let msz : MemWidth :=
      let opcHi := opcode.extractLsb' 1 2
      if opcHi == 0#2 then .B8 else if opcHi == 1#2 then .H16
      else if size.extractLsb' 0 1 == 0#1 then .W32 else .X64
    let idx := simdLdSt1SingleLaneIdx q opcode sBit size
    let ea := st.fs.readReg64 rn
    match checkAccessLoc st.rm none ea msz.bytes with
    | none => none
    | some _ =>
      if isLoad then
        if !(st.fs.mem.canRead ea msz.bytes && allConcreteMemTags st.rm.memTags ea msz.bytes) then none
        else
          let elem := (st.fs.mem.readSized msz false ea).zeroExtend 128
          let v' := setSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8) idx elem
          relocPostIdxFinish st (relocWriteVReg128 st vt v' .concrete) rn postIdx rm ea msz.bytes
      else
        if !st.fs.mem.canWrite ea msz.bytes then none
        else
          let lane := (getSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
          let st1 : RelocState :=
            { fs := st.fs.setMem (st.fs.mem.writeSized msz ea lane)
              rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea msz.bytes .concrete } }
          relocPostIdxFinish st st1 rn postIdx rm ea msz.bytes

theorem relocExecSimdLdSt1Single_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {isLoad q postIdx : Bool} {rm : BitVec 5} {opcode : BitVec 3}
    {sBit : Bool} {size : BitVec 2} {rn : Reg} {vt : BitVec 5}
    (heval : relocExecSimdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt st = some st') :
    RelocAgrees st' env (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s).mem := by
  unfold relocExecSimdLdSt1Single at heval; rw [checkRnSP_eq hag rn] at heval
  cases hv : validSimdLdSt1Single opcode sBit size
  · simp [hv] at heval
  · cases hsp : checkRegSPAligned s rn
    · simp [hv, hsp] at heval
    · simp only [hv, hsp, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heval
      cases hcg : (getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm && getVRegTag st.rm vt == .concrete)
      · simp [hcg] at heval
      · simp only [hcg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        obtain ⟨hcg1, hvt⟩ := Bool.and_eq_true _ _ |>.mp hcg
        obtain ⟨hrn, hrm⟩ := Bool.and_eq_true _ _ |>.mp hcg1
        have hea : s.readReg64 rn = st.fs.readReg64 rn := readReg64_eq_of_concrete hag (beq_iff_eq.mp hrn)
        have hvteq : s.readVReg128 vt = st.fs.readVReg128 vt := readVReg128_eq_of_concrete hag (beq_iff_eq.mp hvt)
        set msz : MemWidth :=
          let opcHi := opcode.extractLsb' 1 2
          if opcHi == 0#2 then .B8 else if opcHi == 1#2 then .H16
          else if size.extractLsb' 0 1 == 0#1 then .W32 else .X64
        cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) msz.bytes with
        | none => simp [hloc] at heval
        | some loc =>
          rw [hloc] at heval; dsimp only at heval
          obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) hea hloc
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at heval
            cases hcr : (st.fs.mem.canRead (st.fs.readReg64 rn) msz.bytes &&
                allConcreteMemTags st.rm.memTags (st.fs.readReg64 rn) msz.bytes)
            · simp [hcr] at heval
            · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              obtain ⟨hcr1, hconc⟩ := Bool.and_eq_true _ _ |>.mp hcr
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr1)).1
              have hrd := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees msz false hval (hca.symm ▸ hcr1) (hca.symm ▸ hconc)
              rw [hra] at hcr_m; rw [hca, hra] at hrd
              have hv_eq : setSimdLane (s.readVReg128 vt) (msz.bytes * 8) (simdLdSt1SingleLaneIdx q opcode sBit size)
                  ((s.mem.readSized msz false (s.readReg64 rn)).zeroExtend 128) =
                  setSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8) (simdLdSt1SingleLaneIdx q opcode sBit size)
                  ((st.fs.mem.readSized msz false (st.fs.readReg64 rn)).zeroExtend 128) := by rw [hvteq, hrd]
              have hst1 := relocWriteVReg128_agrees hag vt (vregTag_agrees_concrete_iff.mpr hv_eq)
              have hfin := relocPostIdxFinish_agrees hag hst1 hea (postIdxRmConcrete_sound hrm) heval
              dsimp only [msz] at hcr_m hfin
              simp only [execInstPure, hv, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr_m]
              exact ⟨hfin.1, by rw [hfin.2]; exact keepsFrozen_refl s.mem⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at heval
            cases hcw : st.fs.mem.canWrite (st.fs.readReg64 rn) msz.bytes
            · simp [hcw] at heval
            · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
              have hl_eq : (getSimdLane (s.readVReg128 vt) (msz.bytes * 8) (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64 =
                  (getSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8) (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64 := by rw [hvteq]
              have hw := writeSized_agrees_of_loc hag msz hval (hca.symm ▸ hcw)
                (regTag_agrees_concrete_iff.mpr hl_eq)
              rw [hra] at hcw_m; rw [hca, hra] at hw
              have hfin := relocPostIdxFinish_agrees hag hw.1 hea (postIdxRmConcrete_sound hrm) heval
              dsimp only [msz] at hcw_m hw hfin
              simp only [execInstPure, hv, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw_m]
              exact ⟨hfin.1, by rw [hfin.2]; exact hw.2.1⟩

@[expose] def relocPostIdxFinishPtr (st0 st1 : RelocState) (rn : Reg)
    (bp : Option (Nat × BitVec 64)) (postIdx : Bool) (rm : BitVec 5) (ea : BitVec 64)
    (total : Nat) : Option RelocState :=
  if postIdx then
    let inc := if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)
    let newTag := match bp with | none => .concrete | some (r, off) => .ptr r (off + inc)
    match relocWriteReg64 st1 rn (ea + inc) newTag with
    | some st2 => some (relocAdvancePC st2)
    | none => none
  else some (relocAdvancePC st1)

private theorem relocPostIdxFinishPtr_agrees {st0 st1 st' : RelocState} {env : Nat → BitVec 64}
    {s0 s1 : State} (hag0 : RelocAgrees st0 env s0) (hag1 : RelocAgrees st1 env s1)
    {rn : Reg} {bp : Option (Nat × BitVec 64)} {postIdx : Bool} {rm : BitVec 5}
    {ea : BitVec 64} {total : Nat}
    (hbp : match bp with | none => s0.readReg64 rn = ea | some (r, off) => s0.readReg64 rn = env r + off)
    (hrm : postIdx = true → rm ≠ 31#5 → getGprTag st0.rm (Reg.fromZRBits rm) = .concrete)
    (hfin : relocPostIdxFinishPtr st0 st1 rn bp postIdx rm ea total = some st') :
    let incS := if rm == 31#5 then BitVec.ofNat 64 total else s0.readReg64 (Reg.fromZRBits rm)
    let s' := if postIdx then (s1.writeReg64 rn (s0.readReg64 rn + incS)).advancePC else s1.advancePC
    RelocAgrees st' env s' ∧ s'.mem = s1.mem := by
  unfold relocPostIdxFinishPtr at hfin
  cases postIdx with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin ⊢
    subst hfin; exact ⟨relocAdvancePC_agrees hag1, rfl⟩
  | true =>
    simp only [↓reduceIte] at hfin ⊢
    have hinc : (if rm == 31#5 then BitVec.ofNat 64 total else s0.readReg64 (Reg.fromZRBits rm)) =
        (if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)) := by
      by_cases h31 : rm = 31#5
      · simp [h31]
      · simp only [beq_iff_eq, h31, ↓reduceIte]
        exact readReg64_eq_of_concrete hag0 (hrm rfl h31)
    rw [hinc]
    set inc := if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)
    cases bp with
    | none =>
      dsimp only at hbp hfin
      cases hw : relocWriteReg64 st1 rn (ea + inc) .concrete with
      | none => rw [hw] at hfin; cases hfin
      | some st2 =>
        rw [hw] at hfin; simp only [Option.some.injEq] at hfin; subst hfin
        rw [hbp]
        exact ⟨relocAdvancePC_agrees (relocWriteReg64_agrees hag1 rn (regTag_agrees_concrete_iff.mpr rfl) hw),
          by rw [advancePC_mem, writeReg64_mem]⟩
    | some p =>
      rcases p with ⟨r, off⟩
      dsimp only at hbp hfin
      cases hw : relocWriteReg64 st1 rn (ea + inc) (.ptr r (off + inc)) with
      | none => rw [hw] at hfin; cases hfin
      | some st2 =>
        rw [hw] at hfin; simp only [Option.some.injEq] at hfin; subst hfin
        have htag : RegTag.Agrees env (ea + inc) (s0.readReg64 rn + inc) (.ptr r (off + inc)) := by
          rw [hbp, BitVec.add_assoc]; exact regTag_agrees_ptr_iff.mpr rfl
        exact ⟨relocAdvancePC_agrees (relocWriteReg64_agrees hag1 rn htag hw),
          by rw [advancePC_mem, writeReg64_mem]⟩

@[expose] def relocSimdLoadRegsTagged (sz : SimdMemSize) (fm : FastMem) (rm0 : RelocMeta) :
    Nat → BitVec 5 → BitVec 64 → RelocState → RelocState
  | 0, _, _, st => st
  | k + 1, vt, ea, st =>
    let val := fm.readSimdSized sz ea
    let tag := readSimdMemVRegTagChecked rm0.regions rm0.memTags ea sz val
    relocSimdLoadRegsTagged sz fm rm0 k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (relocWriteVReg128 st vt val tag)

private theorem relocSimdLoadRegsTagged_agrees (sz : SimdMemSize) :
    ∀ (k : Nat) (vt : BitVec 5) {loc : AddrLoc} {st : RelocState} {env : Nat → BitVec 64} {s : State},
      RelocAgrees st env s →
      loc.Valid st.rm.regions (k * sz.bytes) →
      st.fs.mem.canRead loc.canonAddr (k * sz.bytes) = true →
      RelocAgrees (relocSimdLoadRegsTagged sz st.fs.mem st.rm k vt loc.canonAddr st) env
        (simdLoadRegs sz s.mem k vt (loc.realAddr env) s) ∧
      (simdLoadRegs sz s.mem k vt (loc.realAddr env) s).mem = s.mem
  | 0, _, _, _, _, _, hag, _, _ => ⟨hag, rfl⟩
  | k + 1, vt, loc, st, env, s, hag, hval, hcr => by
    rcases st with ⟨⟨rg, sp, pc, ps, fm, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hval1 : loc.Valid rm.regions sz.bytes := hval.mono (by omega)
    have hcr1 : fm.canRead loc.canonAddr sz.bytes = true := by
      simpa using canRead_subrange hcr (k := 0) (m := sz.bytes) (by omega)
    have hval2 : (loc.shift sz.bytes).Valid rm.regions (k * sz.bytes) := (hmul ▸ hval).shift_valid
    have hcr2 : fm.canRead (loc.shift sz.bytes).canonAddr (k * sz.bytes) = true := by
      rw [AddrLoc.canonAddr_shift]; exact canRead_subrange hcr (k := sz.bytes) (m := k * sz.bytes) (by omega)
    have htag := readSimdSized_agrees_of_loc hag.envValid hag.memAgrees sz hval1 hcr1
    have hw := relocWriteVReg128_agrees hag vt htag
    have hreg : (setVRegTag rm vt (readSimdMemVRegTagChecked rm.regions rm.memTags loc.canonAddr sz
        (fm.readSimdSized sz loc.canonAddr))).regions = rm.regions := by
      dsimp only [setVRegTag]; split <;>
        simp [withForcedVRegTag_eq, Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.withForcedBinTree_eq]
    have hmt : (setVRegTag rm vt (readSimdMemVRegTagChecked rm.regions rm.memTags loc.canonAddr sz
        (fm.readSimdSized sz loc.canonAddr))).memTags = rm.memTags := by
      dsimp only [setVRegTag]; split <;>
        simp [withForcedVRegTag_eq, Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.withForcedBinTree_eq]
    have hrm_eq : ∀ (n : Nat) (v : BitVec 5) (ea' : BitVec 64) (st1 : RelocState) (rm1 rm2 : RelocMeta),
        rm1.regions = rm2.regions → rm1.memTags = rm2.memTags →
        relocSimdLoadRegsTagged sz fm rm1 n v ea' st1 =
          relocSimdLoadRegsTagged sz fm rm2 n v ea' st1 := by
      intro n; induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro v ea' st1 rm1 rm2 hr hm
        dsimp only [relocSimdLoadRegsTagged]; rw [hr, hm]; exact ih _ _ _ _ _ hr hm
    dsimp only [relocSimdLoadRegsTagged, relocWriteVReg128, FastState.writeVReg128] at hw ⊢
    rw [hrm_eq k _ _ _ _ _ hreg.symm hmt.symm]
    have hih := relocSimdLoadRegsTagged_agrees sz k (vt + 1#5) (loc := loc.shift sz.bytes) hw
      (by simpa [hreg] using hval2) hcr2
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift] at hih
    exact hih

@[expose] def relocSimdStoreMemTags (sz : SimdMemSize) (rm0 : RelocMeta) :
    Nat → BitVec 5 → BitVec 64 → MemTags → MemTags
  | 0, _, _, mt => mt
  | k + 1, vt, ea, mt =>
    relocSimdStoreMemTags sz rm0 k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (writeSimdMemVRegTag mt ea sz (getVRegTag rm0 vt))

private theorem simdStoreRegs_tagged_agrees_of_loc (sz : SimdMemSize) (rm0 : RelocMeta)
    {rdF rdS : BitVec 5 → BitVec 128} :
    ∀ (k : Nat) (vt : BitVec 5) {loc : AddrLoc} {st : RelocState} {env : Nat → BitVec 64} {s : State},
      RelocAgrees st env s →
      loc.Valid st.rm.regions (k * sz.bytes) →
      st.fs.mem.canWrite loc.canonAddr (k * sz.bytes) = true →
      (∀ j < k, VRegTag.Agrees env (rdF (vt + BitVec.ofNat 5 j)) (rdS (vt + BitVec.ofNat 5 j))
        (getVRegTag rm0 (vt + BitVec.ofNat 5 j))) →
      let fm' := fastSimdStoreRegs sz rdF k vt loc.canonAddr st.fs.mem
      let m' := simdStoreRegs sz rdS k vt (loc.realAddr env) s.mem
      let mt' := relocSimdStoreMemTags sz rm0 k vt loc.canonAddr st.rm.memTags
      RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } } env (s.setMem m') ∧
      s.mem.KeepsFrozen m' ∧ (∀ a, fm'.perm a = st.fs.mem.perm a)
  | 0, _, _, st, _, s, hag, _, _, _ => by
    rcases st with ⟨⟨_,_,_,_,⟨_,_,_⟩,_,_,_,_,_,_,_,_,_,_⟩, ⟨_,_,_,_,_⟩⟩
    cases s
    dsimp only [fastSimdStoreRegs, simdStoreRegs, relocSimdStoreMemTags,
      FastState.setMem, CpuState.setMem]
    exact ⟨hag, keepsFrozen_refl _, fun _ => rfl⟩
  | k + 1, vt, loc, st, env, s, hag, hval, hcw, hvag => by
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hcw1 : st.fs.mem.canWrite loc.canonAddr sz.bytes = true := by
      simpa using canWrite_subrange hcw (k := 0) (m := sz.bytes) (by omega)
    have hv0 : VRegTag.Agrees env (rdF vt) (rdS vt) (getVRegTag rm0 vt) := by
      simpa using hvag 0 (by omega)
    set fm1 := st.fs.mem.writeSimdSized sz loc.canonAddr (rdF vt)
    have h0 := writeSimdSized_agrees_of_loc hag sz (hval.mono (by omega)) hcw1 hv0
    dsimp only at h0
    have hcw2 : fm1.canWrite (loc.shift sz.bytes).canonAddr (k * sz.bytes) = true := by
      rw [canWrite_step_of_perm h0.2.2, AddrLoc.canonAddr_shift]
      exact canWrite_subrange hcw (k := sz.bytes) (m := k * sz.bytes) (by omega)
    have hvag' : ∀ j < k, VRegTag.Agrees env (rdF (vt + 1#5 + BitVec.ofNat 5 j))
        (rdS (vt + 1#5 + BitVec.ofNat 5 j)) (getVRegTag rm0 (vt + 1#5 + BitVec.ofNat 5 j)) := by
      intro j hj
      have hadd : vt + 1#5 + BitVec.ofNat 5 j = vt + BitVec.ofNat 5 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_comm]
      rw [hadd]; exact hvag (j + 1) (by omega)
    have h1 := simdStoreRegs_tagged_agrees_of_loc sz rm0 k (vt + 1#5) (loc := loc.shift sz.bytes)
      h0.1 ((hmul ▸ hval).shift_valid) hcw2 hvag'
    dsimp only at h1
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, setMem_setMem] at h1
    exact ⟨h1.1, keepsFrozen_trans h0.2.1 h1.2.1, fun a => (h1.2.2 a).trans (h0.2.2 a)⟩

@[expose] def relocExecSimdLdSt1Multi (isLoad q : Bool) (nregs : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn || !postIdxRmConcrete st postIdx rm then none
  else match relocRegPtr st rn with
  | none => none
  | some (ea, bp) =>
    let sz := SimdMemSize.ofQ q
    let total := nregs * sz.bytes
    match checkAccessLoc st.rm bp ea total with
    | none => none
    | some _ =>
      if isLoad then
        if !st.fs.mem.canRead ea total then none
        else relocPostIdxFinishPtr st (relocSimdLoadRegsTagged sz st.fs.mem st.rm nregs vt ea st)
          rn bp postIdx rm ea total
      else
        if !st.fs.mem.canWrite ea total then none
        else
          let st1 : RelocState :=
            { fs := st.fs.setMem (fastSimdStoreRegs sz st.fs.readVReg128 nregs vt ea st.fs.mem)
              rm := { st.rm with memTags := relocSimdStoreMemTags sz st.rm nregs vt ea st.rm.memTags } }
          relocPostIdxFinishPtr st st1 rn bp postIdx rm ea total

theorem relocExecSimdLdSt1Multi_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {isLoad q : Bool} {size : BitVec 2} {nregs : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    (heval : relocExecSimdLdSt1Multi isLoad q nregs rn postIdx rm vt st = some st') :
    RelocAgrees st' env (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s).mem := by
  unfold relocExecSimdLdSt1Multi at heval; rw [checkRnSP_eq hag rn] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · cases hrm : postIdxRmConcrete st postIdx rm
    · simp [hsp, hrm] at heval
    · simp only [hsp, hrm, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heval
      cases hrp : relocRegPtr st rn with
      | none => rw [hrp] at heval; cases heval
      | some p =>
        rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
        obtain ⟨hea, hbp⟩ := relocRegPtr_sound hag hrp
        let sz := SimdMemSize.ofQ q
        cases hloc : checkAccessLoc st.rm bp ea (nregs * sz.bytes) with
        | none => rw [hloc] at heval; cases heval
        | some loc =>
          rw [hloc] at heval; dsimp only at heval
          obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn)
            (by cases bp <;> exact hbp) hloc
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at heval
            cases hcr : st.fs.mem.canRead ea (nregs * sz.bytes)
            · rw [hcr] at heval; cases heval
            · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr)).1
              have hld := relocSimdLoadRegsTagged_agrees sz nregs vt hag hval (hca.symm ▸ hcr)
              rw [hra] at hcr_m; rw [hca, hra] at hld
              have hfin := relocPostIdxFinishPtr_agrees hag hld.1 (by cases bp <;> exact hbp)
                (postIdxRmConcrete_sound hrm) heval
              dsimp only [sz] at hcr_m hld hfin
              simp only [execInstPure, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr_m]
              exact ⟨hfin.1, by rw [hfin.2, hld.2]; exact keepsFrozen_refl s.mem⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at heval
            cases hcw : st.fs.mem.canWrite ea (nregs * sz.bytes)
            · rw [hcw] at heval; cases heval
            · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw)
              have hvag : ∀ j < nregs, VRegTag.Agrees env
                  (st.fs.readVReg128 (vt + BitVec.ofNat 5 j))
                  (s.readVReg128 (vt + BitVec.ofNat 5 j))
                  (getVRegTag st.rm (vt + BitVec.ofNat 5 j)) :=
                fun j _ => hag.vregAgrees (vt + BitVec.ofNat 5 j)
              have hst := simdStoreRegs_tagged_agrees_of_loc sz st.rm nregs vt hag hval (hca.symm ▸ hcw) hvag
              rw [hra] at hcw_m; rw [hca, hra] at hst
              have hfin := relocPostIdxFinishPtr_agrees hag hst.1 (by cases bp <;> exact hbp)
                (postIdxRmConcrete_sound hrm) heval
              dsimp only [sz] at hcw_m hst hfin
              simp only [execInstPure, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw_m]
              exact ⟨hfin.1, by rw [hfin.2]; exact hst.2.1⟩

private theorem simdInterleaveChunk_congr (q : Bool) (size : BitVec 2) (selem : Nat)
    (hpos : 0 < selem) (vt : BitVec 5) {rd1 rd2 : BitVec 5 → BitVec 128}
    (hrd : ∀ j < selem, rd1 (vt + BitVec.ofNat 5 j) = rd2 (vt + BitVec.ofNat 5 j)) (r : BitVec 5) :
    simdInterleaveChunk q size selem vt rd1 r = simdInterleaveChunk q size selem vt rd2 r := by
  unfold simdInterleaveChunk
  have hfold : ∀ (xs : List Nat) (acc : BitVec 128),
      xs.foldl (fun a j => a ||| (getSimdLane (rd1 (vt + BitVec.ofNat 5 (((r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem))) (8 <<< size.toNat) (((r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) / selem) <<< (j * (8 <<< size.toNat)))) acc =
      xs.foldl (fun a j => a ||| (getSimdLane (rd2 (vt + BitVec.ofNat 5 (((r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem))) (8 <<< size.toNat) (((r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) / selem) <<< (j * (8 <<< size.toNat)))) acc := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc; dsimp only [List.foldl]
      rw [hrd _ (Nat.mod_lt _ hpos)]; exact ih _
  exact hfold _ 0#128

@[expose] def relocExecSimdLdStMulti (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg)
    (postIdx : Bool) (rm vt : BitVec 5) (st : RelocState) : Option RelocState :=
  if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) || !checkRnSP st rn then none
  else if !(getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm) then none
  else
    let sz := SimdMemSize.ofQ q
    let ea := st.fs.readReg64 rn
    let step := BitVec.ofNat 64 sz.bytes
    let total := selem * sz.bytes
    match checkAccessLoc st.rm none ea total with
    | none => none
    | some _ =>
      if isLoad then
        if !(st.fs.mem.canRead ea total && allConcreteMemTags st.rm.memTags ea total) then none
        else
          let c0 := st.fs.mem.readSimdSized sz ea
          let c1 := st.fs.mem.readSimdSized sz (ea + step)
          let c2 := if selem ≥ 3 then st.fs.mem.readSimdSized sz (ea + step + step) else 0#128
          let c3 := if selem ≥ 4 then st.fs.mem.readSimdSized sz (ea + step + step + step) else 0#128
          let st1 := relocWriteVReg128 (relocWriteVReg128 st vt (simdDeinterleaveReg q size selem 0 c0 c1 c2 c3) .concrete)
            (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0 c1 c2 c3) .concrete
          let st2 := if selem ≥ 3 then relocWriteVReg128 st1 (vt + 2#5) (simdDeinterleaveReg q size selem 2 c0 c1 c2 c3) .concrete else st1
          let st3 := if selem ≥ 4 then relocWriteVReg128 st2 (vt + 3#5) (simdDeinterleaveReg q size selem 3 c0 c1 c2 c3) .concrete else st2
          relocPostIdxFinish st st3 rn postIdx rm ea total
      else
        if !(st.fs.mem.canWrite ea total && allConcreteVRegTags st.rm vt selem) then none
        else
          let st1 : RelocState :=
            { fs := st.fs.setMem (fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt st.fs.readVReg128) selem vt ea st.fs.mem)
              rm := { st.rm with memTags := clearMemTagsLoop st.rm.memTags ea total } }
          relocPostIdxFinish st st1 rn postIdx rm ea total

theorem relocExecSimdLdStMulti_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    (heval : relocExecSimdLdStMulti isLoad q size selem rn postIdx rm vt st = some st') :
    RelocAgrees st' env (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem := by
  unfold relocExecSimdLdStMulti at heval; rw [checkRnSP_eq hag rn] at heval
  cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4))
  · cases hsp : checkRegSPAligned s rn
    · rw [hbad, hsp] at heval; simp at heval
    · rw [hbad, hsp] at heval; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heval
      have hsel : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
        have h1 : (selem == 2 || selem == 3 || selem == 4) = true := by
          cases h2 : (selem == 2 || selem == 3 || selem == 4) <;> simp_all
        simp only [Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with (h | h) | h <;> simp [h]
      cases hcg : (getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm)
      · simp [hcg] at heval
      · simp only [hcg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        obtain ⟨hrn, hrm⟩ := Bool.and_eq_true _ _ |>.mp hcg
        have hea : s.readReg64 rn = st.fs.readReg64 rn := readReg64_eq_of_concrete hag (beq_iff_eq.mp hrn)
        let sz := SimdMemSize.ofQ q
        cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) (selem * sz.bytes) with
        | none => rw [hloc] at heval; cases heval
        | some loc =>
          rw [hloc] at heval; dsimp only at heval
          obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) hea hloc
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at heval
            cases hcr : (st.fs.mem.canRead (st.fs.readReg64 rn) (selem * sz.bytes) &&
                allConcreteMemTags st.rm.memTags (st.fs.readReg64 rn) (selem * sz.bytes))
            · rw [hcr] at heval; cases heval
            · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              obtain ⟨hcr1, hconc⟩ := Bool.and_eq_true _ _ |>.mp hcr
              have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr1)).1
              rw [hra] at hcr_m
              have hchunk : ∀ k, (k + 1) * sz.bytes ≤ selem * sz.bytes →
                  s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 (k * sz.bytes)) =
                  st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 (k * sz.bytes)) := by
                intro k hle
                have hvalk : (loc.shift (k * sz.bytes)).Valid st.rm.regions sz.bytes :=
                  (hval.mono (show k * sz.bytes + sz.bytes ≤ selem * sz.bytes by rw [Nat.succ_mul] at hle; omega)).shift_valid
                have hcrk : st.fs.mem.canRead (loc.shift (k * sz.bytes)).canonAddr sz.bytes = true := by
                  rw [AddrLoc.canonAddr_shift, hca]; exact canRead_subrange hcr1 (by rw [Nat.succ_mul] at hle; omega)
                have hconck : allConcreteMemTags st.rm.memTags (loc.shift (k * sz.bytes)).canonAddr sz.bytes = true := by
                  rw [AddrLoc.canonAddr_shift, hca]
                  have hsub : ∀ j < sz.bytes, getMemByteTag st.rm.memTags (st.fs.readReg64 rn + BitVec.ofNat 64 (k * sz.bytes) + BitVec.ofNat 64 j) = .concrete := by
                    intro j hj; rw [bv64_add_ofNat_add]; exact allConcreteMemTags_get hconc _ (by rw [Nat.succ_mul] at hle; omega)
                  have hall : ∀ n a, (∀ j < n, getMemByteTag st.rm.memTags (a + BitVec.ofNat 64 j) = .concrete) →
                      allConcreteMemTags st.rm.memTags a n = true := by
                    intro n; induction n with
                    | zero => intros; rfl
                    | succ n ih =>
                      intro a ha; rw [allConcreteMemTags]
                      have h0 : getMemByteTag st.rm.memTags a = .concrete := by simpa using ha 0 (by omega)
                      rw [h0]; simp only [beq_self_eq_true, Bool.true_and]
                      exact ih (a + 1#64) (fun j hj => by rw [bv64_add_ofNat_add]; exact ha (1 + j) (by omega))
                  exact hall sz.bytes _ hsub
                have hr := readSimdSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz hvalk hcrk hconck
                rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, hca, hra] at hr; exact hr
              have hc0 : s.mem.readSimdSized sz (s.readReg64 rn) = st.fs.mem.readSimdSized sz (st.fs.readReg64 rn) := by
                simpa using hchunk 0 (Nat.mul_le_mul_right sz.bytes (by rcases hsel with h | h | h <;> omega))
              have hc1 : s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) =
                  st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes) := by
                simpa using hchunk 1 (Nat.mul_le_mul_right sz.bytes (by rcases hsel with h | h | h <;> omega))
              have hc2 : (if selem ≥ 3 then s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128) =
                  (if selem ≥ 3 then st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128) := by
                split
                · rename_i hge; rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
                  have := hchunk 2 (Nat.mul_le_mul_right sz.bytes (by omega))
                  simpa [Nat.two_mul] using this
                · rfl
              have hc3 : (if selem ≥ 4 then s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128) =
                  (if selem ≥ 4 then st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128) := by
                split
                · rename_i hge; rw [bv64_add_ofNat_add, bv64_add_ofNat_add, bv64_add_ofNat_add, bv64_add_ofNat_add]
                  have := hchunk 3 (Nat.mul_le_mul_right sz.bytes (by omega))
                  simpa [show 3 * sz.bytes = sz.bytes + (sz.bytes + sz.bytes) by omega] using this
                · rfl
              let c0F := st.fs.mem.readSimdSized sz (st.fs.readReg64 rn)
              let c1F := st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes)
              let c2F := if selem ≥ 3 then st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128
              let c3F := if selem ≥ 4 then st.fs.mem.readSimdSized sz (st.fs.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128
              let c0S := s.mem.readSimdSized sz (s.readReg64 rn)
              let c1S := s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes)
              let c2S := if selem ≥ 3 then s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128
              let c3S := if selem ≥ 4 then s.mem.readSimdSized sz (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) else 0#128
              have hde : ∀ i, simdDeinterleaveReg q size selem i c0S c1S c2S c3S =
                  simdDeinterleaveReg q size selem i c0F c1F c2F c3F := fun i => by
                dsimp only [c0S, c1S, c2S, c3S, c0F, c1F, c2F, c3F]; rw [hc0, hc1, hc2, hc3]
              let st1 := relocWriteVReg128 (relocWriteVReg128 st vt (simdDeinterleaveReg q size selem 0 c0F c1F c2F c3F) .concrete)
                (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0F c1F c2F c3F) .concrete
              let s1 := (s.writeVReg128 vt (simdDeinterleaveReg q size selem 0 c0S c1S c2S c3S)).writeVReg128
                (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0S c1S c2S c3S)
              have hst1 : RelocAgrees st1 env s1 :=
                relocWriteVReg128_agrees (relocWriteVReg128_agrees hag vt (vregTag_agrees_concrete_iff.mpr (hde 0)))
                  (vt + 1#5) (vregTag_agrees_concrete_iff.mpr (hde 1))
              let st2 := if selem ≥ 3 then relocWriteVReg128 st1 (vt + 2#5) (simdDeinterleaveReg q size selem 2 c0F c1F c2F c3F) .concrete else st1
              let s2 := if selem ≥ 3 then s1.writeVReg128 (vt + 2#5) (simdDeinterleaveReg q size selem 2 c0S c1S c2S c3S) else s1
              have hst2 : RelocAgrees st2 env s2 := by
                dsimp only [st2, s2]; split
                · exact relocWriteVReg128_agrees hst1 (vt + 2#5) (vregTag_agrees_concrete_iff.mpr (hde 2))
                · exact hst1
              let st3 := if selem ≥ 4 then relocWriteVReg128 st2 (vt + 3#5) (simdDeinterleaveReg q size selem 3 c0F c1F c2F c3F) .concrete else st2
              let s3 := if selem ≥ 4 then s2.writeVReg128 (vt + 3#5) (simdDeinterleaveReg q size selem 3 c0S c1S c2S c3S) else s2
              have hst3 : RelocAgrees st3 env s3 := by
                dsimp only [st3, s3]; split
                · exact relocWriteVReg128_agrees hst2 (vt + 3#5) (vregTag_agrees_concrete_iff.mpr (hde 3))
                · exact hst2
              have hs3_mem : s3.mem = s.mem := by
                dsimp only [s3, s2, s1]; split <;> split <;> rfl
              have hfin := relocPostIdxFinish_agrees hag hst3 hea (postIdxRmConcrete_sound hrm) heval
              dsimp only [sz, s3, s2, s1, c0S, c1S, c2S, c3S] at hcr_m hfin hs3_mem
              simp only [execInstPure, hbad, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr_m]
              exact ⟨hfin.1, by rw [hfin.2, hs3_mem]; exact keepsFrozen_refl s.mem⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at heval
            cases hcw : (st.fs.mem.canWrite (st.fs.readReg64 rn) (selem * sz.bytes) && allConcreteVRegTags st.rm vt selem)
            · rw [hcw] at heval; cases heval
            · rw [hcw] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
              obtain ⟨hcw1, hvconc⟩ := Bool.and_eq_true _ _ |>.mp hcw
              have hcw_m := canWrite_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcw1)
              have hpos : 0 < selem := by rcases hsel with h | h | h <;> omega
              have hcongr : ∀ j < selem,
                  simdInterleaveChunk q size selem vt st.fs.readVReg128 (vt + BitVec.ofNat 5 j) =
                  simdInterleaveChunk q size selem vt s.readVReg128 (vt + BitVec.ofNat 5 j) := fun j _ =>
                simdInterleaveChunk_congr q size selem hpos vt
                  (fun i hi => (readVReg128_eq_of_concrete hag (allConcreteVRegTags_get hvconc i hi)).symm) _
              have hst := simdStoreRegs_concrete_agrees_of_loc sz selem vt hag hval (hca.symm ▸ hcw1) hcongr
              rw [hra] at hcw_m; rw [hca, hra] at hst
              have hfin := relocPostIdxFinish_agrees hag hst.1 hea (postIdxRmConcrete_sound hrm) heval
              dsimp only [sz] at hcw_m hst hfin
              simp only [execInstPure, hbad, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw_m]
              exact ⟨hfin.1, by rw [hfin.2]; exact hst.2.1⟩
  · rw [hbad] at heval; simp at heval

@[expose] def relocExecSimdLd1r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (st : RelocState) : Option RelocState :=
  if !checkRnSP st rn then none
  else if !(getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm) then none
  else
    let msz := MemWidth.ofBits size
    let ea := st.fs.readReg64 rn
    match checkAccessLoc st.rm none ea msz.bytes with
    | none => none
    | some _ =>
      if !(st.fs.mem.canRead ea msz.bytes && allConcreteMemTags st.rm.memTags ea msz.bytes) then none
      else
        let elem := (st.fs.mem.readSized msz false ea).zeroExtend 128
        let res := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)
        relocPostIdxFinish st (relocWriteVReg128 st vt res .concrete) rn postIdx rm ea msz.bytes

theorem relocExecSimdLd1r_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {q : Bool} {size : BitVec 2} {rn : Reg} {postIdx : Bool}
    {rm vt : BitVec 5} (heval : relocExecSimdLd1r q size rn postIdx rm vt st = some st') :
    RelocAgrees st' env (execInstPure (.simdLd1r q size rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdLd1r q size rn postIdx rm vt) s).mem := by
  unfold relocExecSimdLd1r at heval; rw [checkRnSP_eq hag rn] at heval
  simp only [fastMapSimdLanes_eq] at heval
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hcg : (getGprTag st.rm rn == .concrete && postIdxRmConcrete st postIdx rm)
    · simp [hcg] at heval
    · simp only [hcg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      obtain ⟨hrn, hrm⟩ := Bool.and_eq_true _ _ |>.mp hcg
      have hea : s.readReg64 rn = st.fs.readReg64 rn := readReg64_eq_of_concrete hag (beq_iff_eq.mp hrn)
      let msz := MemWidth.ofBits size
      cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) msz.bytes with
      | none => rw [hloc] at heval; cases heval
      | some loc =>
        rw [hloc] at heval; dsimp only at heval
        obtain ⟨hca, hra, hval⟩ := checkAccessLoc_sound (env := env) (realEa := s.readReg64 rn) hea hloc
        cases hcr : (st.fs.mem.canRead (st.fs.readReg64 rn) msz.bytes &&
            allConcreteMemTags st.rm.memTags (st.fs.readReg64 rn) msz.bytes)
        · rw [hcr] at heval; cases heval
        · rw [hcr] at heval; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          obtain ⟨hcr1, hconc⟩ := Bool.and_eq_true _ _ |>.mp hcr
          have hcr_m := (canRead_real_of_canon hag.envValid hag.memAgrees hval (hca.symm ▸ hcr1)).1
          have hrd := readSized_concrete_eq_of_loc hag.envValid hag.memAgrees msz false hval (hca.symm ▸ hcr1) (hca.symm ▸ hconc)
          rw [hra] at hcr_m; rw [hca, hra] at hrd
          have hres : mapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => (s.mem.readSized msz false (s.readReg64 rn)).zeroExtend 128) =
              mapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => (st.fs.mem.readSized msz false (st.fs.readReg64 rn)).zeroExtend 128) := by
            rw [hrd]
          have hst1 := relocWriteVReg128_agrees hag vt (vregTag_agrees_concrete_iff.mpr hres)
          have hfin := relocPostIdxFinish_agrees hag hst1 hea (postIdxRmConcrete_sound hrm) heval
          dsimp only [msz] at hcr_m hfin
          simp only [execInstPure, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr_m]
          exact ⟨hfin.1, by rw [hfin.2]; exact keepsFrozen_refl s.mem⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon
