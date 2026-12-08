/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Kernel.Signal
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort

import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallSig

open Arm64 (State Mem Reg EPERM ENOMEM EINVAL EFAULT_RET
  LINUX_SIGABRT LINUX_SIGKILL LINUX_SIGSTOP LINUX_SIGSEGV LINUX_SIGBUS
  SIG_DFL SIG_IGN SIG_UNBLOCKABLE_MASK UAPI_SA_FLAGS
  SS_DISABLE SS_ONSTACK SS_AUTODISARM MINSIGSTKSZ
  SigAction SigAltStack execSigaltstack execRtSigaction)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RelocState getGprTag
  setGprTag allConcreteMemTags clearMemTagsLoop RelocAgrees cellAgrees_concrete_iff)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete tagsBounded_setGprTag
  tagsBounded_clearMemTagsLoop readReg64_concrete readReg32_concrete
  allConcreteMemTags_spec relocAgrees_advancePC
  relocAgrees_writeX0_concrete relocAgrees_setSigAltStack
  perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  cellsHavePerm_writeBytes canRead_base_of_fast relocAgrees_writeBytes_base)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem setMem_mem)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort (RelocAbortSigState
  relocAgrees_setSigAction abortSig_ret_x0)

public section

/-- `SYS_sigaltstack` (`132`) evaluator on `RelocAbortSigState`. -/
@[expose] def relocExecSigaltstack (ast : RelocAbortSigState) : Option RelocAbortSigState :=
  let fs := ast.st.fs
  let rm := ast.st.rm
  if getGprTag rm Reg.x0 != .concrete || getGprTag rm Reg.x1 != .concrete then
    none
  else
    let uss  := fs.readReg64 Reg.x0
    let uoss := fs.readReg64 Reg.x1
    let retX0 (v : BitVec 64) : Option RelocAbortSigState :=
      some { ast with st := { fs := (fs.writeReg64 Reg.x0 v).advancePC, rm := setGprTag rm Reg.x0 .concrete } }
    if uss != 0#64 && !decide (uss.toNat + 24 ≤ BASE_VA_LIMIT) then
      none
    else if uss != 0#64 && !fs.mem.allPerm (·.r) uss 24 then
      if !rm.regions.all (!·.live) then none else retX0 EFAULT_RET
    else if uss != 0#64 && !fs.mem.canRead uss 24 then
      none
    else if uss != 0#64 && fs.sigAltStack.onSigStack fs.sp then
      retX0 (-EPERM)
    else if uss != 0#64 && !allConcreteMemTags rm.memTags uss 24 then
      none
    else
      let ssSp    := fs.mem.read64 uss
      let ssFlags := fs.mem.read32 (uss + 8#64)
      let ssSize  := fs.mem.read64 (uss + 16#64)
      let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
      if uss != 0#64 && ssMode != SS_DISABLE && ssMode != SS_ONSTACK && ssMode != 0#32 then
        retX0 (-EINVAL)
      else if uss != 0#64 && ssMode != SS_DISABLE && ssSize.toNat < MINSIGSTKSZ &&
          fs.sigAltStack != { sp := ssSp, size := ssSize, ssFlags } then
        retX0 (-ENOMEM)
      else
        let oldBytes := fs.sigAltStack.toBytes fs.sp
        let fs1 :=
          if uss == 0#64 then fs
          else if ssMode == SS_DISABLE then
            { fs with sigAltStack := { sp := 0#64, size := 0#64, ssFlags } }
          else
            { fs with sigAltStack := { sp := ssSp, size := ssSize, ssFlags } }
        if uoss == 0#64 then
          some { ast with st := { fs := (fs1.writeReg64 Reg.x0 0#64).advancePC,
                                  rm := setGprTag rm Reg.x0 .concrete } }
        else if !decide (uoss.toNat + 24 ≤ BASE_VA_LIMIT) then
          none
        else if !fs1.mem.canWrite uoss 24 then
          if !rm.regions.all (!·.live) then none
          else some { ast with st := { fs := (fs1.writeReg64 Reg.x0 EFAULT_RET).advancePC,
                                       rm := setGprTag rm Reg.x0 .concrete } }
        else
          some { ast with st := {
            fs := ((fs1.setMem (fs1.mem.writeBytes uoss oldBytes)).writeReg64 Reg.x0 0#64).advancePC
            rm := setGprTag { rm with memTags := clearMemTagsLoop rm.memTags uoss 24 }
              Reg.x0 .concrete } }

/-- `SYS_rt_sigaction` (`134`) evaluator on `RelocAbortSigState` preserving default dispositions
(`sigActions = fun _ => {}`). -/
@[expose] def relocExecRtSigaction (ast : RelocAbortSigState) : Option RelocAbortSigState :=
  let fs := ast.st.fs
  let rm := ast.st.rm
  if getGprTag rm Reg.x0 != .concrete || getGprTag rm Reg.x1 != .concrete ||
      getGprTag rm Reg.x2 != .concrete || getGprTag rm Reg.x3 != .concrete then
    none
  else
    let signum     := fs.readReg32 Reg.x0
    let act        := fs.readReg64 Reg.x1
    let oldact     := fs.readReg64 Reg.x2
    let sigsetsize := fs.readReg64 Reg.x3
    let retX0 (v : BitVec 64) : Option RelocAbortSigState :=
      some { ast with st := { fs := (fs.writeReg64 Reg.x0 v).advancePC, rm := setGprTag rm Reg.x0 .concrete } }
    if sigsetsize != 8#64 then
      retX0 (-EINVAL)
    else if act != 0#64 && !decide (act.toNat + 32 ≤ BASE_VA_LIMIT) then
      none
    else if act != 0#64 && !fs.mem.allPerm (·.r) act 32 then
      if !rm.regions.all (!·.live) then none else retX0 EFAULT_RET
    else if act != 0#64 && !fs.mem.canRead act 32 then
      none
    else if signum.sle 0#32 || signum.toNat > 64 then
      retX0 (-EINVAL)
    else if act != 0#64 && (signum == LINUX_SIGKILL || signum == LINUX_SIGSTOP) then
      retX0 (-EINVAL)
    else if act != 0#64 && !allConcreteMemTags rm.memTags act 32 then
      none
    else
      let dflt : SigAction := {}
      let isDefaultAct : Bool :=
        act == 0#64 ||
        (fs.mem.read64 act == dflt.handler &&
         (fs.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS) == dflt.flags &&
         fs.mem.read64 (act + 16#64) == dflt.restorer &&
         (fs.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK) == dflt.mask)
      if !isDefaultAct then
        none
      else if oldact == 0#64 then
        retX0 0#64
      else if !decide (oldact.toNat + 32 ≤ BASE_VA_LIMIT) then
        none
      else if !fs.mem.canWrite oldact 32 then
        if !rm.regions.all (!·.live) then none else retX0 EFAULT_RET
      else
        some { ast with st := {
          fs := ((fs.setMem (fs.mem.writeBytes oldact (SigAction.toBytes {}))).writeReg64
            Reg.x0 0#64).advancePC
          rm := setGprTag { rm with memTags := clearMemTagsLoop rm.memTags oldact 32 }
            Reg.x0 .concrete } }

private theorem read8_sub_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {base : BitVec 64} {n off j : Nat}
    (hlim : base.toNat + n ≤ BASE_VA_LIMIT)
    (hcr : st.fs.mem.canRead base n = true)
    (hconc : allConcreteMemTags st.rm.memTags base n = true)
    (hbound : off + j < n) :
    (fmToMemory st.fs.mem).read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
      s.mem.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  have hca := (canRead_base_of_fast hag hlim hcr).2 (off + j) hbound
  rw [allConcreteMemTags_spec hconc (off + j) hbound, cellAgrees_concrete_iff] at hca
  simp [Mem.read8, fmToMemory, hca]

private theorem read64_sub_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {base : BitVec 64} {n off : Nat}
    (hlim : base.toNat + n ≤ BASE_VA_LIMIT)
    (hcr : st.fs.mem.canRead base n = true)
    (hconc : allConcreteMemTags st.rm.memTags base n = true)
    (hbound : off + 8 ≤ n) :
    st.fs.mem.read64 (base + BitVec.ofNat 64 off) = s.mem.read64 (base + BitVec.ofNat 64 off) := by
  have hb := fun j hj => read8_sub_base_eq hag hlim hcr hconc (off := off) (j := j) (by omega)
  rw [FastMem.read64_eq (fmToMemory_agrees st.fs.mem)]; unfold Mem.read64
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem read32_sub_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {base : BitVec 64} {n off : Nat}
    (hlim : base.toNat + n ≤ BASE_VA_LIMIT)
    (hcr : st.fs.mem.canRead base n = true)
    (hconc : allConcreteMemTags st.rm.memTags base n = true)
    (hbound : off + 4 ≤ n) :
    st.fs.mem.read32 (base + BitVec.ofNat 64 off) = s.mem.read32 (base + BitVec.ofNat 64 off) := by
  have hb := fun j hj => read8_sub_base_eq hag hlim hcr hconc (off := off) (j := j) (by omega)
  rw [FastMem.read32_eq (fmToMemory_agrees st.fs.mem)]; unfold Mem.read32
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

private theorem sigAltStack_toBytes_len (sas : SigAltStack) (sp : BitVec 64) :
    (sas.toBytes sp).length = 24 := rfl

private theorem sigAction_toBytes_len (sa : SigAction) :
    (sa.toBytes).length = 32 := rfl

private theorem base_writeOut_sound
    {ast st' : RelocAbortSigState} {fs1 : Symbolic.BugInjection.Proofs.CliExec.FastState.FastState}
    {env : Nat → BitVec 64} {s s1 : State} {out : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hs1_ag : RelocAgrees { fs := fs1, rm := ast.st.rm } env s1)
    (hclean1 : CellsHavePerm fs1.mem) (htb : TagsBounded ast.st.rm)
    (hs1_mem : s1.mem = s.mem)
    (hs1_mask : ast.sigMask = s1.sigMask) (hs1_pend : ast.sigPending = s1.sigPending)
    (hs1_acts : s1.sigActions = fun _ => {})
    (hlen : bs.length = n)
    (heval :
      (if out == 0#64 then
        some { ast with st := { fs := (fs1.writeReg64 Reg.x0 0#64).advancePC,
                                rm := setGprTag ast.st.rm Reg.x0 .concrete } }
       else if !decide (out.toNat + n ≤ BASE_VA_LIMIT) then none
       else if !fs1.mem.canWrite out n then
         if !ast.st.rm.regions.all (!·.live) then none
         else some { ast with st := { fs := (fs1.writeReg64 Reg.x0 EFAULT_RET).advancePC,
                                      rm := setGprTag ast.st.rm Reg.x0 .concrete } }
       else
         some { ast with st := {
           fs := ((fs1.setMem (fs1.mem.writeBytes out bs)).writeReg64 Reg.x0 0#64).advancePC
           rm := setGprTag { ast.st.rm with memTags := clearMemTagsLoop ast.st.rm.memTags out n }
             Reg.x0 .concrete } }) = some st') :
    let res :=
      if out == 0#64 then (s1.writeReg64 Reg.x0 0#64).advancePC
      else if !decide (out.toNat + n ≤ 2 ^ 64) || !s1.mem.canWrite out n then
        (s1.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else ((s1.setMem (s1.mem.writeBytes out bs)).writeReg64 Reg.x0 0#64).advancePC
    st'.Agrees env res ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen res.mem := by
  dsimp only
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  by_cases ho0 : (out == 0#64) = true
  · simp only [ho0, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hs1_ag 0#64)
    dsimp only at hag2
    refine ⟨⟨hag2, hs1_mask, hs1_pend, hs1_acts⟩, ?_,
      tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), ?_⟩
    · rw [advancePC_mem, writeReg64_mem]; exact hclean1
    · rw [show ((s1.writeReg64 Reg.x0 0#64).advancePC).mem = s.mem from hs1_mem]
      exact keepsFrozen_refl_mem s.mem
  simp only [Bool.eq_false_iff.mpr ho0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases holim : (!decide (out.toNat + n ≤ BASE_VA_LIMIT)) = true
  · simp only [holim, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr holim, Bool.false_eq_true, ↓reduceIte] at heval
  have hole : out.toNat + n ≤ BASE_VA_LIMIT := Classical.byContradiction fun hlt =>
    holim (by simp [hlt])
  have howrap : decide (out.toNat + n ≤ 2 ^ 64) = true := decide_eq_true (by omega)
  by_cases hcw : (!fs1.mem.canWrite out n) = true
  · simp only [hcw, ↓reduceIte] at heval
    by_cases hnd : (!ast.st.rm.regions.all (!·.live)) = true
    · simp only [hnd, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hdead : ast.st.rm.regions.all (!·.live) = true := by
      cases h : ast.st.rm.regions.all (!·.live) <;> simp [h] at hnd ⊢
    have hcw_eq : fs1.mem.canWrite out n = s1.mem.canWrite out n := by
      rw [FastMem.canWrite_eq (fmToMemory_agrees fs1.mem)]
      exact allPerm_eq_of_range fun k _ =>
        (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hs1_ag hdead _)).1
    rw [hcw_eq] at hcw
    simp only [howrap, Bool.not_true, Bool.false_or, hcw, ↓reduceIte]
    have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hs1_ag EFAULT_RET)
    dsimp only at hag2
    refine ⟨⟨hag2, hs1_mask, hs1_pend, hs1_acts⟩, ?_,
      tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _), ?_⟩
    · rw [advancePC_mem, writeReg64_mem]; exact hclean1
    · rw [show ((s1.writeReg64 Reg.x0 EFAULT_RET).advancePC).mem = s.mem from hs1_mem]
      exact keepsFrozen_refl_mem s.mem
  · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hfcw : fs1.mem.canWrite out n = true := by
      cases h : fs1.mem.canWrite out n <;> simp [h] at hcw ⊢
    obtain ⟨hscw, hwb, hkf⟩ := relocAgrees_writeBytes_base hs1_ag (bs := bs)
      (by rw [hlen]; exact hole) (by rw [hlen]; exact hfcw)
    rw [hlen] at hscw hwb
    simp only [howrap, Bool.not_true, Bool.false_or, hscw, Bool.false_eq_true, ↓reduceIte]
    have hag2 := relocAgrees_advancePC (relocAgrees_writeX0_concrete hwb 0#64)
    dsimp only at hag2
    refine ⟨⟨hag2, hs1_mask, hs1_pend, hs1_acts⟩, ?_,
      tagsBounded_setGprTag (tagsBounded_clearMemTagsLoop htb (by omega)) Reg.x0
        (regTagBounded_concrete _), ?_⟩
    · rw [advancePC_mem, writeReg64_mem, setMem_mem]
      exact cellsHavePerm_writeBytes hclean1 (by rw [hlen]; omega) (by rw [hlen]; exact hfcw)
    · rw [show (((s1.setMem (s1.mem.writeBytes out bs)).writeReg64 Reg.x0 0#64).advancePC).mem =
        s1.mem.writeBytes out bs from rfl]
      rw [← hs1_mem]; exact hkf

private theorem base_readCheck_efault {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {ptr : BitVec 64} {n : Nat}
    (hup : (ptr != 0#64 && !st.fs.mem.allPerm (·.r) ptr n) = true)
    (hnd : ¬(!st.rm.regions.all (!·.live)) = true) :
    (ptr != 0#64 && (!decide (ptr.toNat + n ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ptr n)) = true := by
  have hdead : st.rm.regions.all (!·.live) = true := by
    cases h : st.rm.regions.all (!·.live) <;> simp [h] at hnd ⊢
  have hap_eq : st.fs.mem.allPerm (·.r) ptr n = s.mem.allPerm (·.r) ptr n := by
    rw [FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
    exact allPerm_eq_of_range fun k _ =>
      (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead _)).1
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hup ⊢
  exact ⟨hup.1, Or.inr (hap_eq ▸ hup.2)⟩

private theorem base_readCheck_ok {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {ptr : BitVec 64} {n : Nat}
    (hlim : ¬(ptr != 0#64 && !decide (ptr.toNat + n ≤ BASE_VA_LIMIT)) = true)
    (hcr : ¬(ptr != 0#64 && !st.fs.mem.canRead ptr n) = true) :
    (ptr ≠ 0#64 → st.fs.mem.canRead ptr n = true ∧ ptr.toNat + n ≤ BASE_VA_LIMIT) ∧
    (ptr != 0#64 && (!decide (ptr.toNat + n ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ptr n)) = false ∧
    (ptr != 0#64 && !s.mem.canRead ptr n) = false := by
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hall : ptr ≠ 0#64 → st.fs.mem.canRead ptr n = true ∧ ptr.toNat + n ≤ BASE_VA_LIMIT ∧
      s.mem.canRead ptr n = true ∧ s.mem.allPerm (·.r) ptr n = true := by
    intro hne
    have hneb : (ptr != 0#64) = true := bne_iff_ne.mpr hne
    have hle : ptr.toNat + n ≤ BASE_VA_LIMIT := Classical.byContradiction fun hlt =>
      hlim (by simp [hneb, hlt])
    have hfcr : st.fs.mem.canRead ptr n = true := by
      cases hc : st.fs.mem.canRead ptr n
      · exfalso; exact hcr (by simp [hneb, hc])
      · rfl
    have hsc := (canRead_base_of_fast hag hle hfcr).1
    have hsap : s.mem.allPerm (·.r) ptr n = true := by
      unfold Mem.canRead at hsc; exact (Bool.and_eq_true _ _ |>.mp hsc).1
    exact ⟨hfcr, hle, hsc, hsap⟩
  refine ⟨fun hne => ⟨(hall hne).1, (hall hne).2.1⟩, ?_, ?_⟩
  · by_cases h0 : ptr = 0#64
    · simp [h0]
    · have h := hall h0; simp [show ptr.toNat + n ≤ 2 ^ 64 by omega, h.2.2.2]
  · by_cases h0 : ptr = 0#64
    · simp [h0]
    · simp [(hall h0).2.2.1]

/-- Soundness of `relocExecSigaltstack` against `Arm64.execSigaltstack`. -/
theorem relocExecSigaltstack_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecSigaltstack st = some st') :
    st'.Agrees env (execSigaltstack s) ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen (execSigaltstack s).mem := by
  unfold relocExecSigaltstack at heval
  unfold execSigaltstack
  dsimp only at heval ⊢
  by_cases ht : (getGprTag st.st.rm Reg.x0 != .concrete ||
      getGprTag st.st.rm Reg.x1 != .concrete) = true
  · simp only [ht, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x0 <;> simp [h] at ht ⊢
  have hx1c : getGprTag st.st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x1 <;> simp [h] at ht ⊢
  rw [← readReg64_concrete hag.1 hx0c, ← readReg64_concrete hag.1 hx1c] at heval
  set uss := s.readReg64 Reg.x0
  set uoss := s.readReg64 Reg.x1
  by_cases hulim : (uss != 0#64 && !decide (uss.toNat + 24 ≤ BASE_VA_LIMIT)) = true
  · simp only [hulim, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hulim, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hup : (uss != 0#64 && !st.st.fs.mem.allPerm (·.r) uss 24) = true
  · simp only [hup, ↓reduceIte] at heval
    by_cases hnd : (!st.st.rm.regions.all (!·.live)) = true
    · simp only [hnd, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    simp only [base_readCheck_efault hag.1 hup hnd, ↓reduceIte]
    exact abortSig_ret_x0 hag hclean htb EFAULT_RET
  simp only [Bool.eq_false_iff.mpr hup, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hucr : (uss != 0#64 && !st.st.fs.mem.canRead uss 24) = true
  · simp only [hucr, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hucr, Bool.false_eq_true, ↓reduceIte] at heval
  obtain ⟨huscr, hus_ef_f, hus_cr_f⟩ := base_readCheck_ok hag.1 hulim hucr
  simp only [hus_ef_f, hus_cr_f, Bool.false_eq_true, ↓reduceIte]
  have hon_eq : st.st.fs.sigAltStack.onSigStack st.st.fs.sp = s.sigAltStack.onSigStack s.sp := by
    rw [hag.1.sigAltStack, hag.1.sp]
  rw [hon_eq] at heval
  by_cases hon : (uss != 0#64 && s.sigAltStack.onSigStack s.sp) = true
  · simp only [hon, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EPERM)
  simp only [Bool.eq_false_iff.mpr hon, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hconc : (uss != 0#64 && !allConcreteMemTags st.st.rm.memTags uss 24) = true
  · simp only [hconc, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hconc, Bool.false_eq_true, ↓reduceIte] at heval
  have hreads : uss ≠ 0#64 →
      st.st.fs.mem.read64 uss = s.mem.read64 uss ∧
      st.st.fs.mem.read32 (uss + 8#64) = s.mem.read32 (uss + 8#64) ∧
      st.st.fs.mem.read64 (uss + 16#64) = s.mem.read64 (uss + 16#64) := by
    intro hne
    have hct : allConcreteMemTags st.st.rm.memTags uss 24 = true := by
      cases hc : allConcreteMemTags st.st.rm.memTags uss 24
      · exfalso; exact hconc (by simp [bne_iff_ne.mpr hne, hc])
      · rfl
    have h := huscr hne
    refine ⟨by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        read64_sub_base_eq hag.1 h.2 h.1 hct (off := 0) (by omega),
      read32_sub_base_eq hag.1 h.2 h.1 hct (off := 8) (by omega),
      read64_sub_base_eq hag.1 h.2 h.1 hct (off := 16) (by omega)⟩
  have hmode_cond :
      (uss != 0#64 && (st.st.fs.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
        (st.st.fs.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_ONSTACK &&
        (st.st.fs.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != 0#32) =
      (uss != 0#64 && (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
        (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_ONSTACK &&
        (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != 0#32) := by
    by_cases h0 : uss = 0#64 <;> first | simp [h0] | simp [(hreads h0).2.1]
  rw [hmode_cond] at heval
  by_cases hmd : (uss != 0#64 && (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
      (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_ONSTACK &&
      (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != 0#32) = true
  · simp only [hmd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hmd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  have hnomem_cond :
      (uss != 0#64 && (st.st.fs.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
        decide ((st.st.fs.mem.read64 (uss + 16#64)).toNat < MINSIGSTKSZ) &&
        (st.st.fs.sigAltStack != { sp := st.st.fs.mem.read64 uss, size := st.st.fs.mem.read64 (uss + 16#64), ssFlags := st.st.fs.mem.read32 (uss + 8#64) })) =
      (uss != 0#64 && (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
        decide ((s.mem.read64 (uss + 16#64)).toNat < MINSIGSTKSZ) &&
        (s.sigAltStack != { sp := s.mem.read64 uss, size := s.mem.read64 (uss + 16#64), ssFlags := s.mem.read32 (uss + 8#64) })) := by
    rw [hag.1.sigAltStack]
    by_cases h0 : uss = 0#64
    · simp [h0]
    · obtain ⟨hr0, hr8, hr16⟩ := hreads h0; simp [hr0, hr8, hr16]
  rw [hnomem_cond] at heval
  by_cases hnm : (uss != 0#64 && (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
      decide ((s.mem.read64 (uss + 16#64)).toNat < MINSIGSTKSZ) &&
      (s.sigAltStack != { sp := s.mem.read64 uss, size := s.mem.read64 (uss + 16#64), ssFlags := s.mem.read32 (uss + 8#64) })) = true
  · simp only [hnm, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-ENOMEM)
  simp only [Bool.eq_false_iff.mpr hnm, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  have hold_eq : st.st.fs.sigAltStack.toBytes st.st.fs.sp = s.sigAltStack.toBytes s.sp := by
    rw [hag.1.sigAltStack, hag.1.sp]
  rw [hold_eq] at heval
  set fs1 :=
    if uss == 0#64 then st.st.fs
    else if (st.st.fs.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE then
      { st.st.fs with sigAltStack := { sp := 0#64, size := 0#64, ssFlags := st.st.fs.mem.read32 (uss + 8#64) } }
    else
      { st.st.fs with sigAltStack := { sp := st.st.fs.mem.read64 uss, size := st.st.fs.mem.read64 (uss + 16#64), ssFlags := st.st.fs.mem.read32 (uss + 8#64) } }
  set s1 : State :=
    if uss == 0#64 then s
    else if (s.mem.read32 (uss + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE then
      s.setSigAltStack { sp := 0#64, size := 0#64, ssFlags := s.mem.read32 (uss + 8#64) }
    else
      s.setSigAltStack { sp := s.mem.read64 uss, size := s.mem.read64 (uss + 16#64),
                         ssFlags := s.mem.read32 (uss + 8#64) }
  have hs1_ag : RelocAgrees { fs := fs1, rm := st.st.rm } env s1 := by
    dsimp only [fs1, s1]
    by_cases h0 : uss = 0#64
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact hag.1
    · have h0f : (uss == 0#64) = false := beq_eq_false_iff_ne.mpr h0
      obtain ⟨hr0, hr8, hr16⟩ := hreads h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, hr0, hr8, hr16]
      split <;> exact relocAgrees_setSigAltStack hag.1 _
  have hfs1_mem : fs1.mem = st.st.fs.mem := by
    dsimp only [fs1]; split <;> first | rfl | (split <;> rfl)
  have hs1_mem : s1.mem = s.mem := by
    dsimp only [s1]; split <;> first | rfl | (split <;> rfl)
  have hs1_sig : s1.sigMask = s.sigMask ∧ s1.sigPending = s.sigPending ∧ s1.sigActions = fun _ => {} := by
    dsimp only [s1]; split
    · exact ⟨rfl, rfl, hag.2.2.2⟩
    · split <;> exact ⟨rfl, rfl, hag.2.2.2⟩
  exact base_writeOut_sound hs1_ag (hfs1_mem ▸ hclean) htb hs1_mem
    (hag.2.1.trans hs1_sig.1.symm) (hag.2.2.1.trans hs1_sig.2.1.symm) hs1_sig.2.2
    (sigAltStack_toBytes_len s.sigAltStack s.sp) heval

/-- Soundness of `relocExecRtSigaction` against `Arm64.execRtSigaction`. -/
theorem relocExecRtSigaction_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecRtSigaction st = some st') :
    st'.Agrees env (execRtSigaction s) ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
      s.mem.KeepsFrozen (execRtSigaction s).mem := by
  unfold relocExecRtSigaction at heval
  unfold execRtSigaction
  dsimp only at heval ⊢
  by_cases ht : (getGprTag st.st.rm Reg.x0 != .concrete || getGprTag st.st.rm Reg.x1 != .concrete ||
      getGprTag st.st.rm Reg.x2 != .concrete || getGprTag st.st.rm Reg.x3 != .concrete) = true
  · simp only [ht, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.st.rm Reg.x0 = .concrete := by cases h : getGprTag st.st.rm Reg.x0 <;> simp [h] at ht ⊢
  have hx1c : getGprTag st.st.rm Reg.x1 = .concrete := by cases h : getGprTag st.st.rm Reg.x1 <;> simp [h] at ht ⊢
  have hx2c : getGprTag st.st.rm Reg.x2 = .concrete := by cases h : getGprTag st.st.rm Reg.x2 <;> simp [h] at ht ⊢
  have hx3c : getGprTag st.st.rm Reg.x3 = .concrete := by cases h : getGprTag st.st.rm Reg.x3 <;> simp [h] at ht ⊢
  rw [← readReg32_concrete hag.1 hx0c, ← readReg64_concrete hag.1 hx1c,
    ← readReg64_concrete hag.1 hx2c, ← readReg64_concrete hag.1 hx3c] at heval
  set signum := s.readReg32 Reg.x0; set act := s.readReg64 Reg.x1
  set oldact := s.readReg64 Reg.x2; set sigsetsize := s.readReg64 Reg.x3
  by_cases hsz : (sigsetsize != 8#64) = true
  · simp only [hsz, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval; exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hsz, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases halim : (act != 0#64 && !decide (act.toNat + 32 ≤ BASE_VA_LIMIT)) = true
  · simp only [halim, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr halim, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hap : (act != 0#64 && !st.st.fs.mem.allPerm (·.r) act 32) = true
  · simp only [hap, ↓reduceIte] at heval
    by_cases hnd : (!st.st.rm.regions.all (!·.live)) = true
    · simp only [hnd, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
    simp only [base_readCheck_efault hag.1 hap hnd, ↓reduceIte]; exact abortSig_ret_x0 hag hclean htb EFAULT_RET
  simp only [Bool.eq_false_iff.mpr hap, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hacr : (act != 0#64 && !st.st.fs.mem.canRead act 32) = true
  · simp only [hacr, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hacr, Bool.false_eq_true, ↓reduceIte] at heval
  obtain ⟨hascr, has_ef_f, has_cr_f⟩ := base_readCheck_ok hag.1 halim hacr
  simp only [has_ef_f, has_cr_f, Bool.false_eq_true, ↓reduceIte]
  by_cases hsig : (signum.sle 0#32 || decide (signum.toNat > 64)) = true
  · simp only [hsig, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hsig, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hks : (act != 0#64 && (signum == LINUX_SIGKILL || signum == LINUX_SIGSTOP)) = true
  · simp only [hks, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact abortSig_ret_x0 hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hks, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hconc : (act != 0#64 && !allConcreteMemTags st.st.rm.memTags act 32) = true
  · simp only [hconc, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hconc, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hdflt : (!(act == 0#64 ||
      (st.st.fs.mem.read64 act == ({} : SigAction).handler &&
       (st.st.fs.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS) == ({} : SigAction).flags &&
       st.st.fs.mem.read64 (act + 16#64) == ({} : SigAction).restorer &&
       (st.st.fs.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK) == ({} : SigAction).mask))) = true
  · simp only [hdflt, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hdflt, Bool.false_eq_true, ↓reduceIte] at heval
  have hact_dflt : act ≠ 0#64 →
      s.mem.read64 act = ({} : SigAction).handler ∧
      s.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS = ({} : SigAction).flags ∧
      s.mem.read64 (act + 16#64) = ({} : SigAction).restorer ∧
      s.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK = ({} : SigAction).mask := by
    intro hne
    have h0f : (act == 0#64) = false := beq_eq_false_iff_ne.mpr hne
    have hct : allConcreteMemTags st.st.rm.memTags act 32 = true := by
      cases hc : allConcreteMemTags st.st.rm.memTags act 32
      · exfalso; exact hconc (by simp [bne_iff_ne.mpr hne, hc])
      · rfl
    have h := hascr hne
    have hr0 : st.st.fs.mem.read64 act = s.mem.read64 act := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        read64_sub_base_eq hag.1 h.2 h.1 hct (off := 0) (by omega)
    have hr8 := read64_sub_base_eq hag.1 h.2 h.1 hct (off := 8) (by omega)
    have hr16 := read64_sub_base_eq hag.1 h.2 h.1 hct (off := 16) (by omega)
    have hr24 := read64_sub_base_eq hag.1 h.2 h.1 hct (off := 24) (by omega)
    have hbt : (st.st.fs.mem.read64 act == ({} : SigAction).handler &&
        (st.st.fs.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS) == ({} : SigAction).flags &&
        st.st.fs.mem.read64 (act + 16#64) == ({} : SigAction).restorer &&
        (st.st.fs.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK) == ({} : SigAction).mask) = true := by
      cases hb : (st.st.fs.mem.read64 act == ({} : SigAction).handler &&
          (st.st.fs.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS) == ({} : SigAction).flags &&
          st.st.fs.mem.read64 (act + 16#64) == ({} : SigAction).restorer &&
          (st.st.fs.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK) == ({} : SigAction).mask)
      · exfalso; exact hdflt (by simp [h0f, hb])
      · rfl
    simp only [hr0, hr8, hr16, hr24, Bool.and_eq_true, beq_iff_eq] at hbt
    exact ⟨hbt.1.1.1, hbt.1.1.2, hbt.1.2, hbt.2⟩
  have hunmod_f : (act != 0#64 && s.mem.read64 act != SIG_DFL && s.mem.read64 act != SIG_IGN &&
      signum != LINUX_SIGSEGV && signum != LINUX_SIGBUS) = false := by
    by_cases h0 : act = 0#64 <;> first | (simp [h0]; done) | simp [(hact_dflt h0).1, SIG_DFL]
  simp only [hunmod_f, Bool.false_eq_true, ↓reduceIte]
  have hold_eq : s.getSigAction signum = {} := by
    have ha := hag.2.2.2
    simp [Arm64.CpuState.getSigAction, Arm64.CpuState.sigActions] at ha ⊢; simp [ha]
  set s1 : State :=
    if act == 0#64 then s
    else
      let handler := s.mem.read64 act
      let sAct := s.setSigAction signum
        { handler := handler, flags := s.mem.read64 (act + 8#64) &&& UAPI_SA_FLAGS,
          restorer := s.mem.read64 (act + 16#64),
          mask := s.mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
      if signum == LINUX_SIGABRT && handler == SIG_IGN then
        sAct.setSigPending (sAct.sigPending &&& ~~~Arm64.SIGABRT_MASK)
      else sAct
  have hs1_props : RelocAgrees st.st env s1 ∧ s1.mem = s.mem ∧ s1.sigMask = s.sigMask ∧
      s1.sigPending = s.sigPending ∧ s1.sigActions = fun _ => {} := by
    dsimp only [s1]
    by_cases h0 : act = 0#64
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact ⟨hag.1, trivial, trivial, trivial, hag.2.2.2⟩
    · have h0f : (act == 0#64) = false := beq_eq_false_iff_ne.mpr h0
      obtain ⟨hh, hf, hr, hm⟩ := hact_dflt h0
      have hign : (s.mem.read64 act == SIG_IGN) = false := by rw [hh]; rfl
      simp only [h0f, hign, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      refine ⟨relocAgrees_setSigAction hag.1 _ _, rfl, rfl, rfl, ?_⟩
      funext k; simp only [Arm64.CpuState.sigActions, Arm64.CpuState.setSigAction]
      split <;> first | (rw [hh, hf, hr, hm]) | exact congrFun hag.2.2.2 k
  obtain ⟨hs1_ag, hs1_mem, hs1_mask, hs1_pend, hs1_acts⟩ := hs1_props
  rw [hold_eq]
  exact base_writeOut_sound hs1_ag hclean htb hs1_mem
    (hag.2.1.trans hs1_mask.symm) (hag.2.2.1.trans hs1_pend.symm) hs1_acts
    (sigAction_toBytes_len {}) heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallSig
