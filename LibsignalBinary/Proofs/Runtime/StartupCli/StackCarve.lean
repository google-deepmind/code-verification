/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj

/-!
# Loader Stack Carving, `world_init_transparent_at`, & `argv`/`auxv` Extraction (`StartupCli.StackCarve`)

Carves `TransparentExecveStackLayout` from `ElfImage.loadState` without `arm64-semantics` edits,
establishing `world_init_transparent_at`, 7-byte padded `transparent_cstrPadded_at` (`0`
`ExecveInfoUnfold` hypotheses), `transparent_argv_pairs`, and `transparent_auxv_encode` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StackCarve

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessInputs AuxvValid ProcessOutcome alignUp16
  buildInitialStack initFsState
  argBytes argLimit ARG_MAX STK_LIM STACK_BASE_MIN TASK_SIZE)
open Carbon (Dfrac SepProp VaGranularity Entails fullStateWorldAt stateBaseWorldAt
  fullStateWorldAt_eq stateBaseWorldAt_eq memPool addrRangeDom memPool_range_rw
  StackBelow emp ptsTo ptsToU64 ptsTo_append ptsTo_persist ptsTo_uninit_of_full
  regsOwn tpidrOwn brkOwn physMem fdCredit vaSlotsAt vaSlotsAt_add
  sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn oracleOwn oracleIdxOwn
  stdinStream fdOwn stdioOutFdEntry stdoutStream stderrStream fsEntries
  countFreeDynamicFds countFreeDynamicFds_initFsState countFreeVaSlotsAt
  pers_dup affine_elim pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  bupd_bind bupd_frame_l bupd_frame_r bupd_mono bupd_sepConj)
open Carbon.Process (initMachineRegs platformCStringBytes execveStackBaseNat execveStackBase
  execveArgvPtr execveAuxvPtr memPool_split_at_bound memPool_carve_above memPool_range_split
  loadState_state_props loadState_vaSlots_and_sigAltStack_at loadState_sigActions
  loadState_sigMask_and_sigPending)
open VerifiedLibraries.MuslRust (encodeAuxvPairs lookupAuxvFirst)
open LibsignalBinary.Proofs.Runtime.Defs (cstrPaddedPtsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrFlatBytes cstrAddrsFrom
  transparentUpperRawLen transparentInfoLen transparentInfoBaseNat
  transparentRandomAddr transparentArgvStrBase transparentArgvAddrs
  transparentAuxvEntries transparentFixedAuxvEntries transparentTableWordCount
  transparentInitialSpNat transparentInitialSp transparentTableWords transparentInfoBytes
  transparentFrameBytes transparentArgvPairs ArgvCstrsOwn TransparentExecveStackLayout)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom (
  bv_toNat_ofNat_lt packCStringList_eq cstrFlatBytes_split_getElem
  length_transparentArgvAddrs length_transparentAuxvEntries
  length_flatMap_bytesLE8 length_transparentTableWords length_transparentInfoBytes
  length_transparentFrameBytes transparent_frame_budget transparent_nat_bounds
  transparentAuxvEntries_tag_ne_zero)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (
  ptsTo_mid valid_and_sp info_ptsTo argv_ptr_ptsTo auxv_entry_ptsTo auxv_null_ptsTo
  transparentInfoBytes_eq)

/-! ## 1. `buildInitialStack` & `loadState_transparent_stack_extract` -/

private theorem except_ite_err_ok {ε α : Type} {P : Prop} [Decidable P]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if P then Except.error msg else k) = Except.ok v) :
    ¬ P ∧ k = Except.ok v := by
  split at h
  · cases h
  · rename_i hnp; exact ⟨hnp, h⟩

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok x => simp [hm, bind, Except.bind] at h; exact ⟨x, rfl, h⟩

private theorem bv_sub_toNat_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt; rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_toNat_of_lt {a b : BitVec 64} (hlt : a.toNat < b.toNat) :
    (a - b).toNat = 2 ^ 64 + a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt; rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + a.toNat - b.toNat := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

private theorem findSome_append_of_none {α β : Type} (xs ys : List α) (f : α → Option β)
    (hnone : ∀ x ∈ xs, f x = none) :
    (xs ++ ys).findSome? f = ys.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [hnone x (List.mem_cons_self ..), ih fun y hy => hnone y (List.mem_cons_of_mem x hy)]

theorem buildInitialStack_transparent_eq_ok {img : ElfImage} {inputs : ProcessInputs}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ execveStackBaseNat inputs) :
    buildInitialStack img inputs =
      .ok (transparentInitialSp inputs,
        { start := transparentInitialSp inputs
          perm  := Perm.rw
          bytes := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }) := by
  rcases hvalid with ⟨hargs, ⟨hauxv, hstk⟩, hfs⟩
  have hbud := transparent_frame_budget ⟨hargs, ⟨hauxv, hstk⟩, hfs⟩
  have hrand : (inputs.init.auxv.randomBytes.length != 16) = false := by rw [hauxv.random16]; rfl
  have hargv_nul : inputs.argv.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]; intro s hs
    cases hc : s.contains 0#8
    · simp
    · exact False.elim (hargs.no_nul.1 s hs (List.contains_iff_mem.mp hc))
  have henvp_nul : inputs.envp.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]; intro s hs
    cases hc : s.contains 0#8
    · simp
    · exact False.elim (hargs.no_nul.2.1 s hs (List.contains_iff_mem.mp hc))
  have hexec_nul : inputs.execfn.contains 0#8 = false := by
    cases hc : inputs.execfn.contains 0#8
    · rfl
    · exact False.elim (hargs.no_nul.2.2 (List.contains_iff_mem.mp hc))
  have hstk_nz : inputs.init.stackSize ≠ 0 := by have := hstk.size_floor; unfold STK_LIM at this; omega
  have hpage : (inputs.init.stackTop.toNat % Obj.pageSize != 0 ||
      inputs.init.stackSize == 0 || inputs.init.stackSize % Obj.pageSize != 0) = false := by
    rw [hstk.top_aligned.1, hstk.size_aligned.1]; simp [hstk_nz]
  have hunder : ¬ (inputs.init.stackSize > inputs.init.stackTop.toNat) := by
    have := hstk.size_aligned.2; omega
  have hbrk_not : ¬ (img.brkStart.toNat > inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    unfold execveStackBaseNat at hbrk; omega
  have hinfo_le : ¬ (transparentInfoLen inputs > inputs.init.stackSize) := by omega
  have htot_le :
      ¬ ((transparentTableWords inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
          (Obj.bytesLE 8)).length + (transparentInfoBytes inputs).length >
        inputs.init.stackSize := by
    rw [length_flatMap_bytesLE8, length_transparentTableWords, length_transparentInfoBytes hauxv.random16]
    omega
  unfold buildInitialStack; dsimp only
  simp only [hrand, hargv_nul, henvp_nul, hexec_nul, hpage, hunder, hbrk_not,
    Bool.false_eq_true, ↓reduceIte]
  change (if transparentInfoLen inputs > inputs.init.stackSize then
      Except.error "buildInitialStack: argv/envp strings exceed stackSize"
    else
      if ((transparentTableWords inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
            (Obj.bytesLE 8)).length + (transparentInfoBytes inputs).length >
          inputs.init.stackSize then
        Except.error "buildInitialStack: initial stack frame exceeds stackSize"
      else
        Pure.pure (BitVec.ofNat 64 (transparentInfoBaseNat inputs -
            ((transparentTableWords inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
              (Obj.bytesLE 8)).length),
          ({ start := BitVec.ofNat 64 (transparentInfoBaseNat inputs -
              ((transparentTableWords inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
                (Obj.bytesLE 8)).length)
             perm  := Perm.rw
             bytes := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry } : Snapshot.Region))) = _
  simp only [hinfo_le, htot_le, ↓reduceIte, Pure.pure]
  have hsp_eq :
      transparentInfoBaseNat inputs -
        ((transparentTableWords inputs img.phdrVaddr img.phent img.phnum img.entry).flatMap
          (Obj.bytesLE 8)).length = transparentInitialSpNat inputs := by
    rw [length_flatMap_bytesLE8, length_transparentTableWords]; rfl
  rw [hsp_eq]; rfl

theorem loadState_transparent_sp {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := transparentInitialSp inputs
        perm  := Perm.rw
        bytes := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧
    s0.sp = transparentInitialSp inputs ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hb := transparent_nat_bounds hvalid
  have hbld_ok := buildInitialStack_transparent_eq_ok (img := img) hvalid (by omega)
  unfold ElfImage.loadState at hload; dsimp only at hload
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  rw [hbld_ok] at hbld; injection hbld with hpair; injection hpair with hsp hreg
  subst hsp hreg; injection hok with hs0; subst hs0
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  exact ⟨hnwf, rfl, rfl⟩

private theorem loadCellAt_above_brk {img : ElfImage} (ys : List Snapshot.Region) {a : BitVec 64}
    (hwf : img.WellFormed = true) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (ha : STACK_BASE_MIN ≤ a.toNat) :
    Snapshot.loadCellAt (img.segments ++ ys) a = Snapshot.loadCellAt ys a := by
  unfold ElfImage.WellFormed at hwf
  simp only [Bool.and_eq_true, and_assoc] at hwf
  rcases hwf with ⟨_, _, _, _, _, hall_seg⟩
  unfold Snapshot.loadCellAt; apply findSome_append_of_none
  intro r hr
  have hr_le : r.start.toNat + r.bytes.length ≤ img.brkStart.toNat :=
    of_decide_eq_true (List.all_eq_true.mp hall_seg r hr)
  have hsub : (a - r.start).toNat = a.toNat - r.start.toNat := bv_sub_toNat_of_le (by omega)
  have hnlt : ¬ ((a - r.start).toNat < r.bytes.length) := by omega
  simp only [hnlt, ↓reduceDIte]

/-- Carve `StackBelow` and `TransparentExecveStackLayout` from the upper `memPool` of `loadState`. -/
theorem loadState_transparent_stack_extract {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            TransparentExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, hsp, hmem⟩ := loadState_transparent_sp hvalid hbrk hload
  have hb := transparent_nat_bounds hvalid
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  let cap := (transparentInitialSp inputs).toNat - execveStackBaseNat inputs
  let frame := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry
  let stackRegion : Snapshot.Region :=
    { start := transparentInitialSp inputs, perm := Perm.rw, bytes := frame }
  let baseMem : Memory := ⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
  have hmem' : s0.mem = baseMem.mapZero (execveStackBase inputs) inputs.init.stackSize := hmem
  have hframe_len : frame.length = 8 * transparentTableWordCount inputs + transparentInfoLen inputs :=
    length_transparentFrameBytes _ _ _ _ hvalid.2.1.1.random16
  have hcap_def : cap = transparentInitialSpNat inputs - execveStackBaseNat inputs := by
    dsimp only [cap]; rw [hb.2.2.2.2.2.2.1]
  have hcap_add : cap + frame.length = inputs.init.stackSize := by omega
  have hbase_add_cap : execveStackBase inputs + BitVec.ofNat 64 cap = transparentInitialSp inputs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
      bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsp_sub_cap : transparentInitialSp inputs - BitVec.ofNat 64 cap = execveStackBase inputs := by
    rw [← hbase_add_cap, BitVec.add_sub_cancel]
  have hlow_rw' :
      memPool s0.mem (addrRangeDom (execveStackBase inputs) (List.replicate cap (0#8)).length) =
        ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8) := by
    apply memPool_range_rw s0.mem (execveStackBase inputs) (List.replicate cap 0#8)
      (by rw [List.length_replicate]; omega)
    intro i hi; rw [List.length_replicate] at hi
    let a := execveStackBase inputs + BitVec.ofNat 64 i
    have ha_nat : a.toNat = execveStackBaseNat inputs + i := by
      dsimp only [a]
      rw [BitVec.toNat_add, hb.2.2.2.2.2.2.2.1, bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbase_cell : baseMem.cells a = none := by
      show Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = none
      rw [loadCellAt_above_brk [stackRegion] hwf hbrk (by omega)]
      unfold Snapshot.loadCellAt
      have htask : TASK_SIZE = 2 ^ 48 := rfl
      have hlt_sp : a.toNat < stackRegion.start.toNat := by
        show a.toNat < (transparentInitialSp inputs).toNat; omega
      have hwrap := bv_sub_toNat_of_lt hlt_sp
      have hnlt : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
        dsimp only [stackRegion] at hwrap ⊢
        rw [hwrap, hb.2.2.2.2.2.2.1]; omega
      simp only [List.findSome?_cons, List.findSome?_nil, hnlt, ↓reduceDIte]
    have hbase_unmap : (baseMem.perm a).mapped = false := by simp [Mem.perm, hbase_cell, Option.mapped]
    have ha_off : decide ((a - execveStackBase inputs).toNat < inputs.init.stackSize) = true := by
      have hsub : a - execveStackBase inputs = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub, bv_toNat_ofNat_lt (by omega)]; exact decide_eq_true (by omega)
    have hs0_cell : s0.mem.cells a = some (some (Perm.rw, {}), 0#8) := by
      rw [hmem']; dsimp only [Mem.mapZero]; rw [ha_off, hbase_unmap]; rfl
    show s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = (List.replicate cap (0#8))[i]'(by rw [List.length_replicate]; exact hi)
    simp [Mem.perm, Mem.isLazyFree, Mem.read8, hs0_cell]
  have hlow_rw : memPool s0.mem (addrRangeDom (execveStackBase inputs) cap) =
      ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8) := by
    simpa only [List.length_replicate] using hlow_rw'
  have hhigh_rw : memPool s0.mem (addrRangeDom (transparentInitialSp inputs) frame.length) =
      ptsTo (transparentInitialSp inputs) .full frame := by
    apply memPool_range_rw s0.mem (transparentInitialSp inputs) frame (by omega)
    intro i hi
    let a := transparentInitialSp inputs + BitVec.ofNat 64 i
    have ha_nat : a.toNat = transparentInitialSpNat inputs + i := by
      dsimp only [a]
      rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbase_cell : baseMem.cells a = some (some (Perm.rw, {}), frame[i]'hi) := by
      show Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = _
      rw [loadCellAt_above_brk [stackRegion] hwf hbrk (by omega)]
      unfold Snapshot.loadCellAt; rw [List.findSome?_cons, List.findSome?_nil]
      dsimp only [stackRegion]
      have hsub : a - transparentInitialSp inputs = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hi_nat : (a - transparentInitialSp inputs).toNat = i := by
        rw [hsub, bv_toNat_ofNat_lt (by omega)]
      simp only [hi_nat, hi, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
    have hbase_map : (baseMem.perm a).mapped = true := by simp [Mem.perm, hbase_cell, Option.mapped]
    have hs0_cell : s0.mem.cells a = some (some (Perm.rw, {}), frame[i]'hi) := by
      rw [hmem']; dsimp only [Mem.mapZero]; rw [hbase_map, Bool.not_true, Bool.and_false]
      exact hbase_cell
    show s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false ∧ s0.mem.read8 a = frame[i]'hi
    simp [Mem.perm, Mem.isLazyFree, Mem.read8, hs0_cell]
  have hcarve := memPool_carve_above (m := s0.mem) (lo := STACK_BASE_MIN)
    (base := execveStackBase inputs) (len := inputs.init.stackSize)
    (by rw [hb.2.2.2.2.2.2.2.1]; exact hb.1) (by rw [hb.2.2.2.2.2.2.2.1]; omega)
  refine Entails.trans hcarve ?_
  rw [← hcap_add,
    memPool_range_split s0.mem (execveStackBase inputs) (n1 := cap) (n2 := frame.length) (by omega),
    hbase_add_cap, hlow_rw, hhigh_rw]
  have h1 : ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8) ⊢
      |==> StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono ?_)
    have hcap_eq : s0.sp.toNat - execveStackBaseNat inputs = cap := by rw [hsp]
    rw [List.length_replicate, hcap_eq, hsp, ← hsp_sub_cap]
    exact pure_sepConj_intro_left (by omega) Entails.rfl
  have h2 : ptsTo (transparentInitialSp inputs) .full frame ⊢
      |==> TransparentExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry := by
    refine Entails.trans (ptsTo_persist _ _ _) (bupd_mono ?_)
    unfold TransparentExecveStackLayout; rw [hsp]
    exact pure_sepConj_intro_left ⟨hvalid, rfl⟩ Entails.rfl
  exact Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

/-- Unpack `fullStateWorldAt g s0` with `TransparentExecveStackLayout` and carved static image. -/
theorem world_init_transparent_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hvalid : inputs.Valid)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            TransparentExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  obtain ⟨_, _, _, _, _, _, _, hmregs, _, htp, hbrks, hbrke, hpm, hfs, htr⟩ :=
    loadState_state_props hvalid hbrk hload
  obtain ⟨hvas, hsas⟩ := loadState_vaSlots_and_sigAltStack_at g hvalid hbrk hload
  have hsa := loadState_sigActions hload
  obtain ⟨hsm, hspnd⟩ := loadState_sigMask_and_sigPending hload
  have hstk := loadState_transparent_stack_extract hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hstk
  have hstdin : s0.fs.stdin = inputs.stdin := by rw [hfs]; rfl
  have hfdc : countFreeDynamicFds s0.fs = FsState.maxOpenFds - 3 := by
    rw [hfs]; exact countFreeDynamicFds_initFsState inputs
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.trace = [] := by rw [htr]; rfl
  have hent : s0.fs.entries = (initFsState inputs).entries := by rw [hfs]
  have hva_split : vaSlotsAt g (countFreeVaSlotsAt g s0.mem) =
      (vaSlotsAt g g.initSupply ∗ vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply)) := by
    conv => lhs; rw [show countFreeVaSlotsAt g s0.mem =
      g.initSupply + (countFreeVaSlotsAt g s0.mem - g.initSupply) by omega]
    exact vaSlotsAt_add g g.initSupply (countFreeVaSlotsAt g s0.mem - g.initSupply)
  rw [fullStateWorldAt_eq, stateBaseWorldAt_eq, hstdin, hmregs, htp, hbrks, hbrke, hpm, hfdc,
      hva_split, hsa, hsas, hsm, hspnd, hout, herr, hent,
      memPool_split_at_bound s0.mem STACK_BASE_MIN]
  let Wkeep : SepProp :=
    regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full 0#64 ∗ brkOwn img.brkStart img.brkStart ∗
    physMem inputs.init.physMemAvail ∗ fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt g g.initSupply ∗
    sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
    stdinStream inputs.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
    stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries
  have hdrop :
      (stdinStream inputs.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
        regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full 0#64 ∗ brkOwn img.brkStart img.brkStart ∗
        physMem inputs.init.physMemAvail ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        (vaSlotsAt g g.initSupply ∗ vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply)) ∗
        sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
        oracleOwn .full s0.oracle ∗ oracleIdxOwn s0.oracleIdx ∗
        stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries ∗
        (memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
          memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) ⊢
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
        memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ∗ Wkeep := by
    dsimp only [Wkeep]; sep_cancel
  refine Entails.trans hdrop (Entails.trans (sepConj_mono hcarve (sepConj_mono_left Wkeep hstk)) ?_)
  refine Entails.trans (bupd_frame_r _ _) (bupd_bind ?_)
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_r _ Wkeep)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  dsimp only [Wkeep]; sep_perm

/-! ## 2. Transparent `cstrPaddedPtsTo`, `transparent_argv_pairs`, & `transparent_auxv_encode` -/

theorem transparent_argvAddrs_eq (inputs : ProcessInputs) :
    transparentArgvAddrs inputs =
      cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv := by
  unfold transparentArgvAddrs; rw [packCStringList_eq]

theorem transparent_argv_pairs (inputs : ProcessInputs) :
    transparentArgvPairs inputs =
      ((cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv).zip inputs.argv).drop 1 := by
  unfold transparentArgvPairs; rw [transparent_argvAddrs_eq]

theorem transparent_argvPairs_length (inputs : ProcessInputs) :
    (transparentArgvPairs inputs).length = inputs.argv.length - 1 := by
  unfold transparentArgvPairs; simp [length_transparentArgvAddrs]

theorem transparent_argvPtr_tail_bound {inputs : ProcessInputs} (hv : inputs.Valid) :
    (execveArgvPtr (transparentInitialSp inputs) + 8#64).toNat +
      8 * (transparentArgvPairs inputs).length ≤ 2 ^ 64 := by
  have hb := transparent_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_le_top : transparentInitialSpNat inputs ≤ inputs.init.stackTop.toNat := by
    have h1 := hb.2.2.2.2.1; have h2 := hb.2.2.2.2.2.1; omega
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have htot := hv.1.total
  have harg_le : 8 * (inputs.argv.length + inputs.envp.length) ≤ 6291456 := by
    unfold argBytes argLimit ARG_MAX STK_LIM at htot
    simp only [Nat.max_def, Nat.min_def] at htot; repeat (split at htot <;> try omega)
  have hp_len := transparent_argvPairs_length inputs
  unfold execveArgvPtr
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      BitVec.toNat_add, hb.2.2.2.2.2.2.1, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), hp_len]
  omega

/-- Extract `ptsToU64` + 7-byte padded `cstrPaddedPtsTo` for `argv[j]` with zero unfolding axioms. -/
theorem transparent_cstrPadded_at {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.argv.length) :
    let argPtr := (transparentArgvAddrs inputs)[j]'(by rw [length_transparentArgvAddrs]; exact hj)
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ pad : List (BitVec 8),
        ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * j)) .discarded argPtr ∗
        cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad := by
  intro argPtr
  let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
  refine Entails.trans (Entails.trans hdup (sepConj_mono_left E valid_and_sp)) ?_
  refine pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  have hb := transparent_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hinfo_eq_top : transparentInfoBaseNat inputs + transparentInfoLen inputs = inputs.init.stackTop.toNat :=
    hb.2.2.2.2.2.1
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have hrand_nat : (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs := hb.2.2.2.2.2.2.2.2
  have hbase_pos : 0 < transparentInfoBaseNat inputs := by
    have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
    have h1 := hb.1; have h2 := hb.2.2.2.1; have h3 := hb.2.2.2.2.1; omega
  have hptr := argv_ptr_ptsTo (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hj
  let raw := transparentUpperRawLen inputs
  let infoPad := alignUp16 raw - raw
  let strBase := transparentArgvStrBase inputs
  obtain ⟨pre, post, hflat, haddr_rel, _⟩ := cstrFlatBytes_split_getElem strBase 0 inputs.argv hj
  let tailAll := post ++ cstrFlatBytes inputs.envp ++ (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8
  let pad7 := tailAll.take 7
  have htail_ge7 : 7 ≤ tailAll.length := by
    dsimp only [tailAll]; simp only [List.length_append, List.length_replicate]; omega
  have hpad7_len : pad7.length = 7 := List.length_take_of_le htail_ge7
  have hinfo_eq :
      transparentInfoBytes inputs =
        (inputs.init.auxv.randomBytes ++ List.replicate infoPad 0#8 ++ platformCStringBytes ++ pre) ++
          (inputs.argv[j] ++ [0#8] ++ pad7) ++ (tailAll.drop 7) := by
    have h0 := transparentInfoBytes_eq inputs; dsimp only [raw, infoPad] at h0 ⊢
    have htd : tailAll = pad7 ++ tailAll.drop 7 := (List.take_append_drop 7 tailAll).symm
    rw [h0, hflat]; dsimp only [tailAll, pad7] at htd ⊢
    simp only [List.append_assoc] at htd ⊢; conv => lhs; rw [htd]
  have hinfo_len : (transparentInfoBytes inputs).length ≤ 2 ^ 64 := by
    rw [length_transparentInfoBytes hv.2.1.1.random16]; omega
  let preAll := inputs.init.auxv.randomBytes ++ List.replicate infoPad 0#8 ++ platformCStringBytes ++ pre
  have hpre_len : preAll.length = ((16 + infoPad) + 8) + pre.length := by
    dsimp only [preAll]; simp [hv.2.1.1.random16, platformCStringBytes]; omega
  have hstrBase_eq : strBase = transparentRandomAddr inputs + BitVec.ofNat 64 ((16 + infoPad) + 8) := by
    dsimp only [strBase, raw, infoPad]
    unfold transparentArgvStrBase LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentPlatformAddr
    rw [BitVec.add_assoc]; congr 1
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hargPtr_eq : argPtr = transparentRandomAddr inputs + BitVec.ofNat 64 preAll.length := by
    have hget : argPtr = strBase + BitVec.ofNat 64 pre.length := by
      dsimp only [argPtr]
      simp only [transparent_argvAddrs_eq, Nat.zero_add] at haddr_rel ⊢
      exact haddr_rel
    rw [hget, hstrBase_eq, hpre_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  have htot_len_le : preAll.length + (inputs.argv[j].length + 1 + pad7.length) ≤ transparentInfoLen inputs := by
    have h1 : (transparentInfoBytes inputs).length = transparentInfoLen inputs :=
      length_transparentInfoBytes hv.2.1.1.random16
    rw [hinfo_eq] at h1; dsimp only [preAll] at h1 ⊢
    simp only [List.length_append, List.length_singleton] at h1 ⊢; omega
  have harg_nat : argPtr.toNat = transparentInfoBaseNat inputs + preAll.length := by
    rw [hargPtr_eq, BitVec.toNat_add, hrand_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have harg_nz : argPtr ≠ 0#64 := by
    intro hz; have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_ofNat] at this; omega
  have hnn : (0#8 : BitVec 8) ∉ inputs.argv[j] := hv.1.no_nul.1 _ (List.getElem_mem hj)
  have hcstr : E ⊢ cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad7 := by
    unfold cstrPaddedPtsTo
    refine pure_sepConj_intro_left ⟨harg_nz, hnn, by omega, by omega⟩ ?_
    rw [hargPtr_eq]
    exact Entails.trans
      (info_ptsTo (sp := sp) (inputs := inputs)
        (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr))
      (ptsTo_mid (transparentRandomAddr inputs) .discarded hinfo_eq hinfo_len)
  exact Entails.trans (Entails.trans hdup (sepConj_mono hptr hcstr))
    (sepExists_intro
      (fun pad => ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * j)) .discarded argPtr ∗
        cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad) pad7)

private theorem transparent_argvCstrsOwn_drop {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ∀ rem ≤ inputs.argv.length,
      let fullPairs := (transparentArgvAddrs inputs).zip inputs.argv
      let k := inputs.argv.length - rem
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        ArgvCstrsOwn (execveArgvPtr sp + BitVec.ofNat 64 (8 * k)) (fullPairs.drop k) := by
  intro rem; induction rem with
  | zero =>
    intro _ fullPairs k
    have hlen_z : fullPairs.length = inputs.argv.length := by
      dsimp only [fullPairs]; simp [length_transparentArgvAddrs]
    have hk_eq : k = fullPairs.length := by dsimp only [k]; omega
    rw [hk_eq, List.drop_length]; unfold ArgvCstrsOwn; exact affine_elim _
  | succ rem ih =>
    intro hle fullPairs k
    have hlen_z : fullPairs.length = inputs.argv.length := by
      dsimp only [fullPairs]; simp [length_transparentArgvAddrs]
    have hk_lt_a : k < inputs.argv.length := by dsimp only [k]; omega
    have hk_lt : k < fullPairs.length := by omega
    have hk1 : inputs.argv.length - rem = k + 1 := by dsimp only [k]; omega
    rw [List.drop_eq_getElem_cons hk_lt]
    have hget_z : fullPairs[k]'hk_lt =
        ((transparentArgvAddrs inputs)[k]'(by rw [length_transparentArgvAddrs]; exact hk_lt_a), inputs.argv[k]) := by
      dsimp only [fullPairs]; exact List.getElem_zip
    rw [hget_z]; unfold ArgvCstrsOwn
    let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
    have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    have hhead := transparent_cstrPadded_at (sp := sp) (phdrAddr := phdrAddr)
      (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hk_lt_a
    have htail := ih (by omega); dsimp only at htail
    have hadd8 : (execveArgvPtr sp + BitVec.ofNat 64 (8 * k)) + 8#64 =
        execveArgvPtr sp + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [hk1] at htail; rw [hadd8]; exact Entails.trans hdup (sepConj_mono hhead htail)

theorem transparent_argvCstrsOwn {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ArgvCstrsOwn (execveArgvPtr sp + 8#64) (transparentArgvPairs inputs) := by
  have hpos : 1 ≤ inputs.argv.length := List.length_pos_iff.mpr hv.1.argc_pos
  have h := transparent_argvCstrsOwn_drop (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    (inputs.argv.length - 1) (by omega)
  dsimp only at h
  have hk1 : inputs.argv.length - (inputs.argv.length - 1) = 1 := by omega
  rw [hk1, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h; exact h

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [encodeAuxvPairs, List.length_append, List.length_cons]
    have hk : (leBytes64 k).length = 8 := rfl
    have hv : (leBytes64 v).length = 8 := rfl
    rw [hk, hv, ih]; omega

private theorem transparent_auxv_encode_drop {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hmax : (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length ≤ 24) :
    ∀ rem ≤ (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length,
      let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
      let k := pairs.length - rem
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (encodeAuxvPairs (pairs.drop k)) := by
  intro rem; induction rem with
  | zero =>
    intro _ pairs k
    have hk_eq : k = pairs.length := Nat.sub_zero _
    rw [hk_eq, List.drop_length]
    have hnull := auxv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    dsimp only at hnull; refine Entails.trans hnull ?_
    unfold encodeAuxvPairs ptsToU64
    have hadd : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length)) + 8#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * pairs.length + 8) := by
      rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add (16 * pairs.length) 8).symm
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    dsimp only [pairs] at hadd ⊢
    change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
    rw [hadd]; exact Entails.rfl
  | succ rem ih =>
    intro hle pairs k
    have hk_lt : k < pairs.length := by dsimp only [k, pairs] at hle ⊢; omega
    have hk1 : pairs.length - rem = k + 1 := by dsimp only [k, pairs] at hle ⊢; omega
    rw [List.drop_eq_getElem_cons hk_lt]
    rcases hp : pairs[k] with ⟨t, v⟩
    have hentry := auxv_entry_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hk_lt
    dsimp only at hentry; rw [hp] at hentry
    have hpair :
        (ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded t ∗
          ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded v) ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (leBytes64 t ++ leBytes64 v) := by
      unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
      have hadd8 : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) + 8#64 =
          execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add (16 * k) 8).symm
      change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
      rw [hadd8]; exact Entails.rfl
    have hih := ih (by omega); dsimp only at hih; rw [hk1] at hih
    let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
    have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    refine Entails.trans hdup (Entails.trans (sepConj_mono (Entails.trans hentry hpair) hih) ?_)
    have henc_cons : encodeAuxvPairs ((t, v) :: pairs.drop (k + 1)) =
        (leBytes64 t ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (k + 1)) := rfl
    rw [henc_cons]
    have hlen_tail :
        (leBytes64 t ++ leBytes64 v).length + (encodeAuxvPairs (pairs.drop (k + 1))).length ≤ 2 ^ 64 := by
      rw [encodeAuxvPairs_length, List.length_drop]
      have h16 : (leBytes64 t ++ leBytes64 v).length = 16 := rfl
      rw [h16]; dsimp only [pairs]; omega
    rw [ptsTo_append hlen_tail]
    have h16 : BitVec.ofNat 64 (leBytes64 t ++ leBytes64 v).length = 16#64 := rfl
    have hadd16 : (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) + 16#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h16, hadd16]; dsimp only [pairs]; exact Entails.rfl

/-- Extract encoded `(tag, val)` auxiliary vector `encodeAuxvPairs (transparentAuxvEntries ...)`. -/
theorem transparent_auxv_encode {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveAuxvPtr sp inputs) .discarded
        (encodeAuxvPairs (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr)) := by
  have hlen : (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length ≤ 24 := by
    rw [length_transparentAuxvEntries]; have hex := hv.2.1.1.extra_le; omega
  have h := transparent_auxv_encode_drop (sp := sp) (phdrAddr := phdrAddr)
    (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hlen
    (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length (Nat.le_refl _)
  dsimp only at h; simpa [Nat.sub_self] using h

/-- `AT_HWCAP` (`16#64`), `AT_RANDOM` (`25#64`), `AT_SECURE` (`23#64`), and `MallocngLibcAuxvCtx`
    bounds for `transparentAuxvEntries`. -/
theorem transparent_auxv_props {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    let sp := transparentInitialSp inputs
    let auxvPtr := execveAuxvPtr sp inputs
    let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
    (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (∀ p ∈ pairs, p.1 = 25#64 → p.2 = transparentRandomAddr inputs) ∧
    lookupAuxvFirst pairs 16#64 = inputs.init.auxv.hwcap ∧
    lookupAuxvFirst pairs 25#64 = transparentRandomAddr inputs ∧
    lookupAuxvFirst pairs 23#64 = 0#64 ∧
    auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    inputs.init.auxv.randomBytes.length = 16 ∧
    (transparentRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by
  intro sp auxvPtr pairs
  have hauxv : AuxvValid inputs.init.auxv := hv.2.1.1
  have hnz := transparentAuxvEntries_tag_ne_zero phdrAddr phent phnum entryAddr hauxv
  have hrand : ∀ p ∈ pairs, p.1 = 25#64 → p.2 = transparentRandomAddr inputs := by
    intro p hp ht; rcases List.mem_append.mp hp with hfix | hext
    · unfold transparentFixedAuxvEntries Arm64.Process.AuxvTag.phdr Arm64.Process.AuxvTag.phent
        Arm64.Process.AuxvTag.phnum Arm64.Process.AuxvTag.pagesz Arm64.Process.AuxvTag.base
        Arm64.Process.AuxvTag.flags Arm64.Process.AuxvTag.entry Arm64.Process.AuxvTag.uid
        Arm64.Process.AuxvTag.euid Arm64.Process.AuxvTag.gid Arm64.Process.AuxvTag.egid
        Arm64.Process.AuxvTag.platform Arm64.Process.AuxvTag.hwcap Arm64.Process.AuxvTag.clktck
        Arm64.Process.AuxvTag.secure Arm64.Process.AuxvTag.random Arm64.Process.AuxvTag.hwcap2
        Arm64.Process.AuxvTag.execfn at hfix
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases ht
    · exfalso
      exact (hauxv.extra_fresh.2 p hext).1
        (ht ▸ (by decide : (25#64 : BitVec 64) ∈ Arm64.Process.AuxvTag.fixedTags))
  have hsec_eq : lookupAuxvFirst pairs 23#64 = 0#64 := hauxv.nonsecure
  have hb := transparent_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_le_top : transparentInitialSpNat inputs ≤ inputs.init.stackTop.toNat := by
    have h1 := hb.2.2.2.2.1; have h2 := hb.2.2.2.2.2.1; omega
  have hinfo_le_top : transparentInfoBaseNat inputs ≤ inputs.init.stackTop.toNat := by
    have h2 := hb.2.2.2.2.2.1; omega
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have htot := hv.1.total
  have harg_le : 8 * (inputs.argv.length + inputs.envp.length) ≤ 6291456 := by
    unfold argBytes argLimit ARG_MAX STK_LIM at htot
    simp only [Nat.max_def, Nat.min_def] at htot; repeat (split at htot <;> try omega)
  have hp_len : pairs.length = 18 + inputs.init.auxv.extra.length :=
    length_transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
  have hextra_le : inputs.init.auxv.extra.length ≤ 6 := hauxv.extra_le
  have hoff_lt : 8 * (inputs.argv.length + inputs.envp.length + 3) < 2 ^ 64 := by omega
  have hauxv_nat : auxvPtr.toNat =
      transparentInitialSpNat inputs + 8 * (inputs.argv.length + inputs.envp.length + 3) := by
    dsimp only [auxvPtr, sp, execveAuxvPtr]
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hrand_nat : (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs := hb.2.2.2.2.2.2.2.2
  exact ⟨hnz, hrand, rfl, rfl, hsec_eq, by omega, hauxv.random16, by omega⟩

end LibsignalBinary.Proofs.Runtime.StartupCli.StackCarve
