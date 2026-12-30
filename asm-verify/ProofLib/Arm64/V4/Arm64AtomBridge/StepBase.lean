/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.StepBase`

Internal shared step-simulation, base-shift invariance, `FsCompat`, relocation, and `NoTpidr` lifting lemmas.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

public section

theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl

theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl

theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl

theorem v4_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl

theorem v4_ptsToUninit (a : BitVec 64) (n : Nat) :
    arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n := rfl

theorem v4_bupd (P : SepProp) : arm64V4Arch.logic.bupd P = (|==> P) := rfl

theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = (∃ₛ x, Φ x) := rfl

theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl

theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl

theorem v4_sepOr (P Q : SepProp) : arm64V4Arch.logic.sepOr P Q = (P ∨ₛ Q) := rfl

theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = (□ P) := rfl

theorem v4_entails (P Q : SepProp) : arm64V4Arch.logic.Entails P Q = (P ⊢ Q) := rfl

theorem v4Opt_sepConj (b : Bool) (P Q : SepProp) :
    (arm64V4ArchOpt b).logic.sepConj P Q = (P ∗ Q) := by
  cases b <;> rfl

theorem v4Opt_pure (b : Bool) (φ : Prop) :
    (arm64V4ArchOpt b).logic.pure φ = ⌜φ⌝ := by
  cases b <;> rfl

end -- public section

private theorem findArm64MemExtInsnSplitAux_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st st' : Arm64StepState) (revPref rest ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rest = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ rest := by
  induction rest generalizing revPref with
  | nil =>
      unfold findArm64MemExtInsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
  | cons op more ih =>
      unfold findArm64MemExtInsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          rcases ih (op :: revPref) h with ⟨hc, happ⟩
          exact ⟨hc, by simpa [List.reverse_cons, List.append_assoc] using happ⟩

public section

theorem findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops1 ++ ops2 = ops :=
  findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st' [] ops ops1 ops2 h

theorem stripArm64OpsPrefix_sound :
    ∀ {pref ops rest : List Op},
      stripArm64OpsPrefix pref ops = some rest → ops = pref ++ rest
  | [], ops, rest, h => by simp [stripArm64OpsPrefix] at h; exact h
  | e :: es, [], _, h => by simp [stripArm64OpsPrefix] at h
  | e :: es, o :: os, rest, h => by
      simp only [stripArm64OpsPrefix] at h
      split at h
      · rename_i heq
        rw [arm64OpEq_iff] at heq; subst heq
        exact congrArg (e :: ·) (stripArm64OpsPrefix_sound h)
      · cases h

end -- public section

private theorem findArm64StxrInsnSplitAux_sound (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) :
    ∀ (revPref ops ops1 ops2 : List Op),
      findArm64StxrInsnSplitAux cc insn st revPref ops = some (st', ops1, ops2) →
      checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ ops := by
  intro revPref ops
  induction ops generalizing revPref with
  | nil =>
      intro ops1 ops2 h
      simp only [findArm64StxrInsnSplitAux] at h
      cases hChk : checkArm64StxrInsn .erased cc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, by simp⟩
  | cons op more ih =>
      intro ops1 ops2 h
      simp only [findArm64StxrInsnSplitAux] at h
      cases hChk : checkArm64StxrInsn .erased cc insn st revPref.reverse with
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          rcases ih (op :: revPref) ops1 ops2 h with ⟨hc, happ⟩
          exact ⟨hc, by simpa [List.reverse_cons, List.append_assoc] using happ⟩

public section

theorem findArm64StxrInsnSplit_sound (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64StxrInsnSplit cc insn st ops = some (st', ops1, ops2)) :
    checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops := by
  unfold findArm64StxrInsnSplit at h
  cases insn with
  | stxr _ _ _ _ _ =>
      exact findArm64StxrInsnSplitAux_sound cc _ st st' [] ops ops1 ops2 h
  | _ => cases h

theorem l1RetRel_extract_frame {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {R : SepProp} {P : List Val → SepProp} {pc' : BitVec 64} :
    L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (fun vs => R ∗ P vs) pc' ⊢
      (R ∗ L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs P pc') := by
  simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure, v4_emp]
  apply sepExists_elim; intro sRet
  apply sepExists_elim; intro retVals
  apply sepExists_elim; intro trRet
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ sRet)
  refine Entails.trans ?_ (sepExists_intro _ retVals)
  refine Entails.trans ?_ (sepExists_intro _ trRet)
  sep_perm

end -- public section

private theorem l1ExitRel_extract_frame {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {R : SepProp} {post tailPost : List Val → SepProp} {pc' : BitVec 64} :
    L1ExitRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs) pc' ⊢
      (R ∗ L1ExitRel (arm64L0MachineOpt useTpidr) lm cfg cc fs post tailPost pc') := by
  simp only [L1ExitRel, L1TailRel, v4_sepOr]
  exact sepOr_elim
    (Entails.trans l1RetRel_extract_frame (sepConj_mono_right _ (sepOr_intro_left _ _)))
    (Entails.trans l1RetRel_extract_frame (sepConj_mono_right _ (sepOr_intro_right _ _)))

public section

theorem l1RetRel_false_elim {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {pc' : BitVec 64} {Q : SepProp} :
    L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (fun _ => ⌜False⌝) pc' ⊢ Q := by
  simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure, v4_emp]
  apply sepExists_elim; intro _; apply sepExists_elim; intro _; apply sepExists_elim; intro _
  exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)

theorem l1ExitRel_false_elim {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {pc' : BitVec 64} {Q : SepProp} :
    L1ExitRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) pc' ⊢ Q := by
  simp only [L1ExitRel, L1TailRel, v4_sepOr]
  exact sepOr_elim l1RetRel_false_elim l1RetRel_false_elim

theorem sepImp_elim_pure {φ : Prop} {P : SepProp} (h : φ) :
    (⌜φ⌝ -∗ P) ⊢ P :=
  Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro h)) (sepImp_mp _ _))

theorem ptsToUninit_to_wpWritable (a : BitVec 64) (n : Nat) :
    ptsToUninit a n ⊢ wpWritable arm64V4Arch.logic a n := by
  change ptsToUninit a n ⊢ (ptsToUninit a n ∨ₛ _)
  exact sepOr_intro_left _ _

theorem arm64LocToRegLoc?_read_exact {loc : Arm64Loc} {rl : RegLoc}
    (rb : MachineRegs) (h : arm64LocToRegLoc? loc = some rl) :
    abiValToValExact (rl.read rb) = Arm64Loc.readMachineRegs rb loc := by
  rw [← arm64LocToRegLoc?_read rb h]
  cases loc with
  | x _ | v _ | sp => rfl
  | flagN | flagZ | flagC | flagV => simp [arm64LocToRegLoc?] at h

theorem arm64Locs_mapM_read (rb : MachineRegs) :
    ∀ (ls : List Arm64Loc) (rls : List RegLoc),
      ls.mapM arm64LocToRegLoc? = some rls →
      rls.map (fun rl => abiValToValExact (rl.read rb)) =
        ls.map (Arm64Loc.readMachineRegs rb)
  | [], rls, h => by
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
      subst h; rfl
  | l :: rest, rls, h => by
      simp only [List.mapM_cons, Pure.pure, Bind.bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨rl, hrl, rls', hrls', hEq⟩
      cases hEq
      simp only [List.map_cons, arm64LocToRegLoc?_read_exact rb hrl, arm64Locs_mapM_read rb rest rls' hrls']

theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl

theorem v4_hasCallInd (envCtx : Arm64EnvCtx) (addr : BitVec 64) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd envCtx addr cc spec = envCtx.callsInd addr cc spec := rfl

theorem l0_readLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readLoc = Arm64Loc.readLoc := rfl

theorem l0_readSp {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readSp = fun s => s.sp := rfl

theorem l0_readTls {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readTls = fun s => s.tpidrEl0 := rfl

theorem l0_stateOwn {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).stateOwn = arm64StateOwnOpt useTpidr := rfl

theorem l0_lrLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).lrLoc? = some Arm64Loc.x30 := rfl

theorem l0_spLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).spLoc = Arm64Loc.sp := rfl

theorem arm64L0Machine_eq_opt : arm64L0Machine = arm64L0MachineOpt true := rfl

theorem arm64StateOwnOpt_true (s : _root_.Arm64.State) :
    arm64StateOwnOpt true s = arm64StateOwn s := by
  simp [arm64StateOwnOpt, arm64StateOwn, arm64TpidrOwnOpt]

theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl

theorem removeSlot?_sound (sp : BitVec 64) {off : Int} {slots slots' : List Int}
    (h : removeSlot? off slots = some slots') :
    freeSlotsRes sp slots = (ptsToUninit (sp + intToBv64 off) 8 ∗ freeSlotsRes sp slots') := by
  induction slots generalizing slots' with
  | nil => simp [removeSlot?] at h
  | cons x xs ih =>
      simp only [removeSlot?] at h
      split at h
      · rename_i hEq
        have hxe : x = off := eq_of_beq hEq
        subst hxe; injection h with hxs; subst hxs; rfl
      · cases hRec : removeSlot? off xs with
        | none => rw [hRec] at h; cases h
        | some ys =>
            rw [hRec] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h
            simp only [freeSlotsRes]
            rw [ih hRec]
            sep_perm

theorem permSlots_sound (sp : BitVec 64) : ∀ {xs ys : List Int},
    permSlots xs ys = true → freeSlotsRes sp xs = freeSlotsRes sp ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, ys, h => by
      simp only [permSlots] at h
      cases hRem : removeSlot? x ys with
      | none => rw [hRem] at h; cases h
      | some ys' =>
          rw [hRem] at h
          simp only [freeSlotsRes]
          rw [removeSlot?_sound sp hRem, permSlots_sound sp h]

@[expose] def savedLocSlots : SavedLocState → List Int
  | .inReg => []
  | .spilled off .w64 => [off]
  | .spilled off .w128 => [off, off + 8]
  | .spilled _ _ => []

@[expose] def preservedMapSlots : PreservedMap Arm64Loc → List Int
  | [] => []
  | (_, sl) :: rest => savedLocSlots sl ++ preservedMapSlots rest

@[expose] def occupiedSlots (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (d64Spills : List (Arm64Loc × Int)) : List Int :=
  preservedMapSlots savedMap ++ savedLocSlots retState ++ d64Spills.map Prod.snd

@[expose] def SlotPermInv (trackSlots : Bool) (hints : Arm64AtomHints)
    (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) : Prop :=
  trackSlots = true →
    List.Perm (occupiedSlots savedMap retState d64Spills ++ freeSlots)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks)

end -- public section

private theorem freeSlotsRes_append (sp : BitVec 64) (xs ys : List Int) :
    freeSlotsRes sp (xs ++ ys) = (freeSlotsRes sp xs ∗ freeSlotsRes sp ys) := by
  induction xs with
  | nil => simp [freeSlotsRes, emp_sepConj]
  | cons x rest ih =>
      simp only [List.cons_append, freeSlotsRes, ih]
      sep_perm

private theorem freeSlotsRes_of_perm (sp : BitVec 64) {xs ys : List Int}
    (h : List.Perm xs ys) : freeSlotsRes sp xs = freeSlotsRes sp ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [freeSlotsRes, ih]
  | swap x y l => simp only [freeSlotsRes]; sep_perm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem emp_of_any (P : SepProp) : P ⊢ emp :=
  Entails.trans (Entails.of_eq (sepConj_emp P).symm) (sepConj_elim_right P emp)

private theorem ptsTo_encodeLE_to_freeSlotsRes (sp : BitVec 64) (off : Int) (w : MemW) (v : Val) :
    ptsTo (sp + intToBv64 off) .full (Val.encodeLE w v) ⊢
      |==> freeSlotsRes sp (savedLocSlots (.spilled off w)) := by
  cases w with
  | w64 =>
      have hLen : (Val.encodeLE .w64 v).length = 8 := Val.encodeLE_length .w64 v
      simp only [savedLocSlots, freeSlotsRes, sepConj_emp]
      rw [← hLen]
      exact ptsTo_uninit_of_full _ _
  | w128 =>
      have hLen : (Val.encodeLE .w128 v).length = 16 := Val.encodeLE_length .w128 v
      simp only [savedLocSlots, freeSlotsRes, sepConj_emp]
      have hSplit : ptsToUninit (sp + intToBv64 off) 16 =
          (ptsToUninit (sp + intToBv64 off) 8 ∗ ptsToUninit (sp + intToBv64 (off + 8)) 8) := by
        have hAddr : sp + intToBv64 off + BitVec.ofNat 64 8 = sp + intToBv64 (off + 8) := by
          simp only [intToBv64, BitVec.ofInt_add]
          rw [BitVec.add_assoc]; rfl
        rw [← hAddr]
        exact ptsToUninit_add (m := 8) (n := 8) (by omega)
      rw [← hSplit, ← hLen]
      exact ptsTo_uninit_of_full _ _
  | w8 | w16 | w32 =>
      simp only [savedLocSlots, freeSlotsRes]
      exact Entails.trans (emp_of_any _) (bupd_intro emp)

private theorem preservedMap_interp_reclaim {useTpidr : Bool} (fs : FrameState Arm64Loc)
    (pm : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s ⊢
      |==> freeSlotsRes fs.entrySp (preservedMapSlots pm) := by
  induction pm with
  | nil =>
      simp only [PreservedMap.interp, preservedMapSlots, freeSlotsRes]
      exact bupd_intro emp
  | cons p rest ih =>
      rcases p with ⟨l, sl⟩
      simp only [PreservedMap.interp, preservedMapSlots, freeSlotsRes_append]
      have hHead : PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l sl s ⊢
          |==> freeSlotsRes fs.entrySp (savedLocSlots sl) := by
        cases sl with
        | inReg =>
            simp only [PreservedMap.entryRes, savedLocSlots, freeSlotsRes]
            exact Entails.trans (emp_of_any _) (bupd_intro emp)
        | spilled off w =>
            simp only [PreservedMap.entryRes]
            exact ptsTo_encodeLE_to_freeSlotsRes fs.entrySp off w (fs.savedPreserved l)
      exact Entails.trans (sepConj_mono hHead ih)
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

private theorem retAddrRes_reclaim {useTpidr : Bool} (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (retState : SavedLocState) (s : _root_.Arm64.State)
    (hNoSlot : cc.callerReturnSlot = false) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s ⊢
      |==> freeSlotsRes fs.entrySp (savedLocSlots retState) := by
  unfold retAddrRes
  simp only [hNoSlot, Bool.false_eq_true, ↓reduceIte]
  cases retState with
  | inReg =>
      simp only [savedLocSlots, freeSlotsRes]
      exact Entails.trans (emp_of_any _) (bupd_intro emp)
  | spilled off w =>
      exact ptsTo_encodeLE_to_freeSlotsRes fs.entrySp off w (.int .w64 fs.retAddr)

private theorem d64SpillsRes_reclaim (fs : FrameState Arm64Loc)
    (d64Spills : List (Arm64Loc × Int)) :
    d64SpillsRes fs d64Spills ⊢
      |==> freeSlotsRes fs.entrySp (d64Spills.map Prod.snd) := by
  induction d64Spills with
  | nil =>
      simp only [d64SpillsRes, List.map_nil, freeSlotsRes]
      exact bupd_intro emp
  | cons p rest ih =>
      rcases p with ⟨loc, off⟩
      simp only [d64SpillsRes, List.map_cons, freeSlotsRes]
      have hHead : d64SpillRes fs loc off ⊢ |==> ptsToUninit (fs.entrySp + intToBv64 off) 8 := by
        unfold d64SpillRes
        have hLen : (AsmCore.leBytes64 ((fs.savedPreserved loc).as128.truncate 64)).length = 8 := by
          simp [AsmCore.leBytes64]
        rw [← hLen]
        exact ptsTo_uninit_of_full _ _
      exact Entails.trans (sepConj_mono hHead ih)
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

public section

theorem occupiedSlots_reclaim {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {spOff : Int}
    {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {freeSlots initFreeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    {s : _root_.Arm64.State}
    (hNoSlot : cc.callerReturnSlot = false)
    (hPerm : List.Perm (occupiedSlots savedMap retState d64Spills ++ freeSlots) initFreeSlots) :
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset spOff) savedMap s ∗
     retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset spOff) retState s ∗
     freeSlotsRes fs.entrySp freeSlots ∗
     d64SpillsRes fs d64Spills) ⊢
      |==> freeSlotsRes fs.entrySp initFreeSlots := by
  have hBupdPair : ∀ {A B A' B' : SepProp},
      (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B) ⊢ |==> (A' ∗ B') := fun hA hB =>
    Entails.trans (sepConj_mono hA hB)
      (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
  have h1 := preservedMap_interp_reclaim (useTpidr := useTpidr) (fs.withSpOffset spOff) savedMap s
  have h2 := retAddrRes_reclaim (useTpidr := useTpidr) cc (fs.withSpOffset spOff) retState s hNoSlot
  have h3 : freeSlotsRes fs.entrySp freeSlots ⊢ |==> freeSlotsRes fs.entrySp freeSlots :=
    bupd_intro _
  have h4 := d64SpillsRes_reclaim fs d64Spills
  have hAll := hBupdPair h1 (hBupdPair h2 (hBupdPair h3 h4))
  refine Entails.trans hAll (bupd_mono ?_)
  rw [← freeSlotsRes_of_perm fs.entrySp hPerm]
  simp only [occupiedSlots, FrameState.withSpOffset, freeSlotsRes_append]
  sep_perm

theorem removeSlot?_perm {x : Int} : ∀ {xs ys : List Int},
    removeSlot? x xs = some ys → List.Perm xs (x :: ys)
  | [], _, h => by simp [removeSlot?] at h
  | a :: xs', ys, h => by
      simp only [removeSlot?] at h
      by_cases hEq : a = x
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; exact List.Perm.refl _
      · have hBeq : (a == x) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at h
        cases hRec : removeSlot? x xs' with
        | none => rw [hRec] at h; cases h
        | some xs'' =>
            rw [hRec] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact (List.Perm.cons a (removeSlot?_perm hRec)).trans (List.Perm.swap x a xs'')

theorem permSlots_to_perm : ∀ {xs ys : List Int},
    permSlots xs ys = true → List.Perm xs ys
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, ys, h => by
      simp only [permSlots] at h
      cases hRem : removeSlot? x ys with
      | none => rw [hRem] at h; cases h
      | some ys' =>
          rw [hRem] at h
          exact (List.Perm.cons x (permSlots_to_perm h)).trans (removeSlot?_perm hRem).symm

theorem removeD64Spill?_perm_snd {l : Arm64Loc} {o : Int} :
    ∀ {xs ys : List (Arm64Loc × Int)},
      removeD64Spill? l o xs = some ys →
      List.Perm (xs.map Prod.snd) (o :: ys.map Prod.snd)
  | [], _, h => by simp [removeD64Spill?] at h
  | (l', o') :: xs', ys, h => by
      simp only [removeD64Spill?] at h
      cases hC : (arm64LocEq l' l && (o' == o)) with
      | true =>
          simp only [hC, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          rw [hC.2]; exact List.Perm.refl _
      | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
          cases hRec : removeD64Spill? l o xs' with
          | none => rw [hRec] at h; cases h
          | some xs'' =>
              rw [hRec] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              simp only [List.map_cons]
              exact (List.Perm.cons o' (removeD64Spill?_perm_snd hRec)).trans
                (List.Perm.swap o o' (xs''.map Prod.snd))

theorem permD64Spills_to_perm_snd : ∀ {xs ys : List (Arm64Loc × Int)},
    permD64Spills xs ys = true → List.Perm (xs.map Prod.snd) (ys.map Prod.snd)
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by simp [permD64Spills] at h
  | (l, o) :: xs, ys, h => by
      simp only [permD64Spills] at h
      cases hRem : removeD64Spill? l o ys with
      | none => rw [hRem] at h; cases h
      | some ys' =>
          rw [hRem] at h
          simp only [List.map_cons]
          exact (List.Perm.cons o (permD64Spills_to_perm_snd h)).trans
            (removeD64Spill?_perm_snd hRem).symm

end -- public section

private theorem preservedMapSlots_allInRegList (ls : List Arm64Loc) :
    preservedMapSlots (@PreservedMap.allInRegList Arm64Loc arm64LocDecEq .sp ls) = [] := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      unfold PreservedMap.allInRegList
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, preservedMapSlots, savedLocSlots, List.nil_append]
        exact ih
      · exact ih

public section

theorem preservedMapSlots_allInReg (cc : CallConv Arm64Loc) :
    preservedMapSlots (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) = [] :=
  preservedMapSlots_allInRegList cc.preservedLocs

end -- public section

private theorem savedLocState_beq_eq {a b : SavedLocState} (h : (a == b) = true) : a = b := by
  cases a with
  | inReg => cases b <;> first | rfl | cases h
  | spilled o1 w1 =>
      cases b with
      | inReg => cases h
      | spilled o2 w2 =>
          simp only [BEq.beq, SavedLocState.beq, Bool.and_eq_true] at h
          rcases h with ⟨ho, hw⟩
          have hoEq : o1 = o2 := of_decide_eq_true ho
          subst hoEq
          have hweq : w1 = w2 := by cases w1 <;> cases w2 <;> first | rfl | cases hw
          rw [hweq]

public section

theorem option_savedLocState_beq_eq {a b : Option SavedLocState} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> first | rfl | cases h
  | some x =>
      cases b with
      | none => cases h
      | some y => exact congrArg some (savedLocState_beq_eq h)

theorem preservedMapSlots_setState_spill {pm : PreservedMap Arm64Loc} {l : Arm64Loc}
    (off : Int)
    (hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l = some .inReg) :
    List.Perm
      (preservedMapSlots (@PreservedMap.setState Arm64Loc arm64LocDecEq pm l (.spilled off .w64)))
      (off :: preservedMapSlots pm) := by
  letI := arm64LocDecEq
  induction pm with
  | nil => simp [PreservedMap.lookup] at hLu
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      by_cases hEq : l' = l
      · subst hEq
        simp only [PreservedMap.lookup, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu
        simp only [PreservedMap.setState, ↓reduceIte, preservedMapSlots, savedLocSlots,
          List.singleton_append, List.nil_append]
        exact List.Perm.refl _
      · simp only [PreservedMap.lookup, hEq, ↓reduceIte] at hLu
        simp only [PreservedMap.setState, hEq, ↓reduceIte, preservedMapSlots]
        exact (List.Perm.append_left (savedLocSlots sl) (ih hLu)).trans
          (List.perm_middle)

theorem preservedMapSlots_setState_reload {pm : PreservedMap Arm64Loc} {l : Arm64Loc}
    {off : Int}
    (hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l = some (.spilled off .w64)) :
    List.Perm
      (preservedMapSlots pm)
      (off :: preservedMapSlots (@PreservedMap.setState Arm64Loc arm64LocDecEq pm l .inReg)) := by
  letI := arm64LocDecEq
  induction pm with
  | nil => simp [PreservedMap.lookup] at hLu
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      by_cases hEq : l' = l
      · subst hEq
        simp only [PreservedMap.lookup, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu
        simp only [PreservedMap.setState, ↓reduceIte, preservedMapSlots, savedLocSlots,
          List.singleton_append, List.nil_append]
        exact List.Perm.refl _
      · simp only [PreservedMap.lookup, hEq, ↓reduceIte] at hLu
        simp only [PreservedMap.setState, hEq, ↓reduceIte, preservedMapSlots]
        exact (List.Perm.append_left (savedLocSlots sl) (ih hLu)).trans
          (List.perm_middle)

theorem preservedMapSlots_removeFirst_inReg {pm : PreservedMap Arm64Loc} {l : Arm64Loc}
    (hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l = some .inReg) :
    preservedMapSlots (savedMapRemoveFirst pm l) = preservedMapSlots pm := by
  letI := arm64LocDecEq
  induction pm with
  | nil => simp [PreservedMap.lookup] at hLu
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      dsimp only [savedMapRemoveFirst]
      split
      · rename_i hDec
        have hEq : l' = l := of_decide_eq_true hDec
        subst hEq
        simp only [PreservedMap.lookup, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu
        simp only [preservedMapSlots, savedLocSlots, List.nil_append]
      · rename_i hDec
        have hNe : l' ≠ l := of_decide_eq_false (Bool.eq_false_iff.mpr hDec)
        simp only [PreservedMap.lookup, hNe, ↓reduceIte] at hLu
        simp only [preservedMapSlots, ih hLu]

theorem preservedMapSlots_insertByOrder_inReg (order : List Arm64Loc)
    (pm : PreservedMap Arm64Loc) (l : Arm64Loc) :
    preservedMapSlots (savedMapInsertByOrder order pm l .inReg) = preservedMapSlots pm := by
  induction pm with
  | nil => simp [savedMapInsertByOrder, preservedMapSlots, savedLocSlots]
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      unfold savedMapInsertByOrder
      split
      · simp [preservedMapSlots, savedLocSlots]
      · simp [preservedMapSlots, ih]

theorem spillSingleReg_occupiedSlots_perm {cc : CallConv Arm64Loc} {r : Reg} {off : Int}
    {st st' : Arm64StepState} {d64Spills : List (Arm64Loc × Int)}
    (h : spillSingleReg cc r off st = some st') :
    List.Perm (occupiedSlots st'.savedMap st'.retState d64Spills)
      (off :: occupiedSlots st.savedMap st.retState d64Spills) := by
  unfold spillSingleReg at h
  cases hGpr : arm64GprLoc? r with
  | none => rw [hGpr] at h; cases h
  | some loc =>
      rw [hGpr] at h; dsimp only at h
      split at h
      · rename_i hRetC
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true] at hRetC
        have hRetEq : st.retState = .inReg := savedLocState_beq_eq hRetC.2
        simp only [occupiedSlots, hRetEq, savedLocSlots, List.append_nil, List.append_assoc, List.singleton_append]
        exact List.perm_middle
      · split at h
        · rename_i _ hLu
          simp only [Option.some.injEq] at h; subst h
          have hLu' := option_savedLocState_beq_eq hLu
          simp only [occupiedSlots]
          have hp := preservedMapSlots_setState_spill off hLu'
          exact List.Perm.append_right _ (List.Perm.append_right _ hp)
        · cases h

theorem reloadSingleReg_occupiedSlots_perm {cc : CallConv Arm64Loc} {r : Reg} {off : Int}
    {st st' : Arm64StepState} {d64Spills : List (Arm64Loc × Int)}
    (h : reloadSingleReg cc r off st = some st') :
    List.Perm (occupiedSlots st.savedMap st.retState d64Spills)
      (off :: occupiedSlots st'.savedMap st'.retState d64Spills) := by
  unfold reloadSingleReg at h
  cases hGpr : arm64GprLoc? r with
  | none => rw [hGpr] at h; cases h
  | some loc =>
      rw [hGpr] at h; dsimp only at h
      split at h
      · rename_i hRetC
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true] at hRetC
        have hRetEq : st.retState = .spilled off .w64 := savedLocState_beq_eq hRetC.2
        simp only [occupiedSlots, hRetEq, savedLocSlots, List.append_nil, List.append_assoc, List.singleton_append]
        exact List.perm_middle
      · split at h
        · rename_i _ hLu
          simp only [Option.some.injEq] at h; subst h
          have hLu' := option_savedLocState_beq_eq hLu
          simp only [occupiedSlots]
          have hp := preservedMapSlots_setState_reload hLu'
          exact List.Perm.append_right _ (List.Perm.append_right _ hp)
        · cases h

theorem slotPerm_of_spill_remove {trackSlots : Bool} {hints : Arm64AtomHints}
    {st st' : Arm64StepState} {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    {off : Int}
    (hOcc : List.Perm (occupiedSlots st'.savedMap st'.retState d64Spills)
      (off :: occupiedSlots st.savedMap st.retState d64Spills))
    (hRem : removeSlot? off freeSlots = some fs')
    (hInv : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  intro hT
  have h1 : List.Perm (occupiedSlots st'.savedMap st'.retState d64Spills ++ fs')
      (off :: (occupiedSlots st.savedMap st.retState d64Spills ++ fs')) :=
    List.Perm.append_right fs' hOcc
  have h2 : List.Perm (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots)
      (off :: (occupiedSlots st.savedMap st.retState d64Spills ++ fs')) :=
    (List.Perm.append_left _ (removeSlot?_perm hRem)).trans List.perm_middle
  exact (h1.trans h2.symm).trans (hInv hT)

theorem slotPerm_of_reload_cons {trackSlots : Bool} {hints : Arm64AtomHints}
    {st st' : Arm64StepState} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    {off : Int}
    (hOcc : List.Perm (occupiedSlots st.savedMap st.retState d64Spills)
      (off :: occupiedSlots st'.savedMap st'.retState d64Spills))
    (hInv : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState (off :: freeSlots) d64Spills := by
  intro hT
  have h1 : List.Perm (occupiedSlots st'.savedMap st'.retState d64Spills ++ off :: freeSlots)
      (off :: (occupiedSlots st'.savedMap st'.retState d64Spills ++ freeSlots)) :=
    List.perm_middle
  have h2 : List.Perm (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots)
      (off :: (occupiedSlots st'.savedMap st'.retState d64Spills ++ freeSlots)) :=
    List.Perm.append_right freeSlots hOcc
  exact (h1.trans h2.symm).trans (hInv hT)

theorem intToBv64_add (a b : Int) :
    intToBv64 (a + b) = intToBv64 a + intToBv64 b := by
  simp [intToBv64, BitVec.ofInt_add]

theorem intToBv64_ofNat' (n : Nat) :
    intToBv64 (n : Int) = BitVec.ofNat 64 n := by
  simp [intToBv64]

end -- public section

private theorem chunksUninit_frameChunks (entrySp : BitVec 64) (frameSize : Nat)
    (allChunks : List FrameChunk) :
    ∀ (chunks : List FrameChunk) (allocas : List AllocaSlot) (nextIdx : Nat) (curOff : Int),
      (∀ c ∈ chunks, match c with
        | .localAlloca slot _ =>
            frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
              frameChunkAllocaOffAux curOff slot chunks
        | _ => True) →
      checkFrameChunksAllocasAux nextIdx chunks allocas = true →
      frameChunksBytes chunks ≤ 2 ^ 64 →
      (∀ (a : AllocaSlot) (off : Int),
        -(frameSize : Int) ≤ off → off + (a.size : Int) ≤ 0 →
        frameSize ≤ entrySp.toNat →
        (entrySp + intToBv64 off).toNat + a.size ≤ 2 ^ 64) →
      -(frameSize : Int) ≤ curOff →
      curOff + (frameChunksBytes chunks : Int) ≤ 0 →
      frameSize ≤ entrySp.toNat →
      ptsToUninit (entrySp + intToBv64 curOff) (frameChunksBytes chunks) =
        (allocaResAux nextIdx allocas (frameChunksAb entrySp frameSize allChunks) ∗
         frameChunksPadRes entrySp curOff chunks ∗
         freeSlotsRes entrySp (frameChunksInitSlots curOff chunks)) := by
  intro chunks
  induction chunks with
  | nil =>
      intro allocas nextIdx curOff _ hChk _ _ _ _ _
      cases allocas with
      | nil => simp [frameChunksBytes, allocaResAux, frameChunksPadRes, frameChunksInitSlots, freeSlotsRes, ptsToUninit_zero]
      | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
  | cons c rest ih =>
      intro allocas nextIdx curOff hSub hChk hBound hNoWrap hLo hHi hSpLe
      have hRestBound : frameChunksBytes rest ≤ 2 ^ 64 := by
        simp only [frameChunksBytes] at hBound; omega
      have hSplit : ptsToUninit (entrySp + intToBv64 curOff) (c.bytes + frameChunksBytes rest) =
          (ptsToUninit (entrySp + intToBv64 curOff) c.bytes ∗
           ptsToUninit (entrySp + intToBv64 (curOff + (c.bytes : Int))) (frameChunksBytes rest)) := by
        have hAdd : entrySp + intToBv64 curOff + BitVec.ofNat 64 c.bytes =
            entrySp + intToBv64 (curOff + (c.bytes : Int)) := by
          rw [intToBv64_add, intToBv64_ofNat', BitVec.add_assoc]
        rw [← hAdd]
        exact ptsToUninit_add (by simp only [frameChunksBytes] at hBound; exact hBound)
      cases c with
      | saved =>
          simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes, frameChunksInitSlots,
            freeSlotsRes] at hBound hHi hSplit ⊢
          simp only [checkFrameChunksAllocasAux] at hChk
          have hOff8 : curOff + (8 : Nat) = curOff + 8 := rfl
          rw [hOff8] at hSplit ⊢
          have hSub' : ∀ c' ∈ rest, match c' with
              | .localAlloca slot _ =>
                  frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
                    frameChunkAllocaOffAux (curOff + 8) slot rest
              | _ => True := by
            intro c' hc'
            have := hSub c' (List.mem_cons_of_mem _ hc')
            cases c' with
            | localAlloca slot sz => simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this
            | saved | pad _ => trivial
          rw [hSplit, ih allocas nextIdx (curOff + 8) hSub' hChk
            hRestBound hNoWrap (by omega) (by omega) hSpLe]
          sep_perm
      | pad sz =>
          simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes, frameChunksInitSlots] at hBound hHi hSplit ⊢
          simp only [checkFrameChunksAllocasAux] at hChk
          have hSub' : ∀ c' ∈ rest, match c' with
              | .localAlloca slot _ =>
                  frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
                    frameChunkAllocaOffAux (curOff + (sz : Int)) slot rest
              | _ => True := by
            intro c' hc'
            have := hSub c' (List.mem_cons_of_mem _ hc')
            cases c' with
            | localAlloca slot sz' => simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this
            | saved | pad _ => trivial
          rw [hSplit, ih allocas nextIdx (curOff + (sz : Int)) hSub' hChk
            hRestBound hNoWrap (by omega) (by omega) hSpLe]
          sep_perm
      | localAlloca slot sz =>
          cases allocas with
          | nil => simp [checkFrameChunksAllocasAux] at hChk
          | cons a al =>
              simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hChk
              rcases hChk with ⟨⟨hSlotEq, hSzEq⟩, hChkRest⟩
              subst hSlotEq; subst hSzEq
              have hHere := hSub (.localAlloca slot a.size) List.mem_cons_self
              simp only [frameChunkAllocaOffAux, beq_self_eq_true, ↓reduceIte] at hHere
              have hAbEq : frameChunksAb entrySp frameSize allChunks slot =
                  entrySp + intToBv64 curOff := by
                simp [frameChunksAb, hHere]
              have hNoWrapA : (frameChunksAb entrySp frameSize allChunks slot).toNat + a.size ≤ 2 ^ 64 := by
                rw [hAbEq]
                exact hNoWrap a curOff hLo (by simp only [frameChunksBytes, FrameChunk.bytes] at hHi; omega) hSpLe
              have hSub' : ∀ c' ∈ rest, match c' with
                  | .localAlloca s' _ =>
                      frameChunkAllocaOffAux (-(frameSize : Int)) s' allChunks =
                        frameChunkAllocaOffAux (curOff + (a.size : Int)) s' rest
                  | _ => True := by
                intro c' hc'
                have hAll := hSub c' (List.mem_cons_of_mem _ hc')
                cases c' with
                | localAlloca s' sz' =>
                    have hNe : s' ≠ slot := by
                      have hGe : ∀ (k : Nat) (cs : List FrameChunk) (al0 : List AllocaSlot),
                          checkFrameChunksAllocasAux k cs al0 = true →
                          ∀ s0 sz0, .localAlloca s0 sz0 ∈ cs → k ≤ s0 := by
                        intro k cs
                        induction cs generalizing k with
                        | nil => intro _ _ _ _ hm; cases hm
                        | cons ch r ihr =>
                            intro al0 hc s0 sz0 hm
                            cases ch with
                            | saved | pad _ =>
                                simp only [checkFrameChunksAllocasAux] at hc
                                cases hm with
                                | tail _ hm' => exact ihr k al0 hc s0 sz0 hm'
                            | localAlloca s1 sz1 =>
                                cases al0 with
                                | nil => simp [checkFrameChunksAllocasAux] at hc
                                | cons a1 al' =>
                                    simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hc
                                    rcases hc with ⟨⟨hs1, _⟩, hcRest⟩
                                    cases hm with
                                    | head => subst hs1; exact Nat.le_refl _
                                    | tail _ hm' =>
                                        have hrec := ihr (k + 1) al' hcRest s0 sz0 hm'
                                        exact Nat.le_trans (Nat.le_succ k) hrec
                      have hle := hGe (slot + 1) rest al hChkRest s' sz' hc'
                      exact Nat.ne_of_gt (Nat.lt_of_succ_le hle)
                    have hBeq : (slot == s') = false := beq_false_of_ne hNe.symm
                    simpa [frameChunkAllocaOffAux, FrameChunk.bytes, hBeq] using hAll
                | saved | pad _ => trivial
              simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes,
                frameChunksInitSlots, allocaResAux] at hBound hHi hSplit ⊢
              rw [hSplit, ih al (slot + 1) (curOff + (a.size : Int))
                hSub' hChkRest hRestBound hNoWrap (by omega) (by omega) hSpLe]
              have hPure : (⌜(frameChunksAb entrySp frameSize allChunks slot).toNat + a.size ≤ 2 ^ 64⌝ ∗
                  ptsToUninit (frameChunksAb entrySp frameSize allChunks slot) a.size) =
                  ptsToUninit (frameChunksAb entrySp frameSize allChunks slot) a.size :=
                Entails.antisymm (sepConj_elim_right _ _) (pure_sepConj_intro_left hNoWrapA Entails.rfl)
              rw [← hAbEq, ← hPure]; sep_perm

private theorem noWrap_stack_slot {entrySp : BitVec 64} {frameSize sz : Nat} {off : Int}
    (hLo : -(frameSize : Int) ≤ off) (hHi : off + (sz : Int) ≤ 0)
    (hSpLe : frameSize ≤ entrySp.toNat) :
    (entrySp + intToBv64 off).toNat + sz ≤ 2 ^ 64 := by
  have hSpLt := entrySp.isLt
  have hDiffNat : ∃ d : Nat, off = -(d : Int) ∧ sz ≤ d ∧ d ≤ frameSize := by
    refine ⟨(-off).toNat, ?_, ?_, ?_⟩ <;> omega
  rcases hDiffNat with ⟨d, rfl, hSzD, hDF⟩
  have hNeg : intToBv64 (-(d : Int)) = -BitVec.ofNat 64 d := by
    simp [intToBv64, BitVec.ofInt_neg]
  rw [hNeg, ← BitVec.sub_eq_add_neg]
  have hDLe : d ≤ entrySp.toNat := Nat.le_trans hDF hSpLe
  have hSubToNat : (entrySp - BitVec.ofNat 64 d).toNat = entrySp.toNat - d := by
    have hdLt : d < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt]
    omega
  omega

public section

theorem carve_frameChunks_eq {entrySp : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {allocas : List AllocaSlot}
    (hBytes : frameSize = frameChunksBytes chunks)
    (hBound : frameSize ≤ 2 ^ 64)
    (hAlloc : checkFrameChunksAllocasAux 0 chunks allocas = true)
    (hSpLe : frameSize ≤ entrySp.toNat) :
    ptsToUninit (entrySp - BitVec.ofNat 64 frameSize) frameSize =
      (allocaRes allocas (frameChunksAb entrySp frameSize chunks) ∗
       frameChunksPadRes entrySp (-(frameSize : Int)) chunks ∗
       freeSlotsRes entrySp (frameChunksInitSlots (-(frameSize : Int)) chunks)) := by
  have hBase : entrySp - BitVec.ofNat 64 frameSize = entrySp + intToBv64 (-(frameSize : Int)) := by
    rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
  rw [hBase, hBytes, allocaRes]
  exact chunksUninit_frameChunks entrySp (frameChunksBytes chunks) chunks chunks allocas 0
    (-(frameChunksBytes chunks : Int))
    (fun c _ => by cases c <;> trivial) hAlloc (by omega)
    (fun a off hLo hHi hLe => noWrap_stack_slot hLo hHi hLe) (by omega) (by omega) (by omega)

end -- public section

private theorem frameChunkAllocaOffAux_shift (curOff shift : Int) (slot : AllocaId)
    (chunks : List FrameChunk) :
    frameChunkAllocaOffAux (curOff + shift) slot chunks =
      (frameChunkAllocaOffAux curOff slot chunks).map (· + shift) := by
  induction chunks generalizing curOff with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | localAlloca s sz =>
          simp only [frameChunkAllocaOffAux]
          split
          · rfl
          · have hAdd : curOff + shift + (sz : Int) = (curOff + (sz : Int)) + shift := by omega
            rw [hAdd, ih]
      | saved =>
          simp only [frameChunkAllocaOffAux, FrameChunk.bytes]
          have hAdd : curOff + shift + (8 : Nat) = (curOff + (8 : Nat)) + shift := by omega
          rw [hAdd, ih]
      | pad sz =>
          simp only [frameChunkAllocaOffAux, FrameChunk.bytes]
          have hAdd : curOff + shift + (sz : Int) = (curOff + (sz : Int)) + shift := by omega
          rw [hAdd, ih]

private theorem frameChunksPadRes_shift8 (entrySp : BitVec 64) (curOff : Int)
    (chunks : List FrameChunk) :
    frameChunksPadRes (entrySp - 8#64) curOff chunks =
      frameChunksPadRes entrySp (curOff - 8) chunks := by
  induction chunks generalizing curOff with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | pad sz =>
          simp only [frameChunksPadRes]
          have hAddr : (entrySp - 8#64) + intToBv64 curOff = entrySp + intToBv64 (curOff - 8) := by
            have hSub : curOff - 8 = curOff + (-8) := by omega
            rw [hSub]
            simp only [intToBv64, BitVec.ofInt_add]
            bv_omega
          have hOff : curOff - 8 + (sz : Int) = (curOff + (sz : Int)) - 8 := by omega
          rw [hAddr, hOff, ih]
      | saved =>
          simp only [frameChunksPadRes, FrameChunk.bytes]
          have hOff : curOff - 8 + (8 : Nat) = (curOff + (8 : Nat)) - 8 := by omega
          rw [hOff, ih]
      | localAlloca _ sz =>
          simp only [frameChunksPadRes, FrameChunk.bytes]
          have hOff : curOff - 8 + (sz : Int) = (curOff + (sz : Int)) - 8 := by omega
          rw [hOff, ih]

private theorem freeSlotsRes_shift8 (entrySp : BitVec 64) (curOff : Int)
    (chunks : List FrameChunk) :
    freeSlotsRes (entrySp - 8#64) (frameChunksInitSlots curOff chunks) =
      freeSlotsRes entrySp (frameChunksInitSlots (curOff - 8) chunks) := by
  induction chunks generalizing curOff with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | saved =>
          simp only [frameChunksInitSlots, freeSlotsRes]
          have hAddr : (entrySp - 8#64) + intToBv64 curOff = entrySp + intToBv64 (curOff - 8) := by
            have hSub : curOff - 8 = curOff + (-8) := by omega
            rw [hSub]
            simp only [intToBv64, BitVec.ofInt_add]
            bv_omega
          have hOff : curOff - 8 + 8 = (curOff + 8) - 8 := by omega
          rw [hAddr, hOff, ih]
      | localAlloca _ sz =>
          simp only [frameChunksInitSlots]
          have hOff : curOff - 8 + (sz : Int) = (curOff + (sz : Int)) - 8 := by omega
          rw [hOff, ih]
      | pad sz =>
          simp only [frameChunksInitSlots]
          have hOff : curOff - 8 + (sz : Int) = (curOff + (sz : Int)) - 8 := by omega
          rw [hOff, ih]

private theorem frameChunksAb_shift8 (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) :
    frameChunksAb (entrySp - 8#64) frameSize chunks =
      frameChunksAbAt entrySp (-(frameSize : Int) - 8) chunks := by
  funext slot
  simp only [frameChunksAb, frameChunksAbAt]
  have hShift : -(frameSize : Int) - 8 = -(frameSize : Int) + (-8) := by omega
  rw [hShift, frameChunkAllocaOffAux_shift]
  cases frameChunkAllocaOffAux (-(frameSize : Int)) slot chunks with
  | none =>
      simp only [Option.map_none, Option.getD_none, intToBv64, BitVec.ofInt_add]; bv_omega
  | some off =>
      simp only [Option.map_some, Option.getD_some, intToBv64, BitVec.ofInt_add]; bv_omega

public section

theorem carve_frameChunks_eq_hints {entrySp : BitVec 64} {hints : Arm64AtomHints}
    {allocas : List AllocaSlot}
    (hBytes : hints.frameSize = frameChunksBytes hints.chunks)
    (hBound : hints.frameSize + hints.redZoneBytes ≤ 2 ^ 64)
    (hAlloc : checkFrameChunksAllocasAux 0 hints.chunks allocas = true)
    (hSpLe : hints.frameSize ≤ (hints.stackEntryBase entrySp).toNat) :
    ptsToUninit (hints.stackRemBase entrySp) hints.frameSize =
      (allocaRes allocas (frameChunksAbAt entrySp hints.frameBaseOff hints.chunks) ∗
       frameChunksPadRes entrySp hints.frameBaseOff hints.chunks ∗
       freeSlotsRes entrySp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) := by
  cases hGo : hints.goFpRedZone with
  | false =>
      simp only [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase,
        Arm64AtomHints.frameBaseOff, Arm64AtomHints.redZoneBytes, hGo, Bool.false_eq_true,
        ↓reduceIte] at hBound hSpLe ⊢
      exact carve_frameChunks_eq hBytes (by omega) hAlloc hSpLe
  | true =>
      simp only [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase,
        Arm64AtomHints.frameBaseOff, Arm64AtomHints.redZoneBytes, hGo, ↓reduceIte] at hBound hSpLe ⊢
      have hC := carve_frameChunks_eq (entrySp := entrySp - 8#64) hBytes (by omega) hAlloc hSpLe
      rw [frameChunksAb_shift8, frameChunksPadRes_shift8, freeSlotsRes_shift8] at hC
      exact hC

theorem mcfgOfBase_getElem? (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (tgt : BlockId) :
    (mcfgOfBase base entry blocks).blocks[tgt]? =
      (blocks[tgt]?).map (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
  simp [mcfgOfBase]

theorem checkBranchTarget_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState) (expectedOff : BitVec 64)
    (tgt : BlockId) (argVars : List VarId)
    (h : checkBranchTarget (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, mcfgOfBase_getElem?] at h ⊢
  cases hGet : blocks[tgt]? with
  | none => rw [hGet] at h; simp at h
  | some bh =>
      rw [hGet] at h
      simp only [Option.map_some, BitVec.zero_add, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
      rw [h.1.1.1.1]

theorem checkArm64Fallthrough_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextOff : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      nextOff st ops term = true) :
    checkArm64Fallthrough (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + nextOff) st ops term = true := by
  cases term with
  | br tgt args =>
      simp only [checkArm64Fallthrough] at h ⊢
      cases hU : checkFallthroughUndefLocMap (entryLocs tgt) args.reverse st.locMap ops with
      | none => simp only [hU] at h; cases h
      | some locMap' =>
          simp only [hU] at h
          dsimp only at h ⊢
          exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
            locMap' st nextOff tgt args h
  | unreachable => exact h
  | _ => simp [checkArm64Fallthrough] at h

theorem checkArm64Term_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (cc : CallConv Arm64Loc)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (offBv : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Term cc (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      offBv insn st ops term = true) :
    checkArm64Term cc (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + offBv) insn st ops term = true := by
  cases term with
  | unreachable =>
      cases insn with
      | system isHalt imm =>
          cases isHalt with
          | true => cases ops <;> exact h
          | false =>
              by_cases himm : imm = 0#16
              · subst himm; cases ops <;> exact h
              · cases ops with
                | nil => exact h
                | cons _ _ => simp [checkArm64Term, himm] at h
      | _ => cases ops <;> exact h
  | ret retVars =>
      cases insn with
      | ret rn => cases rn <;> cases ops <;> exact h
      | system isHalt imm => cases isHalt <;> cases ops <;> simp [checkArm64Term] at h ⊢
      | _ => cases ops <;> exact h
  | tailCall _ _ _ | tailCallInd _ _ _ | switch _ _ _ =>
      cases insn with
      | system isHalt imm => cases isHalt <;> cases ops <;> simp [checkArm64Term] at h ⊢
      | _ => cases ops <;> exact h
  | br tgt argVars =>
      cases ops with
      | cons _ _ =>
          cases insn with
          | system isHalt imm => cases isHalt <;> simp [checkArm64Term] at h ⊢
          | _ => exact h
      | nil =>
          cases insn with
          | b offset =>
              simp only [checkArm64Term] at h ⊢
              rw [BitVec.add_assoc]
              exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                blkRetState st.locMap st (offBv + offset) tgt argVars h
          | _ => exact h
  | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      cases insn with
      | bCond cond offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CondOps cond st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | cbz w isNZ rt offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CbzOps w isNZ rt st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | tbz w isNZ rt bitPos offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64TbzOps isNZ rt bitPos st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | _ => simp [checkArm64Term] at h

theorem checkArm64Insn_pcIrrel (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64Insn lm cc 0#64 insn st ops = checkArm64Insn lm cc pc insn st ops := by
  unfold checkArm64Insn
  cases checkArm64AluInsn lm cc insn st ops with
  | some _ => rfl
  | none =>
      cases checkArm64FlagsInsn lm cc insn st ops with
      | some _ => rfl
      | none =>
          cases insn with
          | adr _ _ _ => simp [insnPcIrrel] at hIrrel
          | stp w _ _ _ => cases w <;> rfl
          | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> rfl
          | ldarStlr _ isLoad _ _ => cases isLoad <;> rfl
          | _ => rfl

theorem codeAtomLoaded_decoded_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : Instr}
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hsvc : insn = .system false 0#16 → word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

@[expose] def fsUpdateV8To15 (pm : PreservedMap Arm64Loc) (fs : FrameState Arm64Loc)
    (rb : MachineRegs) : FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n =>
          if 8 ≤ n.val ∧ n.val ≤ 15 ∧
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm (.v n) = true then
            .v128 (rb.readVReg128 (BitVec.ofNat 5 n.val))
          else fs.savedPreserved l
      | _ => fs.savedPreserved l }

@[expose] def fsZeroHigh64 (fs : FrameState Arm64Loc) (rt1 rt2 : VReg) : FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n =>
          if n.val = rt1.toNat ∨ n.val = rt2.toNat then
            .v128 (((fs.savedPreserved (.v n)).as128.truncate 64).zeroExtend 128)
          else fs.savedPreserved l
      | _ => fs.savedPreserved l }

theorem fsCompat_zeroHigh64 {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {rt1 rt2 : VReg}
    (hCompat : FsCompat rb0 ab fs) :
    FsCompat rb0 ab (fsZeroHigh64 fs rt1 rt2) := by
  rcases hCompat with ⟨hSp, hRet, hAb, hTy, hGpr, hSpSav, hV815⟩
  refine ⟨hSp, hRet, hAb, fun l => ?_, fun l hl => ?_, hSpSav, fun n h8 h15 => ?_⟩
  · cases l with
    | v n =>
        dsimp only [fsZeroHigh64]
        split
        · rfl
        · exact hTy (.v n)
    | _ => exact hTy _
  · cases l with
    | v _ => simp [arm64GprCalleeSaved] at hl
    | _ => exact hGpr _ hl
  · dsimp only [fsZeroHigh64]
    split
    · simp only [Val.as128]
      have hTrunc : (((fs.savedPreserved (.v n)).as128.truncate 64).zeroExtend 128).truncate 64 =
          (fs.savedPreserved (.v n)).as128.truncate 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      rw [hTrunc]
      exact hV815 n h8 h15
    · exact hV815 n h8 h15

theorem fsCompat_entry (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) :
    FsCompat rb0 ab
      { entrySp := rb0.sp
        spOffset := 0
        ab := ab
        retAddr := rb0.x30
        savedPreserved := Arm64Loc.readMachineRegs rb0 } := by
  refine ⟨rfl, rfl, rfl, fun l => ?_, fun _ _ => rfl, rfl, fun n _ _ => rfl⟩
  cases l <;> rfl

theorem calleeSavedPreserved_of_fsCompat {rb0 rb' : MachineRegs}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {cc : CallConv Arm64Loc}
    (hCompat : FsCompat rb0 ab fs)
    (hSub : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hRet : ∀ l ∈ cc.preservedLocs, l ≠ .sp → Arm64Loc.readMachineRegs rb' l = fs.savedPreserved l)
    (hSp : rb'.sp = fs.entrySp) :
    CalleeSavedPreserved rb0 rb' := by
  rcases hCompat with ⟨hEntrySp, _, _, _, hGpr, _, hV815⟩
  have gprEq : ∀ (k : Nat) (hk : k < 31),
      Arm64Loc.x ⟨k, hk⟩ ∈ arm64GprCalleeSaved →
      Arm64Loc.x ⟨k, hk⟩ ∈ Arm64Loc.aapcs64Preserved →
      rb'.readGpr (BitVec.ofNat 5 k) = rb0.readGpr (BitVec.ofNat 5 k) := by
    intro k hk hMemGpr hMemPres
    have h1 := hRet (.x ⟨k, hk⟩) (hSub _ hMemPres) (by intro h; cases h)
    rw [hGpr _ hMemGpr] at h1
    simpa [Arm64Loc.readMachineRegs] using h1
  have dEq : ∀ (k : Nat) (hk : k < 32), 8 ≤ k → k ≤ 15 →
      Arm64Loc.v ⟨k, hk⟩ ∈ Arm64Loc.aapcs64Preserved →
      (rb'.readVReg128 (BitVec.ofNat 5 k)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 k)).truncate 64 := by
    intro k hk h8 h15 hMemPres
    have h1 := hRet (.v ⟨k, hk⟩) (hSub _ hMemPres) (by intro h; cases h)
    have hAs128 : rb'.readVReg128 (BitVec.ofNat 5 k) = (fs.savedPreserved (.v ⟨k, hk⟩)).as128 := by
      have := congrArg Val.as128 h1
      simpa [Arm64Loc.readMachineRegs] using this
    rw [hAs128]
    exact hV815 ⟨k, hk⟩ h8 h15
  exact
    { x19_eq := gprEq 19 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x20_eq := gprEq 20 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x21_eq := gprEq 21 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x22_eq := gprEq 22 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x23_eq := gprEq 23 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x24_eq := gprEq 24 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x25_eq := gprEq 25 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x26_eq := gprEq 26 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x27_eq := gprEq 27 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x28_eq := gprEq 28 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x29_eq := gprEq 29 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      sp_eq  := hSp.trans hEntrySp
      d8_eq  := dEq 8  (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d9_eq  := dEq 9  (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d10_eq := dEq 10 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d11_eq := dEq 11 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d12_eq := dEq 12 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d13_eq := dEq 13 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d14_eq := dEq 14 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d15_eq := dEq 15 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved]) }

theorem gpr_eq_of_calleeSaved {rb1 rb2 : MachineRegs} (hCs : CalleeSavedPreserved rb1 rb2)
    {l : Arm64Loc} (hl : l ∈ arm64GprCalleeSaved) :
    Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  simp only [arm64GprCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Arm64Loc.readMachineRegs]
  · exact congrArg (Val.int .w64) hCs.x19_eq
  · exact congrArg (Val.int .w64) hCs.x20_eq
  · exact congrArg (Val.int .w64) hCs.x21_eq
  · exact congrArg (Val.int .w64) hCs.x22_eq
  · exact congrArg (Val.int .w64) hCs.x23_eq
  · exact congrArg (Val.int .w64) hCs.x24_eq
  · exact congrArg (Val.int .w64) hCs.x25_eq
  · exact congrArg (Val.int .w64) hCs.x26_eq
  · exact congrArg (Val.int .w64) hCs.x27_eq
  · exact congrArg (Val.int .w64) hCs.x28_eq
  · exact congrArg (Val.int .w64) hCs.x29_eq

theorem d815_eq_of_calleeSaved {rb1 rb2 : MachineRegs} (hCs : CalleeSavedPreserved rb1 rb2)
    (n : Fin 32) (h8 : 8 ≤ n.val) (h15 : n.val ≤ 15) :
    (rb2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
  rcases n with ⟨k, hk⟩; dsimp only at h8 h15
  have hCases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hCs.d8_eq
  · exact hCs.d9_eq
  · exact hCs.d10_eq
  · exact hCs.d11_eq
  · exact hCs.d12_eq
  · exact hCs.d13_eq
  · exact hCs.d14_eq
  · exact hCs.d15_eq

end -- public section

private theorem calleeSaved_of_for {flavor : AbiFlavor} {rb1 rb2 : MachineRegs}
    (h : CalleeSavedPreservedFor flavor rb1 rb2) (hne : flavor ≠ .goInternal := by decide) :
    CalleeSavedPreserved rb1 rb2 :=
  h.toSysv hne

public section

@[expose] def PreservedSubFor (flavor : AbiFlavor) (cc : CallConv Arm64Loc) : Prop :=
  match flavor with
  | .sysv => ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs
  | .goInternal => ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs
  | .fixedX18 => False

theorem calleeSavedPreservedFor_of_fsCompat {outerFlavor : AbiFlavor}
    {rb0 rb' : MachineRegs} {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {cc : CallConv Arm64Loc}
    (hCompat : FsCompat rb0 ab fs)
    (hSub : PreservedSubFor outerFlavor cc)
    (hRet : ∀ l ∈ cc.preservedLocs, l ≠ .sp → Arm64Loc.readMachineRegs rb' l = fs.savedPreserved l)
    (hSp : rb'.sp = fs.entrySp) :
    CalleeSavedPreservedFor outerFlavor rb0 rb' := by
  cases outerFlavor with
  | sysv => exact calleeSavedPreserved_of_fsCompat hCompat hSub hRet hSp
  | fixedX18 => exact False.elim hSub
  | goInternal =>
      rcases hCompat with ⟨hEntrySp, _, _, _, hGpr, _, _⟩
      have gprEq : ∀ (k : Nat) (hk : k < 31),
          Arm64Loc.x ⟨k, hk⟩ ∈ arm64GprCalleeSaved →
          Arm64Loc.x ⟨k, hk⟩ ∈ Arm64Loc.goInternalPreserved →
          rb'.readGpr (BitVec.ofNat 5 k) = rb0.readGpr (BitVec.ofNat 5 k) := by
        intro k hk hMemGpr hMemPres
        have h1 := hRet (.x ⟨k, hk⟩) (hSub _ hMemPres) (by intro h; cases h)
        rw [hGpr _ hMemGpr] at h1
        simpa [Arm64Loc.readMachineRegs] using h1
      exact ⟨gprEq 28 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.goInternalPreserved]),
             gprEq 29 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.goInternalPreserved]),
             hSp.trans hEntrySp⟩

theorem calleeSavedPreservedFor_tail_trans {outerFlavor calleeFlavor : AbiFlavor}
    {cc : CallConv Arm64Loc} {rb0 rb1 rb2 : MachineRegs}
    (hSub : PreservedSubFor outerFlavor cc)
    (hCompatTail : arm64TailFlavorOk cc calleeFlavor = true)
    (h01 : CalleeSavedPreservedFor outerFlavor rb0 rb1)
    (h12 : CalleeSavedPreservedFor calleeFlavor rb1 rb2) :
    CalleeSavedPreservedFor outerFlavor rb0 rb2 := by
  cases outerFlavor with
  | fixedX18 => exact False.elim hSub
  | goInternal => exact CalleeSavedPreservedFor.trans h01 h12.toGoInternal
  | sysv =>
      have hX19Mem : Arm64Loc.x19 ∈ cc.preservedLocs :=
        hSub Arm64Loc.x19 (by simp [Arm64Loc.aapcs64Preserved])
      have hAnyTrue : (cc.preservedLocs.any fun l => arm64LocEq l Arm64Loc.x19) = true :=
        List.any_eq_true.mpr ⟨Arm64Loc.x19, hX19Mem, by decide⟩
      have hNeGo : calleeFlavor ≠ .goInternal := by
        cases calleeFlavor with
        | sysv => decide
        | fixedX18 => decide
        | goInternal =>
            unfold arm64TailFlavorOk at hCompatTail
            change (false || !(cc.preservedLocs.any fun l => arm64LocEq l Arm64Loc.x19)) = true at hCompatTail
            simp [hAnyTrue] at hCompatTail
      exact CalleeSavedPreserved.trans h01 (h12.toSysv hNeGo)

theorem gpr_eq_of_goInternal {rb1 rb2 : MachineRegs}
    (hCs : CalleeSavedPreservedFor .goInternal rb1 rb2)
    {l : Arm64Loc} (hl : l ∈ arm64GprCalleeSavedFor .goInternal) :
    Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  simp only [arm64GprCalleeSavedFor, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [Arm64Loc.readMachineRegs]
  · exact congrArg (Val.int .w64) hCs.1
  · exact congrArg (Val.int .w64) hCs.2.1

theorem sp_aligned_of_offset {sp : BitVec 64} {off : Int}
    (hSp : sp.toNat % 16 = 0) (hOff : off % 16 = 0) :
    ((sp + intToBv64 off) &&& 0xf#64) == 0#64 := by
  have h16 : (sp + intToBv64 off).toNat % 16 = 0 := by
    have hBvToNat : (intToBv64 off).toNat % 16 = 0 := by
      have hEq : (intToBv64 off).toNat = (off % ((2 ^ 64 : Nat) : Int)).toNat := by
        simp [intToBv64, BitVec.toNat_ofInt]
      rw [hEq]; omega
    rw [BitVec.toNat_add]
    omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using h16

end -- public section

private theorem hasInReg_iff_mem (pm : PreservedMap Arm64Loc) (l : Arm64Loc) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true ↔ (l, .inReg) ∈ pm := by
  induction pm with
  | nil => simp [PreservedMap.hasInReg]
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true, List.mem_cons,
        Prod.mk.injEq]
      constructor
      · intro h
        rcases h with hHead | hTail
        · cases sl with
          | inReg =>
              simp only [decide_eq_true_eq] at hHead
              exact Or.inl ⟨hHead.symm, rfl⟩
          | spilled _ _ => simp at hHead
        · exact Or.inr (ih.mp hTail)
      · intro h
        rcases h with ⟨rfl, rfl⟩ | hTail
        · exact Or.inl (by simp)
        · exact Or.inr (ih.mpr hTail)

private theorem preservedMap_v815_sync_aux {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {fullPm pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hSub : ∀ p ∈ pm, p ∈ fullPm)
    (hOk : arm64SavedOkAcrossFnSpecCallD64 fullPm = true)
    (hS2Eq : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 ⊢
      ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        (Arm64Loc.v n, .inReg) ∈ pm →
        Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)) pm s2 := by
  induction pm with
  | nil =>
      refine pure_sepConj_intro_left (fun _ _ _ hm => by cases hm) Entails.rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      have hMemFull : (l, st) ∈ fullPm := hSub (l, st) List.mem_cons_self
      have hSubRest : ∀ q ∈ rest, q ∈ fullPm := fun q hq => hSub q (List.mem_cons_of_mem _ hq)
      have hp := List.all_eq_true.mp hOk (l, st) hMemFull
      have hRec := ih hSubRest
      cases st with
      | spilled off w =>
          have hSavedEq : (fsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved l =
              fs.savedPreserved l := by
            cases l with
            | v n =>
                dsimp only [fsUpdateV8To15]
                split
                · rename_i hCond
                  rcases hCond with ⟨h8, h15, hIn⟩
                  have hDec : decide (8 ≤ n.val ∧ n.val ≤ 15) = true := decide_eq_true ⟨h8, h15⟩
                  simp only [hDec, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hp
                  rw [hIn] at hp; exact absurd hp.2 (by decide)
                · rfl
            | _ => rfl
          simp only [PreservedMap.interp, PreservedMap.entryRes, v4_sepConj, v4_ptsTo, hSavedEq]
          refine Entails.trans (sepConj_mono_right _ hRec) ?_
          refine Entails.trans
            (Q := ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, SavedLocState.inReg) ∈ rest →
                Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
              (ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)) rest s2))
            (by sep_perm) (pure_sepConj_elim_left fun hAll => ?_)
          refine pure_sepConj_intro_left ?_ Entails.rfl
          intro n h8 h15 hm
          cases hm with
          | tail _ hm' => exact hAll n h8 h15 hm'
      | inReg =>
          cases l with
          | x n =>
              simp only [decide_eq_true_eq] at hp
              have hMemGpr : Arm64Loc.x n ∈ arm64GprCalleeSaved := by
                rcases n with ⟨k, hk⟩; dsimp only at hp
                have hCases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
                    k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
                rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [arm64GprCalleeSaved]
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure, fsUpdateV8To15]
              have hEq2 : Arm64Loc.readLoc s2 (.x n) = Arm64Loc.readLoc s1 (.x n) :=
                hS2Eq (.x n) hMemGpr
              rw [hEq2]
              refine Entails.trans (sepConj_mono_right _ hRec) ?_
              refine Entails.trans
                (Q := ⌜∀ m : Fin 32, 8 ≤ m.val → m.val ≤ 15 → (Arm64Loc.v m, SavedLocState.inReg) ∈ rest →
                    Arm64Loc.readLoc s1 (.v m) = fs.savedPreserved (.v m)⌝ ∗
                  (⌜Arm64Loc.readLoc s1 (.x n) = fs.savedPreserved (.x n)⌝ ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)) rest s2))
                (by sep_perm) (pure_sepConj_elim_left fun hAll => ?_)
              refine pure_sepConj_intro_left ?_ Entails.rfl
              intro m h8 h15 hm
              cases hm with
              | tail _ hm' => exact hAll m h8 h15 hm'
          | v n =>
              simp only [decide_eq_true_eq] at hp
              rcases hp with ⟨h8, h15⟩
              have hHasIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq fullPm (.v n) = true :=
                (hasInReg_iff_mem fullPm (.v n)).mpr hMemFull
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure]
              refine pure_sepConj_elim_left fun hEq1 => ?_
              refine Entails.trans hRec (pure_sepConj_elim_left fun hAll => ?_)
              refine pure_sepConj_intro_left ?_ ?_
              · intro m hm8 hm15 hm
                cases hm with
                | head => exact hEq1
                | tail _ hm' => exact hAll m hm8 hm15 hm'
              · have hSelf : Arm64Loc.readLoc s2 (.v n) =
                    (fsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved (.v n) := by
                  simp only [fsUpdateV8To15, h8, h15, hHasIn, and_self, ↓reduceIte, Arm64Loc.readLoc,
                    MachineRegs.readVReg128_ofState]
                  rfl
                exact pure_sepConj_intro_left hSelf Entails.rfl
          | sp | flagN | flagZ | flagC | flagV =>
              simp at hp

public section

theorem preservedMap_v815_sync {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hOk : arm64SavedOkAcrossFnSpecCallD64 pm = true)
    (_hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hS2Eq : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 ⊢
      ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        (Arm64Loc.v n, .inReg) ∈ pm →
        Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsUpdateV8To15 pm fs (MachineRegs.ofState s2)) pm s2 :=
  preservedMap_v815_sync_aux (fun _ h => h) hOk hS2Eq

theorem fsCompat_updateV8To15 {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hCompat : FsCompat rb0 ab fs)
    (hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hSync : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm →
      Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)) :
    FsCompat rb0 ab (fsUpdateV8To15 pm fs (MachineRegs.ofState s2)) := by
  rcases hCompat with ⟨hSp, hRet, hAb, hTy, hGpr, hSpSav, hV815⟩
  refine ⟨hSp, hRet, hAb, fun l => ?_, fun l hl => ?_, hSpSav, fun n h8 h15 => ?_⟩
  · cases l with
    | v n =>
        dsimp only [fsUpdateV8To15]
        split
        · rfl
        · exact hTy (.v n)
    | _ => exact hTy _
  · cases l with
    | v _ => simp [arm64GprCalleeSaved] at hl
    | _ => exact hGpr _ hl
  · dsimp only [fsUpdateV8To15]
    split
    · rename_i hCond
      have hInMem : (Arm64Loc.v n, .inReg) ∈ pm :=
        (hasInReg_iff_mem pm (.v n)).mp hCond.2.2
      simp only [Val.as128]
      rw [d815_eq_of_calleeSaved hCs n h8 h15]
      have hEq := hSync n h8 h15 hInMem
      have h1 : (MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val) =
          (fs.savedPreserved (.v n)).as128 := by
        have := congrArg Val.as128 hEq
        simp only [Arm64Loc.readLoc, MachineRegs.readVReg128_ofState, Val.as128] at this ⊢
        exact this
      rw [h1]
      exact hV815 n h8 h15
    · exact hV815 n h8 h15

theorem preservedMap_interp_eq_of_other_x30 {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s s1 : _root_.Arm64.State}
    (hNoX30 : ∀ l, (l, .inReg) ∈ pm → l ≠ .x30)
    (hOther : ∀ l, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, sl⟩
      have hRest := ih (fun l' hl' => hNoX30 l' (List.mem_cons_of_mem _ hl'))
      simp only [PreservedMap.interp, hRest]
      cases sl with
      | spilled _ _ => rfl
      | inReg =>
          have hne := hNoX30 l List.mem_cons_self
          simp [PreservedMap.entryRes, arm64L0MachineOpt, hOther l hne]

end -- public section

private theorem arm64SavedOk_no_x30_inReg {pm : PreservedMap Arm64Loc}
    (hOk : arm64SavedOkAcrossFnSpecCallD64 pm = true) :
    ∀ l, (l, .inReg) ∈ pm → l ≠ .x30 := by
  intro l hMem
  have hp := List.all_eq_true.mp hOk (l, .inReg) hMem
  cases l with
  | x n =>
      simp only [decide_eq_true_eq] at hp
      intro heq; cases heq; exact absurd hp.2 (by decide)
  | v _ => intro heq; cases heq
  | sp | flagN | flagZ | flagC | flagV => simp at hp

public section

theorem arm64SavedOk_no_x30_inReg_for {flavor : AbiFlavor} {pm : PreservedMap Arm64Loc}
    (hOk : arm64SavedOkAcrossFnSpecCallD64For flavor pm = true) :
    ∀ l, (l, .inReg) ∈ pm → l ≠ .x30 := by
  cases flavor with
  | sysv | fixedX18 => exact arm64SavedOk_no_x30_inReg hOk
  | goInternal =>
      intro l hMem
      have hp := List.all_eq_true.mp hOk (l, .inReg) hMem
      cases l with
      | x n =>
          simp only [decide_eq_true_eq] at hp
          intro heq; cases heq; rcases hp with h | h <;> exact absurd h (by decide)
      | v _ | sp | flagN | flagZ | flagC | flagV => simp at hp

theorem preservedMap_goInternal_sync {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hOk : arm64SavedOkAcrossFnSpecCallD64For .goInternal pm = true)
    (hS2Eq : ∀ l ∈ arm64GprCalleeSavedFor .goInternal, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 ⊢
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 := by
  induction pm with
  | nil => exact Entails.rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      simp only [arm64SavedOkAcrossFnSpecCallD64For, List.all_cons, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hp, hRest⟩
      have hRec := ih hRest
      cases st with
      | spilled _ _ =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, v4_sepConj, v4_ptsTo]
          exact sepConj_mono_right _ hRec
      | inReg =>
          cases l with
          | x n =>
              simp only [decide_eq_true_eq] at hp
              have hMem : Arm64Loc.x n ∈ arm64GprCalleeSavedFor .goInternal := by
                rcases n with ⟨k, hk⟩; dsimp only at hp
                rcases hp with rfl | rfl <;> simp [arm64GprCalleeSavedFor]
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure]
              rw [hS2Eq (.x n) hMem]
              exact sepConj_mono_right _ hRec
          | v _ | sp | flagN | flagZ | flagC | flagV => simp at hp

theorem locMap_lookup_filter_key' (m : LocMap Arm64Loc) (P : Arm64Loc → Bool)
    (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (m.filter fun p => P p.1) l =
      if P l then @LocMap.lookup Arm64Loc arm64LocDecEq m l else none := by
  induction m with
  | nil => simp [LocMap.lookup]
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    cases hp : P l' with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq]
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq, ih]

@[expose] def FsCompatExact (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) : Prop :=
  fs.entrySp = rb0.sp ∧
  fs.retAddr = rb0.x30 ∧
  fs.ab = ab ∧
  fs.savedPreserved = Arm64Loc.readMachineRegs rb0

@[expose] def FsCompatOpt (exactPres : Bool) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) : Prop :=
  if exactPres then FsCompatExact rb0 ab fs else FsCompat rb0 ab fs

@[expose] def PresRel (exactPres : Bool) (cc : CallConv Arm64Loc) (rb0 rb' : MachineRegs)
    (outerFlavor : AbiFlavor := .sysv) : Prop :=
  if exactPres then CallConvPreserved cc rb0 rb' else CalleeSavedPreservedFor outerFlavor rb0 rb'

theorem fsCompatOpt_entry (exactPres : Bool) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) :
    FsCompatOpt exactPres rb0 ab
      { entrySp := rb0.sp
        spOffset := 0
        ab := ab
        retAddr := rb0.x30
        savedPreserved := Arm64Loc.readMachineRegs rb0 } := by
  cases exactPres with
  | true => exact ⟨rfl, rfl, rfl, rfl⟩
  | false => exact fsCompat_entry rb0 ab

theorem fsCompatOpt_entrySp {exactPres : Bool} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} (h : FsCompatOpt exactPres rb0 ab fs) :
    fs.entrySp = rb0.sp := by
  cases exactPres with
  | true => exact h.1
  | false => exact h.1

theorem fsCompatOpt_retAddr {exactPres : Bool} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} (h : FsCompatOpt exactPres rb0 ab fs) :
    fs.retAddr = rb0.x30 := by
  cases exactPres with
  | true => exact h.2.1
  | false => exact h.2.1

theorem fsCompatOpt_ab {exactPres : Bool} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} (h : FsCompatOpt exactPres rb0 ab fs) :
    fs.ab = ab := by
  cases exactPres with
  | true => exact h.2.2.1
  | false => exact h.2.2.1

theorem fsCompatOpt_savedPreserved_ty {exactPres : Bool} {rb0 : MachineRegs}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} (h : FsCompatOpt exactPres rb0 ab fs) :
    ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty := by
  cases exactPres with
  | true => intro l; rw [h.2.2.2]; exact Arm64Loc.readMachineRegs_ty rb0 l
  | false => exact h.2.2.2.1

theorem fsCompat_fsRestoreD64 {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {loc : Arm64Loc}
    (hCompat : FsCompat rb0 ab fs) (hV : ∃ n : Fin 32, loc = .v n) :
    FsCompat rb0 ab (fsRestoreD64 fs loc) := by
  rcases hV with ⟨nv, rfl⟩
  rcases hCompat with ⟨hSp, hRet, hAb, hTy, hGpr, hSpPres, hV815⟩
  refine ⟨hSp, hRet, hAb, fun l => ?_, fun l hl => ?_, ?_, fun n h8 h15 => ?_⟩
  · cases l with
    | v n =>
        dsimp only [fsRestoreD64]
        by_cases h : (Arm64Loc.v n : Arm64Loc) = .v nv
        · simp [h, Arm64Loc.ty]
        · simp [h]; exact hTy (.v n)
    | x n =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.x n ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy (.x n)
    | sp =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.sp ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy .sp
    | flagN =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.flagN ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy .flagN
    | flagZ =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.flagZ ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy .flagZ
    | flagC =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.flagC ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy .flagC
    | flagV =>
        dsimp only [fsRestoreD64]
        have hNe : Arm64Loc.flagV ≠ Arm64Loc.v nv := by intro h; cases h
        simp [hNe]; exact hTy .flagV
  · dsimp only [fsRestoreD64]
    have hNe : l ≠ Arm64Loc.v nv := by
      intro h; subst h; simp [arm64GprCalleeSaved] at hl
    simp [hNe]; exact hGpr l hl
  · dsimp only [fsRestoreD64]
    have hNe : Arm64Loc.sp ≠ Arm64Loc.v nv := by intro h; cases h
    simp [hNe]; exact hSpPres
  · rw [fsRestoreD64_vreg_trunc64]
    exact hV815 n h8 h15

theorem d64SpillsRes_fsUpdateV8To15 {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hSync : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm →
      Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n))
    (slots : List (Arm64Loc × Int)) :
    d64SpillsRes (fsUpdateV8To15 pm fs (MachineRegs.ofState s2)) slots =
      d64SpillsRes fs slots := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, off⟩
      simp only [d64SpillsRes, ih]
      congr 1
      unfold d64SpillRes
      have hTr : ((fsUpdateV8To15 pm fs (MachineRegs.ofState s2)).savedPreserved l).as128.truncate 64 =
          (fs.savedPreserved l).as128.truncate 64 := by
        cases l with
        | v n =>
            dsimp only [fsUpdateV8To15]
            split
            · rename_i hCond
              rcases hCond with ⟨h8, h15, hIn⟩
              simp only [Val.as128]
              rw [d815_eq_of_calleeSaved hCs n h8 h15]
              have hEq := hSync n h8 h15 ((hasInReg_iff_mem pm (.v n)).mp hIn)
              have h1 : (MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val) =
                  (fs.savedPreserved (.v n)).as128 := by
                have := congrArg Val.as128 hEq
                simp only [Arm64Loc.readLoc, MachineRegs.readVReg128_ofState, Val.as128] at this ⊢
                exact this
              rw [h1]
            · rfl
        | _ => rfl
      rw [hTr]
      rfl

end -- public section

private theorem presRel_of_fsCompatOpt {exactPres : Bool} {outerFlavor : AbiFlavor}
    {cc : CallConv Arm64Loc}
    {rb0 rb' : MachineRegs} {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hPres : PreservedSubFor outerFlavor cc)
    (hAll : ∀ l ∈ cc.preservedLocs, Arm64Loc.readMachineRegs rb' l = fs.savedPreserved l) :
    PresRel exactPres cc rb0 rb' outerFlavor := by
  cases exactPres with
  | true =>
      dsimp only [PresRel, ite_true]
      intro l hl
      rw [hAll l hl, hCompat.2.2.2]
  | false =>
      dsimp only [PresRel, Bool.false_eq_true, ↓reduceIte]
      have hC : FsCompat rb0 ab fs := hCompat
      have hSp : rb'.sp = fs.entrySp := by
        have hSpIn : Arm64Loc.sp ∈ cc.preservedLocs := by
          cases outerFlavor with
          | sysv => exact hPres .sp (by simp [Arm64Loc.aapcs64Preserved])
          | goInternal => exact hPres .sp (by simp [Arm64Loc.goInternalPreserved])
          | fixedX18 => exact False.elim hPres
        rw [hC.1]
        simpa [Arm64Loc.readMachineRegs, Val.as64] using congrArg Val.as64 ((hAll .sp hSpIn).trans hC.2.2.2.2.2.1)
      exact calleeSavedPreservedFor_of_fsCompat hC hPres (fun l hl _ => hAll l hl) hSp

public section

theorem envMatches_pushLocsAux_live' {locs : List Arm64Loc} {acc : LocMap Arm64Loc}
    {env : List Val} {s : _root_.Arm64.State}
    (hAcc : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc acc env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq locs acc)
      ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
  induction locs generalizing acc env with
  | nil => simpa [LocMap.pushLocsAux] using hAcc
  | cons l rest ih =>
    simp only [LocMap.pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (@LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      acc env s hAcc l)

theorem frame_forall_wand (F : SepProp) (P : List Val → SepProp) (k : List Val → SepProp) :
    (F ∗ ∀ₛ retVals : List Val, P retVals -∗ k retVals) ⊢
      ∀ₛ retVals : List Val, P retVals -∗ (F ∗ k retVals) := by
  apply sepForall_intro; intro rv
  apply sepImp_intro
  refine Entails.trans (Q := F ∗ ((∀ₛ rv' : List Val, P rv' -∗ k rv') ∗ P rv)) (by sep_perm) ?_
  exact sepConj_mono_right F (Entails.trans (sepConj_mono_left _ (sepForall_elim _ rv)) (sepImp_mp _ _))

theorem readReg64_of_readLoc_gpr_bridge (s : _root_.Arm64.State) (rt : Reg) (loc : Arm64Loc)
    (hloc : arm64GprLoc? rt = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 ((MachineRegs.ofState s).readReg64 rt) := by
  cases rt with
  | sp | xzr => simp [arm64GprLoc?] at hloc
  | gpr idx =>
    simp only [arm64GprLoc?] at hloc
    split at hloc
    · rename_i hlt
      injection hloc with hEq; subst hEq
      rw [Arm64Loc.readLoc_x_eq_readReg64]
      have hidx : BitVec.ofNat 5 idx.toNat = idx := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hidx, MachineRegs.readReg64_ofState]
    · cases hloc

theorem arm64LocListEq_sound' : ∀ {xs ys : List Arm64Loc},
    arm64LocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
      simp only [arm64LocListEq, Bool.and_eq_true] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1), arm64LocListEq_sound' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [arm64LocListEq] at h

theorem arm64LocMapEq_sound' : ∀ {xs ys : LocMap Arm64Loc},
    arm64LocMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1.1), h.1.2, arm64LocMapEq_sound' h.2]

theorem savedLocState_beq_sound' {a b : SavedLocState}
    (h : SavedLocState.beq a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [SavedLocState.beq, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rfl
  · rename_i o1 w1 o2 w2
    rcases h with ⟨ho, hw⟩; subst ho
    cases w1 <;> cases w2 <;> simp only [memWEq] at hw <;>
      try exact False.elim (Bool.false_ne_true hw)
    all_goals rfl

theorem arm64SavedMapEq_sound' : ∀ {xs ys : PreservedMap Arm64Loc},
    arm64SavedMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1.1), savedLocState_beq_sound' h.1.2, arm64SavedMapEq_sound' h.2]

theorem l1Ctx_dup_extract_erased {useTpidr : Bool} {ctx P : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ P) :
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ P) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
  have h1 : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ P := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) h))
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)

theorem l1Ctx_dup_mode_erased {useTpidr : Bool} {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ arm64ModeCtx .erased) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
  have h1 : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ arm64ModeCtx .erased := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_left _ _) effErased_to_channels))
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)

theorem allocas_nil_of_noLocalAllocas :
    ∀ (nextIdx : Nat) (chunks : List FrameChunk) (allocas : List AllocaSlot),
      frameChunksNoLocalAllocas chunks = true →
      checkFrameChunksAllocasAux nextIdx chunks allocas = true →
      allocas = []
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, hChk => by simp [checkFrameChunksAllocasAux] at hChk
  | nextIdx, .saved :: cs, allocas, hNo, hChk => by
      simp only [frameChunksNoLocalAllocas, List.all_cons, Bool.true_and] at hNo
      simp only [checkFrameChunksAllocasAux] at hChk
      exact allocas_nil_of_noLocalAllocas nextIdx cs allocas hNo hChk
  | nextIdx, .pad _ :: cs, allocas, hNo, hChk => by
      simp only [frameChunksNoLocalAllocas, List.all_cons, Bool.true_and] at hNo
      simp only [checkFrameChunksAllocasAux] at hChk
      exact allocas_nil_of_noLocalAllocas nextIdx cs allocas hNo hChk
  | _, .localAlloca _ _ :: _, _, hNo, _ => by
      simp [frameChunksNoLocalAllocas] at hNo

theorem l1StepRel_gprWrite_step
    {useTpidr : Bool}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {st : Arm64StepState}
    {w : RegWidth} {rd : Reg} {val : BitVec 64} {n : Nat} {valVar : VarId} {lm' : LocMap Arm64Loc}
    {pushed env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hLen : pushed.length = n)
    (hHead : envGet (pushed ++ env) valVar =
      .int .w64 (match w with | .W64 => val | .W32 => (val.truncate 32).zeroExtend 64))
    (hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap n) valVar = some lm') :
    let rb' := (MachineRegs.ofState s).writeReg w rd val
    let s' := arm64ApplyRegs rb' s
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' (pushed ++ env) s' ∧
    s'.sp = s.sp ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∧
    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
  intro rb' s'
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb' s
  have hShiftMatch : ∀ l v0, @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap n) l = some v0 →
      envGet (pushed ++ env) v0 = Arm64Loc.readLoc s l := by
    intro l v0 hlu
    rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
    cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
    | none => simp [hlu0] at hlu
    | some v1 =>
        simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
        have hGe : envGet (pushed ++ env) (v1 + n) = envGet env v1 := by
          simp only [envGet, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel]
        rw [hGe]; exact (hMatch l v1 hlu0).symm
  have hNoOp : (∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) →
      lm' = LocMap.shift st.locMap n →
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' (pushed ++ env) s' ∧
      s'.sp = s.sp ∧ s'.tpidrEl0 = s.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
    intro hAllEq hLmEq
    have hSp' : s'.sp = s.sp := by
      have h1 := hAllEq .sp
      simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1; exact h1
    have hPres : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
      induction st.savedMap with
      | nil => rfl
      | cons p rest ih =>
          rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
          cases st0 with
          | spilled _ _ => rfl
          | inReg => simp only [PreservedMap.entryRes, l0_readLoc, hAllEq l]
    have hRet : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
      cases st.retState with
      | spilled _ _ => simp [retAddrRes]
      | inReg =>
          cases cc.callerReturnSlot <;> simp [retAddrRes, l0_readLoc, l0_lrLoc, hAllEq .x30]
    refine ⟨?_, hSp', hTls', hPres, hRet⟩
    intro l v hlu; rw [hLmEq] at hlu; rw [hAllEq l]; exact (hShiftMatch l v hlu).symm
  cases hRd : rd with
  | sp => simp [checkGprWriteUpdate, hRd] at hGpr
  | xzr =>
      simp only [checkGprWriteUpdate, hRd, Option.some.injEq] at hGpr
      refine hNoOp (fun l => ?_) hGpr.symm
      have hW : (MachineRegs.ofState s).writeReg w .xzr val = MachineRegs.ofState s := by
        cases w <;> simp [MachineRegs.writeReg, MachineRegs.writeReg64]
      dsimp only [s', rb']; rw [hRd, hW, arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  | gpr idx =>
      simp only [checkGprWriteUpdate, hRd] at hGpr
      cases hLoc : arm64GprLoc? (.gpr idx) with
      | none =>
          simp only [hLoc, Option.some.injEq] at hGpr
          have hIdx31 : idx = 31#5 := by
            simp only [arm64GprLoc?] at hLoc
            split at hLoc
            · cases hLoc
            · rename_i hge
              apply BitVec.eq_of_toNat_eq
              have hLt : idx.toNat < 32 := idx.isLt
              show idx.toNat = 31; omega
          refine hNoOp (fun l => ?_) hGpr.symm
          have hW : (MachineRegs.ofState s).writeReg w (.gpr 31#5) val = MachineRegs.ofState s := by
            have h1 := MachineRegs.ofState_writeReg s w (.gpr 31#5) val
            rw [← h1]
            have hS : s.writeReg w (.gpr 31#5) val = s := by
              cases w <;> simp [_root_.Arm64.CpuState.writeReg, _root_.Arm64.CpuState.writeReg64]
            rw [hS]
          dsimp only [s', rb']; rw [hRd, hIdx31, hW, arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
      | some loc =>
          simp only [hLoc] at hGpr
          cases hClob : canClobberLoc cc st loc with
          | false => simp [hClob] at hGpr
          | true =>
              simp only [hClob, ↓reduceIte, Option.some.injEq] at hGpr
              have hlt : idx.toNat < 31 ∧ loc = .x ⟨idx.toNat, by
                  simp only [arm64GprLoc?] at hLoc; split at hLoc <;> simp_all⟩ := by
                simp only [arm64GprLoc?] at hLoc
                split at hLoc
                · rename_i hlt0; cases hLoc; exact ⟨hlt0, rfl⟩
                · cases hLoc
              rcases hlt with ⟨hlt0, hLocEq⟩
              let resVal : BitVec 64 := match w with | .W64 => val | .W32 => (val.truncate 32).zeroExtend 64
              have hRb'Eq : rb' = MachineRegs.ofState (Arm64Loc.writeLoc s loc (.int .w64 resVal)) := by
                have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
                have hNe31 : (idx == 31#5) = false := by
                  rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt0 (by decide)
                have hW : Arm64Loc.writeLoc s loc (.int .w64 resVal) = s.writeReg w (.gpr idx) val := by
                  rw [hLocEq]; cases w <;>
                    simp [resVal, Arm64Loc.writeLoc, Val.as64, hBit,
                      _root_.Arm64.CpuState.writeReg, _root_.Arm64.CpuState.writeReg64, hNe31]
                rw [hW, MachineRegs.ofState_writeReg]; dsimp only [rb']; rw [hRd]
              have hReadEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s' l =
                  Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 resVal)) l := by
                intro l; rw [arm64ApplyRegs_readLoc, hRb'Eq]; exact Arm64Loc.readMachineRegs_ofState _ l
              have hLocTy : loc.ty = .int .w64 := by rw [hLocEq]
              have hSp' : s'.sp = s.sp := by
                have hNeSp : loc ≠ .sp := by rw [hLocEq]; intro h; cases h
                have h1 := hReadEq .sp
                rw [Arm64Loc.readLoc_writeLoc_other s hNeSp] at h1
                simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1; exact h1
              have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  lm' (pushed ++ env) s' := by
                rw [← hGpr]; intro l v hlu; rw [hReadEq l]
                by_cases hld : l = loc
                · subst hld
                  rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                  rw [Arm64Loc.readLoc_writeLoc_same s l (.int .w64 resVal) hLocTy.symm]
                  cases w <;> exact hHead.symm
                · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld] at hlu
                  rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
                  exact (hShiftMatch l v hlu).symm
              have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false := by
                simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
              have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true := by
                simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
              have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
                have h1 : ∀ pm : PreservedMap Arm64Loc,
                    (∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
                      Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) →
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s' =
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s := by
                  intro pm; induction pm with
                  | nil => intro _; rfl
                  | cons p rest ih =>
                      intro hAg; rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp]
                      rw [ih (fun l0 hl0 => hAg l0 (by
                        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]; exact Or.inr hl0))]
                      cases st0 with
                      | spilled _ _ => rfl
                      | inReg =>
                          have hL := hAg l (by simp [PreservedMap.hasInReg])
                          simp only [PreservedMap.entryRes, l0_readLoc, hL]
                refine h1 st.savedMap fun l hl => ?_
                rw [hReadEq l]
                have hne : l ≠ loc := by intro heq; subst heq; rw [hl] at hNotSaved; cases hNotSaved
                exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
              have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
                cases hRS : st.retState with
                | spilled _ _ => simp [retAddrRes]
                | inReg =>
                    cases hSl : cc.callerReturnSlot with
                    | true => simp [retAddrRes, hSl]
                    | false =>
                        have hne : loc ≠ .x30 := by
                          intro hEq; subst hEq; simp [retAddrDisjoint, hRS, hSl] at hRetDisj
                        have hX30 : Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30 := by
                          rw [hReadEq .x30]; exact Arm64Loc.readLoc_writeLoc_other s hne _
                        simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hX30]
              exact ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩

theorem wpAtEff_uninitBupd_elim
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P R : SepProp} {cont : BitVec 64 → SepProp}
    (h : (P ∗ R) ⊢ WpAtEff onExit pc cont) :
    (P ∗ uninitBupd arm64V4Arch.logic R) ⊢ WpAtEff onExit pc cont := by
  refine Entails.trans (uninitBupd_frame_l arm64V4Arch.logic P R) ?_
  exact uninitBupd_elim arm64V4Arch.logic h
    (AtomSep.Effects.instElimBupdWpAtEff onExit pc cont).1
    fun addr len P' hP' => AtomSep.Effects.WpAtEff.materialize_uninit addr len hP'

theorem wpAtEff_load_branch_erased
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {n : Nat} {P : SepProp} {k : List (BitVec 8) → SepProp}
    {cont : BitVec 64 → SepProp}
    (hPts : ∀ (dq : Dfrac) (bs : List (BitVec 8)), bs.length = n →
      (P ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k bs)) ⊢ WpAtEff onExit pc cont) :
    (P ∗ uninitBupd arm64V4Arch.logic
      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k bs)) ∨ₛ
       (ptsToUninit ea n ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ ptsTo ea .full bs -∗ k bs))) ⊢
      WpAtEff onExit pc cont := by
  refine wpAtEff_uninitBupd_elim ?_
  refine Entails.trans (Q :=
    ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k bs)) ∨ₛ
     (ptsToUninit ea n ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ ptsTo ea .full bs -∗ k bs)) ∗ P)
    (by sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · simp only [sepExists_sepConj_left]
    refine sepExists_elim fun dq => sepExists_elim fun bs => ?_
    refine Entails.trans (Q := ⌜bs.length = n⌝ ∗ (P ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k bs)))
      (by sep_perm) (pure_sepConj_elim_left (hPts dq bs))
  · refine Entails.trans (Q :=
      ptsToUninit ea n ∗
      (P ∗ ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ ptsTo ea .full bs -∗ k bs))
      (by sep_perm) ?_
    refine AtomSep.Effects.WpAtEff.materialize_uninit ea n fun bs hLen => ?_
    have hInst := sepForall_elim
      (fun bs' : List (BitVec 8) => ⌜bs'.length = n⌝ -∗ ptsTo ea .full bs' -∗ k bs') bs
    have hPureElim :
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = n⌝ -∗ ptsTo ea .full bs' -∗ k bs') ⊢
          (ptsTo ea .full bs -∗ k bs) :=
      Entails.trans (pure_sepConj_intro_left hLen hInst)
        (Entails.trans
          (Q := (⌜bs.length = n⌝ -∗ ptsTo ea .full bs -∗ k bs) ∗ ⌜bs.length = n⌝)
          (by sep_perm) (sepImp_mp _ _))
    refine Entails.trans (Q :=
      P ∗ ptsTo ea .full bs ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = n⌝ -∗ ptsTo ea .full bs' -∗ k bs'))
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hPureElim)) (hPts .full bs hLen)

theorem checkTermFreeSlots_jump {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (hChk : checkTermFreeSlots blocks initFreeSlots freeSlots term = true)
    (hMem : tgt ∈ termTargets term) (hGet : blocks[tgt]? = some bh) :
    permSlots freeSlots bh.freeSlots = true := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [checkTermFreeSlots, hGet] at hChk; exact hChk
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [checkTermFreeSlots] at hChk
      cases ht : blocks[t]? <;> cases he : blocks[e]? <;> simp [ht, he] at hChk
      rcases hMem with rfl | rfl
      · rw [ht] at hGet; injection hGet with hEq; subst hEq; exact hChk.1
      · rw [he] at hGet; injection hGet with hEq; subst hEq; exact hChk.2
  | ret _ | unreachable | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [termTargets] at hMem
  | switch _ arms defTgt =>
      simp only [checkTermFreeSlots, Bool.and_eq_true, List.all_eq_true] at hChk
      rcases hChk with ⟨hArms, hDef⟩
      simp only [termTargets, List.mem_append, List.mem_map] at hMem
      rcases hMem with ⟨⟨t, a⟩, hIn, rfl⟩ | hInDef
      · have hArm := hArms (t, a) hIn
        simp only [hGet] at hArm; exact hArm
      · cases defTgt with
        | none => simp at hInDef
        | some p =>
            rcases p with ⟨dBlk, _⟩
            simp only [List.mem_singleton] at hInDef; subst hInDef
            simp only [hGet] at hDef; exact hDef

theorem checkTermFreeSlots_ret {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {retVars : List VarId}
    (hChk : checkTermFreeSlots blocks initFreeSlots freeSlots (.ret retVars) = true) :
    permSlots freeSlots initFreeSlots = true := hChk

theorem arm64WpSyscall_frame (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4Arch.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  dsimp only [arm64V4Arch, arm64WpSyscall]
  cases lm with
  | traced =>
      ipm enter as [_, pure hF]
      exact False.elim hF
  | erased =>
  cases arm64SyscallContract.whitelist nr with
  | none =>
      dsimp only
      ipm enter as [_, pure hF]
      exact False.elim hF
  | some sc =>
      dsimp only
      cases sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite
          ipm have hRes from hyp hW with [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite]
          ipm goal exact hRes
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite, onExit', hSub
          ipm have hWp from hyp hW with
            [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite, val onExit', hyp hSub]
          ipm have hF consuming [hWp, hR] by AtomSep.Effects.wpAtEff_frame R
          have hPostMono : ∀ pc' : BitVec 64,
              ((⌜pc' = pc + 4#64⌝ ∗ arm64DitInv .erased ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes .erased tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  k (.int .w64 r)) ∗ R) ⊢
              (⌜pc' = pc + 4#64⌝ ∗ arm64DitInv .erased ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes .erased tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  (R ∗ k (.int .w64 r))) := by
            intro pc'
            ipm enter as [[pure hPc, [hDit, [hTp, ⟨r, ⟨tr', [hLk, [hRegs, hK]]⟩⟩]]], hR0]
            ipm goal split
            · ipm goal pure; exact hPc
            · ipm goal split left [hDit]
              · ipm goal exact hDit
              · ipm goal split left [hTp]
                · ipm goal exact hTp
                · ipm goal exists r, tr'
                  ipm frame!
          ipm have hF2 consuming hF by AtomSep.Effects.wpAtEff_mono hPostMono
          ipm goal exact hF2

theorem l1Ctx_dup_step_erased {useTpidr : Bool} {ctx P : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ P) :
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
       l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ P) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
  ipm enter as [hL]
  ipm have [hL, hL2] consuming hL by
    Entails.of_eq (pers_dup (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)))
  ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
  ipm have [hL, hD] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) h
  ipm frame!

theorem l1Ctx_dup_eff_ctx_erased {useTpidr : Bool} {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ effErased ∗ ctx) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
  have hEC : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEC)

theorem matchArm64OpPrefix_sound :
    ∀ {pref ops rest : List Op},
      matchArm64OpPrefix pref ops = some rest → ops = pref ++ rest
  | [], ops, rest, h => by simp [matchArm64OpPrefix] at h; exact h
  | _ :: _, [], _, h => by simp [matchArm64OpPrefix] at h
  | e :: es, o :: os, rest, h => by
      simp only [matchArm64OpPrefix] at h
      split at h
      · rename_i hEq
        rw [arm64OpEq_iff] at hEq
        subst hEq
        simpa using congrArg (List.cons e) (matchArm64OpPrefix_sound h)
      · cases h

theorem arm64GprLoc?_eq_gpr {rd : Reg} {loc : Arm64Loc} (hGpr : arm64GprLoc? rd = some loc) :
    ∃ idx : BitVec 5, ∃ hlt : idx.toNat < 31, rd = .gpr idx ∧ loc = .x ⟨idx.toNat, hlt⟩ := by
  cases rd with
  | sp | xzr => simp [arm64GprLoc?] at hGpr
  | gpr idx =>
      simp only [arm64GprLoc?] at hGpr
      split at hGpr
      · rename_i hlt; cases hGpr; exact ⟨idx, hlt, rfl, rfl⟩
      · cases hGpr

theorem arm64_readReg64_of_gprLoc {s : _root_.Arm64.State} {rn : Reg} {rnLoc : Arm64Loc}
    {env : List Val} {locMap : LocMap Arm64Loc} {rnVar : VarId}
    (hGpr : arm64GprLoc? rn = some rnLoc)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hLu : arm64Lookup locMap rnLoc = some rnVar) :
    (MachineRegs.ofState s).readReg64 rn = (envGet env rnVar).as64 := by
  rcases arm64GprLoc?_eq_gpr hGpr with ⟨idx, hlt, rfl, rfl⟩
  have hR := hMatch (.x ⟨idx.toNat, hlt⟩) rnVar hLu
  have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
  have hRead : Arm64Loc.readLoc s (.x ⟨idx.toNat, hlt⟩) =
      Val.int .w64 ((MachineRegs.ofState s).readReg64 (.gpr idx)) := by
    have hidx : idx ≠ 31#5 := by
      intro h; subst h; simp at hlt
    rw [← Arm64Loc.readMachineRegs_ofState s]
    simp [Arm64Loc.readMachineRegs, MachineRegs.readReg64, hBit, hidx]
  rw [hRead] at hR
  exact congrArg Val.as64 hR

theorem arm64_writeGpr_l1StepRel
    {useTpidr : Bool}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {st : Arm64StepState}
    {tp : BitVec 64} {env envRest : List Val} {tr' : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {rd : Reg} {loc : Arm64Loc} {v : BitVec 64} {shiftN : Nat}
    (hGpr : arm64GprLoc? rd = some loc)
    (hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hEnvShift : ∀ idx, envGet (Val.int .w64 v :: envRest) (idx + shiftN) = envGet env idx) :
    let rb' := (MachineRegs.ofState s).writeReg64 rd v
    let s' := arm64ApplyRegs rb' s
    (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ⊢
    L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap shiftN) loc 0)
      st.savedMap st.retState (Val.int .w64 v :: envRest) tr' s' := by
  intro rb' s'
  rcases arm64GprLoc?_eq_gpr hGpr with ⟨idx, hlt, hRdEq, hLocEq⟩
  have hRb'Eq : rb' = MachineRegs.ofState (Arm64Loc.writeLoc s loc (.int .w64 v)) := by
    have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
    have hNe31 : (idx == 31#5) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt (by decide)
    have hW : Arm64Loc.writeLoc s loc (.int .w64 v) = s.writeReg64 (.gpr idx) v := by
      rw [hLocEq]
      simp [Arm64Loc.writeLoc, Val.as64, hBit, _root_.Arm64.CpuState.writeReg64, hNe31]
    rw [hW, MachineRegs.ofState_writeReg64]
    dsimp only [rb']; rw [hRdEq]
  have hReadEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s' l =
      Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 v)) l := by
    intro l
    rw [arm64ApplyRegs_readLoc, hRb'Eq]
    exact Arm64Loc.readMachineRegs_ofState _ l
  have hLocTy : loc.ty = .int .w64 := by rw [hLocEq]
  have hSp' : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by
    have hNeSp : loc ≠ .sp := by rw [hLocEq]; intro h; cases h
    have h1 := hReadEq .sp
    rw [Arm64Loc.readLoc_writeLoc_other s hNeSp] at h1
    simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
    exact h1.trans hSpEq
  have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap shiftN) loc 0)
      (Val.int .w64 v :: envRest) s' := by
    intro l vr hlu
    rw [hReadEq l]
    by_cases hld : l = loc
    · subst hld
      rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
      rw [Arm64Loc.readLoc_writeLoc_same s l (.int .w64 v) hLocTy.symm]
      rfl
    · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
          @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
      cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
      | none => simp [hlu0] at hlu
      | some v0 =>
          simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
          rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld), hEnvShift v0]
          exact hMatch l v0 hlu0
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
    have h1 : ∀ pm : PreservedMap Arm64Loc,
        (∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
          Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) →
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s' =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s := by
      intro pm; induction pm with
      | nil => intro _; rfl
      | cons p rest ih =>
          intro hAg
          rcases p with ⟨l, st0⟩
          simp only [PreservedMap.interp]
          have hRest := ih (fun l0 hl0 => hAg l0 (by
            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
            exact Or.inr hl0))
          rw [hRest]
          cases st0 with
          | spilled _ _ => rfl
          | inReg =>
              have hL : Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
                hAg l (by simp [PreservedMap.hasInReg])
              simp only [PreservedMap.entryRes, l0_readLoc, hL]
    refine h1 st.savedMap fun l hl => ?_
    rw [hReadEq l]
    have hne : l ≠ loc := by intro heq; subst heq; rw [hl] at hNotSaved; cases hNotSaved
    exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
    cases hRS : st.retState with
    | spilled _ _ => simp [retAddrRes]
    | inReg =>
        cases hSl : cc.callerReturnSlot with
        | true => simp [retAddrRes, hSl]
        | false =>
            have hne : loc ≠ .x30 := by
              intro hEq; subst hEq
              simp [retAddrDisjoint, hRS, hSl] at hRetDisj
            have hX30 : Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30 := by
              rw [hReadEq .x30]
              exact Arm64Loc.readLoc_writeLoc_other s hne _
            simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hX30]
  have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
    simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
  have hTls' : s'.tpidrEl0 = tp := by simp [s', arm64ApplyRegs_tpidr, hTlsEq]
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hState', hPresEq, hRetEq]
  refine pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ ?_
  sep_perm

theorem bindMissingSvcArgs_sound
    {svcNoTpidr : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {s : _root_.Arm64.State} {k : List Val → SepProp} :
    ∀ (locs : List Arm64Loc),
      (∀ l ∈ locs, l.ty = .int .w64) →
      ∀ (lm lm' : LocMap Arm64Loc) (n0 n1 : Nat) (remOps opsRest : List Op) (env : List Val),
        bindMissingSvcArgs locs lm n0 remOps = some (lm', n1, opsRest) →
        @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s →
        ∃ (prefixVals : List Val),
          prefixVals.length = n1 - n0 ∧
          n0 ≤ n1 ∧
          @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' (prefixVals ++ env) s ∧
          (wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit remOps env k ⊢
            wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit opsRest (prefixVals ++ env) k)
  | [], _, lm, lm', n0, n1, remOps, opsRest, env, hChk, hMatch => by
      simp only [bindMissingSvcArgs, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl, rfl⟩
      exact ⟨[], by simp, Nat.le_refl _, hMatch, Entails.rfl⟩
  | l :: ls, hTys, lm, lm', n0, n1, remOps, opsRest, env, hChk, hMatch => by
      have hTyL : l.ty = .int .w64 := hTys l (List.mem_cons_self)
      have hTyLs : ∀ l' ∈ ls, l'.ty = .int .w64 := fun l' hl' => hTys l' (List.mem_cons_of_mem _ hl')
      simp only [bindMissingSvcArgs] at hChk
      cases hLu : arm64Lookup lm l with
      | some v =>
          rw [hLu] at hChk
          exact bindMissingSvcArgs_sound (svcNoTpidr := svcNoTpidr) ls hTyLs lm lm' n0 n1 remOps opsRest env hChk hMatch
      | none =>
          rw [hLu] at hChk
          cases remOps with
          | nil => cases hChk
          | cons op ops1 =>
              cases op with
              | undef ty =>
                  cases ty with
                  | int w =>
                      cases w with
                      | w64 =>
                          have hMatch1 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                              (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lm 1) l 0)
                              (Arm64Loc.readLoc s l :: env) s :=
                            @LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                              lm env s hMatch l
                          rcases bindMissingSvcArgs_sound (svcNoTpidr := svcNoTpidr) ls hTyLs
                              (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lm 1) l 0)
                              lm' (n0 + 1) n1 ops1 opsRest (Arm64Loc.readLoc s l :: env) hChk hMatch1
                            with ⟨pv, hLen, hLe, hMatch', hEnt⟩
                          have hTyRead : (Arm64Loc.readLoc s l).ty = .int .w64 := by
                            rw [Arm64Loc.readLoc_ty, hTyL]
                          have hUndef : wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit (.undef (.int .w64)) env
                              (fun env1 => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit ops1 env1 k) ⊢
                              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit ops1 (Arm64Loc.readLoc s l :: env) k :=
                            Entails.trans
                              (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx cfg ab onExit (.undef (.int .w64)) env _)
                              (wpOp_undef_bind arm64L0Machine .erased envCtx cfg ab onExit (.int .w64) env _ s l hTyRead)
                          refine ⟨pv ++ [Arm64Loc.readLoc s l], ?_, by omega, ?_, ?_⟩
                          · simp [hLen]; omega
                          · simpa [List.append_assoc] using hMatch'
                          · simpa [wpOps, List.append_assoc] using Entails.trans hUndef hEnt
                      | w8 | w16 | w32 => cases hChk
                  | bool | v128 => cases hChk
              | _ => cases hChk

theorem checkArm64SvcRegs_match {locMap : LocMap Arm64Loc} {nrVar : VarId}
    {sysArgs : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hRegsChk : checkArm64SvcRegs locMap nrVar sysArgs = true) :
    arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env sysArgs)
      (MachineRegs.ofState s) := by
  simp only [checkArm64SvcRegs, Bool.and_eq_true, beq_iff_eq] at hRegsChk
  rcases hRegsChk with ⟨hNr, hArgs⟩
  have h8 := hMatch arm64SyscallNrLoc nrVar hNr
  have hPref : ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsPrefixVars locMap locs vars = true →
      ∀ (i : Nat) (v : Val), (envGetList env vars)[i]? = some v →
        ∃ l, locs[i]? = some l ∧ Arm64Loc.readLoc s l = v := by
    intro locs
    induction locs with
    | nil =>
        intro vars h i v hv
        cases vars with
        | nil => simp [envGetList] at hv
        | cons _ _ => simp [checkLocsPrefixVars] at h
    | cons l rest ih =>
        intro vars h i v hv
        cases vars with
        | nil => simp [envGetList] at hv
        | cons u us =>
            simp only [checkLocsPrefixVars, Bool.and_eq_true, beq_iff_eq] at h
            cases i with
            | zero =>
                simp only [envGetList, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hv
                exact ⟨l, rfl, by rw [← hv]; exact hMatch l u h.1⟩
            | succ i' =>
                simp only [envGetList, List.map_cons, List.getElem?_cons_succ] at hv
                rcases ih h.2 i' v hv with ⟨l', hAt, hEq⟩
                exact ⟨l', hAt, hEq⟩
  have hAt : ∀ (i : Nat) (l : Arm64Loc), arm64SyscallArgLocs[i]? = some l →
      ∀ v, (envGetList env sysArgs)[i]? = some v → Arm64Loc.readLoc s l = v := by
    intro i l hL v hv
    rcases hPref hArgs i v hv with ⟨l', hL', hEq⟩
    rw [hL] at hL'; cases hL'; exact hEq
  refine ⟨by simp only [Arm64Loc.readLoc] at h8; rw [← h8]; rfl,
    fun v hv => by have h := hAt 0 (.x 0) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl,
    fun v hv => by have h := hAt 1 (.x 1) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl,
    fun v hv => by have h := hAt 2 (.x 2) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl,
    fun v hv => by have h := hAt 3 (.x 3) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl,
    fun v hv => by have h := hAt 4 (.x 4) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl,
    fun v hv => by have h := hAt 5 (.x 5) rfl v hv; simp [Arm64Loc.readLoc] at h; rw [← h]; rfl⟩

theorem envGet_cons_zero (x : Val) (xs : List Val) : envGet (x :: xs) 0 = x := rfl

theorem envGet_cons_succ (x : Val) (xs : List Val) (i : Nat) : envGet (x :: xs) (i + 1) = envGet xs i := rfl

theorem val_asInt_w64_eq_as64 (v : Val) : v.asInt .w64 = v.as64 := by
  cases v with
  | int w x => cases w <;> rfl
  | bool _ | v128 _ => rfl

theorem matchAtomDataOrSymRef_sound {pl : LinkPlacement} {envCtx : Arm64EnvCtx}
    {hints : Arm64AtomHints} {sym : SymId} {symAddend : Int} {target : TargetRef} {addend : Int}
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hOk : matchAtomDataOrSymRef hints sym symAddend target addend = true) :
    envCtx.symAddr sym + BitVec.ofInt 64 symAddend = pl.resolveTarget target addend := by
  unfold matchAtomDataOrSymRef at hOk
  rw [Bool.or_eq_true] at hOk
  rcases hOk with hDataAny | hSymAny
  · rw [List.any_eq_true] at hDataAny
    rcases hDataAny with ⟨desc, hDescMem, hDescCond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hDescCond
    rcases hDescCond with ⟨⟨⟨hSymEq, hSymAddEq⟩, hDescTgtEq⟩, hDescAddEq⟩
    rw [← hSymEq, ← hSymAddEq, ← hDescTgtEq, ← hDescAddEq]
    exact hDataRefs desc hDescMem
  · rw [List.any_eq_true] at hSymAny
    rcases hSymAny with ⟨desc, hDescMem, hDescCond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hDescCond
    rcases hDescCond with ⟨⟨hSymEq, hDescTgtEq⟩, hDescAddEq⟩
    rw [← hSymEq, hSyms desc hDescMem]
    dsimp only [LinkPlacement.resolveTarget]
    rw [hDescTgtEq, ← hDescAddEq, BitVec.ofInt_add, BitVec.add_assoc]

theorem arm64L0Machine_wpAtEffAt_eq
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc nextPc : BitVec 64) (Q : SepProp) :
    arm64L0Machine.wpAtEffAt onExit pc nextPc Q =
      WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗ Q) := rfl

@[expose] def tpidrOpt (tpidrMode : Option Dfrac) (tp : BitVec 64) : SepProp :=
  match tpidrMode with
  | none => emp
  | some dq => tpidrOwn dq tp

theorem removeD64Spill?_sound (fs : FrameState Arm64Loc) {loc : Arm64Loc} {off : Int}
    {slots slots' : List (Arm64Loc × Int)}
    (h : removeD64Spill? loc off slots = some slots') :
    d64SpillsRes fs slots = (d64SpillRes fs loc off ∗ d64SpillsRes fs slots') := by
  induction slots generalizing slots' with
  | nil => simp [removeD64Spill?] at h
  | cons p xs ih =>
      rcases p with ⟨l, o⟩
      simp only [removeD64Spill?] at h
      split at h
      · rename_i hEq
        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
        have hl : l = loc := arm64LocIdx_inj (eq_of_beq hEq.1)
        have ho : o = off := hEq.2
        subst hl; subst ho; injection h with hxs; subst hxs; rfl
      · cases hRec : removeD64Spill? loc off xs with
        | none => rw [hRec] at h; cases h
        | some ys =>
            rw [hRec] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h
            simp only [d64SpillsRes]
            rw [ih hRec]
            sep_perm

theorem permD64Spills_sound (fs : FrameState Arm64Loc) :
    ∀ {xs ys : List (Arm64Loc × Int)},
      permD64Spills xs ys = true → d64SpillsRes fs xs = d64SpillsRes fs ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [permD64Spills] at h
  | (l, o) :: xs, ys, h => by
      simp only [permD64Spills] at h
      cases hRem : removeD64Spill? l o ys with
      | none => rw [hRem] at h; cases h
      | some ys' =>
          rw [hRem] at h
          simp only [d64SpillsRes]
          rw [removeD64Spill?_sound fs hRem, permD64Spills_sound fs h]

end -- public section

private theorem d64SpillRes_fsRestoreD64 (fs : FrameState Arm64Loc) (loc loc' : Arm64Loc) (off : Int) :
    d64SpillRes (fsRestoreD64 fs loc) loc' off = d64SpillRes fs loc' off := by
  unfold d64SpillRes
  cases loc' with
  | v n => rw [fsRestoreD64_vreg_trunc64]; rfl
  | x n =>
      dsimp only [fsRestoreD64]
      split
      · next hEq => subst hEq; simp [Val.as128]
      · rfl
  | sp | flagN | flagZ | flagC | flagV =>
      dsimp only [fsRestoreD64]
      split
      · next hEq => subst hEq; simp [Val.as128]
      · rfl

public section

theorem d64SpillsRes_fsRestoreD64 (fs : FrameState Arm64Loc) (loc : Arm64Loc)
    (slots : List (Arm64Loc × Int)) :
    d64SpillsRes (fsRestoreD64 fs loc) slots = d64SpillsRes fs slots := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, o⟩
      simp only [d64SpillsRes, d64SpillRes_fsRestoreD64, ih]

theorem atomMatchOpsPrefix_sound : ∀ {es os rest : List Op},
    atomMatchOpsPrefix es os = some rest → os = es ++ rest
  | [], os, rest, h => by simp [atomMatchOpsPrefix] at h; subst h; rfl
  | e :: es, [], rest, h => by simp [atomMatchOpsPrefix] at h
  | e :: es, o :: os, rest, h => by
      simp only [atomMatchOpsPrefix] at h
      split at h
      · rename_i hEq
        have ho : o = e := arm64OpEq_iff o e |>.mp hEq
        subst ho
        rw [atomMatchOpsPrefix_sound h]; rfl
      · cases h

/-! ### `NoTpidr` Single-Step Lifting Infrastructure -/

/-- `tpidr`-free analogue of `L1StepRel` for `.erased` mode: holds `regsOwn` directly without
    `tpidrOwn .discarded` or `s.tpidrEl0 = cfg.tlsBase`. -/

theorem checkTermD64Spills_jump {blocks : List Arm64AtomBlockHint}
    {d64Spills : List (Arm64Loc × Int)} {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (hChk : checkTermD64Spills blocks d64Spills term = true)
    (hMem : tgt ∈ termTargets term) (hGet : blocks[tgt]? = some bh) :
    permD64Spills d64Spills bh.d64Spills = true := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [checkTermD64Spills, hGet] at hChk; exact hChk
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [checkTermD64Spills] at hChk
      cases ht : blocks[t]? <;> cases he : blocks[e]? <;> simp [ht, he] at hChk
      rcases hMem with rfl | rfl
      · rw [ht] at hGet; injection hGet with hEq; subst hEq; exact hChk.1
      · rw [he] at hGet; injection hGet with hEq; subst hEq; exact hChk.2
  | ret _ | unreachable | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [termTargets] at hMem
  | switch _ arms defTgt =>
      simp only [checkTermD64Spills, Bool.and_eq_true, List.all_eq_true] at hChk
      rcases hChk with ⟨hArms, hDef⟩
      cases defTgt with
      | none =>
          simp only [termTargets, List.append_nil, List.mem_map] at hMem
          rcases hMem with ⟨⟨t, args⟩, hIn, rfl⟩
          have hArm := hArms (t, args) hIn
          simp only [hGet] at hArm
          exact hArm
      | some d =>
          rcases d with ⟨dBlk, dArgs⟩
          simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton] at hMem
          rcases hMem with ⟨⟨t, args⟩, hIn, rfl⟩ | rfl
          · have hArm := hArms (t, args) hIn
            simp only [hGet] at hArm
            exact hArm
          · simp only [hGet] at hDef
            exact hDef

theorem l1StepRelFalse_peek_sp (tp : BitVec 64)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (st : Arm64StepState) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) :
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ⊢
      (⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
       L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env tr s) := by
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, FrameState.withSpOffset, FrameState.currentSp]
  refine pure_sepConj_elim_left fun hP =>
    pure_sepConj_intro_left hP.2.1 (pure_sepConj_intro_left hP Entails.rfl)

theorem l1StepRelFalse_envMatches_mono {tp : BitVec 64}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {locMap locMap' : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env env' : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    (hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s →
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap' env' s) :
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ⊢
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap' savedMap retState env' tr s := by
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  refine pure_sepConj_elim_left fun ⟨hM, hSp, hTls⟩ =>
    pure_sepConj_intro_left ⟨hTransfer hM, hSp, hTls⟩ Entails.rfl

theorem l1StepRelFalse_peek_envMatches {tp : BitVec 64}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {φ : Prop}
    (hEx : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s → φ) :
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ⊢
      (⌜φ⌝ ∗ L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s) := by
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  refine pure_sepConj_elim_left fun hP =>
    pure_sepConj_intro_left (hEx hP.1) (pure_sepConj_intro_left hP Entails.rfl)

theorem l1StepRelFalse_peek_gpr (tp : BitVec 64)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (st : Arm64StepState) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (rn : Reg) (loc : Arm64Loc) (v : VarId)
    (hGpr : arm64GprLoc? rn = some loc)
    (hLu : arm64Lookup st.locMap loc = some v) :
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ⊢
      (⌜(MachineRegs.ofState s).readReg64 rn = (envGet env v).as64⌝ ∗
       L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env tr s) := by
  refine l1StepRelFalse_peek_envMatches fun hMatch => ?_
  cases rn with
  | sp | xzr => simp [arm64GprLoc?] at hGpr
  | gpr idx =>
      simp only [arm64GprLoc?] at hGpr
      split at hGpr
      · rename_i hlt; cases hGpr
        have hLu' : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (.x ⟨idx.toNat, hlt⟩) = some v := hLu
        have hM := congrArg Val.as64 (hMatch _ _ hLu')
        have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
        have hNe31 : (idx == 31#5) = false := by
          rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt (by decide)
        simpa [Arm64Loc.readLoc, Val.as64, MachineRegs.readReg64,
          MachineRegs.readGpr_ofState, _root_.Arm64.CpuState.readReg64, hBit, hNe31] using hM
      · cases hGpr

theorem arm64_step_decoded_pure_noTpidr_wp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {rb rb' : MachineRegs}
    (hEval : evalPureInstr? pc insn rb = some (nextPc, rb'))
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (effErased ∗ arm64DecodedAt pc insn ∗ regsOwn rb) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  unfold arm64DecodedAt
  refine Entails.trans (Q := (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
        (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
      codeAt pc (leBytes32 word)) ∗ (effErased ∗ regsOwn rb)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro word
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hAlign, hDecWord, _⟩ => ?_
  have hReach : Reaches onExit pc (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') :=
    Reaches.mono_pre (Entails.of_eq (by rw [sepConj_emp]))
      (Reaches.step_pure_in_ctx (ctx := codeAt pc (leBytes32 word)) (R := emp)
        (Entails.refl _) hAlign hDecWord hEval (hcpu := hcpu)
        (Reaches.mono_pre (by sep_perm) (Reaches.refl onExit nextPc (regsOwn rb'))))
  exact Entails.trans (by sep_perm) (wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach))

@[expose] def arm64Set (lm : LocMap Arm64Loc) (l : Arm64Loc) (v : VarId) : LocMap Arm64Loc :=
  @LocMap.set Arm64Loc arm64LocDecEq lm l v

theorem l1StepRelFalse_writeGpr_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {st : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp pc nextPc : BitVec 64} {rd : Reg} {loc : Arm64Loc} {val : BitVec 64}
    {prefixVals env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hGpr : arm64GprLoc? rd = some loc)
    (hClob : canClobberLoc cc st loc = true)
    (hStep : (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ⊢
      WpAtEff (fun out _ => onExit out) pc
        (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn ((MachineRegs.ofState s).writeReg64 rd val)))
    (hCont : ∀ s' : _root_.Arm64.State,
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          (arm64Set (LocMap.shift st.locMap (prefixVals.length + 1)) loc 0)
          st.savedMap st.retState (Val.int .w64 val :: prefixVals ++ env) tr s' ∗
        k (Val.int .w64 val :: prefixVals ++ env)) ⊢
      WpAtEff (fun out _ => onExit out) nextPc cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      k (Val.int .w64 val :: prefixVals ++ env)) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hCtxDup : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ effErased ∗ ctx) := by
    have hEC : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
    exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEC)
  refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
  have hGprW : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap (prefixVals.length + 1)) 0 =
      some (arm64Set (LocMap.shift st.locMap (prefixVals.length + 1)) loc 0) := by
    cases rd with
    | sp | xzr => simp [arm64GprLoc?] at hGpr
    | gpr idx => simp [checkGprWriteUpdate, hGpr, hClob, arm64Set]
  have hPushed : (Val.int .w64 val :: prefixVals).length = prefixVals.length + 1 := by simp
  have hHead : envGet ((Val.int .w64 val :: prefixVals) ++ env) 0 = .int .w64 val := rfl
  have hUp := l1StepRel_gprWrite_step (useTpidr := false) (fs := fs)
    (w := .W64) (val := val) hMatch hPushed hHead hGprW
  dsimp only at hUp
  rcases hUp with ⟨hMatch', hSp', hTls', hPres', hRet'⟩
  let s' := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 rd val) s
  let Frame := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
    k (Val.int .w64 val :: prefixVals ++ env)
  refine Entails.trans (Q := (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ∗ Frame)
    (by dsimp only [Frame]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left Frame hStep) ?_
  refine Entails.trans (wpAtEff_frame Frame) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
  refine Entails.trans ?_ (hCont s')
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  have hRb' : MachineRegs.ofState s' = (MachineRegs.ofState s).writeReg64 rd val :=
    arm64ApplyRegs_ofState _ _
  have hS'Eq : s' = arm64ApplyRegs ((MachineRegs.ofState s).writeReg .W64 rd val) s := rfl
  rw [hRb', hS'Eq, hPres', hRet']
  have hSp'2 : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by rw [hS'Eq, hSp', hSpEq]
  have hTls'2 : s'.tpidrEl0 = tp := by rw [hS'Eq, hTls', hTlsEq]
  have hMatch'2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (arm64Set (LocMap.shift st.locMap (prefixVals.length + 1)) loc 0)
      (Val.int .w64 val :: prefixVals ++ env) s' := hMatch'
  refine Entails.trans
    (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      (regsOwn ((MachineRegs.ofState s).writeReg64 rd val) ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
      k (Val.int .w64 val :: prefixVals ++ env))
    (by dsimp only [Frame]; sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hMatch'2, hSp'2, hTls'2⟩ (by sep_perm)))

theorem arm64_step_mrs_tpidr_dfrac_wp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {rt : Reg} {dqTp : Dfrac} {tp : BitVec 64} {rb : MachineRegs} :
    (effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗ regsOwn rb ∗ tpidrOwn dqTp tp) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗ regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dqTp tp) := by
  unfold arm64DecodedAt
  refine Entails.trans (Q := (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.sysReg true 0x5e82#15 rt) ∧
        (Instr.sysReg true 0x5e82#15 rt = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
      codeAt pc (leBytes32 word)) ∗ (effErased ∗ regsOwn rb ∗ tpidrOwn dqTp tp)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro word
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hAlign, hDecWord, _⟩ => ?_
  have hwp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp
    (Reaches.step_mrs_tpidr (onExit := onExit) (rb := rb) (dq := dqTp) (tp := tp) hAlign hDecWord))
  exact Entails.trans (by sep_perm) hwp

theorem arm64_writeReg64_isZr_eq (rb : MachineRegs) {rd : Reg}
    (hz : arm64IsZr rd = true) (v : BitVec 64) : rb.writeReg64 rd v = rb := by
  cases rd with
  | xzr => rfl
  | sp => simp [arm64IsZr] at hz
  | gpr r => simp [arm64IsZr] at hz; subst hz; rfl

theorem l1StepRelFalse_to_true {tp : BitVec 64}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State} :
    (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ∗
      tpidrOwn .discarded tp) ⊢
    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s := by
  change (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ∗
      tpidrOwn .discarded tp) ⊢
    L1StepRel (arm64L0MachineOpt true) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hM, hSp, hTls⟩ => ?_
  have hPm : PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s =
      PreservedMap.interp (arm64L0MachineOpt true) fs savedMap s := by
    induction savedMap with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
        cases st0 <;> rfl
  have hRt : retAddrRes (arm64L0MachineOpt false) cc fs retState s =
      retAddrRes (arm64L0MachineOpt true) cc fs retState s := by
    cases retState with
    | inReg => cases cc.callerReturnSlot <;> rfl
    | spilled _ _ => rfl
  rw [hPm, hRt]
  exact pure_sepConj_intro_left ⟨hM, hSp, hTls⟩ (by rw [hTls]; sep_perm)

theorem l1StepRelTrue_to_false {tp : BitVec 64}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ⊢
    (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ∗
      tpidrOwn .discarded tp) := by
  change L1StepRel (arm64L0MachineOpt true) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ⊢
    (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ∗
      tpidrOwn .discarded tp)
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  refine pure_sepConj_elim_left fun ⟨hM, hSp, hTls⟩ => ?_
  have hPm : PreservedMap.interp (arm64L0MachineOpt true) fs savedMap s =
      PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s := by
    induction savedMap with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
        cases st0 <;> rfl
  have hRt : retAddrRes (arm64L0MachineOpt true) cc fs retState s =
      retAddrRes (arm64L0MachineOpt false) cc fs retState s := by
    cases retState with
    | inReg => cases cc.callerReturnSlot <;> rfl
    | spilled _ _ => rfl
  rw [hPm, hRt]
  refine Entails.trans (Q := (regsOwn (MachineRegs.ofState s) ∗
      PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc fs retState s) ∗ tpidrOwn .discarded tp)
    (by rw [hTls]; sep_perm) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hM, hSp, hTls⟩ (by sep_perm))

end -- public section

private theorem readLoc_with_tpidr (s : _root_.Arm64.State) (tp : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readLoc { s with tpidrEl0 := tp } l = Arm64Loc.readLoc s l := by
  cases l <;> rfl

private theorem l1StepRelFalse_with_tpidr {tp tp' : BitVec 64}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State} :
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs locMap savedMap retState env tr s ⊢
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp' } cc fs locMap savedMap retState env tr
      { s with tpidrEl0 := tp' } := by
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  refine pure_sepConj_elim_left fun ⟨hM, hSp, _⟩ => ?_
  have hM' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env { s with tpidrEl0 := tp' } := by
    intro l v hlu; rw [readLoc_with_tpidr]; exact hM l v hlu
  have hRb : MachineRegs.ofState { s with tpidrEl0 := tp' } = MachineRegs.ofState s := rfl
  have hPm : PreservedMap.interp (arm64L0MachineOpt false) fs savedMap { s with tpidrEl0 := tp' } =
      PreservedMap.interp (arm64L0MachineOpt false) fs savedMap s := by
    induction savedMap with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
        cases st0 with
        | inReg => simp [PreservedMap.entryRes, l0_readLoc, readLoc_with_tpidr]
        | spilled _ _ => rfl
  have hRt : retAddrRes (arm64L0MachineOpt false) cc fs retState { s with tpidrEl0 := tp' } =
      retAddrRes (arm64L0MachineOpt false) cc fs retState s := by
    cases retState with
    | inReg => cases cc.callerReturnSlot <;> simp [retAddrRes, l0_readLoc, l0_lrLoc, readLoc_with_tpidr]
    | spilled _ _ => rfl
  rw [hRb, hPm, hRt]
  exact pure_sepConj_intro_left ⟨hM', hSp, trivial⟩ Entails.rfl

public section

theorem l1Ctx_true_iff_false {ctx : SepProp} :
    l1Ctx arm64L0Machine .erased ctx = l1Ctx (arm64L0MachineOpt false) .erased ctx := rfl

theorem wpAtEff_elim_tpidr_discarded
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} [SepNoTpidrOwn P]
    {post : BitVec 64 → SepProp} [∀ pc', SepNoTpidr (post pc')]
    (h : ∀ tp : BitVec 64, (effErased ∗ P ∗ tpidrOwn .discarded tp) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' => post pc' ∗ tpidrOwn .discarded tp)) :
    (effErased ∗ P) ⊢ WpAtEff (fun out _ => onExit out) pc post := by
  have hReach : Reaches onExit pc P post :=
    reaches_elim_tpidr_discarded (fun tp =>
      reaches_iff_reachesEff_erased.mpr (reachesEff_of_wpAtEff (Entails.trans (by sep_perm) (h tp))))
  exact wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)

instance sepNoTpidr_preservedMap_false (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s : _root_.Arm64.State) :
    SepNoTpidr (PreservedMap.interp (arm64L0MachineOpt false) fs pm s) := by
  induction pm with
  | nil => change SepNoTpidr emp; infer_instance
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      change SepNoTpidr (PreservedMap.entryRes (arm64L0MachineOpt false) fs l st s ∗
        PreservedMap.interp (arm64L0MachineOpt false) fs rest s)
      have hEntry : SepNoTpidr (PreservedMap.entryRes (arm64L0MachineOpt false) fs l st s) := by
        cases st with
        | inReg => change SepNoTpidr (⌜_⌝); infer_instance
        | spilled off ty =>
            change SepNoTpidr (ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE ty (fs.savedPreserved l)))
            infer_instance
      infer_instance

instance sepNoTpidr_retAddrRes_false (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (rs : SavedLocState) (s : _root_.Arm64.State) :
    SepNoTpidr (retAddrRes (arm64L0MachineOpt false) cc fs rs s) := by
  unfold retAddrRes
  split
  · change SepNoTpidr (ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr)))
    infer_instance
  · cases rs with
    | inReg => change SepNoTpidr (⌜_⌝); infer_instance
    | spilled off ty =>
        change SepNoTpidr (ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE ty (.int .w64 fs.retAddr)))
        infer_instance

instance sepNoTpidr_l1StepRelFalse (tp : BitVec 64) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (lm : LocMap Arm64Loc) (pm : PreservedMap Arm64Loc)
    (rs : SavedLocState) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) :
    SepNoTpidr (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs lm pm rs env tr s) := by
  unfold L1StepRel
  simp only [l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
    Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
  infer_instance

instance sepNoTpidr_arm64DecodedAt (pc : BitVec 64) (insn : Instr) :
    SepNoTpidr (arm64DecodedAt pc insn) := by
  unfold arm64DecodedAt; infer_instance

instance sepNoTpidr_d64SpillRes (fs : FrameState Arm64Loc) (loc : Arm64Loc) (off : Int) :
    SepNoTpidr (d64SpillRes fs loc off) := by
  unfold d64SpillRes; infer_instance

instance sepNoTpidr_wpWritable (a : BitVec 64) (n : Nat) :
    SepNoTpidr (wpWritable arm64V4Arch.logic a n) := by
  change SepNoTpidr (ptsToUninit a n ∨ₛ ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo a .full bs)
  infer_instance

instance sepNoTpidrOwn_l1Ctx_false {ctx : SepProp} [SepPersistent ctx] :
    SepNoTpidrOwn (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  exact sepNoTpidrOwn_of_sepPersistent _

instance sepNoTpidrOwn_arm64ModeCtx :
    SepNoTpidrOwn (arm64ModeCtx .erased) := by
  haveI : SepPersistent (arm64ModeCtx .erased) := by unfold arm64ModeCtx; infer_instance
  exact sepNoTpidrOwn_of_sepPersistent _

end -- public section

private theorem l1Ctx_dup_eff_false {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (effErased ∗ l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ ?_)
  simp only [l1Ctx, v4_sepConj, v4_pers]
  exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_elim_left _ _))

public section

theorem l1Step_zeroOp_false_lift
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {insn : Instr} {tp : BitVec 64}
    {fs fs' : FrameState Arm64Loc} {st st' : Arm64StepState}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {ExtraPre ExtraPost : SepProp} [SepNoTpidr ExtraPre] [SepNoTpidr ExtraPost]
    (hStep : ∀ (tp0 : BitVec 64) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
      s0.sp = s.sp →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp0 } cc
          { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr0 s0 ∗
        ExtraPre) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        ∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine .erased { tlsBase := tp0 } cc
            { fs' with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env tr' s' ∗
          ExtraPost)) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      ExtraPre) ⊢
    WpAtEff (fun out _ => onExit out) pc (fun pc' =>
      ⌜pc' = pc + 4#64⌝ ∗
      ∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        ExtraPost) := by
  refine Entails.trans (sepConj_mono_left _ l1Ctx_dup_eff_false) ?_
  refine Entails.trans
    (Q := effErased ∗
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        ExtraPre)) (by sep_perm) ?_
  refine wpAtEff_elim_tpidr_discarded fun tp0 => ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp0 } cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr { s with tpidrEl0 := tp0 } ∗
         tpidrOwn .discarded tp0) ∗
        ExtraPre) ∗ effErased)
    ?_ ?_
  · rw [l1Ctx_true_iff_false]
    refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗ tpidrOwn .discarded tp0) ∗
        ExtraPre ∗ effErased) (by dsimp only [FrameState.withSpOffset]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepConj_mono_left _ (l1StepRelFalse_with_tpidr (tp' := tp0))))))) (by sep_perm)
  · refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ l1StepRelFalse_to_true)))) ?_
    refine Entails.trans (hStep tp0 tr { s with tpidrEl0 := tp0 } rfl) (wpAtEff_mono fun pc' => ?_)
    refine pure_sepConj_elim_left fun hPcEq => ?_
    apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
    refine Entails.trans (sepConj_mono_left _ l1StepRelTrue_to_false) ?_
    refine Entails.trans (Q := (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp0 } cc
        (fs'.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env tr' s' ∗ ExtraPost) ∗
        tpidrOwn .discarded tp0) (by dsimp only [FrameState.withSpOffset]; sep_perm) ?_
    refine sepConj_mono_left _ (pure_sepConj_intro_left hPcEq ?_)
    refine Entails.trans ?_ (sepExists_intro _ { s' with tpidrEl0 := tp })
    refine Entails.trans ?_ (sepExists_intro _ tr')
    exact sepConj_mono_left _ (l1StepRelFalse_with_tpidr (tp' := tp))

theorem ldstLo12DecodeTemplate_sound {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite} {tmpl : Instr}
    (hSingle : singleRelocRealizesWord atomId pl pc off w0 wElf r = true)
    (hTmpl : ldstLo12DecodeTemplate r.kind w0 0#64 = some tmpl) :
    let target := if r.kind == .ld64GotLo12Nc then pl.gotSlot r.target else pl.resolveTarget r.target r.addend
    ∃ insnReal : Instr,
      ldstLo12DecodeTemplate r.kind w0 (target &&& 0xfff#64) = some insnReal ∧
      _root_.Arm64.decode wElf = some insnReal := by
  dsimp only
  unfold singleRelocRealizesWord at hSingle
  cases hK : r.kind <;> rw [hK] at hSingle hTmpl <;>
    simp only [ldstLo12DecodeTemplate, Bool.and_eq_true, beq_iff_eq,
      lo12AlignedBV_iff] at hSingle hTmpl ⊢ <;>
    try cases hTmpl
  · subst hSingle
    by_cases h1 : w0 &&& 0xffc00000#32 = 0x39400000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldrb h1⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x39000000#32
    · exact ⟨_, by simp [h2], decode_ldstLo12Word_strb h2⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0x39800000#32
    · exact ⟨_, by simp [h3], decode_ldstLo12Word_ldrsb64 h3⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0x39c00000#32
    · exact ⟨_, by simp [h4], decode_ldstLo12Word_ldrsb32 h4⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0x3d400000#32
    · exact ⟨_, by simp [h5], decode_ldstLo12Word_ldrBSimd h5⟩
    by_cases h6 : w0 &&& 0xffc00000#32 = 0x3d000000#32
    · exact ⟨_, by simp [h6], decode_ldstLo12Word_strBSimd h6⟩
    simp [h1, h2, h3, h4, h5, h6] at hTmpl
  · rcases hSingle with ⟨hAl, rfl⟩
    by_cases h1 : w0 &&& 0xffc00000#32 = 0x79400000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldrh h1 hAl⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x79000000#32
    · exact ⟨_, by simp [h2], decode_ldstLo12Word_strh h2 hAl⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0x79800000#32
    · exact ⟨_, by simp [h3], decode_ldstLo12Word_ldrsh64 h3 hAl⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0x79c00000#32
    · exact ⟨_, by simp [h4], decode_ldstLo12Word_ldrsh32 h4 hAl⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0x7d400000#32
    · exact ⟨_, by simp [h5], decode_ldstLo12Word_ldrHSimd h5 hAl⟩
    by_cases h6 : w0 &&& 0xffc00000#32 = 0x7d000000#32
    · exact ⟨_, by simp [h6], decode_ldstLo12Word_strHSimd h6 hAl⟩
    simp [h1, h2, h3, h4, h5, h6] at hTmpl
  · rcases hSingle with ⟨hAl, rfl⟩
    by_cases h1 : w0 &&& 0xffc00000#32 = 0xb9400000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldr32 h1 hAl⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0xb9000000#32
    · exact ⟨_, by simp [h2], decode_ldstLo12Word_str32 h2 hAl⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0xb9800000#32
    · exact ⟨_, by simp [h3], decode_ldstLo12Word_ldrsw h3 hAl⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0xbd400000#32
    · exact ⟨_, by simp [h4], decode_ldstLo12Word_ldrS h4 hAl⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0xbd000000#32
    · exact ⟨_, by simp [h5], decode_ldstLo12Word_strS h5 hAl⟩
    simp [h1, h2, h3, h4, h5] at hTmpl
  · rcases hSingle with ⟨hAl, rfl⟩
    by_cases h1 : w0 &&& 0xffc00000#32 = 0xf9400000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldr64 h1 hAl⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0xf9000000#32
    · exact ⟨_, by simp [h2], decode_ldstLo12Word_str64 h2 hAl⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0xfd400000#32
    · exact ⟨_, by simp [h3], decode_ldstLo12Word_ldrD h3 hAl⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0xfd000000#32
    · exact ⟨_, by simp [h4], decode_ldstLo12Word_strD h4 hAl⟩
    simp [h1, h2, h3, h4] at hTmpl
  · rcases hSingle with ⟨hAl, rfl⟩
    by_cases h1 : w0 &&& 0xffc00000#32 = 0x3dc00000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldrQ h1 hAl⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x3d800000#32
    · exact ⟨_, by simp [h2], decode_ldstLo12Word_strQ h2 hAl⟩
    simp [h1, h2] at hTmpl
  · rcases hSingle with ⟨hAl, rfl⟩
    by_cases h1 : w0 &&& 0xffc00000#32 = 0xf9400000#32
    · exact ⟨_, by simp [h1], decode_ldstLo12Word_ldr64 h1 hAl⟩
    simp [h1] at hTmpl

theorem stripArm64OpsPrefix_self : ∀ xs : List Op, stripArm64OpsPrefix xs xs = some []
  | [] => rfl
  | x :: xs => by simp [stripArm64OpsPrefix, arm64OpEq_iff, stripArm64OpsPrefix_self xs]

theorem matchArm64OpPrefix_self : ∀ xs : List Op, matchArm64OpPrefix xs xs = some []
  | [] => rfl
  | x :: xs => by simp [matchArm64OpPrefix, arm64OpEq_iff, matchArm64OpPrefix_self xs]

theorem atomMatchOpsPrefix_self : ∀ xs : List Op, atomMatchOpsPrefix xs xs = some []
  | [] => rfl
  | x :: xs => by simp [atomMatchOpsPrefix, arm64OpEq_iff, atomMatchOpsPrefix_self xs]

theorem matchArm64OpsPrefix_self : ∀ xs : List Op, matchArm64OpsPrefix xs xs = some []
  | [] => rfl
  | x :: xs => by simp [matchArm64OpsPrefix, arm64OpEq_iff, matchArm64OpsPrefix_self xs]

theorem matchArm64OpsPrefix_sound_local :
    ∀ {pref ops rest : List Op}, matchArm64OpsPrefix pref ops = some rest → ops = pref ++ rest
  | [], _, _, h => by simp [matchArm64OpsPrefix] at h; exact h
  | _ :: _, [], _, h => by simp [matchArm64OpsPrefix] at h
  | e :: es, o :: os, rest, h => by
      simp only [matchArm64OpsPrefix] at h
      split at h
      · rename_i heq
        have hEq : e = o := (arm64OpEq_iff e o).mp heq
        subst hEq
        exact congrArg (e :: ·) (matchArm64OpsPrefix_sound_local h)
      · cases h

theorem matchArm64OpsPrefix_append_some :
    ∀ {pref xs ys rest : List Op},
      matchArm64OpsPrefix pref xs = some rest →
      matchArm64OpsPrefix pref (xs ++ ys) = some (rest ++ ys)
  | [], _, _, _, h => by simp [matchArm64OpsPrefix] at h; simp [matchArm64OpsPrefix, h]
  | _ :: _, [], _, _, h => by simp [matchArm64OpsPrefix] at h
  | e :: es, o :: os, ys, rest, h => by
      simp only [matchArm64OpsPrefix] at h
      split at h
      · rename_i heq
        simp only [List.cons_append, matchArm64OpsPrefix, heq, ↓reduceIte]
        exact matchArm64OpsPrefix_append_some h
      · cases h

theorem matchArm64OpsPrefix_append_none {pref xs ys : List Op}
    (h : matchArm64OpsPrefix pref (xs ++ ys) = none) :
    matchArm64OpsPrefix pref xs = none := by
  cases h1 : matchArm64OpsPrefix pref xs with
  | none => rfl
  | some r =>
      have h2 := matchArm64OpsPrefix_append_some (ys := ys) h1
      rw [h] at h2; cases h2

end -- public section

end ProofLib.Arm64.V4
