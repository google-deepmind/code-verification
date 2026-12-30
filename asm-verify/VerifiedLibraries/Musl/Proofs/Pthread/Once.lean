/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Pthread.Atoms
public import VerifiedLibraries.Musl.Proofs.Pthread.Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Musl.Generated.PthreadOnceV4
import VerifiedLibraries.Musl.Generated.PthreadCleanupPushV4
import VerifiedLibraries.Musl.Generated.PthreadCleanupPopV4
import VerifiedLibraries.Musl.Generated.PthreadDoCleanupStubV4
import VerifiedLibraries.Musl.Generated.PthreadDoCleanupPushRealV4
import VerifiedLibraries.Musl.Generated.PthreadDoCleanupPopRealV4

/-!
# Single-Threaded `pthread_once` & Cleanup Hook Proofs (`VerifiedLibraries.Musl.Proofs.Pthread.Once`)

Placement-generic, arbitrary-`CodeAtom` proofs for stock Zig 0.17.1 / musl 1.2.5 single-threaded
one-time initialization and cleanup-frame hooks:
1. Weak `ret` stub (`__do_cleanup_push` / `__do_cleanup_pop`, `1` insn, ProofLib V5 `MidProg`).
2. Real `pthread_create.o` `__do_cleanup_push` (`5` insns) & `__do_cleanup_pop` (`4` insns)
   threading `CancelBufAt tp` (ProofLib V5 pinned-`tp`).
3. Parameterized `_pthread_cleanup_push` (`2` insns) & `_pthread_cleanup_pop` (`14` insns,
   `execute = 0`, ProofLib V5 `MidProg`).
4. Parameterized `__pthread_once_full` (`68` insns, LL/SC `sym_*` + `AtomTemplate`, first-call
   `0 -> 2` transition parameterized over arbitrary `CleanState`/`CleanActive`).
5. Parameterized `pthread_once` (`11` insns, ProofLib V5 `MidProg`), together with both
   weak-stub (`pthreadOnceSpec`) and `pthread_create.o` real `CancelBufAt` (`pthreadOnceRealSpec`)
   corollaries.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pthread

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.PthreadOnceV4
open VerifiedLibraries.Musl.Generated.PthreadCleanupPushV4
open VerifiedLibraries.Musl.Generated.PthreadCleanupPopV4
open VerifiedLibraries.Musl.Generated.PthreadDoCleanupStubV4
open VerifiedLibraries.Musl.Generated.PthreadDoCleanupPushRealV4
open VerifiedLibraries.Musl.Generated.PthreadDoCleanupPopRealV4

/-! ## 1. Internal Helpers & Real-Cleanup State Predicates -/

public section

/-- Cleanup-hook idle state for `pthread_create.o` real `__do_cleanup_{push,pop}` hooks. -/
@[expose] def realCleanState (tp oldCb : BitVec 64) : SepProp :=
  ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb

/-- Active cleanup-frame state after `pthread_create.o` `__do_cleanup_push(cb)`. -/
@[expose] def realCleanActive (tp oldCb cb : BitVec 64) : SepProp :=
  ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ CancelBufAt tp cb ∗ ptsToU64 (cb + 0x10#64) .full oldCb

/-- Canonical `AtomId` remapping for `__pthread_once_full`. -/
@[expose] def pthreadOnceFullIdMap (id undoId : AtomId) : AtomId → AtomId :=
  fun a =>
    if a == pthreadOnceFullCanonAtom.id then id
    else if a == pthreadOnceUndoCanonId then undoId
    else a

end

private theorem tp_add_neg60 (tp : BitVec 64) :
    tp + 18446744073709551520#64 = tp - 0x60#64 := by bv_solve

private theorem matches_doCleanupStubAtomOf (id : AtomId) :
    matchesNoRelocAtom doCleanupStubCanonAtom (doCleanupStubAtomOf id) = true := by
  simp [matchesNoRelocAtom, doCleanupStubAtomOf, doCleanupStubCanonAtom]

private theorem matches_doCleanupPushRealAtomOf (id : AtomId) :
    matchesNoRelocAtom doCleanupPushRealCanonAtom (doCleanupPushRealAtomOf id) = true := by
  simp [matchesNoRelocAtom, doCleanupPushRealAtomOf, doCleanupPushRealCanonAtom]

private theorem matches_doCleanupPopRealAtomOf (id : AtomId) :
    matchesNoRelocAtom doCleanupPopRealCanonAtom (doCleanupPopRealAtomOf id) = true := by
  simp [matchesNoRelocAtom, doCleanupPopRealAtomOf, doCleanupPopRealCanonAtom]

private theorem matches_pthreadCleanupPushAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadCleanupPushCanonAtom
      (pthreadCleanupPushAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, pthreadCleanupPushCanonAtom, pthreadCleanupPushAtomOf,
    remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadCleanupPopAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadCleanupPopCanonAtom
      (pthreadCleanupPopAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadCleanupPopAtomOf
  have hrel : pthreadCleanupPopCanonAtom.relocs =
      [{ offset := 0x14, kind := .call26, target := .sym "__do_cleanup_pop" true, addend := 0 }] := rfl
  have hal : pthreadCleanupPopCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadOnceAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadOnceCanonAtom (pthreadOnceAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadOnceAtomOf
  have hrel : pthreadOnceCanonAtom.relocs =
      [{ offset := 0x1c, kind := .call26, target := .sym "__pthread_once_full" false, addend := 0 }] := rfl
  have hal : pthreadOnceCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem pack_done_pthreadOnceInv (oncePtr : BitVec 64) (PreInv DoneInv : SepProp)
    [SepPersistent DoneInv]
    (honce_nz : oncePtr ≠ 0#64) (honce_al : oncePtr.toNat % 4 = 0)
    (honce_bnd : oncePtr.toNat + 4 ≤ 2 ^ 64) :
    (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv) ⊢
      PthreadOnceInv oncePtr PreInv DoneInv ∗ DoneInv := by
  have hdup : (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv) ⊢
      (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv) ∗ DoneInv :=
    (sepConj_mono_right _ (Entails.of_eq (pers_dup DoneInv))).trans (by sep_perm)
  refine hdup.trans (sepConj_mono_left _ ?_)
  dsimp only [PthreadOnceInv]
  exact pure_sepConj_intro_left ⟨honce_nz, honce_al, honce_bnd⟩ (sepOr_intro_right _ _)

/-! ## 2. Weak `ret` Stub (`__do_cleanup_push` / `__do_cleanup_pop`, `1` insn, ProofLib V5) -/

public section

theorem do_cleanup_stub_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom doCleanupStubCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) doCleanupStubSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded doCleanupStubCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := doCleanupStub_ccTable) (flavor := .sysv)
    1 0 0 0 doCleanupStub_l2 [] 0
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      doCleanupStub_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [], _ =>
        prog_inline
        intro ab _
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)

theorem do_cleanup_stub_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (doCleanupStubAtomOf id) pl) doCleanupStubSpec :=
  do_cleanup_stub_codeAtom_ok onExit (doCleanupStubAtomOf id) pl (matches_doCleanupStubAtomOf id)

theorem do_cleanup_stub_push_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hStub : AbiCallOk onExit addr ctx doCleanupStubSpec) (cb : BitVec 64) :
    AbiCallOk onExit addr ctx (doCleanupPushSpec emp (fun c => ptsToUninit (c + 0x10#64) 8) cb) := by
  have hFr := AbiCallOk.frame (R := ptsToUninit (cb + 0x10#64) 8) hStub
  refine AbiCallOk.conseq (spec := doCleanupStubSpec.frame (ptsToUninit (cb + 0x10#64) 8))
    (Nat.le_refl 0)
    (fun _ => by
      dsimp only [doCleanupPushSpec, doCleanupStubSpec, AbiSpec.frame]
      exact pure_sepConj_elim_left fun _ => by sep_perm)
    (fun _ _ => by
      dsimp only [doCleanupPushSpec, doCleanupStubSpec, AbiSpec.frame]; sep_perm)
    hFr

theorem do_cleanup_stub_pop_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hStub : AbiCallOk onExit addr ctx doCleanupStubSpec) (cb : BitVec 64) :
    AbiCallOk onExit addr ctx (doCleanupPopSpec emp (fun c => ptsToUninit (c + 0x10#64) 8) cb) := by
  have hFr := AbiCallOk.frame (R := ptsToUninit (cb + 0x10#64) 8) hStub
  refine AbiCallOk.conseq (spec := doCleanupStubSpec.frame (ptsToUninit (cb + 0x10#64) 8))
    (Nat.le_refl 0)
    (fun _ => by
      dsimp only [doCleanupPopSpec, doCleanupStubSpec, AbiSpec.frame]
      exact pure_sepConj_elim_left fun _ => by sep_perm)
    (fun _ _ => by
      dsimp only [doCleanupPopSpec, doCleanupStubSpec, AbiSpec.frame]; sep_perm)
    hFr

/-! ## 3. Real `pthread_create.o` `__do_cleanup_push` & `__do_cleanup_pop` (ProofLib V5 Pinned-`tp`) -/

theorem do_cleanup_push_real_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (tp oldCb cb : BitVec 64)
    (hMatch : matchesNoRelocAtom doCleanupPushRealCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (doCleanupPushRealSpec tp oldCb cb) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded doCleanupPushRealCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr doCleanupPushRealCanonAtom.id)
      doCleanupPushReal_ccTable
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0] =>
        ⌜x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        CancelBufAt tp oldCb ∗ ptsToUninit (cb + 0x10#64) 8
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [] => CancelBufAt tp cb ∗ ptsToU64 (cb + 0x10#64) .full oldCb
      | _ => ⌜False⌝
  }
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) ext doCleanupPushReal_cc 0 .sysv (fun _ => True)
      doCleanupPushReal_l2 :=
    arm64Tpidr_to_with
      (doCleanupPushReal_lowerSound onExit pl' (CodeAtomLoaded atom pl) ext hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
  have hRaw := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower
    (fun args ab _ => by
      dsimp only [v4Spec]
      split
      · rename_i x0
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, htp60, hcb10⟩ => ?_
        subst x0
        dsimp only [CancelBufAt]
        prog_steps
        rw [tp_add_neg60]
        prog_steps
        rw [tp_add_neg60]
        prog_steps
        dsimp only [allocaRes]
        refine Entails.trans ?_ (bupd_intro _)
        exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun _ => ?_) (fun _ _ => ?_) hRaw
  · dsimp only [doCleanupPushRealSpec, v4Spec, doCleanupPushReal_cc, readCallConvArgs,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm
  · dsimp only [doCleanupPushRealSpec, v4Spec, doCleanupPushReal_cc, readCallConvRets,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm

theorem do_cleanup_push_real_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (tp oldCb cb : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (doCleanupPushRealAtomOf id) pl)
      (doCleanupPushRealSpec tp oldCb cb) :=
  do_cleanup_push_real_codeAtom_ok onExit (doCleanupPushRealAtomOf id) pl tp oldCb cb
    (matches_doCleanupPushRealAtomOf id)

theorem do_cleanup_push_real_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__do_cleanup_push" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (tp oldCb cb : BitVec 64)
    (hMatch : matchesNoRelocAtom doCleanupPushRealCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx (doCleanupPushRealSpec tp oldCb cb) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (do_cleanup_push_real_codeAtom_ok onExit atom pl tp oldCb cb hMatch)

theorem do_cleanup_push_real_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__do_cleanup_push" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (doCleanupPushRealAtomOf id) pl) (tp oldCb cb : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx (doCleanupPushRealSpec tp oldCb cb) :=
  do_cleanup_push_real_codeAtom_sym_ok hsym hcode tp oldCb cb (matches_doCleanupPushRealAtomOf id)

theorem do_cleanup_push_real_param_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {tp oldCb cb : BitVec 64}
    (hcb_bnd : (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64)
    (hReal : AbiCallOk onExit addr ctx (doCleanupPushRealSpec tp oldCb cb)) :
    AbiCallOk onExit addr ctx (doCleanupPushSpec (realCleanState tp oldCb) (realCleanActive tp oldCb) cb) := by
  have hFr := AbiCallOk.frame
    (R := ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝) hReal
  refine AbiCallOk.conseq
    (spec := (doCleanupPushRealSpec tp oldCb cb).frame
      ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝)
    (Nat.le_refl 0)
    (fun rb => by
      dsimp only [doCleanupPushSpec, doCleanupPushRealSpec, realCleanState, AbiSpec.frame]
      refine pure_sepConj_elim_left fun hx0 => ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun htp60 => ?_)
      have hp1 : rb.x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 :=
        ⟨hx0, htp60, hcb_bnd⟩
      have hp2 : (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 :=
        ⟨htp60, hcb_bnd⟩
      exact Entails.trans (pure_sepConj_intro_left hp1 Entails.rfl)
        (Entails.trans (pure_sepConj_intro_left hp2 Entails.rfl) (by sep_perm)))
    (fun _ _ => by
      dsimp only [doCleanupPushSpec, doCleanupPushRealSpec, realCleanActive, AbiSpec.frame]; sep_perm)
    hFr

theorem do_cleanup_pop_real_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (tp oldCb cb : BitVec 64)
    (hMatch : matchesNoRelocAtom doCleanupPopRealCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (doCleanupPopRealSpec tp oldCb cb) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded doCleanupPopRealCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr doCleanupPopRealCanonAtom.id)
      doCleanupPopReal_ccTable
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0] =>
        ⌜x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        CancelBufAt tp cb ∗ ptsToU64 (cb + 0x10#64) .full oldCb
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [] => CancelBufAt tp oldCb ∗ ptsToU64 (cb + 0x10#64) .full oldCb
      | _ => ⌜False⌝
  }
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) ext doCleanupPopReal_cc 0 .sysv (fun _ => True)
      doCleanupPopReal_l2 :=
    arm64Tpidr_to_with
      (doCleanupPopReal_lowerSound onExit pl' (CodeAtomLoaded atom pl) ext hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
  have hRaw := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower
    (fun args ab _ => by
      dsimp only [v4Spec]
      split
      · rename_i x0
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, htp60, hcb10⟩ => ?_
        subst x0
        dsimp only [CancelBufAt]
        prog_steps
        rw [tp_add_neg60]
        prog_steps
        dsimp only [allocaRes]
        refine Entails.trans ?_ (bupd_intro _)
        exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun _ => ?_) (fun _ _ => ?_) hRaw
  · dsimp only [doCleanupPopRealSpec, v4Spec, doCleanupPopReal_cc, readCallConvArgs,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm
  · dsimp only [doCleanupPopRealSpec, v4Spec, doCleanupPopReal_cc, readCallConvRets,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm

theorem do_cleanup_pop_real_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (tp oldCb cb : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (doCleanupPopRealAtomOf id) pl)
      (doCleanupPopRealSpec tp oldCb cb) :=
  do_cleanup_pop_real_codeAtom_ok onExit (doCleanupPopRealAtomOf id) pl tp oldCb cb
    (matches_doCleanupPopRealAtomOf id)

theorem do_cleanup_pop_real_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__do_cleanup_pop" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (tp oldCb cb : BitVec 64)
    (hMatch : matchesNoRelocAtom doCleanupPopRealCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx (doCleanupPopRealSpec tp oldCb cb) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (do_cleanup_pop_real_codeAtom_ok onExit atom pl tp oldCb cb hMatch)

theorem do_cleanup_pop_real_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__do_cleanup_pop" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (doCleanupPopRealAtomOf id) pl) (tp oldCb cb : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx (doCleanupPopRealSpec tp oldCb cb) :=
  do_cleanup_pop_real_codeAtom_sym_ok hsym hcode tp oldCb cb (matches_doCleanupPopRealAtomOf id)

theorem do_cleanup_pop_real_param_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {tp oldCb cb : BitVec 64}
    (hReal : AbiCallOk onExit addr ctx (doCleanupPopRealSpec tp oldCb cb)) :
    AbiCallOk onExit addr ctx (doCleanupPopSpec (realCleanState tp oldCb) (realCleanActive tp oldCb) cb) := by
  have hFr := AbiCallOk.frame (R := ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64⌝) hReal
  refine AbiCallOk.elim_post_bupd
    (spec := doCleanupPopSpec (realCleanState tp oldCb) (realCleanActive tp oldCb) cb)
    (AbiCallOk.conseq
      (spec := (doCleanupPopRealSpec tp oldCb cb).frame ⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64⌝)
      (Nat.le_refl 0)
      (fun rb => by
        dsimp only [doCleanupPopSpec, doCleanupPopRealSpec, realCleanActive, AbiSpec.frame]
        refine pure_sepConj_elim_left fun hx0 => ?_
        refine pure_sepConj_elim_left fun ⟨htp60, hcb10⟩ => ?_
        have hp1 : rb.x0 = cb ∧ (tp - 0x60#64).toNat + 8 ≤ 2 ^ 64 ∧ (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 :=
          ⟨hx0, htp60, hcb10⟩
        exact Entails.trans (pure_sepConj_intro_left hp1 Entails.rfl)
          (Entails.trans (pure_sepConj_intro_left htp60 Entails.rfl) (by sep_perm)))
      (fun _ _ => by
        dsimp only [doCleanupPopSpec, doCleanupPopRealSpec, realCleanState, AbiSpec.frame, ptsToU64]
        have hu8 : ptsTo (cb + 0x10#64) .full (leBytes64 oldCb) ⊢ |==> ptsToUninit (cb + 0x10#64) 8 := by
          simpa using ptsTo_uninit_of_full (cb + 0x10#64) (leBytes64 oldCb)
        refine (by sep_perm : _ ⊢
          (⌜(tp - 0x60#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ tpidrOwn .discarded tp ∗ CancelBufAt tp oldCb) ∗
          ptsTo (cb + 0x10#64) .full (leBytes64 oldCb)).trans ?_
        exact (sepConj_mono_right _ hu8).trans (AtomSep.bupd_frame_l _ _))
      hFr)

/-! ## 4. Parameterized `_pthread_cleanup_push` & `_pthread_cleanup_pop` (ProofLib V5 `MidProg`) -/

theorem pthread_cleanup_push_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPushCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hdef : pl.undefWeak "__do_cleanup_push" = false)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadCleanupPushCanonAtom atom = true := by decide)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPush : AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx
      (doCleanupPushSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadCleanupPushSpec CleanState CleanActive cb) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadCleanupPushCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cPush : Arm64ExtCallee onExit ctx pthreadCleanupPush_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 1 0 (pl.symAddr "__do_cleanup_push")
      (fun xs => match xs with
        | [x0] => ⌜x0 = cb⌝ ∗ CleanState ∗ ptsToUninit (cb + 0x10#64) 8
        | _ => ⌜False⌝)
      (fun _ _ => CleanActive cb)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hDoPush
  refine abiCallOk_of_midFn_ext (ccTable := pthreadCleanupPush_ccTable) (flavor := .sysv)
    99 0 3 0 pthreadCleanupPush_l2 [cPush] 0
    (fun xs => match xs with
      | [x0, _, _] =>
        ⌜x0 = cb ∧ cb ≠ 0#64 ∧ cb.toNat % 8 = 0 ∧ cb.toNat + 16 ≤ 2 ^ 64⌝ ∗
        CleanState ∗ ptsToUninit cb 16 ∗ ptsToUninit (cb + 0x10#64) 8
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [_, x1, x2] => ptsTo cb .full (leBytes64 x1 ++ leBytes64 x2) ∗ CleanActive cb
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadCleanupPushCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadCleanupPush_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 0 [cPush] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadCleanupPush_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cPush, Arm64ExtCallee.ofAbiCallOk, doCleanupPushSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadCleanupPush_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by simpa [pl', remapAtomPlacement, LinkPlacement.isUndefWeakTarget] using hdef,
            by simp [Arm64ExtCallee.symAddrOf, cPush, Arm64ExtCallee.ofAbiCallOk, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = cb ∧ cb ≠ 0#64 ∧ cb.toNat % 8 = 0 ∧ cb.toNat + 16 ≤ 2 ^ 64⌝ ∗
             CleanState ∗ ptsToUninit cb 16 ∗ ptsToUninit (cb + 0x10#64) 8))
          (Q := ⌜x0 = cb ∧ cb ≠ 0#64 ∧ cb.toNat % 8 = 0 ∧ cb.toNat + 16 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ CleanState ∗ ptsToUninit cb 16 ∗ ptsToUninit (cb + 0x10#64) 8)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, _, _, _⟩ => ?_)
        subst x0
        have hsplit16 : ptsToUninit cb 16 ⊢ ptsToUninit cb 8 ∗ ptsToUninit (cb + 8#64) 8 := by
          rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit16))) ?_
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call (Or.inl ⟨rfl, rfl, rfl⟩ : arm64V4Arch.hasCall
            (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) [cPush] (fun _ => 0#64)) 0 1 cPush.spec) with
          (ptsTo cb .full (leBytes64 x1) ∗ ptsTo (cb + 8#64) .full (leBytes64 x2) ∗ ctx)
        · dsimp only [cPush, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList,
            Val.encodeLE, Val.as64]
          exact Entails.trans (pure_sepConj_intro_left (rfl : cb = cb) Entails.rfl) (by sep_perm)
        · intro rets
          cases rets with
          | nil =>
            dsimp only [cPush, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList,
              midAllocaRes, allocaRes]
            have hjoin : (ptsTo cb .full (leBytes64 x1) ∗ ptsTo (cb + 8#64) .full (leBytes64 x2)) ⊢
                ptsTo cb .full (leBytes64 x1 ++ leBytes64 x2) := by
              rw [show cb + 8#64 = cb + BitVec.ofNat 64 (leBytes64 x1).length by
                simp [leBytes64_length]]
              exact Entails.of_eq (ptsTo_append (by simp [leBytes64_length])).symm
            exact (by sep_perm : _ ⊢
              (ptsTo cb .full (leBytes64 x1) ∗ ptsTo (cb + 8#64) .full (leBytes64 x2)) ∗
              (CleanActive cb ∗ ctx)).trans ((sepConj_mono_left _ hjoin).trans (by sep_cancel))
          | cons _ _ =>
            dsimp only [cPush, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim)
    (hNodup := by dsimp only [cPush, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cPush, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_cleanup_push_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadCleanupPushAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPushCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    (hdef : pl.undefWeak "__do_cleanup_push" = false)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPush : AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx
      (doCleanupPushSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadCleanupPushSpec CleanState CleanActive cb) :=
  pthread_cleanup_push_codeAtom_ok hcode hven hdef (matches_pthreadCleanupPushAtomOf id) hDoPush

theorem pthread_cleanup_push_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "_pthread_cleanup_push" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPushCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hdef : pl.undefWeak "__do_cleanup_push" = false)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadCleanupPushCanonAtom atom = true := by decide)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPush : AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx
      (doCleanupPushSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
      (pthreadCleanupPushSpec CleanState CleanActive cb) := by
  rw [hsym]
  exact pthread_cleanup_push_codeAtom_ok hcode hven hdef hMatch hDoPush

theorem pthread_cleanup_push_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "_pthread_cleanup_push" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadCleanupPushAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPushCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    (hdef : pl.undefWeak "__do_cleanup_push" = false)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPush : AbiCallOk onExit (pl.symAddr "__do_cleanup_push") ctx
      (doCleanupPushSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
      (pthreadCleanupPushSpec CleanState CleanActive cb) :=
  pthread_cleanup_push_codeAtom_sym_ok hsym hcode hven hdef (matches_pthreadCleanupPushAtomOf id) hDoPush

theorem pthread_cleanup_pop_noop_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPopCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hdef : pl.undefWeak "__do_cleanup_pop" = false)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadCleanupPopCanonAtom atom = true := by decide)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPop : AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx
      (doCleanupPopSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadCleanupPopNoopSpec CleanState CleanActive cb) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadCleanupPopCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cPop : Arm64ExtCallee onExit ctx pthreadCleanupPop_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 1 0 (pl.symAddr "__do_cleanup_pop")
      (fun xs => match xs with
        | [x0] => ⌜x0 = cb⌝ ∗ CleanActive cb
        | _ => ⌜False⌝)
      (fun _ _ => CleanState ∗ ptsToUninit (cb + 0x10#64) 8)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hDoPop
  refine abiCallOk_of_midFn_ext (ccTable := pthreadCleanupPop_ccTable) (flavor := .sysv)
    99 0 2 0 pthreadCleanupPop_l2 [cPop] 32
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = cb ∧ x1.truncate 32 = 0#32⌝ ∗ CleanActive cb
      | _ => ⌜False⌝)
    (fun _ _ => CleanState ∗ ptsToUninit (cb + 0x10#64) 8)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ hCallsInd _ hCalls => by
      have hEntry : pl'.atomAddr pthreadCleanupPopCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadCleanupPop_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 32 [cPop] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadCleanupPop_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cPop, Arm64ExtCallee.ofAbiCallOk, doCleanupPopSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadCleanupPop_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by simpa [pl', remapAtomPlacement, LinkPlacement.isUndefWeakTarget] using hdef,
            by simp [Arm64ExtCallee.symAddrOf, cPop, Arm64ExtCallee.ofAbiCallOk, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
        (fun _ _ _ _ _ _ hInd => by rw [hCallsInd] at hInd; exact False.elim hInd))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗ (⌜x0 = cb ∧ x1.truncate 32 = 0#32⌝ ∗ CleanActive cb))
          (Q := ⌜x0 = cb ∧ x1.truncate 32 = 0#32⌝ ∗ (ctx ∗ CleanActive cb)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_)
        subst x0
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call (Or.inl ⟨rfl, rfl, rfl⟩ : arm64V4Arch.hasCall
            (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) [cPop] (fun _ => 0#64)) 0 1 cPop.spec) with ctx
        · dsimp only [cPop, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
          exact Entails.trans (pure_sepConj_intro_left (rfl : cb = cb) Entails.rfl) (by sep_perm)
        · intro rets
          cases rets with
          | nil =>
            dsimp only [cPop, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            prog_steps
            rw [show BitVec.truncate 32 x1 = 0#32 from hx1]
            simp only [beq_self_eq_true, ↓reduceIte]
            prog_steps
            dsimp only [midAllocaRes, allocaRes, matchGprList]
            sep_cancel
          | cons _ _ =>
            dsimp only [cPop, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim)
    (hNodup := by dsimp only [cPop, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cPop, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_cleanup_pop_noop_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadCleanupPopAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPopCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    (hdef : pl.undefWeak "__do_cleanup_pop" = false)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPop : AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx
      (doCleanupPopSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadCleanupPopNoopSpec CleanState CleanActive cb) :=
  pthread_cleanup_pop_noop_codeAtom_ok hcode hven hdef (matches_pthreadCleanupPopAtomOf id) hDoPop

theorem pthread_cleanup_pop_noop_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "_pthread_cleanup_pop" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPopCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hdef : pl.undefWeak "__do_cleanup_pop" = false)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadCleanupPopCanonAtom atom = true := by decide)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPop : AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx
      (doCleanupPopSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
      (pthreadCleanupPopNoopSpec CleanState CleanActive cb) := by
  rw [hsym]
  exact pthread_cleanup_pop_noop_codeAtom_ok hcode hven hdef hMatch hDoPop

theorem pthread_cleanup_pop_noop_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "_pthread_cleanup_pop" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadCleanupPopAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadCleanupPopCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    (hdef : pl.undefWeak "__do_cleanup_pop" = false)
    {CleanState : SepProp} {CleanActive : BitVec 64 → SepProp} {cb : BitVec 64}
    (hDoPop : AbiCallOk onExit (pl.symAddr "__do_cleanup_pop") ctx
      (doCleanupPopSpec CleanState CleanActive cb)) :
    AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
      (pthreadCleanupPopNoopSpec CleanState CleanActive cb) :=
  pthread_cleanup_pop_noop_codeAtom_sym_ok hsym hcode hven hdef (matches_pthreadCleanupPopAtomOf id) hDoPop

/-! ## 5. Parameterized `__pthread_once_full` (`68` insns, LL/SC `sym_*` + `AtomTemplate`) -/

end

private def etaSimdR (s : SimdRegs) : SimdRegs :=
  { v0 := s.v0, v1 := s.v1, v2 := s.v2, v3 := s.v3,
    v4 := s.v4, v5 := s.v5, v6 := s.v6, v7 := s.v7,
    v8 := s.v8, v9 := s.v9, v10 := s.v10, v11 := s.v11,
    v12 := s.v12, v13 := s.v13, v14 := s.v14, v15 := s.v15,
    v16 := s.v16, v17 := s.v17, v18 := s.v18, v19 := s.v19,
    v20 := s.v20, v21 := s.v21, v22 := s.v22, v23 := s.v23,
    v24 := s.v24, v25 := s.v25, v26 := s.v26, v27 := s.v27,
    v28 := s.v28, v29 := s.v29, v30 := s.v30, v31 := s.v31 }

private theorem pthread_once_full_after_claim {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded pthreadOnceFullCanonAtom pl)
    (hven_push : pl.veneerAt pthreadOnceFullCanonAtom.id 0x9c = none)
    (hven_pop : pl.veneerAt pthreadOnceFullCanonAtom.id 0xac = none)
    {CleanState PreInv DoneInv R_aux : SepProp} {CleanActive : BitVec 64 → SepProp}
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    (hPush : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
        (pthreadCleanupPushSpec CleanState CleanActive cb))
    (hPop : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
        (pthreadCleanupPopNoopSpec CleanState CleanActive cb))
    (hInit : AbiCallOk onExit initFn ctx
      (pthreadOnceInitSpec initStackNeed PreInv DoneInv R_aux))
    (rb r1 : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat)
    (_honce_nz : oncePtr ≠ 0#64) (honce_al : oncePtr.toNat % 4 = 0)
    (_honce_bnd : oncePtr.toNat + 4 ≤ 2 ^ 64)
    (hr1_x19 : r1.x19 = oncePtr) (hr1_x20 : r1.x20 = initFn)
    (hr1_x29 : r1.x29 = (rb.sp - 80#64) + 32#64) (hr1_sp : r1.sp = rb.sp - 80#64)
    (hr1_x23 : r1.x23 = rb.x23) (hr1_x24 : r1.x24 = rb.x24)
    (hr1_x25 : r1.x25 = rb.x25) (hr1_x26 : r1.x26 = rb.x26)
    (hr1_x27 : r1.x27 = rb.x27) (hr1_x28 : r1.x28 = rb.x28)
    (hr1_d8 : r1.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hr1_d9 : r1.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hr1_d10 : r1.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hr1_d11 : r1.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hr1_d12 : r1.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hr1_d13 : r1.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hr1_d14 : r1.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hr1_d15 : r1.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    Reaches onExit (pl.atomAddr pthreadOnceFullCanonAtom.id + 0x8c#64)
      (ctx ∗ regsOwn r1 ∗
        StackBelow (rb.sp - 80#64) (max 32 initStackNeed) ∗
        ptsToUninit (rb.sp - 80#64) 8 ∗
        ptsToUninit ((rb.sp - 80#64) + 8#64) 16 ∗
        ptsToUninit ((rb.sp - 80#64) + 24#64) 8 ∗
        ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsTo oncePtr .full (leBytes32 1#32) ∗ CleanState ∗ PreInv ∗ R_aux)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (80 + max 32 initStackNeed) ∗
          (ptsToU32 oncePtr .discarded 2#32 ∗ CleanState ∗ DoneInv ∗ R_aux)) := by
  have hsp'_al : (rb.sp - 80#64).toNat % 16 = 0 := by
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    have hsub : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h80]; exact hsp_bound)), h80]
    omega
  have hsp'_bnd : (rb.sp - 80#64).toNat + 80 ≤ 2 ^ 64 := by
    have hlt := rb.sp.isLt
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    have hsub : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h80]; exact hsp_bound)), h80]
    omega
  have hoff8 : ((rb.sp - 80#64) + 8#64).toNat = (rb.sp - 80#64).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hslot8_nz : (rb.sp - 80#64) + 8#64 ≠ 0#64 := by
    intro h
    have hz : ((rb.sp - 80#64) + 8#64).toNat = 0 := by rw [h]; rfl
    omega
  have hslot8_al : ((rb.sp - 80#64) + 8#64).toNat % 8 = 0 := by omega
  have hslot8_bnd : ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by omega
  have hcb16 : ((rb.sp - 80#64) + 8#64) + 0x10#64 = (rb.sp - 80#64) + 24#64 := by bv_solve
  have hcb16_bnd : (((rb.sp - 80#64) + 8#64) + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [hcb16, BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsplit32 :
      ptsToUninit (rb.sp - 80#64) 32 =
        (ptsToUninit (rb.sp - 80#64) 8 ∗
          ptsToUninit ((rb.sp - 80#64) + 8#64) 16 ∗
          ptsToUninit ((rb.sp - 80#64) + 24#64) 8) := by
    rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide),
      show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
    have ha1 : (rb.sp - 80#64) + BitVec.ofNat 64 8 = (rb.sp - 80#64) + 8#64 := rfl
    have ha2 : (rb.sp - 80#64) + 8#64 + BitVec.ofNat 64 16 = (rb.sp - 80#64) + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2]
  let r1' : MachineRegs :=
    { r1 with
      x19 := oncePtr, x20 := initFn,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
      x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
      x29 := (rb.sp - 80#64) + 32#64, sp := rb.sp - 80#64 }
  have hr1_eq : r1 = r1' := by
    cases r1; dsimp only [r1']
    congr 1 <;> assumption
  rw [hr1_eq]
  sym_steps 3
  have hcall_push := hPush ((rb.sp - 80#64) + 8#64) hcb16_bnd
  have hpure_push : (rb.sp - 80#64) + 8#64 = (rb.sp - 80#64) + 8#64 ∧
      (rb.sp - 80#64) + 8#64 ≠ 0#64 ∧ ((rb.sp - 80#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := ⟨rfl, hslot8_nz, hslot8_al, hslot8_bnd⟩
  sym_call hcall_push
  have hcs1 := hcs
  have hs_init : initStackNeed ≤ max 32 initStackNeed := Nat.le_max_right 32 initStackNeed
  sym_call hInit
  have hcs2 := hcs
  sym_steps 2
  have hcall_pop := hPop ((rb.sp - 80#64) + 8#64) hcb16_bnd
  have hs_pop : 32 ≤ max 32 initStackNeed := Nat.le_max_left 32 initStackNeed
  sym_call hcall_pop
  let rb_pop := rb_ret
  have hcs3 := hcs
  let r2 : MachineRegs :=
    { rb_pop with
      x19 := oncePtr, x20 := initFn, x21 := r1.x21, x22 := r1.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
      x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
      x29 := (rb.sp - 80#64) + 32#64, sp := rb.sp - 80#64,
      simd := etaSimdR rb_pop.simd }
  have hd8_r2 : r2.simd.v8.truncate 64 = rb.simd.v8.truncate 64 :=
    hcs3.d8_eq.trans (hcs2.d8_eq.trans (hcs1.d8_eq.trans hr1_d8))
  have hd9_r2 : r2.simd.v9.truncate 64 = rb.simd.v9.truncate 64 :=
    hcs3.d9_eq.trans (hcs2.d9_eq.trans (hcs1.d9_eq.trans hr1_d9))
  have hd10_r2 : r2.simd.v10.truncate 64 = rb.simd.v10.truncate 64 :=
    hcs3.d10_eq.trans (hcs2.d10_eq.trans (hcs1.d10_eq.trans hr1_d10))
  have hd11_r2 : r2.simd.v11.truncate 64 = rb.simd.v11.truncate 64 :=
    hcs3.d11_eq.trans (hcs2.d11_eq.trans (hcs1.d11_eq.trans hr1_d11))
  have hd12_r2 : r2.simd.v12.truncate 64 = rb.simd.v12.truncate 64 :=
    hcs3.d12_eq.trans (hcs2.d12_eq.trans (hcs1.d12_eq.trans hr1_d12))
  have hd13_r2 : r2.simd.v13.truncate 64 = rb.simd.v13.truncate 64 :=
    hcs3.d13_eq.trans (hcs2.d13_eq.trans (hcs1.d13_eq.trans hr1_d13))
  have hd14_r2 : r2.simd.v14.truncate 64 = rb.simd.v14.truncate 64 :=
    hcs3.d14_eq.trans (hcs2.d14_eq.trans (hcs1.d14_eq.trans hr1_d14))
  have hd15_r2 : r2.simd.v15.truncate 64 = rb.simd.v15.truncate 64 :=
    hcs3.d15_eq.trans (hcs2.d15_eq.trans (hcs1.d15_eq.trans hr1_d15))
  sym_steps 1
  norm_regs
  have hpersist : ptsTo oncePtr .full (leBytes32 2#32) ⊢
      |==> ptsToU32 oncePtr .discarded 2#32 :=
    ptsTo_persist oncePtr .full (leBytes32 2#32)
  have hreclaim16 :
      ptsTo ((rb.sp - 80#64) + 8#64) .full
        (leBytes64 (pl.atomAddr pthreadOnceUndoCanonId) ++ leBytes64 oncePtr) ⊢
      |==> ptsToUninit ((rb.sp - 80#64) + 8#64) 16 := by
    simpa [AtomSep.Pure.leBytes64_length] using
      ptsTo_uninit_of_full ((rb.sp - 80#64) + 8#64)
        (leBytes64 (pl.atomAddr pthreadOnceUndoCanonId) ++ leBytes64 oncePtr)
  have hfinish : ∀ (x9Done x10Done : BitVec 64) (psDone : PState),
      Reaches onExit (pl.atomAddr pthreadOnceFullCanonAtom.id + 0xf8#64)
        (ctx ∗
          regsOwn { r2 with x8 := 2#64, x9 := x9Done, x10 := x10Done, pstate := psDone,
                            simd := etaSimdR r2.simd } ∗
          StackBelow (rb.sp - 80#64) (max 32 initStackNeed) ∗
          ptsToUninit (rb.sp - 80#64) 8 ∗
          ptsTo ((rb.sp - 80#64) + 8#64) .full
            (leBytes64 (pl.atomAddr pthreadOnceUndoCanonId) ++ leBytes64 oncePtr) ∗
          ptsToUninit ((rb.sp - 80#64) + 24#64) 8 ∗
          ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo oncePtr .full (leBytes32 2#32) ∗ CleanState ∗ DoneInv ∗ R_aux)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (80 + max 32 initStackNeed) ∗
            (ptsToU32 oncePtr .discarded 2#32 ∗ CleanState ∗ DoneInv ∗ R_aux)) := by
    intro x9Done x10Done psDone
    sym_bupd hreclaim16
    sym_bupd hpersist
    have hrejoin :
        (ptsToUninit (rb.sp - 80#64) 8 ∗
          ptsToUninit ((rb.sp - 80#64) + 8#64) 16 ∗
          ptsToUninit ((rb.sp - 80#64) + 24#64) 8) ⊢
        ptsToUninit (rb.sp - 80#64) 32 := by
      rw [hsplit32]; exact Entails.rfl
    refine Reaches.mono_pre (by sep_apply hrejoin; sep_perm) ?_
    sym_steps 5
    sym_stack_free
    sym_ret
  apply Reaches.intro_exclFuel
  intro k2
  generalize rb_pop.x9 = x9Loop
  generalize rb_pop.x10 = x10Loop
  revert x9Loop x10Loop
  induction k2 with
  | zero =>
    intro x9Loop x10Loop
    sym_steps 1
    sym_stxr hk2
    · sym_steps 3
      norm_regs
      exact Reaches.mono_pre (by dsimp only [r2]; sep_cancel) (hfinish 1#64 0#64 (subPState 1#32 3#32))
    · omega
  | succ k2' ih2 =>
    intro x9Loop x10Loop
    sym_steps 1
    sym_stxr hk2
    · sym_steps 3
      norm_regs
      exact Reaches.mono_pre (by dsimp only [r2]; sep_cancel) (hfinish 1#64 0#64 (subPState 1#32 3#32))
    · sym_steps 1
      norm_regs
      exact Reaches.mono_pre (by sep_perm) (ih2 1#64 1#64)

public section

theorem pthread_once_full_zero_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_push : pl.veneerAt atom.id 0x9c = none)
    (hven_pop : pl.veneerAt atom.id 0xac = none)
    (hMatch : matchesCodeAtomTemplate idMap pthreadOnceFullCanonAtom atom = true := by decide)
    {CleanState PreInv DoneInv R_aux : SepProp} {CleanActive : BitVec 64 → SepProp}
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    (hPush : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
        (pthreadCleanupPushSpec CleanState CleanActive cb))
    (hPop : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
        (pthreadCleanupPopNoopSpec CleanState CleanActive cb))
    (hInit : AbiCallOk onExit initFn ctx
      (pthreadOnceInitSpec initStackNeed PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  let pl' := remapAtomPlacement idMap pl
  have hcode' : ctx ⊢ CodeAtomLoaded pthreadOnceFullCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdSelf : idMap pthreadOnceFullCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hEntry : pl'.atomAddr pthreadOnceFullCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', remapAtomPlacement, hIdSelf]
  have hven_push' : pl'.veneerAt pthreadOnceFullCanonAtom.id 0x9c = none := by
    simpa [pl', remapAtomPlacement, hIdSelf] using hven_push
  have hven_pop' : pl'.veneerAt pthreadOnceFullCanonAtom.id 0xac = none := by
    simpa [pl', remapAtomPlacement, hIdSelf] using hven_pop
  rw [← hEntry]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [pthreadOnceFullZeroSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = oncePtr ∧ rb.x1 = initFn ∧
        oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (80 + max 32 initStackNeed) ∗
        ptsTo oncePtr .full (leBytes32 0#32) ∗ CleanState ∗ PreInv ∗ R_aux))
    (by dsimp only [ptsToU32]; sep_perm)
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, honce_nz, honce_al, honce_bnd⟩
  sym_stack_alloc 80
  rw [Nat.add_sub_cancel_left]
  sym_steps 9
  rw [hx0, hx1]
  have h48_16 : (rb.sp - 80#64) + 48#64 + 16#64 = (rb.sp - 80#64) + 64#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h48_16]
  have hsplit32 :
      ptsToUninit (rb.sp - 80#64) 32 =
        (ptsToUninit (rb.sp - 80#64) 8 ∗
          ptsToUninit ((rb.sp - 80#64) + 8#64) 16 ∗
          ptsToUninit ((rb.sp - 80#64) + 24#64) 8) := by
    rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide),
      show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
    have ha1 : (rb.sp - 80#64) + BitVec.ofNat 64 8 = (rb.sp - 80#64) + 8#64 := rfl
    have ha2 : (rb.sp - 80#64) + 8#64 + BitVec.ofNat 64 16 = (rb.sp - 80#64) + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2]
  rw [hsplit32]
  norm_regs
  let rClaim : MachineRegs :=
    { rb with
      x0 := oncePtr, x1 := initFn, x8 := 0#64,
      x19 := oncePtr, x20 := initFn, x21 := 1#64, x22 := 3#64,
      x29 := (rb.sp - 80#64) + 32#64, sp := rb.sp - 80#64,
      simd := etaSimdR rb.simd }
  apply Reaches.intro_exclFuel
  intro k1
  generalize rb.x8 = x8Loop
  revert x8Loop
  induction k1 with
  | zero =>
    intro x8Loop
    sym_steps 2
    sym_stxr hk1
    · sym_steps 2
      norm_regs
      exact Reaches.mono_pre (by sep_cancel)
        (pthread_once_full_after_claim hcode' hven_push' hven_pop'
          (fun cb hcb => by simpa [pl', remapAtomPlacement] using hPush cb hcb)
          (fun cb hcb => by simpa [pl', remapAtomPlacement] using hPop cb hcb)
          hInit rb rClaim hsp hsp_bound honce_nz honce_al honce_bnd
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl)
    · omega
  | succ k1' ih1 =>
    intro x8Loop
    sym_steps 2
    sym_stxr hk1
    · sym_steps 2
      norm_regs
      exact Reaches.mono_pre (by sep_cancel)
        (pthread_once_full_after_claim hcode' hven_push' hven_pop'
          (fun cb hcb => by simpa [pl', remapAtomPlacement] using hPush cb hcb)
          (fun cb hcb => by simpa [pl', remapAtomPlacement] using hPop cb hcb)
          hInit rb rClaim hsp hsp_bound honce_nz honce_al honce_bnd
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl)
    · sym_steps 1
      norm_regs
      exact Reaches.mono_pre (by sep_perm) (ih1 1#64)

theorem pthread_once_full_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id undoId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceFullAtomOf id undoId) pl)
    (hven_push : pl.veneerAt id 0x9c = none)
    (hven_pop : pl.veneerAt id 0xac = none)
    (hInj : remapRelocTargetsInjective (pthreadOnceFullIdMap id undoId)
      pthreadOnceFullCanonAtom.relocs = true := by decide)
    {CleanState PreInv DoneInv R_aux : SepProp} {CleanActive : BitVec 64 → SepProp}
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    (hPush : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
        (pthreadCleanupPushSpec CleanState CleanActive cb))
    (hPop : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
        (pthreadCleanupPopNoopSpec CleanState CleanActive cb))
    (hInit : AbiCallOk onExit initFn ctx
      (pthreadOnceInitSpec initStackNeed PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  let idMap := pthreadOnceFullIdMap id undoId
  have hMatch : matchesCodeAtomTemplate idMap pthreadOnceFullCanonAtom
      (pthreadOnceFullAtomOf id undoId) = true := by
    unfold matchesCodeAtomTemplate pthreadOnceFullAtomOf
    have hrel : pthreadOnceFullCanonAtom.relocs =
      [{ offset := 0x84, kind := .call26, target := .sym "__wait" false, addend := 0 },
       { offset := 0x8c, kind := .adrpHi21, target := .atom pthreadOnceUndoCanonId 0, addend := 0 },
       { offset := 0x90, kind := .addLo12, target := .atom pthreadOnceUndoCanonId 0, addend := 0 },
       { offset := 0x9c, kind := .call26, target := .sym "_pthread_cleanup_push" false, addend := 0 },
       { offset := 0xac, kind := .call26, target := .sym "_pthread_cleanup_pop" false, addend := 0 }] := rfl
    have hal : pthreadOnceFullCanonAtom.align = 4 := rfl
    have hidSelf : pthreadOnceFullCanonAtom.id = ⟨"musl_tpl_pthread_once_full", 0⟩ := rfl
    rw [hInj, Bool.and_true, hal]
    simp only [hrel, hidSelf, idMap, pthreadOnceFullIdMap, pthreadOnceUndoCanonId,
      remapReloc, remapTargetRef, List.map, beq_self_eq_true, Bool.and_true]
    simp
  exact pthread_once_full_zero_codeAtom_ok idMap hcode hven_push hven_pop hMatch hPush hPop hInit

theorem pthread_once_full_zero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hsym : pl.symAddr "__pthread_once_full" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_push : pl.veneerAt atom.id 0x9c = none)
    (hven_pop : pl.veneerAt atom.id 0xac = none)
    (hMatch : matchesCodeAtomTemplate idMap pthreadOnceFullCanonAtom atom = true := by decide)
    {CleanState PreInv DoneInv R_aux : SepProp} {CleanActive : BitVec 64 → SepProp}
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    (hPush : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
        (pthreadCleanupPushSpec CleanState CleanActive cb))
    (hPop : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
        (pthreadCleanupPopNoopSpec CleanState CleanActive cb))
    (hInit : AbiCallOk onExit initFn ctx
      (pthreadOnceInitSpec initStackNeed PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  rw [hsym]
  exact pthread_once_full_zero_codeAtom_ok idMap hcode hven_push hven_pop hMatch hPush hPop hInit

theorem pthread_once_full_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id undoId : AtomId)
    (hsym : pl.symAddr "__pthread_once_full" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceFullAtomOf id undoId) pl)
    (hven_push : pl.veneerAt id 0x9c = none)
    (hven_pop : pl.veneerAt id 0xac = none)
    (hInj : remapRelocTargetsInjective (pthreadOnceFullIdMap id undoId)
      pthreadOnceFullCanonAtom.relocs = true := by decide)
    {CleanState PreInv DoneInv R_aux : SepProp} {CleanActive : BitVec 64 → SepProp}
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    (hPush : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_push") ctx
        (pthreadCleanupPushSpec CleanState CleanActive cb))
    (hPop : ∀ cb : BitVec 64, (cb + 0x10#64).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_pthread_cleanup_pop") ctx
        (pthreadCleanupPopNoopSpec CleanState CleanActive cb))
    (hInit : AbiCallOk onExit initFn ctx
      (pthreadOnceInitSpec initStackNeed PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  rw [hsym]
  exact pthread_once_full_zero_atom_ok id undoId hcode hven_push hven_pop hInj hPush hPop hInit

/-! ## 6. Parameterized `pthread_once` (`11` insns, ProofLib V5 `MidProg`) & Weak/Real Corollaries -/

theorem pthread_once_with_cleanup_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {CleanState PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadOnceCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cFull : Arm64ExtCallee onExit ctx pthreadOnce_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 2 0 (pl.symAddr "__pthread_once_full")
      (fun xs => match xs with
        | [x0, x1] =>
          ⌜x0 = oncePtr ∧ x1 = initFn ∧
            oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
          ptsToU32 oncePtr .full 0#32 ∗ CleanState ∗ PreInv ∗ R_aux
        | _ => ⌜False⌝)
      (fun _ _ => ptsToU32 oncePtr .discarded 2#32 ∗ CleanState ∗ DoneInv ∗ R_aux)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hFull
  refine abiCallOk_of_midFn_ext (ccTable := pthreadOnce_ccTable) (flavor := .sysv)
    99 0 2 1 pthreadOnce_l2 [cFull] (96 + max 32 initStackNeed)
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = oncePtr ∧ x1 = initFn⌝ ∗
        PthreadOnceInv oncePtr PreInv DoneInv ∗ CleanState ∗ R_aux
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0 = 0#64⌝ ∗ PthreadOnceInv oncePtr PreInv DoneInv ∗ DoneInv ∗ CleanState ∗ R_aux
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadOnceCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      have hNeed : 16 + (80 + max 32 initStackNeed) = 96 + max 32 initStackNeed := by omega
      rw [← hNeed]
      exact pthreadOnce_lowerSoundWith onExit pl' ctx envCtx (80 + max 32 initStackNeed)
        (fun d => Arm64ExtCallee.stackOf 99 (96 + max 32 initStackNeed) [cFull] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadOnce_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cFull, Arm64ExtCallee.ofAbiCallOk, pthreadOnceFullZeroSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadOnce_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cFull, Arm64ExtCallee.ofAbiCallOk, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = oncePtr ∧ x1 = initFn⌝ ∗
             PthreadOnceInv oncePtr PreInv DoneInv ∗ CleanState ∗ R_aux))
          (Q := ⌜x0 = oncePtr ∧ x1 = initFn⌝ ∗
            (ctx ∗ PthreadOnceInv oncePtr PreInv DoneInv ∗ CleanState ∗ R_aux)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_)
        subst x0; subst x1
        have hUnfold : PthreadOnceInv oncePtr PreInv DoneInv ⊢
            ⌜oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
            ((ptsToU32 oncePtr .full 0#32 ∗ PreInv) ∨ₛ (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv)) :=
          Entails.rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hUnfold)) ?_
        refine Entails.trans (P := ctx ∗
            (⌜oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
             ((ptsToU32 oncePtr .full 0#32 ∗ PreInv) ∨ₛ (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv))) ∗
            CleanState ∗ R_aux)
          (Q := ⌜oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
            (((ptsToU32 oncePtr .full 0#32 ∗ PreInv) ∨ₛ (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv)) ∗
             (ctx ∗ CleanState ∗ R_aux))) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨honce_nz, honce_al, honce_bnd⟩ => ?_)
        refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) (sepOr_elim ?_ ?_)
        · -- Slow path: uninitialized (`0#32`), invoke `__pthread_once_full`
          prog_inline
          intro ab _
          prog_steps
          prog_ext_call (Or.inl ⟨rfl, rfl, rfl⟩ : arm64V4Arch.hasCall
              (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) [cFull] (fun _ => 0#64)) 0 1 cFull.spec) with ctx
          · dsimp only [cFull, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            have hp : oncePtr = oncePtr ∧ initFn = initFn ∧
                oncePtr ≠ 0#64 ∧ oncePtr.toNat % 4 = 0 ∧ oncePtr.toNat + 4 ≤ 2 ^ 64 :=
              ⟨rfl, rfl, honce_nz, honce_al, honce_bnd⟩
            exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
          · intro rets
            cases rets with
            | nil =>
              dsimp only [cFull, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
              prog_steps
              dsimp only [midAllocaRes, allocaRes, matchGprList]
              have hpack := pack_done_pthreadOnceInv oncePtr PreInv DoneInv honce_nz honce_al honce_bnd
              exact (by sep_perm : _ ⊢
                (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv) ∗ (CleanState ∗ R_aux ∗ ctx)).trans
                ((sepConj_mono_left _ hpack).trans (by sep_cancel))
            | cons _ _ =>
              dsimp only [cFull, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
              exact pure_sepConj_elim_left False.elim
        · -- Fast path: already initialized (`2#32`), return `0`
          prog_inline
          intro ab _
          prog_steps
          dsimp only [midAllocaRes, allocaRes, matchGprList]
          have hpack := pack_done_pthreadOnceInv oncePtr PreInv DoneInv honce_nz honce_al honce_bnd
          exact (by sep_perm : _ ⊢
            (ptsToU32 oncePtr .discarded 2#32 ∗ DoneInv) ∗ (CleanState ∗ R_aux ∗ ctx)).trans
            ((sepConj_mono_left _ hpack).trans (by sep_cancel)))
    (hNodup := by dsimp only [cFull, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cFull, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_once_with_cleanup_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {CleanState PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) :=
  pthread_once_with_cleanup_codeAtom_ok hcode hven (matches_pthreadOnceAtomOf id) hFull

theorem pthread_once_with_cleanup_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {CleanState PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) := by
  rw [hsym]
  exact pthread_once_with_cleanup_codeAtom_ok hcode hven hMatch hFull

theorem pthread_once_with_cleanup_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {CleanState PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed CleanState PreInv DoneInv R_aux) :=
  pthread_once_with_cleanup_codeAtom_sym_ok hsym hcode hven (matches_pthreadOnceAtomOf id) hFull

/-! ### Weak-Stub Corollaries (`pthreadOnceSpec`, `CleanState = emp`) -/

theorem pthread_once_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed emp PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadOnceSpec oncePtr initFn initStackNeed PreInv DoneInv R_aux) := by
  have hBase := pthread_once_with_cleanup_codeAtom_ok hcode hven hMatch hFull
  exact AbiCallOk.conseq
    (spec := pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed emp PreInv DoneInv R_aux)
    (Nat.le_refl _)
    (fun _ => by dsimp only [pthreadOnceSpec, pthreadOnceWithCleanupSpec]; sep_perm)
    (fun _ _ => by dsimp only [pthreadOnceSpec, pthreadOnceWithCleanupSpec]; sep_perm)
    hBase

theorem pthread_once_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed emp PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadOnceSpec oncePtr initFn initStackNeed PreInv DoneInv R_aux) :=
  pthread_once_codeAtom_ok hcode hven (matches_pthreadOnceAtomOf id) hFull

theorem pthread_once_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed emp PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceSpec oncePtr initFn initStackNeed PreInv DoneInv R_aux) := by
  rw [hsym]
  exact pthread_once_codeAtom_ok hcode hven hMatch hFull

theorem pthread_once_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed emp PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceSpec oncePtr initFn initStackNeed PreInv DoneInv R_aux) :=
  pthread_once_codeAtom_sym_ok hsym hcode hven (matches_pthreadOnceAtomOf id) hFull

/-! ### Real `pthread_create.o` `CancelBufAt` Corollaries (`pthreadOnceRealSpec`) -/

theorem pthread_once_real_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn tp oldCb : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed (realCleanState tp oldCb) PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadOnceRealSpec oncePtr initFn tp oldCb initStackNeed PreInv DoneInv R_aux) := by
  have hBase := pthread_once_with_cleanup_codeAtom_ok hcode hven hMatch hFull
  exact AbiCallOk.conseq
    (spec := pthreadOnceWithCleanupSpec oncePtr initFn initStackNeed
      (realCleanState tp oldCb) PreInv DoneInv R_aux)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [pthreadOnceRealSpec, pthreadOnceWithCleanupSpec, realCleanState]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, htp60⟩ => ?_
      have hp1 : rb.x0 = oncePtr ∧ rb.x1 = initFn := ⟨hx0, hx1⟩
      exact Entails.trans (pure_sepConj_intro_left hp1 Entails.rfl)
        (Entails.trans (pure_sepConj_intro_left htp60 Entails.rfl) (by sep_perm)))
    (fun _ _ => by
      dsimp only [pthreadOnceRealSpec, pthreadOnceWithCleanupSpec, realCleanState]
      sep_cancel)
    hBase

theorem pthread_once_real_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn tp oldCb : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed (realCleanState tp oldCb) PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadOnceRealSpec oncePtr initFn tp oldCb initStackNeed PreInv DoneInv R_aux) :=
  pthread_once_real_codeAtom_ok hcode hven (matches_pthreadOnceAtomOf id) hFull

theorem pthread_once_real_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadOnceCanonAtom atom = true := by decide)
    {oncePtr initFn tp oldCb : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed (realCleanState tp oldCb) PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceRealSpec oncePtr initFn tp oldCb initStackNeed PreInv DoneInv R_aux) := by
  rw [hsym]
  exact pthread_once_real_codeAtom_ok hcode hven hMatch hFull

theorem pthread_once_real_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_once" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadOnceAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadOnceCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {oncePtr initFn tp oldCb : BitVec 64} {initStackNeed : Nat}
    {PreInv DoneInv R_aux : SepProp} [SepPersistent DoneInv]
    (hFull : AbiCallOk onExit (pl.symAddr "__pthread_once_full") ctx
      (pthreadOnceFullZeroSpec oncePtr initFn initStackNeed (realCleanState tp oldCb) PreInv DoneInv R_aux)) :
    AbiCallOk onExit (pl.symAddr "pthread_once") ctx
      (pthreadOnceRealSpec oncePtr initFn tp oldCb initStackNeed PreInv DoneInv R_aux) :=
  pthread_once_real_codeAtom_sym_ok hsym hcode hven (matches_pthreadOnceAtomOf id) hFull

end

end VerifiedLibraries.Musl.Pthread
