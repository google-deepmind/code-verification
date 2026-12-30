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
import VerifiedLibraries.Musl.Generated.PthreadMutexInitV4
import VerifiedLibraries.Musl.Generated.PthreadMutexDestroyV4

/-!
# Single-Threaded `pthread_mutex_*` Proofs (`VerifiedLibraries.Musl.Proofs.Pthread.Mutex`)

Placement-generic, arbitrary-`CodeAtom` proofs for stock Zig 0.17.1 / musl 1.2.5 single-threaded
normal (`_m_type = 0`) mutex primitives:
1. `pthread_mutex_init` (`16` insns, ProofLib V5 `MidProg`): zero-initializes all 40 bytes when
   `attr = NULL` (unaligned and aligned `MutexOwn` contracts).
2. `pthread_mutex_destroy` (`9` insns, ProofLib V5 `MidProg`): fast-path no-op on `_m_type = 0`
   reclaiming all 40 bytes back as `ptsToUninit lockPtr 40`.
3. `pthread_mutex_lock` (`14` insns, LL/SC `sym_*`): uncontended `0#32 -> 0x10#32`.
4. `pthread_mutex_unlock` (`108` insns, LL/SC `sym_*`): uncontended `0x10#32 -> 0#32`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pthread

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.PthreadMutexInitV4
open VerifiedLibraries.Musl.Generated.PthreadMutexDestroyV4

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem leBytes128_zero : leBytes128 0#128 = List.replicate 16 0#8 := by decide
private theorem leBytes64_zero : leBytes64 0#64 = List.replicate 8 0#8 := by decide

private theorem ptsTo_replicate40_to_mutexOwn (lockPtr : BitVec 64)
    (hnz : lockPtr ≠ 0#64) (hal : lockPtr.toNat % 8 = 0) (hbnd : lockPtr.toNat + 40 ≤ 2 ^ 64) :
    ptsTo lockPtr .full (List.replicate 40 0#8) ⊢ |==> MutexOwn lockPtr 0#32 := by
  have hrep : List.replicate 40 (0#8 : BitVec 8) =
      leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ List.replicate 28 0#8)) := by decide
  rw [hrep]
  have h1 : ptsTo lockPtr .full
      (leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ List.replicate 28 0#8))) ⊢
      ptsTo lockPtr .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 12#64) .full (List.replicate 28 0#8) := by
    rw [ptsTo_append (by decide)]
    refine sepConj_mono_right _ ?_
    rw [ptsTo_append (by decide), show lockPtr + BitVec.ofNat 64 (leBytes32 0#32).length =
      lockPtr + 4#64 from rfl]
    refine sepConj_mono_right _ ?_
    rw [ptsTo_append (by decide), show lockPtr + 4#64 + BitVec.ofNat 64 (leBytes32 0#32).length =
      lockPtr + 8#64 by bv_solve, show lockPtr + 8#64 + BitVec.ofNat 64 (leBytes32 0#32).length =
      lockPtr + 12#64 by bv_solve]
    exact Entails.rfl
  refine h1.trans ?_
  have hu28 : ptsTo (lockPtr + 12#64) .full (List.replicate 28 0#8) ⊢
      |==> ptsToUninit (lockPtr + 12#64) 28 := by
    simpa [List.length_replicate] using ptsTo_uninit_of_full (lockPtr + 12#64) (List.replicate 28 0#8)
  refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu28))).trans ?_
  refine (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))).trans ?_
  refine (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
  refine (AtomSep.bupd_frame_l _ _).trans (bupd_mono ?_)
  dsimp only [MutexOwn, MutexHeader, ptsToU32]
  exact pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ (by sep_perm)

private theorem mutexOwn_to_uninit40 (lockPtr : BitVec 64) :
    MutexOwn lockPtr 0#32 ⊢ |==> ptsToUninit lockPtr 40 := by
  dsimp only [MutexOwn, MutexHeader, ptsToU32]
  refine pure_sepConj_elim_left fun _ => ?_
  have h0 : ptsTo lockPtr .full (leBytes32 0#32) ⊢ |==> ptsToUninit lockPtr 4 := by
    simpa using ptsTo_uninit_of_full lockPtr (leBytes32 0#32)
  have h1 : ptsTo (lockPtr + 4#64) .full (leBytes32 0#32) ⊢ |==> ptsToUninit (lockPtr + 4#64) 4 := by
    simpa using ptsTo_uninit_of_full (lockPtr + 4#64) (leBytes32 0#32)
  have h2 : ptsTo (lockPtr + 8#64) .full (leBytes32 0#32) ⊢ |==> ptsToUninit (lockPtr + 8#64) 4 := by
    simpa using ptsTo_uninit_of_full (lockPtr + 8#64) (leBytes32 0#32)
  have hp1 := (sepConj_mono h0 h1).trans (bupd_sepConj _ _)
  have hp2 := (sepConj_mono h2 (bupd_intro (ptsToUninit (lockPtr + 12#64) 28))).trans (bupd_sepConj _ _)
  refine (by sep_perm : _ ⊢
    (ptsTo lockPtr .full (leBytes32 0#32) ∗ ptsTo (lockPtr + 4#64) .full (leBytes32 0#32)) ∗
    (ptsTo (lockPtr + 8#64) .full (leBytes32 0#32) ∗ ptsToUninit (lockPtr + 12#64) 28)).trans ?_
  refine ((sepConj_mono hp1 hp2).trans (bupd_sepConj _ _)).trans (bupd_mono ?_)
  have hm1 : (ptsToUninit lockPtr 4 ∗ ptsToUninit (lockPtr + 4#64) 4) ⊢ ptsToUninit lockPtr 8 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl
  have hm2 : (ptsToUninit (lockPtr + 8#64) 4 ∗ ptsToUninit (lockPtr + 12#64) 28) ⊢
      ptsToUninit (lockPtr + 8#64) 32 := by
    have ha : lockPtr + 8#64 + BitVec.ofNat 64 4 = lockPtr + 12#64 := by bv_solve
    rw [show (32 : Nat) = 4 + 28 from rfl, ptsToUninit_add (by decide), ha]; exact Entails.rfl
  refine (sepConj_mono hm1 hm2).trans ?_
  rw [show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl

private theorem matches_pthreadMutexInitAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadMutexInitCanonAtom (pthreadMutexInitAtomOf id) = true := by
  simp [matchesNoRelocAtom, pthreadMutexInitAtomOf, pthreadMutexInitCanonAtom]

private theorem matches_pthreadMutexDestroyAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadMutexDestroyCanonAtom
      (pthreadMutexDestroyAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, pthreadMutexDestroyCanonAtom, pthreadMutexDestroyAtomOf,
    remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadMutexLockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadMutexLockCanonAtom
      (pthreadMutexLockAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, pthreadMutexLockCanonAtom, pthreadMutexLockAtomOf,
    remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadMutexUnlockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadMutexUnlockCanonAtom
      (pthreadMutexUnlockAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadMutexUnlockAtomOf
  have hrel : pthreadMutexUnlockCanonAtom.relocs =
      [{ offset := 0xb0, kind := .call26, target := .sym "__vm_lock" false, addend := 0 },
       { offset := 0xfc, kind := .call26, target := .sym "__vm_unlock" false, addend := 0 }] := rfl
  have hal : pthreadMutexUnlockCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem evalCondComparePure_eq (pc : BitVec 64) (w : Width) (isSub isImm : Bool)
    (rn : Reg) (rhs : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs) :
    evalCondComparePure pc w isSub isImm rn rhs rm nzcv cond rb =
      (pc + 4#64, { rb with pstate := (if ConditionHolds cond rb.pstate then
          match (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
            (rb.readReg w rn) (if isImm then rhs else rb.readReg w rm)).2 with
          | some ps => ps
          | none => rb.pstate
        else PState.ofBits4 nzcv) }) := by
  unfold evalCondComparePure
  split
  · dsimp only [applyOptPState, MachineRegs.setPState]
    cases (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
      (rb.readReg w rn) (if isImm then rhs else rb.readReg w rm)).2 <;> rfl
  · rfl

private theorem atomAddr_add_off_add (base : BitVec 64) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem step_ccmp_imm {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (off : Nat) (w : RegWidth) (isSub : Bool) (rn : Reg) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (ps' : PState) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (halign : off % 4 = 0 := by atom_decide) (hbound : off + 4 ≤ atom.bytes.length := by atom_decide)
    (hnone : relocSiteAt atom.relocs off = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.condCompareImm w isSub rn imm5 nzcv cond) := by atom_decide)
    (hps : (if ConditionHolds cond rb.pstate then
        match (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
          (rb.readReg w rn) (imm5.zeroExtend 64)).2 with
        | some ps => ps
        | none => rb.pstate
      else PState.ofBits4 nzcv) = ps' := by
      have h8 : (8#5 : BitVec 5).toNat = 8 := rfl
      simp only [MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
        MachineRegs.readGpr, h8]; decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with pstate := ps' } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc hcode halign hbound hnone halign_atom hdec
    (congrArg some (evalCondComparePure_eq _ _ _ _ _ _ _ _ _ _)) ?_
  simp only [ite_true]
  rwa [hps, atomAddr_add_off_add (pl.atomAddr atom.id) off 4]

/-! ## 2. `pthread_mutex_init` (`16` insns, ProofLib V5 `MidProg`) -/

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for unaligned `pthread_mutex_init(lock, NULL)`. -/
theorem pthread_mutex_init_unaligned_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadMutexInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadMutexInitUnalignedSpec lockPtr) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadMutexInitCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := pthreadMutexInit_ccTable) (flavor := .sysv)
    1 0 2 1 pthreadMutexInit_l2 [] 48
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit lockPtr 40
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo lockPtr .full (List.replicate 40 0#8)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      pthreadMutexInit_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only []
        refine Entails.trans (P := CodeAtomLoaded atom pl ∗
            (⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit lockPtr 40))
          (Q := ⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
            (CodeAtomLoaded atom pl ∗ ptsToUninit lockPtr 40)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd⟩ => ?_)
        subst x0; subst x1
        have hsplit : ptsToUninit lockPtr 40 ⊢
            ptsToUninit lockPtr 16 ∗ ptsToUninit (lockPtr + 16#64) 16 ∗
              ptsToUninit (lockPtr + 32#64) 8 := by
          rw [show (40 : Nat) = 16 + 24 from rfl, ptsToUninit_add (by decide)]
          rw [show lockPtr + BitVec.ofNat 64 16 = lockPtr + 16#64 from rfl,
              show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
          rw [show lockPtr + 16#64 + BitVec.ofNat 64 16 = lockPtr + 32#64 by bv_solve]
          exact Entails.rfl
        refine Entails.trans (sepConj_mono_right _ hsplit) ?_
        prog_inline
        intro ab hAb
        prog_alloca_split (ab 0) into [16, 16, 8, 8]
        prog_steps
        prog_reclaim
        have hmerge :
            (ptsTo lockPtr .full (leBytes128 0#128) ∗
             ptsTo (lockPtr + 16#64) .full (leBytes128 0#128) ∗
             ptsTo (lockPtr + 32#64) .full (leBytes64 0#64)) ⊢
            ptsTo lockPtr .full (List.replicate 40 0#8) := by
          rw [leBytes128_zero, leBytes64_zero]
          have hm1 : (ptsTo (lockPtr + 16#64) .full (List.replicate 16 0#8) ∗
              ptsTo (lockPtr + 32#64) .full (List.replicate 8 0#8)) ⊢
              ptsTo (lockPtr + 16#64) .full (List.replicate 16 0#8 ++ List.replicate 8 0#8) := by
            rw [show lockPtr + 32#64 = lockPtr + 16#64 +
                BitVec.ofNat 64 (List.replicate 16 (0#8 : BitVec 8)).length by
                  simp only [List.length_replicate]; bv_solve, ← ptsTo_append (by decide)]
            exact Entails.rfl
          refine (sepConj_mono_right _ hm1).trans ?_
          rw [show lockPtr + 16#64 = lockPtr +
              BitVec.ofNat 64 (List.replicate 16 (0#8 : BitVec 8)).length from rfl,
              ← ptsTo_append (by decide)]
          have h40 : List.replicate 16 (0#8 : BitVec 8) ++
              (List.replicate 16 0#8 ++ List.replicate 8 0#8) = List.replicate 40 0#8 := by decide
          rw [h40]; exact Entails.rfl
        refine Entails.trans (by sep_apply hmerge; sep_perm) ?_
        exact pure_sepConj_intro_left rfl (by sep_cancel))

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for aligned `pthread_mutex_init(lock, NULL)`. -/
theorem pthread_mutex_init_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadMutexInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadMutexInitSpec lockPtr) := by
  have hbase := pthread_mutex_init_unaligned_codeAtom_ok onExit atom pl lockPtr hMatch
  refine AbiCallOk.elim_post_bupd ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [pthreadMutexInitSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧
      lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗ ptsToUninit lockPtr 40))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnz, hal, hbnd⟩ => ?_)
  have hrun := hbase rb 48 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hrun)
  · dsimp only [pthreadMutexInitUnalignedSpec]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hbnd⟩ Entails.rfl))))
  · dsimp only [pthreadMutexInitUnalignedSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact (sepConj_mono (bupd_intro _) (ptsTo_replicate40_to_mutexOwn lockPtr hnz hal hbnd)).trans
      (bupd_sepConj _ _)

theorem pthread_mutex_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadMutexInitAtomOf id) pl)
      (pthreadMutexInitSpec lockPtr) :=
  pthread_mutex_init_codeAtom_ok onExit (pthreadMutexInitAtomOf id) pl lockPtr
    (matches_pthreadMutexInitAtomOf id)

theorem pthread_mutex_init_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_mutex_init" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadMutexInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_init") ctx (pthreadMutexInitSpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_mutex_init_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_mutex_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_mutex_init" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadMutexInitAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_init") ctx (pthreadMutexInitSpec lockPtr) :=
  pthread_mutex_init_codeAtom_sym_ok hsym hcode lockPtr (matches_pthreadMutexInitAtomOf id)

end

/-! ## 3. `pthread_mutex_destroy` (`9` insns, ProofLib V5 `MidProg`) -/

private def stripMutexDestroyVeneer (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun _ _ => none
    symAddr := fun name =>
      if name == "__vm_wait" then
        (pl.veneerAt pthreadMutexDestroyCanonAtom.id 0x14).getD (pl.symAddr name)
      else pl.symAddr name }

private theorem relocSiteAt_mutexDestroyCanon (off : Nat) (r : RelocSite)
    (h : relocSiteAt pthreadMutexDestroyCanonAtom.relocs off = some r) :
    off = 0x14 ∧ r = { offset := 0x14, kind := .call26, target := .sym "__vm_wait" false, addend := 0 } := by
  unfold relocSiteAt at h
  dsimp only [pthreadMutexDestroyCanonAtom, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hEq
    exact ⟨(by simpa using hEq : (0x14 : Nat) = off).symm, (Option.some.inj h).symm⟩
  · cases h

private theorem singleRelocRealizesWord_stripMutexDestroyVeneer
    (pl : LinkPlacement) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite)
    (h : relocSiteAt pthreadMutexDestroyCanonAtom.relocs off = some r) :
    singleRelocRealizesWord pthreadMutexDestroyCanonAtom.id (stripMutexDestroyVeneer pl) pc off w0 wElf r =
    singleRelocRealizesWord pthreadMutexDestroyCanonAtom.id pl pc off w0 wElf r := by
  obtain ⟨rfl, rfl⟩ := relocSiteAt_mutexDestroyCanon off r h
  simp [singleRelocRealizesWord, stripMutexDestroyVeneer, LinkPlacement.isUndefWeakTarget,
    LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem codeAtomRealizesWords_stripMutexDestroyVeneer (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords pthreadMutexDestroyCanonAtom (stripMutexDestroyVeneer pl) base n off atomRest sliceRest =
      codeAtomRealizesWords pthreadMutexDestroyCanonAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, _, _ => by
    unfold codeAtomRealizesWords
    cases h : relocSiteAt pthreadMutexDestroyCanonAtom.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_stripMutexDestroyVeneer pl _ off _ _ r h
  | k + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    have hNone : relaxableAdrpAddAt pthreadMutexDestroyCanonAtom off = none ∧
        relaxableGotPairAt pthreadMutexDestroyCanonAtom off = none ∧
        relaxableTlsIePairAt pthreadMutexDestroyCanonAtom off = none := by
      unfold relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
      cases h : relocSiteAt pthreadMutexDestroyCanonAtom.relocs off with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some r => obtain ⟨_, rfl⟩ := relocSiteAt_mutexDestroyCanon off r h; exact ⟨rfl, rfl, rfl⟩
    rw [hNone.1, hNone.2.1, hNone.2.2]; dsimp only []
    have hRec := codeAtomRealizesWords_stripMutexDestroyVeneer pl base (k + 1) (off + 4)
      (atomRest.drop 4) (sliceRest.drop 4)
    cases h : relocSiteAt pthreadMutexDestroyCanonAtom.relocs off with
    | none => dsimp only []; rw [hRec]
    | some r => dsimp only []; rw [singleRelocRealizesWord_stripMutexDestroyVeneer pl _ off _ _ r h, hRec]

private theorem codeAtomLoaded_stripMutexDestroyVeneer (pl : LinkPlacement) :
    CodeAtomLoaded pthreadMutexDestroyCanonAtom pl ⊢
      CodeAtomLoaded pthreadMutexDestroyCanonAtom (stripMutexDestroyVeneer pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold codeAtomRealizesSlice at hReal ⊢
  dsimp only [] at hReal ⊢
  rw [show (stripMutexDestroyVeneer pl).atomAddr pthreadMutexDestroyCanonAtom.id =
      pl.atomAddr pthreadMutexDestroyCanonAtom.id from rfl]
  rw [codeAtomRealizesWords_stripMutexDestroyVeneer pl]
  exact hReal

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `pthread_mutex_destroy(lock)` on unlocked
    normal `MutexOwn lock 0#32`. -/
theorem pthread_mutex_destroy_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadMutexDestroySpec lockPtr) := by
  let pl0 := remapAtomPlacement (fun _ => atom.id) pl
  let pl' := stripMutexDestroyVeneer pl0
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadMutexDestroyCanonAtom pl' :=
    (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch).trans
      (codeAtomLoaded_stripMutexDestroyVeneer pl0)
  have hVen : CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded pthreadMutexDestroyCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers fun _ => rfl)
  have hAddr : pl'.atomAddr pthreadMutexDestroyCanonAtom.id = pl.atomAddr atom.id := rfl
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty
      (fun s => if s == 0 then pl'.symAddr "__vm_wait" else pl'.atomAddr pthreadMutexDestroyCanonAtom.id)
      pthreadMutexDestroy_ccTable
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0] => ⌜x0 = lockPtr⌝ ∗ MutexOwn lockPtr 0#32
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] => |==> (⌜r0 = 0#64⌝ ∗ ptsToUninit lockPtr 40)
      | _ => ⌜False⌝
  }
  have hRaw : AbiCallOk onExit (ext.symAddr 1) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec pthreadMutexDestroy_cc 16 v4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun s => if s == 0 then 0 else 16)
      (sym := 1) (ccId := 0) (cc := pthreadMutexDestroy_cc) (sig := CallSig.c 1 1 16 .sysv)
      (fn := pthreadMutexDestroy_l2) (spec := v4Spec)
      (fun _ _ _ _ _ h => nomatch h) rfl rfl
      (fun envCtx _ _ _ hEnvCalls =>
        pthreadMutexDestroy_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx hCode hVen
          (fun desc calleeCc sig spec hMem hLk hSig hCall => by
            simp only [pthreadMutexDestroy_hints, List.mem_singleton] at hMem
            subst hMem
            refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall))
      (fun args => by
        dsimp only [v4Spec]
        split
        · rename_i x0
          refine pure_sepConj_elim_left fun hx0 => ?_
          subst x0
          dsimp only [MutexOwn, MutexHeader]
          refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd⟩ => ?_
          prog_inline
          intro ab _
          prog_steps
          dsimp only [midAllocaRes, allocaRes]
          have hpack :
              ((ptsToU32 lockPtr .full 0#32 ∗ ptsToU32 (lockPtr + 4#64) .full 0#32 ∗
                ptsToU32 (lockPtr + 8#64) .full 0#32) ∗ ptsToUninit (lockPtr + 12#64) 28) ⊢
              |==> ptsToUninit lockPtr 40 := by
            refine Entails.trans ?_ (mutexOwn_to_uninit40 lockPtr)
            dsimp only [MutexOwn, MutexHeader]
            exact pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl
          refine Entails.trans (by sep_cancel : _ ⊢
              ((ptsToU32 lockPtr .full 0#32 ∗ ptsToU32 (lockPtr + 4#64) .full 0#32 ∗
                ptsToU32 (lockPtr + 8#64) .full 0#32) ∗ ptsToUninit (lockPtr + 12#64) 28)) ?_
          refine hpack.trans (bupd_mono ?_)
          exact pure_sepConj_intro_left rfl Entails.rfl
        · exact pure_elim False.elim)
  have hEntry : ext.symAddr 1 = pl.atomAddr atom.id := hAddr
  rw [hEntry] at hRaw
  refine AbiCallOk.elim_post_bupd ?_
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hRaw
  · exact Entails.rfl
  · exact Entails.rfl

theorem pthread_mutex_destroy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadMutexDestroyAtomOf id) pl)
      (pthreadMutexDestroySpec lockPtr) :=
  pthread_mutex_destroy_codeAtom_ok onExit (pthreadMutexDestroyAtomOf id) pl lockPtr
    (matches_pthreadMutexDestroyAtomOf id)

theorem pthread_mutex_destroy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_mutex_destroy" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_destroy") ctx (pthreadMutexDestroySpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_mutex_destroy_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_mutex_destroy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_mutex_destroy" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadMutexDestroyAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_destroy") ctx (pthreadMutexDestroySpec lockPtr) :=
  pthread_mutex_destroy_codeAtom_sym_ok hsym hcode lockPtr (matches_pthreadMutexDestroyAtomOf id)

end

/-! ## 4. `pthread_mutex_lock` (`14` insns, LL/SC `sym_*`) -/

private theorem pthread_mutex_lock_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr pthreadMutexLockCanonAtom.id)
      (CodeAtomLoaded pthreadMutexLockCanonAtom pl) (pthreadMutexLockSpec lockPtr) := by
  have hcode : CodeAtomLoaded pthreadMutexLockCanonAtom pl ⊢
      CodeAtomLoaded pthreadMutexLockCanonAtom pl := Entails.rfl
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [pthreadMutexLockSpec, MutexHeader, ptsToU32]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = lockPtr ∧ lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 12 ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded pthreadMutexLockCanonAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsTo lockPtr .full (leBytes32 0#32) ∗
        ptsTo (lockPtr + 4#64) .full (leBytes32 0#32) ∗
        ptsTo (lockPtr + 8#64) .full (leBytes32 0#32)))
    (by sep_perm)
  apply Reaches.pure_left
  rintro ⟨hx0, _hlock_nz, hlock_al, hlock_bnd⟩
  have hlt4 : lockPtr.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hlock_bnd
  have h4_eq : (lockPtr + 4#64).toNat = lockPtr.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt4]
  have h4_al : (lockPtr + 4#64).toNat % 4 = 0 := by rw [h4_eq]; omega
  have h4_bnd : (lockPtr + 4#64).toNat + 4 ≤ 2 ^ 64 := by rw [h4_eq]; omega
  rw [show regsOwn rb = regsOwn { rb with x0 := lockPtr } by rw [← hx0]]
  sym_steps 5
  norm_regs
  apply Reaches.intro_exclFuel
  intro k
  generalize rb.x10 = x10Loop
  revert x10Loop
  induction k with
  | zero =>
    intro x10Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      sym_ret
    · omega
  | succ k' ih =>
    intro x10Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      sym_ret
    · sym_steps 2
      norm_regs
      exact Reaches.mono_pre (by sep_perm) (ih 1#64)

public section

/-- Arbitrary-`CodeAtom` proof for uncontended `pthread_mutex_lock(lock)` (`0 -> 0x10`). -/
theorem pthread_mutex_lock_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexLockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadMutexLockSpec lockPtr) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadMutexLockCanonAtom pl' :=
    codeAtomLoaded_of_matchesCodeAtomTemplate hMatch
  exact AbiCallOk.mono_ctx hCode (pthread_mutex_lock_canon_ok onExit pl' lockPtr)

theorem pthread_mutex_lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadMutexLockAtomOf id) pl)
      (pthreadMutexLockSpec lockPtr) :=
  pthread_mutex_lock_codeAtom_ok onExit (pthreadMutexLockAtomOf id) pl lockPtr
    (matches_pthreadMutexLockAtomOf id)

theorem pthread_mutex_lock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_mutex_lock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexLockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_lock") ctx (pthreadMutexLockSpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_mutex_lock_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_mutex_lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_mutex_lock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadMutexLockAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_lock") ctx (pthreadMutexLockSpec lockPtr) :=
  pthread_mutex_lock_codeAtom_sym_ok hsym hcode lockPtr (matches_pthreadMutexLockAtomOf id)

end

/-! ## 5. `pthread_mutex_unlock` (`108` insns, LL/SC `sym_*`) -/

private theorem pthread_mutex_unlock_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr pthreadMutexUnlockCanonAtom.id)
      (CodeAtomLoaded pthreadMutexUnlockCanonAtom pl) (pthreadMutexUnlockSpec lockPtr) := by
  have hcode : CodeAtomLoaded pthreadMutexUnlockCanonAtom pl ⊢
      CodeAtomLoaded pthreadMutexUnlockCanonAtom pl := Entails.rfl
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [pthreadMutexUnlockSpec, MutexHeader, ptsToU32]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = lockPtr ∧ lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 12 ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded pthreadMutexUnlockCanonAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 96 ∗
        ptsTo lockPtr .full (leBytes32 0#32) ∗
        ptsTo (lockPtr + 4#64) .full (leBytes32 0x10#32) ∗
        ptsTo (lockPtr + 8#64) .full (leBytes32 0#32)))
    (by sep_perm)
  apply Reaches.pure_left
  rintro ⟨hx0, _hlock_nz, hlock_al, hlock_bnd⟩
  have hlt4 : lockPtr.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hlock_bnd
  have h4_eq : (lockPtr + 4#64).toNat = lockPtr.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt4]
  have h4_al : (lockPtr + 4#64).toNat % 4 = 0 := by rw [h4_eq]; omega
  have h4_bnd : (lockPtr + 4#64).toNat + 4 ≤ 2 ^ 64 := by rw [h4_eq]; omega
  sym_stack_alloc 96
  rw [show regsOwn rb = regsOwn { rb with x0 := lockPtr } by rw [← hx0]]
  sym_steps 16
  norm_regs
  apply Reaches.intro_exclFuel
  intro k
  generalize rb.x8 = x8Loop
  generalize rb.x10 = x10Loop
  revert x8Loop x10Loop
  have hpair_lo : ∀ a b : BitVec 64,
      word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a :=
    fun a _ => AtomSep.word64OfBytesLE_leBytes64 a
  have hpair_hi : ∀ a b : BitVec 64,
      word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b :=
    fun _ b => AtomSep.word64OfBytesLE_leBytes64 b
  induction k with
  | zero =>
    intro x8Loop x10Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      apply step_ccmp_imm hcode 0xe8 .W32 true (.gpr 8#5) 0#5 8#4 .EQ
        { n := false, z := false, c := true, v := false }
      sym_steps 10
      simp only [hpair_lo, hpair_hi]
      sym_stack_free
      sym_ret
    · omega
  | succ k' ih =>
    intro x8Loop x10Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      apply step_ccmp_imm hcode 0xe8 .W32 true (.gpr 8#5) 0#5 8#4 .EQ
        { n := false, z := false, c := true, v := false }
      sym_steps 10
      simp only [hpair_lo, hpair_hi]
      sym_stack_free
      sym_ret
    · sym_steps 2
      norm_regs
      exact Reaches.mono_pre (by sep_perm) (ih 0x10#64 1#64)

public section

/-- Arbitrary-`CodeAtom` proof for uncontended `pthread_mutex_unlock(lock)` (`0x10 -> 0`). -/
theorem pthread_mutex_unlock_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexUnlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadMutexUnlockSpec lockPtr) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadMutexUnlockCanonAtom pl' :=
    codeAtomLoaded_of_matchesCodeAtomTemplate hMatch
  exact AbiCallOk.mono_ctx hCode (pthread_mutex_unlock_canon_ok onExit pl' lockPtr)

theorem pthread_mutex_unlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadMutexUnlockAtomOf id) pl)
      (pthreadMutexUnlockSpec lockPtr) :=
  pthread_mutex_unlock_codeAtom_ok onExit (pthreadMutexUnlockAtomOf id) pl lockPtr
    (matches_pthreadMutexUnlockAtomOf id)

theorem pthread_mutex_unlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_mutex_unlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadMutexUnlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_unlock") ctx (pthreadMutexUnlockSpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_mutex_unlock_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_mutex_unlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_mutex_unlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadMutexUnlockAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_mutex_unlock") ctx (pthreadMutexUnlockSpec lockPtr) :=
  pthread_mutex_unlock_codeAtom_sym_ok hsym hcode lockPtr (matches_pthreadMutexUnlockAtomOf id)

end

end VerifiedLibraries.Musl.Pthread
