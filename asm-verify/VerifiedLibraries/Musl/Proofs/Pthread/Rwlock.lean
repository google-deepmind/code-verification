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
import VerifiedLibraries.Musl.Generated.PthreadRwlockInitV4
import VerifiedLibraries.Musl.Generated.PthreadRwlockDestroyV4
import VerifiedLibraries.Musl.Generated.PthreadRwlockTimedrdlockV4
import VerifiedLibraries.Musl.Generated.PthreadRwlockRdlockV4
import VerifiedLibraries.Musl.Generated.PthreadRwlockTimedwrlockV4
import VerifiedLibraries.Musl.Generated.PthreadRwlockWrlockV4
import VerifiedLibraries.Musl.Generated.PthreadAcquirePtcV4
import VerifiedLibraries.Musl.Generated.PthreadReleasePtcV4
import VerifiedLibraries.Musl.Generated.PthreadAttrInitV4
import VerifiedLibraries.Musl.Generated.PthreadAttrSetstacksizeV4
import VerifiedLibraries.Musl.Generated.PthreadAttrDestroyV4
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame

/-!
# Single-Threaded `musl` Read-Write Locks, PTC Lock, & Thread Attributes (`VerifiedLibraries.Musl.Proofs.Pthread.Rwlock`)

Placement-generic proofs for Zig 0.17.1 musl 1.2.5 single-threaded read-write locks, internal
PTC lock helpers, and `pthread_attr_t` primitives:
1. `pthread_rwlock_init` (`20` insns, ProofLib V5 `MidProg`),
2. `pthread_rwlock_destroy` (`2` insns, ProofLib V5 `MidProg`),
3. `pthread_rwlock_tryrdlock` (`23` insns, LL/SC `sym_*`, general non-saturated `cur`),
4. `__pthread_rwlock_timedrdlock` (`60` insns, ProofLib V5 `MidProg`),
5. `pthread_rwlock_rdlock` (`2` insns, ProofLib V5 `MidProg`),
6. `pthread_rwlock_trywrlock` (`10` insns, LL/SC `sym_*`),
7. `__pthread_rwlock_timedwrlock` (`52` insns, ProofLib V5 `MidProg`),
8. `pthread_rwlock_wrlock` (`2` insns, ProofLib V5 `MidProg`),
9. `pthread_rwlock_unlock` (`35` insns, LL/SC `sym_*`, general `1 ≤ cur ≤ 0x7ffffffe` or `0x7fffffff`),
10. `__acquire_ptc` (`3` insns, ProofLib V5 `MidProg`),
11. `__release_ptc` (`3` insns, ProofLib V5 `MidProg`),
12. `pthread_attr_init` (`30` insns, ProofLib V5 `MidProg`, exact + opaque),
13. `pthread_attr_setstacksize` (`13` insns, ProofLib V5 `MidProg`),
14. `pthread_attr_destroy` (`2` insns, ProofLib V5 `MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pthread

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.PthreadRwlockInitV4
open VerifiedLibraries.Musl.Generated.PthreadRwlockDestroyV4
open VerifiedLibraries.Musl.Generated.PthreadRwlockTimedrdlockV4
open VerifiedLibraries.Musl.Generated.PthreadRwlockRdlockV4
open VerifiedLibraries.Musl.Generated.PthreadRwlockTimedwrlockV4
open VerifiedLibraries.Musl.Generated.PthreadRwlockWrlockV4
open VerifiedLibraries.Musl.Generated.PthreadAcquirePtcV4
open VerifiedLibraries.Musl.Generated.PthreadReleasePtcV4
open VerifiedLibraries.Musl.Generated.PthreadAttrInitV4
open VerifiedLibraries.Musl.Generated.PthreadAttrSetstacksizeV4
open VerifiedLibraries.Musl.Generated.PthreadAttrDestroyV4

/-! ## 1. Internal Helpers -/

private theorem leBytes128_zero : leBytes128 0#128 = List.replicate 16 0#8 := by decide
private theorem leBytes64_zero : leBytes64 0#64 = List.replicate 8 0#8 := by decide

private theorem aligned4_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    MemWidth.W32.isAligned a = true := by
  unfold MemWidth.isAligned
  simp only [beq_iff_eq]
  bv_solve

private theorem rwlock_encode_decode128_zero :
    Val.encodeLE MemW.w128
      (Val.decodeLE MemW.w128 (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128))))) =
      leBytes128 0#128 := by decide

private theorem rwlock_encode_decode64_zero :
    Val.encodeLE MemW.w64
      (Val.decodeLE MemW.w64 (List.take MemW.w64.bytes (List.drop 0 (Val.encodeLE MemW.w64 (Val.int W.w64 0#64))))) =
      leBytes64 0#64 := by decide

private theorem replicate56_to_rwlockOwn (lockPtr : BitVec 64)
    (hnz : lockPtr ≠ 0#64) (hal : lockPtr.toNat % 8 = 0) (hbnd : lockPtr.toNat + 56 ≤ 2 ^ 64) :
    ptsTo lockPtr .full (List.replicate 56 0#8) ⊢ |==> RwlockOwn lockPtr 0#32 := by
  have hbytes : List.replicate 56 0#8 =
      leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ List.replicate 44 0#8)) := by decide
  rw [hbytes]
  have h1 : ptsTo lockPtr .full (leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ List.replicate 44 0#8))) ⊢
      ptsTo lockPtr .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (lockPtr + 12#64) .full (List.replicate 44 0#8) := by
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
  have hu44 : ptsTo (lockPtr + 12#64) .full (List.replicate 44 0#8) ⊢
      |==> ptsToUninit (lockPtr + 12#64) 44 := by
    simpa [List.length_replicate] using ptsTo_uninit_of_full (lockPtr + 12#64) (List.replicate 44 0#8)
  refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu44))).trans ?_
  refine (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))).trans ?_
  refine (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
  refine (AtomSep.bupd_frame_l _ _).trans (bupd_mono ?_)
  dsimp only [RwlockOwn, RwlockHeader, ptsToU32]
  exact pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ (by sep_perm)

private theorem abiCallOk_of_falsePre {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (sn : Nat) :
    AbiCallOk onExit addr ctx { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb _
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn))
    (by sep_perm) (Reaches.pure_left False.elim)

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

private theorem step_ccmp_reg {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (off : Nat) (w : RegWidth) (isSub : Bool) (rn rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode) (ps' : PState) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (halign : off % 4 = 0 := by atom_decide) (hbound : off + 4 ≤ atom.bytes.length := by atom_decide)
    (hnone : relocSiteAt atom.relocs off = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.condCompareReg w isSub rn rm nzcv cond) := by atom_decide)
    (hps : (if ConditionHolds cond rb.pstate then
        match (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
          (rb.readReg w rn) (rb.readReg w rm)).2 with
        | some ps => ps
        | none => rb.pstate
      else PState.ofBits4 nzcv) = ps')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with pstate := ps' } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc hcode halign hbound hnone halign_atom hdec
    (congrArg some (evalCondComparePure_eq _ _ _ _ _ _ _ _ _ _)) ?_
  have hfalse : (false = true) = False := by decide
  simp only [hfalse, ite_false]
  rwa [hps, atomAddr_add_off_add (pl.atomAddr atom.id) off 4]

private theorem matches_pthreadRwlockInitAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadRwlockInitCanonAtom (pthreadRwlockInitAtomOf id) = true := by
  unfold matchesNoRelocAtom pthreadRwlockInitAtomOf
  have hrel : pthreadRwlockInitCanonAtom.relocs = [] := rfl
  have hal : pthreadRwlockInitCanonAtom.align = 4 := rfl
  simp [hrel, hal]

private theorem matches_pthreadRwlockDestroyAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadRwlockDestroyCanonAtom (pthreadRwlockDestroyAtomOf id) = true := by
  simp [matchesNoRelocAtom, pthreadRwlockDestroyAtomOf, pthreadRwlockDestroyCanonAtom]

private theorem matches_pthreadRwlockTryrdlockAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadRwlockTryrdlockCanonAtom (pthreadRwlockTryrdlockAtomOf id) = true := by
  unfold matchesNoRelocAtom pthreadRwlockTryrdlockAtomOf
  have hrel : pthreadRwlockTryrdlockCanonAtom.relocs = [] := rfl
  have hal : pthreadRwlockTryrdlockCanonAtom.align = 4 := rfl
  simp [hrel, hal]

private theorem matches_pthreadRwlockTimedrdlockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadRwlockTimedrdlockCanonAtom
      (pthreadRwlockTimedrdlockAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadRwlockTimedrdlockAtomOf
  have hrel : pthreadRwlockTimedrdlockCanonAtom.relocs =
      [{ offset := 0x18, kind := .call26, target := .sym "pthread_rwlock_tryrdlock" false, addend := 0 },
       { offset := 0x48, kind := .call26, target := .sym "__pthread_rwlock_tryrdlock" false, addend := 0 },
       { offset := 0xb0, kind := .call26, target := .sym "__timedwait" false, addend := 0 },
       { offset := 0xd4, kind := .call26, target := .sym "__pthread_rwlock_tryrdlock" false, addend := 0 }] := rfl
  have hal : pthreadRwlockTimedrdlockCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadRwlockRdlockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadRwlockRdlockCanonAtom
      (pthreadRwlockRdlockAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, pthreadRwlockRdlockCanonAtom, pthreadRwlockRdlockAtomOf,
    remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadRwlockTrywrlockAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadRwlockTrywrlockCanonAtom (pthreadRwlockTrywrlockAtomOf id) = true := by
  unfold matchesNoRelocAtom pthreadRwlockTrywrlockAtomOf
  have hrel : pthreadRwlockTrywrlockCanonAtom.relocs = [] := rfl
  have hal : pthreadRwlockTrywrlockCanonAtom.align = 4 := rfl
  simp [hrel, hal]

private theorem matches_pthreadRwlockTimedwrlockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadRwlockTimedwrlockCanonAtom
      (pthreadRwlockTimedwrlockAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadRwlockTimedwrlockAtomOf
  have hrel : pthreadRwlockTimedwrlockCanonAtom.relocs =
      [{ offset := 0x14, kind := .call26, target := .sym "pthread_rwlock_trywrlock" false, addend := 0 },
       { offset := 0x94, kind := .call26, target := .sym "__timedwait" false, addend := 0 },
       { offset := 0xb8, kind := .call26, target := .sym "__pthread_rwlock_trywrlock" false, addend := 0 }] := rfl
  have hal : pthreadRwlockTimedwrlockCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadRwlockWrlockAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadRwlockWrlockCanonAtom
      (pthreadRwlockWrlockAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, pthreadRwlockWrlockCanonAtom, pthreadRwlockWrlockAtomOf,
    remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadRwlockUnlockAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadRwlockUnlockCanonAtom (pthreadRwlockUnlockAtomOf id) = true := by
  unfold matchesNoRelocAtom pthreadRwlockUnlockAtomOf
  have hrel : pthreadRwlockUnlockCanonAtom.relocs = [] := rfl
  have hal : pthreadRwlockUnlockCanonAtom.align = 4 := rfl
  simp [hrel, hal]

private theorem matches_pthreadAttrInitAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) pthreadAttrInitCanonAtom
      (pthreadAttrInitAtomOf id) = true := by
  unfold matchesCodeAtomTemplate pthreadAttrInitAtomOf
  have hrel : pthreadAttrInitCanonAtom.relocs =
      [{ offset := 0x44, kind := .call26, target := .sym "__acquire_ptc" false, addend := 0 },
       { offset := 0x48, kind := .adrpHi21, target := .sym "__default_stacksize" false, addend := 0 },
       { offset := 0x4c, kind := .ldst32Lo12, target := .sym "__default_stacksize" false, addend := 0 },
       { offset := 0x54, kind := .adrpHi21, target := .sym "__default_guardsize" false, addend := 0 },
       { offset := 0x58, kind := .ldst32Lo12, target := .sym "__default_guardsize" false, addend := 0 },
       { offset := 0x60, kind := .call26, target := .sym "__release_ptc" false, addend := 0 }] := rfl
  have hal : pthreadAttrInitCanonAtom.align = 4 := rfl
  simp [hrel, hal, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem matches_pthreadAttrSetstacksizeAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadAttrSetstacksizeCanonAtom (pthreadAttrSetstacksizeAtomOf id) = true := by
  unfold matchesNoRelocAtom pthreadAttrSetstacksizeAtomOf
  have hrel : pthreadAttrSetstacksizeCanonAtom.relocs = [] := rfl
  have hal : pthreadAttrSetstacksizeCanonAtom.align = 4 := rfl
  simp [hrel, hal]

private theorem matches_pthreadAttrDestroyAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadAttrDestroyCanonAtom (pthreadAttrDestroyAtomOf id) = true := by
  simp [matchesNoRelocAtom, pthreadAttrDestroyAtomOf, pthreadAttrDestroyCanonAtom]

/-! ## 2. `pthread_rwlock_init` (`20` insns, ProofLib V5 `MidProg`) -/

public section

theorem pthread_rwlock_init_unaligned_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadRwlockInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadRwlockInitUnalignedSpec lockPtr) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadRwlockInitCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockInit_ccTable) (flavor := .sysv)
    1 0 2 1 pthreadRwlockInit_l2 [] 64
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗ ptsToUninit lockPtr 56
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo lockPtr .full (List.replicate 56 0#8)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      pthreadRwlockInit_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only []
        refine Entails.trans (P := CodeAtomLoaded atom pl ∗
            (⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗ ptsToUninit lockPtr 56))
          (Q := ⌜x0 = lockPtr ∧ x1 = 0#64 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
            (CodeAtomLoaded atom pl ∗ ptsToUninit lockPtr 56)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd⟩ => ?_)
        subst x0; subst x1
        have hsplit : ptsToUninit lockPtr 56 ⊢
            ptsToUninit lockPtr 16 ∗ ptsToUninit (lockPtr + 16#64) 16 ∗
            ptsToUninit (lockPtr + 32#64) 16 ∗ ptsToUninit (lockPtr + 48#64) 8 := by
          rw [show (56 : Nat) = 16 + 40 from rfl, ptsToUninit_add (by decide)]
          rw [show lockPtr + BitVec.ofNat 64 16 = lockPtr + 16#64 from rfl,
              show (40 : Nat) = 16 + 24 from rfl, ptsToUninit_add (by decide)]
          rw [show lockPtr + 16#64 + BitVec.ofNat 64 16 = lockPtr + 32#64 by bv_solve,
              show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
          rw [show lockPtr + 32#64 + BitVec.ofNat 64 16 = lockPtr + 48#64 by bv_solve]
          exact Entails.rfl
        refine Entails.trans (sepConj_mono_right _ hsplit) ?_
        prog_inline
        intro ab hAb
        prog_alloca_split (ab 0) into [16, 16, 16, 8, 8]
        prog_steps
        prog_reclaim
        have hmerge :
            (ptsTo lockPtr .full (leBytes128 0#128) ∗
             ptsTo (lockPtr + 16#64) .full (leBytes128 0#128) ∗
             ptsTo (lockPtr + 32#64) .full (leBytes128 0#128) ∗
             ptsTo (lockPtr + 48#64) .full (leBytes64 0#64)) ⊢
            ptsTo lockPtr .full (List.replicate 56 0#8) := by
          rw [leBytes128_zero, leBytes64_zero]
          have hm1 : (ptsTo (lockPtr + 32#64) .full (List.replicate 16 0#8) ∗
              ptsTo (lockPtr + 48#64) .full (List.replicate 8 0#8)) ⊢
              ptsTo (lockPtr + 32#64) .full (List.replicate 16 0#8 ++ List.replicate 8 0#8) := by
            rw [show lockPtr + 48#64 = lockPtr + 32#64 +
              BitVec.ofNat 64 (List.replicate 16 0#8).length by bv_solve]
            exact Entails.of_eq (ptsTo_append (by decide)).symm
          have hm2 : (ptsTo (lockPtr + 16#64) .full (List.replicate 16 0#8) ∗
              ptsTo (lockPtr + 32#64) .full (List.replicate 16 0#8 ++ List.replicate 8 0#8)) ⊢
              ptsTo (lockPtr + 16#64) .full
                (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 8 0#8)) := by
            rw [show lockPtr + 32#64 = lockPtr + 16#64 +
              BitVec.ofNat 64 (List.replicate 16 0#8).length by bv_solve]
            exact Entails.of_eq (ptsTo_append (by decide)).symm
          have hm3 : (ptsTo lockPtr .full (List.replicate 16 0#8) ∗
              ptsTo (lockPtr + 16#64) .full
                (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 8 0#8))) ⊢
              ptsTo lockPtr .full
                (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 8 0#8))) := by
            rw [show lockPtr + 16#64 = lockPtr +
              BitVec.ofNat 64 (List.replicate 16 0#8).length by bv_solve]
            exact Entails.of_eq (ptsTo_append (by decide)).symm
          refine (sepConj_mono_right _ (sepConj_mono_right _ hm1)).trans ?_
          refine (sepConj_mono_right _ hm2).trans (hm3.trans ?_)
          rw [show List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++
            (List.replicate 16 0#8 ++ List.replicate 8 0#8)) = List.replicate 56 0#8 by decide]
          exact Entails.rfl
        dsimp only [matchGprList]
        rw [rwlock_encode_decode128_zero, rwlock_encode_decode64_zero]
        refine Entails.trans (by sep_perm)
          (sepConj_mono_left _ hmerge) |>.trans (by sep_cancel))

theorem pthread_rwlock_init_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadRwlockInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadRwlockInitSpec lockPtr) := by
  have hUn := pthread_rwlock_init_unaligned_codeAtom_ok onExit atom pl lockPtr hMatch
  have hFr := AbiCallOk.frame
    (R := ⌜lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64⌝) hUn
  refine AbiCallOk.elim_post_bupd (spec := pthreadRwlockInitSpec lockPtr)
    (AbiCallOk.conseq (Nat.le_refl 64)
      (fun rb => by
        dsimp only [pthreadRwlockInitSpec, pthreadRwlockInitUnalignedSpec, AbiSpec.frame]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnz, hal, hbnd⟩ => ?_
        have hp1 : rb.x0 = lockPtr ∧ rb.x1 = 0#64 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64 := ⟨hx0, hx1, hbnd⟩
        have hp2 : lockPtr ≠ 0#64 ∧ lockPtr.toNat % 8 = 0 ∧ lockPtr.toNat + 56 ≤ 2 ^ 64 := ⟨hnz, hal, hbnd⟩
        exact Entails.trans (pure_sepConj_intro_left hp1 Entails.rfl)
          (Entails.trans (pure_sepConj_intro_left hp2 Entails.rfl) (by sep_perm)))
      (fun _ rb' => by
        dsimp only [pthreadRwlockInitSpec, pthreadRwlockInitUnalignedSpec, AbiSpec.frame]
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (pure_sepConj_elim_left fun ⟨hnz, hal, hbnd⟩ => ?_)
        exact (sepConj_mono_right _ (replicate56_to_rwlockOwn lockPtr hnz hal hbnd)).trans
          (AtomSep.bupd_frame_l _ _))
      hFr)

theorem pthread_rwlock_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadRwlockInitAtomOf id) pl)
      (pthreadRwlockInitSpec lockPtr) :=
  pthread_rwlock_init_codeAtom_ok onExit (pthreadRwlockInitAtomOf id) pl lockPtr
    (matches_pthreadRwlockInitAtomOf id)

theorem pthread_rwlock_init_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_init" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadRwlockInitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_init") ctx (pthreadRwlockInitSpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_rwlock_init_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_rwlock_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_init" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockInitAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_init") ctx (pthreadRwlockInitSpec lockPtr) :=
  pthread_rwlock_init_codeAtom_sym_ok hsym hcode lockPtr (matches_pthreadRwlockInitAtomOf id)

/-! ## 3. `pthread_rwlock_destroy` (`2` insns, ProofLib V5 `MidProg`) -/

theorem pthread_rwlock_destroy_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom pthreadRwlockDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) pthreadRwlockDestroySpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadRwlockDestroyCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockDestroy_ccTable) (flavor := .sysv)
    1 0 1 1 pthreadRwlockDestroy_l2 [] 0
    (fun _ => emp) (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      pthreadRwlockDestroy_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [_], _ =>
        prog_inline
        intro ab _
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)

theorem pthread_rwlock_destroy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadRwlockDestroyAtomOf id) pl)
      pthreadRwlockDestroySpec :=
  pthread_rwlock_destroy_codeAtom_ok onExit (pthreadRwlockDestroyAtomOf id) pl
    (matches_pthreadRwlockDestroyAtomOf id)

theorem pthread_rwlock_destroy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_destroy" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom pthreadRwlockDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_destroy") ctx pthreadRwlockDestroySpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_rwlock_destroy_codeAtom_ok onExit atom pl hMatch)

theorem pthread_rwlock_destroy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_destroy" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockDestroyAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_destroy") ctx pthreadRwlockDestroySpec :=
  pthread_rwlock_destroy_codeAtom_sym_ok hsym hcode (matches_pthreadRwlockDestroyAtomOf id)

/-! ## 4. `pthread_rwlock_tryrdlock` (`23` insns, LL/SC `sym_*`, General Non-Saturated `cur`) -/

end

private theorem pthread_rwlock_tryrdlock_cas_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded pthreadRwlockTryrdlockCanonAtom pl)
    {lockPtr : BitVec 64} {cur : BitVec 32} {rb0 : MachineRegs}
    (hal : lockPtr.toNat % 4 = 0) (_hbnd : lockPtr.toNat + 4 ≤ 2 ^ 64)
    (k : Nat) :
    ∀ (rb : MachineRegs),
      rb.x0 = lockPtr →
      rb.x10 = cur.zeroExtend 64 →
      rb.x11 = (cur + 1#32).zeroExtend 64 →
      rb.x30 = rb0.x30 →
      rb.sp = rb0.sp →
      rb.x29 = rb0.x29 →
      (rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
       rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
       rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28) →
      (rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧
       rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
       rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
       rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15) →
      Reaches onExit (pl.atomAddr pthreadRwlockTryrdlockCanonAtom.id + 0x24#64)
        (ctx ∗ exclFuel k ∗ StackBelow rb0.sp 0 ∗ ptsToU32 lockPtr .full cur ∗ regsOwn rb)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 lockPtr .full (cur + 1#32)) := by
  have halign0 : MemWidth.W32.isAligned lockPtr = true := aligned4_of_mod4 hal
  induction k with
  | zero =>
      intro rb hx0 hx10 hx11 hx30 hsp hx29 hcs hsimd
      rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
      rcases hsimd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have halign : MemWidth.W32.isAligned rb.x0 = true := by rw [hx0]; exact halign0
      have hx11' : BitVec.truncate 32 rb.x11 = cur + 1#32 := by
        rw [hx11]; simp [BitVec.truncate_eq_setWidth]
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp [hx10, BitVec.truncate_eq_setWidth] at hbr_eq
      · sym_stxr hk
        · sym_steps
          rw [hx11', hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
          sym_ret
        · omega
  | succ k ih =>
      intro rb hx0 hx10 hx11 hx30 hsp hx29 hcs hsimd
      rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
      rcases hsimd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have halign : MemWidth.W32.isAligned rb.x0 = true := by rw [hx0]; exact halign0
      have hx11' : BitVec.truncate 32 rb.x11 = cur + 1#32 := by
        rw [hx11]; simp [BitVec.truncate_eq_setWidth]
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp [hx10, BitVec.truncate_eq_setWidth] at hbr_eq
      · sym_stxr hk
        · sym_steps
          rw [hx11', hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
          sym_ret
        · sym_steps to 0x24
          refine Reaches.conseq
            (show _ ⊢ _ from (fun (A B C D E : SepProp) =>
              (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (A ∗ D ∗ E ∗ C ∗ B))) _ _ _ _ _)
            (fun _ => Entails.refl _) ?_
          exact ih _ hx0 hx10 hx11 hx30 hsp hx29
            ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
            ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩

public section

theorem pthread_rwlock_tryrdlock_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64) (cur : BitVec 32)
    (hMatch : matchesNoRelocAtom pthreadRwlockTryrdlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadRwlockTryrdlockSpec lockPtr cur) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hcode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadRwlockTryrdlockCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  change AbiCallOk onExit (pl'.atomAddr pthreadRwlockTryrdlockCanonAtom.id) (CodeAtomLoaded atom pl)
    (pthreadRwlockTryrdlockSpec lockPtr cur)
  sym_open_inv as ⟨hx0, hal, hbnd, hne1, hne2⟩
  sym_steps
  sym_branch hbr1
  · exfalso; apply hne1
    simpa [BitVec.truncate_eq_setWidth] using beq_iff_eq.mp hbr1
  · sym_steps
    sym_branch hbr2
    · exfalso; apply hne2
      simpa [BitVec.truncate_eq_setWidth] using beq_iff_eq.mp hbr2
    · sym_steps to 0x24
      apply Reaches.intro_exclFuel
      intro k
      refine Reaches.conseq
        (show _ ⊢ _ from (fun (A B C D E : SepProp) =>
          (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (B ∗ A ∗ E ∗ D ∗ C))) _ _ _ _ _)
        (fun _ => Entails.refl _) ?_
      exact pthread_rwlock_tryrdlock_cas_loop hcode hal (by omega) k _ hx0 rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pthread_rwlock_tryrdlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) (cur : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadRwlockTryrdlockAtomOf id) pl)
      (pthreadRwlockTryrdlockSpec lockPtr cur) :=
  pthread_rwlock_tryrdlock_codeAtom_ok onExit (pthreadRwlockTryrdlockAtomOf id) pl lockPtr cur
    (matches_pthreadRwlockTryrdlockAtomOf id)

theorem pthread_rwlock_tryrdlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_tryrdlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64) (cur : BitVec 32)
    (hMatch : matchesNoRelocAtom pthreadRwlockTryrdlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_rwlock_tryrdlock_codeAtom_ok onExit atom pl lockPtr cur hMatch)

theorem pthread_rwlock_tryrdlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_tryrdlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTryrdlockAtomOf id) pl)
    (lockPtr : BitVec 64) (cur : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur) :=
  pthread_rwlock_tryrdlock_codeAtom_sym_ok hsym hcode lockPtr cur
    (matches_pthreadRwlockTryrdlockAtomOf id)

/-! ## 5. `__pthread_rwlock_timedrdlock` & `pthread_rwlock_rdlock` (ProofLib V5 `MidProg`) -/

theorem pthread_rwlock_timedrdlock_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedrdlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockTimedrdlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadRwlockTimedrdlockCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cTry : Arm64ExtCallee onExit ctx pthreadRwlockTimedrdlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "pthread_rwlock_tryrdlock")
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
            (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
          ptsToU32 lockPtr .full cur
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full (cur + 1#32) | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hTry
  let cDead1 : Arm64ExtCallee onExit ctx pthreadRwlockTimedrdlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr "__pthread_rwlock_tryrdlock")
      (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (abiCallOk_of_falsePre (onExit := onExit) (addr := pl.symAddr "__pthread_rwlock_tryrdlock") (ctx := ctx) 0)
  let cDead2 : Arm64ExtCallee onExit ctx pthreadRwlockTimedrdlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 2 2 5 1 (pl.symAddr "__timedwait")
      (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (abiCallOk_of_falsePre (onExit := onExit) (addr := pl.symAddr "__timedwait") (ctx := ctx) 0)
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockTimedrdlock_ccTable) (flavor := .sysv)
    99 0 2 1 pthreadRwlockTimedrdlock_l2 [cTry, cDead1, cDead2] 48
    (fun xs => match xs with
      | [x0, _] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
          (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
        ptsToU32 lockPtr .full cur
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full (cur + 1#32)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx hSym _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadRwlockTimedrdlockCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadRwlockTimedrdlock_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 48 [cTry, cDead1, cDead2] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadRwlockTimedrdlock_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cTry, cDead1, cDead2, Arm64ExtCallee.ofAbiCallOk,
              pthreadRwlockTryrdlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadRwlockTimedrdlock_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, cTry, cDead1, cDead2, Arm64ExtCallee.ofAbiCallOk,
                pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
              (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
             ptsToU32 lockPtr .full cur))
          (Q := ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
              (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
            (ctx ∗ ptsToU32 lockPtr .full cur)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hal, hbnd, hne1, hne2⟩ => ?_)
        subst x0
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rTry
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rTry
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (hNodup := by dsimp only [cTry, cDead1, cDead2, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cTry, cDead1, cDead2, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_rwlock_timedrdlock_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTimedrdlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedrdlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadRwlockTimedrdlockSpec lockPtr cur) :=
  pthread_rwlock_timedrdlock_codeAtom_ok hcode hven (matches_pthreadRwlockTimedrdlockAtomOf id) hTry

theorem pthread_rwlock_timedrdlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__pthread_rwlock_timedrdlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedrdlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockTimedrdlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur) := by
  rw [hsym]
  exact pthread_rwlock_timedrdlock_codeAtom_ok hcode hven hMatch hTry

theorem pthread_rwlock_timedrdlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__pthread_rwlock_timedrdlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTimedrdlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedrdlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_tryrdlock") ctx
      (pthreadRwlockTryrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur) :=
  pthread_rwlock_timedrdlock_codeAtom_sym_ok hsym hcode hven
    (matches_pthreadRwlockTimedrdlockAtomOf id) hTry

theorem pthread_rwlock_rdlock_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockRdlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockRdlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (pthreadRwlockRdlockSpec lockPtr cur) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadRwlockRdlockCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cTimed : Arm64ExtCallee onExit ctx pthreadRwlockRdlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "__pthread_rwlock_timedrdlock")
      (fun xs => match xs with
        | [x0, _] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
            (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
          ptsToU32 lockPtr .full cur
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full (cur + 1#32) | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hTimed
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockRdlock_ccTable) (flavor := .sysv)
    99 0 1 1 pthreadRwlockRdlock_l2 [cTimed] 48
    (fun xs => match xs with
      | [x0] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
          (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
        ptsToU32 lockPtr .full cur
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full (cur + 1#32)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadRwlockRdlockCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadRwlockRdlock_lowerSoundWith onExit pl' ctx envCtx 48
        (fun d => Arm64ExtCallee.stackOf 99 48 [cTimed] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadRwlockRdlock_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cTimed, Arm64ExtCallee.ofAbiCallOk,
            pthreadRwlockTimedrdlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadRwlockRdlock_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cTimed, Arm64ExtCallee.ofAbiCallOk,
              pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
              (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
             ptsToU32 lockPtr .full cur))
          (Q := ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64 ∧
              (cur &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (cur &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
            (ctx ∗ ptsToU32 lockPtr .full cur)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hal, hbnd, hne1, hne2⟩ => ?_)
        subst x0
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rT
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rT
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (hNodup := by dsimp only [cTimed, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cTimed, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_rwlock_rdlock_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockRdlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockRdlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadRwlockRdlockSpec lockPtr cur) :=
  pthread_rwlock_rdlock_codeAtom_ok hcode hven (matches_pthreadRwlockRdlockAtomOf id) hTimed

theorem pthread_rwlock_rdlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_rdlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockRdlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockRdlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec lockPtr cur) := by
  rw [hsym]
  exact pthread_rwlock_rdlock_codeAtom_ok hcode hven hMatch hTimed

theorem pthread_rwlock_rdlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_rdlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockRdlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockRdlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64} {cur : BitVec 32}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedrdlock") ctx
      (pthreadRwlockTimedrdlockSpec lockPtr cur)) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec lockPtr cur) :=
  pthread_rwlock_rdlock_codeAtom_sym_ok hsym hcode hven (matches_pthreadRwlockRdlockAtomOf id) hTimed

/-! ## 6. `pthread_rwlock_trywrlock`, `__pthread_rwlock_timedwrlock`, & `pthread_rwlock_wrlock` -/

theorem pthread_rwlock_trywrlock_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadRwlockTrywrlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadRwlockTrywrlockSpec lockPtr) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hcode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadRwlockTrywrlockCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  change AbiCallOk onExit (pl'.atomAddr pthreadRwlockTrywrlockCanonAtom.id) (CodeAtomLoaded atom pl)
    (pthreadRwlockTrywrlockSpec lockPtr)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [pthreadRwlockTrywrlockSpec, ptsToU32]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsTo lockPtr .full (leBytes32 0#32)))
    (by sep_perm)
  apply Reaches.pure_left
  rintro ⟨hx0, hlock_al, hlock_bnd⟩
  have _ := hlock_al; have _ := hlock_bnd
  rw [show regsOwn rb = regsOwn { rb with x0 := lockPtr } by rw [← hx0]]
  sym_step
  norm_regs
  apply Reaches.intro_exclFuel
  intro k
  revert hx0
  intro _
  generalize rb.x9 = x9Loop
  revert x9Loop
  induction k with
  | zero =>
    intro x9Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      sym_ret
    · omega
  | succ k' ih =>
    intro x9Loop
    sym_steps 2
    sym_stxr hk
    · sym_steps 2
      sym_ret
    · sym_step
      norm_regs
      exact Reaches.mono_pre (by sep_perm) (ih 1#64)

theorem pthread_rwlock_trywrlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadRwlockTrywrlockAtomOf id) pl)
      (pthreadRwlockTrywrlockSpec lockPtr) :=
  pthread_rwlock_trywrlock_codeAtom_ok onExit (pthreadRwlockTrywrlockAtomOf id) pl lockPtr
    (matches_pthreadRwlockTrywrlockAtomOf id)

theorem pthread_rwlock_trywrlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_trywrlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadRwlockTrywrlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_rwlock_trywrlock_codeAtom_ok onExit atom pl lockPtr hMatch)

theorem pthread_rwlock_trywrlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_trywrlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTrywrlockAtomOf id) pl) (lockPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr) :=
  pthread_rwlock_trywrlock_codeAtom_sym_ok hsym hcode lockPtr
    (matches_pthreadRwlockTrywrlockAtomOf id)

theorem pthread_rwlock_timedwrlock_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedwrlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockTimedwrlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (pthreadRwlockTimedwrlockSpec lockPtr) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadRwlockTimedwrlockCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cTry : Arm64ExtCallee onExit ctx pthreadRwlockTimedwrlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "pthread_rwlock_trywrlock")
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
          ptsToU32 lockPtr .full 0#32
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full 0x7fffffff#32 | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hTry
  let cDead1 : Arm64ExtCallee onExit ctx pthreadRwlockTimedwrlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 2 5 1 (pl.symAddr "__timedwait")
      (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (abiCallOk_of_falsePre (onExit := onExit) (addr := pl.symAddr "__timedwait") (ctx := ctx) 0)
  let cDead2 : Arm64ExtCallee onExit ctx pthreadRwlockTimedwrlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 2 1 1 1 (pl.symAddr "__pthread_rwlock_trywrlock")
      (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (abiCallOk_of_falsePre (onExit := onExit) (addr := pl.symAddr "__pthread_rwlock_trywrlock") (ctx := ctx) 0)
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockTimedwrlock_ccTable) (flavor := .sysv)
    99 0 2 1 pthreadRwlockTimedwrlock_l2 [cTry, cDead1, cDead2] 32
    (fun xs => match xs with
      | [x0, _] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
        ptsToU32 lockPtr .full 0#32
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full 0x7fffffff#32
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadRwlockTimedwrlockCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadRwlockTimedwrlock_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 32 [cTry, cDead1, cDead2] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadRwlockTimedwrlock_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cTry, cDead1, cDead2, Arm64ExtCallee.ofAbiCallOk,
              pthreadRwlockTrywrlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadRwlockTimedwrlock_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, cTry, cDead1, cDead2, Arm64ExtCallee.ofAbiCallOk,
                pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, _], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
             ptsToU32 lockPtr .full 0#32))
          (Q := ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ ptsToU32 lockPtr .full 0#32)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hal, hbnd⟩ => ?_)
        subst x0
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rTry
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rTry
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (hNodup := by dsimp only [cTry, cDead1, cDead2, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cTry, cDead1, cDead2, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_rwlock_timedwrlock_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTimedwrlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedwrlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadRwlockTimedwrlockSpec lockPtr) :=
  pthread_rwlock_timedwrlock_codeAtom_ok hcode hven (matches_pthreadRwlockTimedwrlockAtomOf id) hTry

theorem pthread_rwlock_timedwrlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__pthread_rwlock_timedwrlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedwrlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockTimedwrlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr) := by
  rw [hsym]
  exact pthread_rwlock_timedwrlock_codeAtom_ok hcode hven hMatch hTry

theorem pthread_rwlock_timedwrlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__pthread_rwlock_timedwrlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockTimedwrlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockTimedwrlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64}
    (hTry : AbiCallOk onExit (pl.symAddr "pthread_rwlock_trywrlock") ctx
      (pthreadRwlockTrywrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr) :=
  pthread_rwlock_timedwrlock_codeAtom_sym_ok hsym hcode hven
    (matches_pthreadRwlockTimedwrlockAtomOf id) hTry

theorem pthread_rwlock_wrlock_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockWrlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockWrlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (pthreadRwlockWrlockSpec lockPtr) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadRwlockWrlockCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let cTimed : Arm64ExtCallee onExit ctx pthreadRwlockWrlock_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "__pthread_rwlock_timedwrlock")
      (fun xs => match xs with
        | [x0, _] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
          ptsToU32 lockPtr .full 0#32
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full 0x7fffffff#32 | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hTimed
  refine abiCallOk_of_midFn_ext (ccTable := pthreadRwlockWrlock_ccTable) (flavor := .sysv)
    99 0 1 1 pthreadRwlockWrlock_l2 [cTimed] 32
    (fun xs => match xs with
      | [x0] => ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
        ptsToU32 lockPtr .full 0#32
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockPtr .full 0x7fffffff#32
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadRwlockWrlockCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadRwlockWrlock_lowerSoundWith onExit pl' ctx envCtx 32
        (fun d => Arm64ExtCallee.stackOf 99 32 [cTimed] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadRwlockWrlock_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cTimed, Arm64ExtCallee.ofAbiCallOk,
            pthreadRwlockTimedwrlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadRwlockWrlock_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cTimed, Arm64ExtCallee.ofAbiCallOk,
              pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
             ptsToU32 lockPtr .full 0#32))
          (Q := ⌜x0 = lockPtr ∧ lockPtr.toNat % 4 = 0 ∧ lockPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ ptsToU32 lockPtr .full 0#32)) (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hal, hbnd⟩ => ?_)
        subst x0
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rT
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rT
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (hNodup := by dsimp only [cTimed, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [cTimed, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem pthread_rwlock_wrlock_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockWrlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockWrlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (pthreadRwlockWrlockSpec lockPtr) :=
  pthread_rwlock_wrlock_codeAtom_ok hcode hven (matches_pthreadRwlockWrlockAtomOf id) hTimed

theorem pthread_rwlock_wrlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_wrlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockWrlockCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadRwlockWrlockCanonAtom atom = true := by decide)
    {lockPtr : BitVec 64}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec lockPtr) := by
  rw [hsym]
  exact pthread_rwlock_wrlock_codeAtom_ok hcode hven hMatch hTimed

theorem pthread_rwlock_wrlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_wrlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockWrlockAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadRwlockWrlockCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {lockPtr : BitVec 64}
    (hTimed : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_timedwrlock") ctx
      (pthreadRwlockTimedwrlockSpec lockPtr)) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec lockPtr) :=
  pthread_rwlock_wrlock_codeAtom_sym_ok hsym hcode hven (matches_pthreadRwlockWrlockAtomOf id) hTimed

/-! ## 7. `pthread_rwlock_unlock` (`35` insns, LL/SC `sym_*`, General `cur`) -/

end

private theorem rwlock_cur_and_mask (cur : BitVec 32)
    (hcur : (1 ≤ cur.toNat ∧ cur.toNat ≤ 0x7ffffffe) ∨ cur = 0x7fffffff#32) :
    cur.zeroExtend 64 &&& 0x7fffffff#64 = cur.zeroExtend 64 := by
  have hlt : cur.toNat < 2 ^ 31 := by
    rcases hcur with ⟨_, h2⟩ | rfl
    · omega
    · decide
  bv_solve

private theorem rwlock_cur_bit31_false (cur : BitVec 32)
    (hcur : (1 ≤ cur.toNat ∧ cur.toNat ≤ 0x7ffffffe) ∨ cur = 0x7fffffff#32) :
    (cur.zeroExtend 64).getLsbD 31 = false := by
  have hlt : cur.toNat < 2 ^ 31 := by
    rcases hcur with ⟨_, h2⟩ | rfl
    · omega
    · decide
  bv_solve

private theorem rwlock_unlock_ccmp_z (cur : BitVec 32)
    (hcur : (1 ≤ cur.toNat ∧ cur.toNat ≤ 0x7ffffffe) ∨ cur = 0x7fffffff#32) :
    let ps1 := subPState (BitVec.truncate 32 (cur.zeroExtend 64)) (BitVec.truncate 32 1#64)
    let ps2 := if ConditionHolds .NE ps1 then
        match (evalAddSubNoCarry .W32 .SUBS (cur.zeroExtend 64) 0x7fffffff#64).2 with
        | some ps => ps | none => ps1
      else PState.ofBits4 4#4
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if ConditionHolds .EQ ps2 = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
         else BitVec.zeroExtend 64 (cur - BitVec.truncate 32 1#64))) =
      (rwlockUnlockNext cur).zeroExtend 64 := by
  by_cases h1 : cur = 1#32
  · subst h1; decide
  · by_cases hmax : cur = 0x7fffffff#32
    · subst hmax; decide
    · have hne1 : cur ≠ 1#32 := h1
      have hnemax : cur ≠ 0x7fffffff#32 := hmax
      dsimp only [rwlockUnlockNext]
      simp only [hmax, ↓reduceIte]
      have hz1 : (subPState (BitVec.truncate 32 (cur.zeroExtend 64)) (BitVec.truncate 32 1#64)).z = false := by
        unfold subPState AddWithCarry; bv_solve
      have hz2 : (subPState (BitVec.truncate 32 (cur.zeroExtend 64)) (BitVec.truncate 32 0x7fffffff#64)).z = false := by
        unfold subPState AddWithCarry; bv_solve
      have heval : (evalAddSubNoCarry .W32 .SUBS (cur.zeroExtend 64) 0x7fffffff#64).2 =
          some (subPState (BitVec.truncate 32 (cur.zeroExtend 64)) (BitVec.truncate 32 0x7fffffff#64)) := by
        rfl
      dsimp only [ConditionHolds]
      simp only [hz1, heval, Bool.not_false, ↓reduceIte, hz2, Bool.false_eq_true]
      bv_solve

private theorem pthread_rwlock_unlock_cas_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded pthreadRwlockUnlockCanonAtom pl)
    {lockPtr : BitVec 64} {cur : BitVec 32} {rb0 : MachineRegs}
    (hal : lockPtr.toNat % 4 = 0) (_hbnd : lockPtr.toNat + 12 ≤ 2 ^ 64)
    (hcur : (1 ≤ cur.toNat ∧ cur.toNat ≤ 0x7ffffffe) ∨ cur = 0x7fffffff#32)
    (k : Nat) :
    ∀ (rb : MachineRegs),
      rb.x9 = lockPtr →
      rb.x11 = 0#64 →
      rb.x12 = cur.zeroExtend 64 →
      rb.x13 = (rwlockUnlockNext cur).zeroExtend 64 →
      rb.x30 = rb0.x30 →
      rb.sp = rb0.sp →
      rb.x29 = rb0.x29 →
      (rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
       rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
       rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28) →
      (rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧
       rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
       rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
       rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15) →
      Reaches onExit (pl.atomAddr pthreadRwlockUnlockCanonAtom.id + 0x28#64)
        (ctx ∗ exclFuel k ∗ StackBelow rb0.sp 0 ∗
         RwlockHeader lockPtr cur ∗ regsOwn rb)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ⌜rb'.x0 = 0#64⌝ ∗ RwlockHeader lockPtr (rwlockUnlockNext cur)) := by
  have halign0 : MemWidth.W32.isAligned lockPtr = true := aligned4_of_mod4 hal
  have hbit31 : (cur.zeroExtend 64).getLsbD 31 = false := rwlock_cur_bit31_false cur hcur
  induction k with
  | zero =>
      intro rb hx9 hx11 hx12 hx13 hx30 hsp hx29 hcs hsimd
      rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
      rcases hsimd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      dsimp only [RwlockHeader]
      have halign : MemWidth.W32.isAligned rb.x9 = true := by rw [hx9]; exact halign0
      have hx13' : BitVec.truncate 32 rb.x13 = rwlockUnlockNext cur := by
        rw [hx13]; simp [BitVec.truncate_eq_setWidth]
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp [hx12, BitVec.truncate_eq_setWidth] at hbr_eq
      · sym_stxr hk
        · sym_steps to 0x48
          rw [hx13', hx13]
          by_cases hzero : rwlockUnlockNext cur = 0#32
          · rw [hzero]
            sym_steps
            sym_branch htbnz
            · rw [hx12, hbit31] at htbnz; cases htbnz
            · rw [hx11]
              sym_steps
              rw [hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
              sym_ret
          · sym_branch hnz
            · sym_steps
              rw [hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
              sym_ret
            · exfalso; apply hzero
              simpa [BitVec.truncate_eq_setWidth] using hnz
        · omega
  | succ k ih =>
      intro rb hx9 hx11 hx12 hx13 hx30 hsp hx29 hcs hsimd
      rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
      rcases hsimd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      dsimp only [RwlockHeader]
      have halign : MemWidth.W32.isAligned rb.x9 = true := by rw [hx9]; exact halign0
      have hx13' : BitVec.truncate 32 rb.x13 = rwlockUnlockNext cur := by
        rw [hx13]; simp [BitVec.truncate_eq_setWidth]
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp [hx12, BitVec.truncate_eq_setWidth] at hbr_eq
      · sym_stxr hk
        · sym_steps to 0x48
          rw [hx13', hx13]
          by_cases hzero : rwlockUnlockNext cur = 0#32
          · rw [hzero]
            sym_steps
            sym_branch htbnz
            · rw [hx12, hbit31] at htbnz; cases htbnz
            · rw [hx11]
              sym_steps
              rw [hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
              sym_ret
          · sym_branch hnz
            · sym_steps
              rw [hx30, hsp, hx29, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
              sym_ret
            · exfalso; apply hzero
              simpa [BitVec.truncate_eq_setWidth] using hnz
        · sym_steps to 0x28
          refine Reaches.conseq
            (show _ ⊢ _ from (fun (A B C D E F G : SepProp) =>
              (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ⊢ (A ∗ D ∗ E ∗ (C ∗ F ∗ G) ∗ B))) _ _ _ _ _ _ _)
            (fun _ => Entails.refl _) ?_
          exact ih _ hx9 hx11 hx12 hx13 hx30 hsp hx29
            ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩
            ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩

public section

theorem pthread_rwlock_unlock_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (lockPtr : BitVec 64) (cur : BitVec 32)
    (hMatch : matchesNoRelocAtom pthreadRwlockUnlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadRwlockUnlockSpec lockPtr cur) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hcode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadRwlockUnlockCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  change AbiCallOk onExit (pl'.atomAddr pthreadRwlockUnlockCanonAtom.id) (CodeAtomLoaded atom pl)
    (pthreadRwlockUnlockSpec lockPtr cur)
  sym_open_inv as ⟨hx0, hal, hbnd, hcur⟩
  dsimp only [RwlockHeader]
  sym_steps 8
  let ps1 := subPState (BitVec.truncate 32 (cur.zeroExtend 64)) (BitVec.truncate 32 1#64)
  let ps2 := if ConditionHolds .NE ps1 then
      match (evalAddSubNoCarry .W32 .SUBS (cur.zeroExtend 64) 0x7fffffff#64).2 with
      | some ps => ps | none => ps1
    else PState.ofBits4 4#4
  apply step_ccmp_reg hcode 0x20 .W32 true (.gpr 2#5) (.gpr 10#5) 4#4 .NE ps2
    (hps := by
      have h2 : (2#5 : BitVec 5).toNat = 2 := rfl
      have h10 : (10#5 : BitVec 5).toNat = 10 := rfl
      have hz32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 cur)) =
          BitVec.zeroExtend 64 cur := by bv_solve
      have hmax : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 18446744071562067967#64))) =
          0x7fffffff#64 := rfl
      simp only [MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
        MachineRegs.readGpr, h2, h10, rwlock_cur_and_mask cur hcur, hz32, hmax]
      rfl)
  sym_steps 1
  norm_regs
  apply Reaches.intro_exclFuel
  intro k
  refine Reaches.conseq
    (show _ ⊢ _ from (fun (A B C D E F G : SepProp) =>
      (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ⊢ (B ∗ A ∗ G ∗ (E ∗ D ∗ F) ∗ C))) _ _ _ _ _ _ _)
    (fun _ => Entails.refl _) ?_
  exact pthread_rwlock_unlock_cas_loop hcode hal (by omega) hcur k _ hx0 rfl rfl
    (rwlock_unlock_ccmp_z cur hcur)
    rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pthread_rwlock_unlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (lockPtr : BitVec 64) (cur : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadRwlockUnlockAtomOf id) pl)
      (pthreadRwlockUnlockSpec lockPtr cur) :=
  pthread_rwlock_unlock_codeAtom_ok onExit (pthreadRwlockUnlockAtomOf id) pl lockPtr cur
    (matches_pthreadRwlockUnlockAtomOf id)

theorem pthread_rwlock_unlock_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_rwlock_unlock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (lockPtr : BitVec 64) (cur : BitVec 32)
    (hMatch : matchesNoRelocAtom pthreadRwlockUnlockCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec lockPtr cur) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_rwlock_unlock_codeAtom_ok onExit atom pl lockPtr cur hMatch)

theorem pthread_rwlock_unlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_rwlock_unlock" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadRwlockUnlockAtomOf id) pl)
    (lockPtr : BitVec 64) (cur : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec lockPtr cur) :=
  pthread_rwlock_unlock_codeAtom_sym_ok hsym hcode lockPtr cur
    (matches_pthreadRwlockUnlockAtomOf id)

/-! ## 8. `__acquire_ptc` & `__release_ptc` (ProofLib V5 `MidProg`) -/

@[expose] def acquirePtcIdMap (id lockId : AtomId) : AtomId → AtomId :=
  fun a => if a == acquirePtcCanonAtom.id then id else if a == ptcLockCanonId then lockId else a

@[expose] def releasePtcIdMap (id lockId : AtomId) : AtomId → AtomId :=
  fun a => if a == releasePtcCanonAtom.id then id else if a == ptcLockCanonId then lockId else a

theorem acquire_ptc_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded acquirePtcCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap acquirePtcCanonAtom atom = true := by decide)
    (hal : (pl.atomAddr (idMap ptcLockCanonId)).toNat % 4 = 0)
    (hbnd : (pl.atomAddr (idMap ptcLockCanonId)).toNat + 4 ≤ 2 ^ 64)
    (hRdlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec (pl.atomAddr (idMap ptcLockCanonId)) 0#32)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (acquirePtcSpec (pl.atomAddr (idMap ptcLockCanonId))) := by
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded acquirePtcCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdSelf : idMap acquirePtcCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  let lockAddr := pl.atomAddr (idMap ptcLockCanonId)
  let cRd : Arm64ExtCallee onExit ctx acquirePtc_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr "pthread_rwlock_rdlock")
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockAddr ∧ lockAddr.toNat % 4 = 0 ∧ lockAddr.toNat + 4 ≤ 2 ^ 64 ∧
            (0#32 &&& 0x7fffffff#32) ≠ 0x7ffffffe#32 ∧ (0#32 &&& 0x7fffffff#32) ≠ 0x7fffffff#32⌝ ∗
          ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 lockAddr .full 1#32 | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRdlock
  let extraAddr : SymId → BitVec 64 := fun s => if s == 0 then lockAddr else 0#64
  have hLinked := arm64ProgLinked_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := acquirePtc_ccTable) (flavor := .sysv)
    (entrySym := 99) (entryCcId := 0) (cc := aapcs64CallConv 0 1 0 0 false)
    (entryAddr := pl.atomAddr atom.id)
    (fn := acquirePtc_l2) (callees := [cRd]) (entryStack := 48) (extraSymAddr := extraAddr)
    (by decide) (by dsimp only [cRd, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (by dsimp only [cRd, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (fun envCtx hSym _ _ hCalls => by
      have hEntry : pl'.atomAddr acquirePtcCanonAtom.id = pl.atomAddr atom.id := by
        simp [pl', remapAtomPlacement, hIdSelf]
      rw [← hEntry]
      exact acquirePtc_lowerSoundWith onExit pl' ctx envCtx 48
        (fun d => Arm64ExtCallee.stackOf 99 48 [cRd] d.sym) hCode' hven
        (fun d hd => by
          simp only [acquirePtc_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cRd, Arm64ExtCallee.ofAbiCallOk, pthreadRwlockRdlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [acquirePtc_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cRd, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
        (fun desc hd => by
          simp only [acquirePtc_hints, List.mem_singleton] at hd; subst hd
          simp [hSym, Arm64ExtCallee.symAddrOf, cRd, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
            remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase, lockAddr]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 99) (ccId := 0) (nArgs := 0) (nRets := 1)
    (tp := 0#64) (abiSpec := acquirePtcSpec lockAddr) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, cRd, Arm64ExtCallee.ofAbiCallOk, acquirePtcSpec])
    (fun _ => PtcLockFree lockAddr)
    (fun _ _ => PtcLockHeld lockAddr)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun xs hLen => by
      match xs, hLen with
      | [], _ =>
        dsimp only [PtcLockFree, PtcLockHeld, RwlockHeader]
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rRd
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rRd
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cRd,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem acquire_ptc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id lockId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (acquirePtcAtomOf id lockId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded acquirePtcCanonAtom
      (remapAtomPlacement (acquirePtcIdMap id lockId) pl))
    (hInj : remapRelocTargetsInjective (acquirePtcIdMap id lockId) acquirePtcCanonAtom.relocs = true := by decide)
    (hal : (pl.atomAddr lockId).toNat % 4 = 0)
    (hbnd : (pl.atomAddr lockId).toNat + 4 ≤ 2 ^ 64)
    (hRdlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec (pl.atomAddr lockId) 0#32)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (acquirePtcSpec (pl.atomAddr lockId)) := by
  let idMap := acquirePtcIdMap id lockId
  have hMatch : matchesCodeAtomTemplate idMap acquirePtcCanonAtom (acquirePtcAtomOf id lockId) = true := by
    unfold matchesCodeAtomTemplate acquirePtcAtomOf
    have hrel : acquirePtcCanonAtom.relocs =
        [{ offset := 0x0, kind := .adrpHi21, target := .atom ptcLockCanonId 0, addend := 0 },
         { offset := 0x4, kind := .addLo12, target := .atom ptcLockCanonId 0, addend := 0 },
         { offset := 0x8, kind := .jump26, target := .sym "pthread_rwlock_rdlock" false, addend := 0 }] := rfl
    have hal' : acquirePtcCanonAtom.align = 4 := rfl
    have hidSelf : acquirePtcCanonAtom.id = ⟨"musl_tpl_acquire_ptc", 0⟩ := rfl
    rw [hInj, Bool.and_true, hal']
    simp only [hrel, hidSelf, idMap, acquirePtcIdMap, ptcLockCanonId, remapReloc, remapTargetRef,
      List.map, beq_self_eq_true, Bool.and_true]
    simp
  simpa [idMap, acquirePtcIdMap, acquirePtcAtomOf, acquirePtcCanonAtom, ptcLockCanonId] using
    acquire_ptc_codeAtom_ok idMap hcode hven hMatch
      (by simpa [idMap, acquirePtcIdMap, acquirePtcCanonAtom, ptcLockCanonId] using hal)
      (by simpa [idMap, acquirePtcIdMap, acquirePtcCanonAtom, ptcLockCanonId] using hbnd)
      (by simpa [idMap, acquirePtcIdMap, acquirePtcCanonAtom, ptcLockCanonId] using hRdlock)

theorem acquire_ptc_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hsym : pl.symAddr "__acquire_ptc" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded acquirePtcCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap acquirePtcCanonAtom atom = true := by decide)
    (hal : (pl.atomAddr (idMap ptcLockCanonId)).toNat % 4 = 0)
    (hbnd : (pl.atomAddr (idMap ptcLockCanonId)).toNat + 4 ≤ 2 ^ 64)
    (hRdlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec (pl.atomAddr (idMap ptcLockCanonId)) 0#32)) :
    AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx
      (acquirePtcSpec (pl.atomAddr (idMap ptcLockCanonId))) := by
  rw [hsym]
  exact acquire_ptc_codeAtom_ok idMap hcode hven hMatch hal hbnd hRdlock

theorem acquire_ptc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id lockId : AtomId)
    (hsym : pl.symAddr "__acquire_ptc" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (acquirePtcAtomOf id lockId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded acquirePtcCanonAtom
      (remapAtomPlacement (acquirePtcIdMap id lockId) pl))
    (hInj : remapRelocTargetsInjective (acquirePtcIdMap id lockId) acquirePtcCanonAtom.relocs = true := by decide)
    (hal : (pl.atomAddr lockId).toNat % 4 = 0)
    (hbnd : (pl.atomAddr lockId).toNat + 4 ≤ 2 ^ 64)
    (hRdlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_rdlock") ctx
      (pthreadRwlockRdlockSpec (pl.atomAddr lockId) 0#32)) :
    AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec (pl.atomAddr lockId)) := by
  rw [hsym]
  exact acquire_ptc_atom_ok id lockId hcode hven hInj hal hbnd hRdlock

theorem release_ptc_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded releasePtcCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap releasePtcCanonAtom atom = true := by decide)
    (hal : (pl.atomAddr (idMap ptcLockCanonId)).toNat % 4 = 0)
    (hbnd : (pl.atomAddr (idMap ptcLockCanonId)).toNat + 12 ≤ 2 ^ 64)
    (hUnlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr (idMap ptcLockCanonId)) 1#32)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (releasePtcSpec (pl.atomAddr (idMap ptcLockCanonId))) := by
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded releasePtcCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdSelf : idMap releasePtcCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  let lockAddr := pl.atomAddr (idMap ptcLockCanonId)
  let cUn : Arm64ExtCallee onExit ctx releasePtc_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr "pthread_rwlock_unlock")
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockAddr ∧ lockAddr.toNat % 4 = 0 ∧ lockAddr.toNat + 12 ≤ 2 ^ 64 ∧
            ((1 ≤ (1#32 : BitVec 32).toNat ∧ (1#32 : BitVec 32).toNat ≤ 0x7ffffffe) ∨
              (1#32 : BitVec 32) = 0x7fffffff#32)⌝ ∗
          RwlockHeader lockAddr 1#32
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ RwlockHeader lockAddr 0#32 | _ => ⌜False⌝)
      (fun _ => Entails.refl _)
      (fun _ _ => by dsimp only [pthreadRwlockUnlockSpec, rwlockUnlockNext]; exact Entails.refl _) hUnlock
  let extraAddr : SymId → BitVec 64 := fun s => if s == 0 then lockAddr else 0#64
  have hLinked := arm64ProgLinked_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := releasePtc_ccTable) (flavor := .sysv)
    (entrySym := 99) (entryCcId := 0) (cc := aapcs64CallConv 0 1 0 0 false)
    (entryAddr := pl.atomAddr atom.id)
    (fn := releasePtc_l2) (callees := [cUn]) (entryStack := 0) (extraSymAddr := extraAddr)
    (by decide) (by dsimp only [cUn, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (by dsimp only [cUn, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (fun envCtx hSym _ _ hCalls => by
      have hEntry : pl'.atomAddr releasePtcCanonAtom.id = pl.atomAddr atom.id := by
        simp [pl', remapAtomPlacement, hIdSelf]
      rw [← hEntry]
      exact releasePtc_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 0 [cUn] d.sym) hCode' hven
        (fun d hd => by
          simp only [releasePtc_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, cUn, Arm64ExtCallee.ofAbiCallOk, pthreadRwlockUnlockSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [releasePtc_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cUn, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
        (fun desc hd => by
          simp only [releasePtc_hints, List.mem_singleton] at hd; subst hd
          simp [hSym, Arm64ExtCallee.symAddrOf, cUn, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
            remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase, lockAddr]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 99) (ccId := 0) (nArgs := 0) (nRets := 1)
    (tp := 0#64) (abiSpec := releasePtcSpec lockAddr) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, cUn, Arm64ExtCallee.ofAbiCallOk, releasePtcSpec])
    (fun _ => PtcLockHeld lockAddr)
    (fun _ _ => PtcLockFree lockAddr)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun xs hLen => by
      match xs, hLen with
      | [], _ =>
        dsimp only [PtcLockFree, PtcLockHeld]
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => rUn
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hr => ?_)
        subst rUn
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cUn,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem release_ptc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id lockId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (releasePtcAtomOf id lockId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded releasePtcCanonAtom
      (remapAtomPlacement (releasePtcIdMap id lockId) pl))
    (hInj : remapRelocTargetsInjective (releasePtcIdMap id lockId) releasePtcCanonAtom.relocs = true := by decide)
    (hal : (pl.atomAddr lockId).toNat % 4 = 0)
    (hbnd : (pl.atomAddr lockId).toNat + 12 ≤ 2 ^ 64)
    (hUnlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr lockId) 1#32)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (releasePtcSpec (pl.atomAddr lockId)) := by
  let idMap := releasePtcIdMap id lockId
  have hMatch : matchesCodeAtomTemplate idMap releasePtcCanonAtom (releasePtcAtomOf id lockId) = true := by
    unfold matchesCodeAtomTemplate releasePtcAtomOf
    have hrel : releasePtcCanonAtom.relocs =
        [{ offset := 0x0, kind := .adrpHi21, target := .atom ptcLockCanonId 0, addend := 0 },
         { offset := 0x4, kind := .addLo12, target := .atom ptcLockCanonId 0, addend := 0 },
         { offset := 0x8, kind := .jump26, target := .sym "pthread_rwlock_unlock" false, addend := 0 }] := rfl
    have hal' : releasePtcCanonAtom.align = 4 := rfl
    have hidSelf : releasePtcCanonAtom.id = ⟨"musl_tpl_release_ptc", 0⟩ := rfl
    rw [hInj, Bool.and_true, hal']
    simp only [hrel, hidSelf, idMap, releasePtcIdMap, ptcLockCanonId, remapReloc, remapTargetRef,
      List.map, beq_self_eq_true, Bool.and_true]
    simp
  simpa [idMap, releasePtcIdMap, releasePtcAtomOf, releasePtcCanonAtom, ptcLockCanonId] using
    release_ptc_codeAtom_ok idMap hcode hven hMatch
      (by simpa [idMap, releasePtcIdMap, releasePtcCanonAtom, ptcLockCanonId] using hal)
      (by simpa [idMap, releasePtcIdMap, releasePtcCanonAtom, ptcLockCanonId] using hbnd)
      (by simpa [idMap, releasePtcIdMap, releasePtcCanonAtom, ptcLockCanonId] using hUnlock)

theorem release_ptc_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hsym : pl.symAddr "__release_ptc" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded releasePtcCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap releasePtcCanonAtom atom = true := by decide)
    (hal : (pl.atomAddr (idMap ptcLockCanonId)).toNat % 4 = 0)
    (hbnd : (pl.atomAddr (idMap ptcLockCanonId)).toNat + 12 ≤ 2 ^ 64)
    (hUnlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr (idMap ptcLockCanonId)) 1#32)) :
    AbiCallOk onExit (pl.symAddr "__release_ptc") ctx
      (releasePtcSpec (pl.atomAddr (idMap ptcLockCanonId))) := by
  rw [hsym]
  exact release_ptc_codeAtom_ok idMap hcode hven hMatch hal hbnd hUnlock

theorem release_ptc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id lockId : AtomId)
    (hsym : pl.symAddr "__release_ptc" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (releasePtcAtomOf id lockId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded releasePtcCanonAtom
      (remapAtomPlacement (releasePtcIdMap id lockId) pl))
    (hInj : remapRelocTargetsInjective (releasePtcIdMap id lockId) releasePtcCanonAtom.relocs = true := by decide)
    (hal : (pl.atomAddr lockId).toNat % 4 = 0)
    (hbnd : (pl.atomAddr lockId).toNat + 12 ≤ 2 ^ 64)
    (hUnlock : AbiCallOk onExit (pl.symAddr "pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr lockId) 1#32)) :
    AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec (pl.atomAddr lockId)) := by
  rw [hsym]
  exact release_ptc_atom_ok id lockId hcode hven hInj hal hbnd hUnlock

/-! ## 9. `pthread_attr_init`, `pthread_attr_setstacksize`, & `pthread_attr_destroy` (ProofLib V5 `MidProg`) -/

end

private theorem page_hi_add_lo (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  bv_solve

private theorem attr_setstacksize_valid_cond (sz : BitVec 64)
    (hlo : 0x800 ≤ sz.toNat) (hhi : sz.toNat < 0x4000000000000800) :
    ((3#64).ule ((sz + 0xbffffffffffff800#64) >>> 62)) = true := by
  unfold BitVec.ule
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add]
  have hc : (0xbffffffffffff800#64 : BitVec 64).toNat = 0xbffffffffffff800 := rfl
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [hc, h3, Nat.mod_eq_of_lt (by omega : sz.toNat + 0xbffffffffffff800 < 2 ^ 64)]
  simp only [decide_eq_true_eq]
  rw [Nat.shiftRight_eq_div_pow]
  omega

public section

theorem pthread_attr_init_exact_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadAttrInitCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadAttrInitCanonAtom atom = true := by decide)
    {ptcLockAddr : BitVec 64}
    (hAcq : AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec ptcLockAddr))
    (hRel : AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec ptcLockAddr))
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadAttrInitExactSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr) := by
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadAttrInitCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let stackSizeAddr := pl.symAddr "__default_stacksize"
  let guardSizeAddr := pl.symAddr "__default_guardsize"
  let cAcq : Arm64ExtCallee onExit ctx pthreadAttrInit_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr "__acquire_ptc")
      (fun _ => PtcLockFree ptcLockAddr) (fun _ _ => PtcLockHeld ptcLockAddr)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAcq
  let cRel : Arm64ExtCallee onExit ctx pthreadAttrInit_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 3 1 0 0 (pl.symAddr "__release_ptc")
      (fun _ => PtcLockHeld ptcLockAddr) (fun _ _ => PtcLockFree ptcLockAddr)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRel
  let extraAddr : SymId → BitVec 64 := fun s =>
    if s == 1 then stackSizeAddr else if s == 2 then guardSizeAddr else 0#64
  have hLinked := arm64ProgLinked_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := pthreadAttrInit_ccTable) (flavor := .sysv)
    (entrySym := 99) (entryCcId := 0) (cc := aapcs64CallConv 1 1 0 0 false)
    (entryAddr := pl.atomAddr atom.id)
    (fn := pthreadAttrInit_l2) (callees := [cAcq, cRel]) (entryStack := 144) (extraSymAddr := extraAddr)
    (by decide) (by dsimp only [cAcq, cRel, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (by dsimp only [cAcq, cRel, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (fun envCtx hSym _ _ hCalls => by
      have hEntry : pl'.atomAddr pthreadAttrInitCanonAtom.id = pl.atomAddr atom.id := rfl
      rw [← hEntry]
      exact pthreadAttrInit_lowerSoundWith onExit pl' ctx envCtx 48
        (fun d => Arm64ExtCallee.stackOf 99 144 [cAcq, cRel] d.sym) hCode' hven
        (fun d hd => by
          simp only [pthreadAttrInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cAcq, cRel, Arm64ExtCallee.ofAbiCallOk,
              acquirePtcSpec, releasePtcSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls fun desc hMem => by
          simp only [pthreadAttrInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;>
            exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, cAcq, cRel, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
                remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
        (fun desc hd => by
          simp only [pthreadAttrInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [hSym, Arm64ExtCallee.symAddrOf, cAcq, cRel, Arm64ExtCallee.ofAbiCallOk, extraAddr, pl',
              remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              stackSizeAddr, guardSizeAddr]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 99) (ccId := 0) (nArgs := 1) (nRets := 1)
    (tp := 0#64)
    (abiSpec := pthreadAttrInitExactSpec ptcLockAddr stackSizeAddr guardSizeAddr
      dqStack dqGuard stackSize guardSize attrPtr) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, cAcq, cRel, Arm64ExtCallee.ofAbiCallOk, pthreadAttrInitExactSpec])
    (fun xs => match xs with
      | [x0] =>
        ⌜x0 = attrPtr ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
          stackSizeAddr.toNat + 4 ≤ 2 ^ 64 ∧ guardSizeAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
        ptsToUninit attrPtr 56 ∗ PtcLockFree ptcLockAddr ∗
        ptsToU32 stackSizeAddr dqStack stackSize ∗ ptsToU32 guardSizeAddr dqGuard guardSize
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0 = 0#64⌝ ∗ ptsToU64 attrPtr .full (stackSize.zeroExtend 64) ∗
        ptsToU64 (attrPtr + 8#64) .full (guardSize.zeroExtend 64) ∗
        ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8) ∗ PtcLockFree ptcLockAddr ∗
        ptsToU32 stackSizeAddr dqStack stackSize ∗ ptsToU32 guardSizeAddr dqGuard guardSize
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only []
        refine Entails.trans (P := ctx ∗
            (⌜x0 = attrPtr ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
              stackSizeAddr.toNat + 4 ≤ 2 ^ 64 ∧ guardSizeAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
             ptsToUninit attrPtr 56 ∗ PtcLockFree ptcLockAddr ∗
             ptsToU32 stackSizeAddr dqStack stackSize ∗ ptsToU32 guardSizeAddr dqGuard guardSize))
          (Q := ⌜x0 = attrPtr ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
              stackSizeAddr.toNat + 4 ≤ 2 ^ 64 ∧ guardSizeAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ ptsToUninit attrPtr 56 ∗ PtcLockFree ptcLockAddr ∗
             ptsToU32 stackSizeAddr dqStack stackSize ∗ ptsToU32 guardSizeAddr dqGuard guardSize))
          (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hx0, hbnd, hst, hgd⟩ => ?_)
        subst x0
        have hsplit : ptsToUninit attrPtr 56 ⊢
            ptsToUninit attrPtr 16 ∗ ptsToUninit (attrPtr + 16#64) 16 ∗
            ptsToUninit (attrPtr + 32#64) 16 ∗ ptsToUninit (attrPtr + 48#64) 8 := by
          rw [show (56 : Nat) = 16 + 40 from rfl, ptsToUninit_add (by decide)]
          rw [show attrPtr + BitVec.ofNat 64 16 = attrPtr + 16#64 from rfl,
              show (40 : Nat) = 16 + 24 from rfl, ptsToUninit_add (by decide)]
          rw [show attrPtr + 16#64 + BitVec.ofNat 64 16 = attrPtr + 32#64 by bv_solve,
              show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
          rw [show attrPtr + 32#64 + BitVec.ofNat 64 16 = attrPtr + 48#64 by bv_solve]
          exact Entails.rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsplit)) ?_
        prog_inline
        intro ab hAb
        prog_alloca_split (ab 0) into [16, 16, 16, 8, 8]
        prog_steps
        rw [rwlock_encode_decode128_zero, rwlock_encode_decode64_zero]
        prog_ext_call (Or.inl ⟨rfl, rfl, rfl⟩ : arm64V4Arch.hasCall
            (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) [cAcq, cRel] extraAddr) 0 1 cAcq.spec) with
          (ptsTo attrPtr .full (leBytes128 0#128) ∗
           ptsTo (attrPtr + 16#64) .full (leBytes128 0#128) ∗
           ptsTo (attrPtr + 32#64) .full (leBytes128 0#128) ∗
           ptsTo (attrPtr + 48#64) .full (leBytes64 0#64) ∗
           ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
           ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
           ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
           ptsTo (ab 0 + 48#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) ∗
           ctx ∗ ptsToU32 stackSizeAddr dqStack stackSize ∗
           ptsToU32 guardSizeAddr dqGuard guardSize ∗
           ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗ emp)
        · dsimp only [cAcq, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
          sep_perm
        · intro rets
          cases rets with
          | nil =>
            dsimp only [cAcq, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            have hsplit16 : ptsTo attrPtr .full (leBytes128 0#128) =
                (ptsToU64 attrPtr .full 0#64 ∗ ptsToU64 (attrPtr + 8#64) .full 0#64) := by
              dsimp only [ptsToU64]
              rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide,
                  ptsTo_append (by decide)]
              rfl
            rw [hsplit16]
            prog_steps
            prog_ext_call (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) : arm64V4Arch.hasCall
                (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) [cAcq, cRel] extraAddr) 3 1 cRel.spec) with
              (ptsToU64 attrPtr .full (stackSize.zeroExtend 64) ∗
               ptsToU64 (attrPtr + 8#64) .full (guardSize.zeroExtend 64) ∗
               ptsTo (attrPtr + 16#64) .full (leBytes128 0#128) ∗
               ptsTo (attrPtr + 32#64) .full (leBytes128 0#128) ∗
               ptsTo (attrPtr + 48#64) .full (leBytes64 0#64) ∗
               ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 48#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) ∗
               ctx ∗ ptsToU32 stackSizeAddr dqStack stackSize ∗
               ptsToU32 guardSizeAddr dqGuard guardSize ∗
               ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
               ptsToUninit (ab 0 + 56#64) 8 ∗ emp)
            · dsimp only [cRel, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
              sep_perm
            · intro rets2
              cases rets2 with
              | nil =>
                dsimp only [cRel, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
                prog_steps
                prog_reclaim
                have hmerge40 :
                    (ptsTo (attrPtr + 16#64) .full (leBytes128 0#128) ∗
                     ptsTo (attrPtr + 32#64) .full (leBytes128 0#128) ∗
                     ptsTo (attrPtr + 48#64) .full (leBytes64 0#64)) ⊢
                    ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8) := by
                  rw [leBytes128_zero, leBytes64_zero]
                  have hm1 : (ptsTo (attrPtr + 32#64) .full (List.replicate 16 0#8) ∗
                      ptsTo (attrPtr + 48#64) .full (List.replicate 8 0#8)) ⊢
                      ptsTo (attrPtr + 32#64) .full (List.replicate 16 0#8 ++ List.replicate 8 0#8) := by
                    rw [show attrPtr + 48#64 = attrPtr + 32#64 +
                      BitVec.ofNat 64 (List.replicate 16 0#8).length by bv_solve]
                    exact Entails.of_eq (ptsTo_append (by decide)).symm
                  have hm2 : (ptsTo (attrPtr + 16#64) .full (List.replicate 16 0#8) ∗
                      ptsTo (attrPtr + 32#64) .full (List.replicate 16 0#8 ++ List.replicate 8 0#8)) ⊢
                      ptsTo (attrPtr + 16#64) .full
                        (List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 8 0#8)) := by
                    rw [show attrPtr + 32#64 = attrPtr + 16#64 +
                      BitVec.ofNat 64 (List.replicate 16 0#8).length by bv_solve]
                    exact Entails.of_eq (ptsTo_append (by decide)).symm
                  refine (sepConj_mono_right _ hm1).trans (hm2.trans ?_)
                  rw [show List.replicate 16 0#8 ++ (List.replicate 16 0#8 ++ List.replicate 8 0#8) =
                    List.replicate 40 0#8 by decide]
                  exact Entails.rfl
                dsimp only [matchGprList]
                refine Entails.trans (by sep_perm)
                  (sepConj_mono_left _ hmerge40) |>.trans (by sep_cancel)
              | cons _ _ =>
                dsimp only [cRel, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
                exact pure_sepConj_elim_left False.elim
          | cons _ _ =>
            dsimp only [cAcq, Arm64ExtCallee.ofAbiCallOk, Bridges.mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cAcq, cRel,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem pthread_attr_init_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadAttrInitCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadAttrInitCanonAtom atom = true := by decide)
    {ptcLockAddr : BitVec 64}
    (hAcq : AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec ptcLockAddr))
    (hRel : AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec ptcLockAddr))
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadAttrInitSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr) := by
  have hExact := pthread_attr_init_exact_codeAtom_ok hcode hven hMatch hAcq hRel
    dqStack dqGuard stackSize guardSize attrPtr
  refine AbiCallOk.elim_post_bupd
    (spec := pthreadAttrInitSpec ptcLockAddr (pl.symAddr "__default_stacksize")
      (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr)
    (AbiCallOk.conseq
      (spec := pthreadAttrInitExactSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr)
      (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ rb' => by
      dsimp only [pthreadAttrInitExactSpec, pthreadAttrInitSpec, ptsToU64]
      have h0 : ptsTo attrPtr .full (leBytes64 (stackSize.zeroExtend 64)) ⊢ |==> ptsToUninit attrPtr 8 := by
        simpa using ptsTo_uninit_of_full attrPtr (leBytes64 (stackSize.zeroExtend 64))
      have h1 : ptsTo (attrPtr + 8#64) .full (leBytes64 (guardSize.zeroExtend 64)) ⊢
          |==> ptsToUninit (attrPtr + 8#64) 8 := by
        simpa using ptsTo_uninit_of_full (attrPtr + 8#64) (leBytes64 (guardSize.zeroExtend 64))
      have h2 : ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8) ⊢
          |==> ptsToUninit (attrPtr + 16#64) 40 := by
        simpa [List.length_replicate] using ptsTo_uninit_of_full (attrPtr + 16#64) (List.replicate 40 0#8)
      have h01 := (sepConj_mono h0 h1).trans (bupd_sepConj _ _)
      have h012 := (sepConj_mono h01 h2).trans (bupd_sepConj _ _)
      have hjoin :
          (ptsTo attrPtr .full (leBytes64 (stackSize.zeroExtend 64)) ∗
           ptsTo (attrPtr + 8#64) .full (leBytes64 (guardSize.zeroExtend 64)) ∗
           ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8)) ⊢
          |==> ptsToUninit attrPtr 56 := by
        refine (by sep_perm : _ ⊢
          (ptsTo attrPtr .full (leBytes64 (stackSize.zeroExtend 64)) ∗
           ptsTo (attrPtr + 8#64) .full (leBytes64 (guardSize.zeroExtend 64))) ∗
          ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8)).trans ?_
        refine h012.trans (bupd_mono ?_)
        have hm1 : (ptsToUninit attrPtr 8 ∗ ptsToUninit (attrPtr + 8#64) 8) ⊢ ptsToUninit attrPtr 16 := by
          rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl
        refine (sepConj_mono_left _ hm1).trans ?_
        rw [show (56 : Nat) = 16 + 40 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl
      refine (by sep_perm : _ ⊢
        (⌜rb'.x0 = 0#64⌝ ∗ PtcLockFree ptcLockAddr ∗
          ptsToU32 (pl.symAddr "__default_stacksize") dqStack stackSize ∗
          ptsToU32 (pl.symAddr "__default_guardsize") dqGuard guardSize) ∗
        (ptsTo attrPtr .full (leBytes64 (stackSize.zeroExtend 64)) ∗
         ptsTo (attrPtr + 8#64) .full (leBytes64 (guardSize.zeroExtend 64)) ∗
         ptsTo (attrPtr + 16#64) .full (List.replicate 40 0#8))).trans ?_
      exact ((sepConj_mono_right _ hjoin).trans (AtomSep.bupd_frame_l _ _)).trans (bupd_mono (by sep_perm)))
      hExact)

theorem pthread_attr_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadAttrInitAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadAttrInitCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {ptcLockAddr : BitVec 64}
    (hAcq : AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec ptcLockAddr))
    (hRel : AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec ptcLockAddr))
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadAttrInitSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr) :=
  pthread_attr_init_codeAtom_ok hcode hven (matches_pthreadAttrInitAtomOf id) hAcq hRel
    dqStack dqGuard stackSize guardSize attrPtr

theorem pthread_attr_init_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_attr_init" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadAttrInitCanonAtom
      (remapAtomPlacement (fun _ => atom.id) pl))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) pthreadAttrInitCanonAtom atom = true := by decide)
    {ptcLockAddr : BitVec 64}
    (hAcq : AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec ptcLockAddr))
    (hRel : AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec ptcLockAddr))
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_init") ctx
      (pthreadAttrInitSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr) := by
  rw [hsym]
  exact pthread_attr_init_codeAtom_ok hcode hven hMatch hAcq hRel
    dqStack dqGuard stackSize guardSize attrPtr

theorem pthread_attr_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_attr_init" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadAttrInitAtomOf id) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadAttrInitCanonAtom
      (remapAtomPlacement (fun _ => id) pl))
    {ptcLockAddr : BitVec 64}
    (hAcq : AbiCallOk onExit (pl.symAddr "__acquire_ptc") ctx (acquirePtcSpec ptcLockAddr))
    (hRel : AbiCallOk onExit (pl.symAddr "__release_ptc") ctx (releasePtcSpec ptcLockAddr))
    (dqStack dqGuard : Dfrac) (stackSize guardSize : BitVec 32) (attrPtr : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_init") ctx
      (pthreadAttrInitSpec ptcLockAddr (pl.symAddr "__default_stacksize")
        (pl.symAddr "__default_guardsize") dqStack dqGuard stackSize guardSize attrPtr) :=
  pthread_attr_init_codeAtom_sym_ok hsym hcode hven (matches_pthreadAttrInitAtomOf id) hAcq hRel
    dqStack dqGuard stackSize guardSize attrPtr

theorem pthread_attr_setstacksize_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (attrPtr sz : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadAttrSetstacksizeCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadAttrSetstacksizeSpec attrPtr sz) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadAttrSetstacksizeCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  let exactSpec : AbiSpec :=
    { stackNeed := 0
      pre := (pthreadAttrSetstacksizeSpec attrPtr sz).pre
      post := fun _ rb' =>
        ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 attrPtr .full sz ∗ ptsToUninit (attrPtr + 8#64) 8 ∗
        ptsToU64 (attrPtr + 16#64) .full 0#64 ∗ ptsToUninit (attrPtr + 24#64) 32 }
  have hExact : AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) exactSpec :=
    abiCallOk_of_midFn_ext (ccTable := pthreadAttrSetstacksize_ccTable) (flavor := .sysv)
      1 0 2 1 pthreadAttrSetstacksize_l2 [] 0
      (fun xs => match xs with
        | [x0, x1] =>
          ⌜x0 = attrPtr ∧ x1 = sz ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
            0x800 ≤ sz.toNat ∧ sz.toNat < 0x4000000000000800⌝ ∗
          ptsToUninit attrPtr 56
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ⌜r0 = 0#64⌝ ∗ ptsToU64 attrPtr .full sz ∗ ptsToUninit (attrPtr + 8#64) 8 ∗
          ptsToU64 (attrPtr + 16#64) .full 0#64 ∗ ptsToUninit (attrPtr + 24#64) 32
        | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (fun envCtx _ _ _ _ =>
        pthreadAttrSetstacksize_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
          (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
      (fun xs hLen => by
        match xs, hLen with
        | [x0, x1], _ =>
          dsimp only []
          refine Entails.trans (P := CodeAtomLoaded atom pl ∗
              (⌜x0 = attrPtr ∧ x1 = sz ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
                0x800 ≤ sz.toNat ∧ sz.toNat < 0x4000000000000800⌝ ∗
               ptsToUninit attrPtr 56))
            (Q := ⌜x0 = attrPtr ∧ x1 = sz ∧ attrPtr.toNat + 56 ≤ 2 ^ 64 ∧
                0x800 ≤ sz.toNat ∧ sz.toNat < 0x4000000000000800⌝ ∗
              (CodeAtomLoaded atom pl ∗ ptsToUninit attrPtr 56)) (by sep_perm)
            (pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd, hlo, hhi⟩ => ?_)
          subst x0; subst x1
          have hsplit : ptsToUninit attrPtr 56 ⊢
              ptsToUninit attrPtr 8 ∗ ptsToUninit (attrPtr + 8#64) 8 ∗
              ptsToUninit (attrPtr + 16#64) 8 ∗ ptsToUninit (attrPtr + 24#64) 32 := by
            rw [show (56 : Nat) = 8 + 48 from rfl, ptsToUninit_add (by decide)]
            rw [show attrPtr + BitVec.ofNat 64 8 = attrPtr + 8#64 from rfl,
                show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
            rw [show attrPtr + 8#64 + BitVec.ofNat 64 8 = attrPtr + 16#64 by bv_solve,
                show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_add (by decide)]
            rw [show attrPtr + 16#64 + BitVec.ofNat 64 8 = attrPtr + 24#64 by bv_solve]
            exact Entails.rfl
          refine Entails.trans (sepConj_mono_right _ hsplit) ?_
          prog_inline
          intro ab _
          prog_steps
          have hCond := attr_setstacksize_valid_cond sz hlo hhi
          simp only [hCond, ↓reduceIte]
          prog_steps
          dsimp only [midAllocaRes, allocaRes, matchGprList]
          sep_cancel)
  refine AbiCallOk.elim_post_bupd (spec := pthreadAttrSetstacksizeSpec attrPtr sz)
    (AbiCallOk.conseq (spec := exactSpec) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ rb' => by
      dsimp only [exactSpec, pthreadAttrSetstacksizeSpec, ptsToU64]
      have h0 : ptsTo attrPtr .full (leBytes64 sz) ⊢ |==> ptsToUninit attrPtr 8 := by
        simpa using ptsTo_uninit_of_full attrPtr (leBytes64 sz)
      have h2 : ptsTo (attrPtr + 16#64) .full (leBytes64 0#64) ⊢
          |==> ptsToUninit (attrPtr + 16#64) 8 := by
        simpa using ptsTo_uninit_of_full (attrPtr + 16#64) (leBytes64 0#64)
      have h02 := (sepConj_mono h0 h2).trans (bupd_sepConj _ _)
      refine (by sep_perm : _ ⊢
        (⌜rb'.x0 = 0#64⌝ ∗ ptsToUninit (attrPtr + 8#64) 8 ∗ ptsToUninit (attrPtr + 24#64) 32) ∗
        (ptsTo attrPtr .full (leBytes64 sz) ∗ ptsTo (attrPtr + 16#64) .full (leBytes64 0#64))).trans ?_
      refine ((sepConj_mono_right _ h02).trans (AtomSep.bupd_frame_l _ _)).trans (bupd_mono ?_)
      have hjoin :
          (ptsToUninit attrPtr 8 ∗ ptsToUninit (attrPtr + 8#64) 8 ∗
           ptsToUninit (attrPtr + 16#64) 8 ∗ ptsToUninit (attrPtr + 24#64) 32) ⊢
          ptsToUninit attrPtr 56 := by
        have hm1 : (ptsToUninit (attrPtr + 16#64) 8 ∗ ptsToUninit (attrPtr + 24#64) 32) ⊢
            ptsToUninit (attrPtr + 16#64) 40 := by
          rw [show attrPtr + 24#64 = attrPtr + 16#64 + BitVec.ofNat 64 8 by bv_solve,
              show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_add (by decide)]
          exact Entails.rfl
        have hm2 : (ptsToUninit (attrPtr + 8#64) 8 ∗ ptsToUninit (attrPtr + 16#64) 40) ⊢
            ptsToUninit (attrPtr + 8#64) 48 := by
          rw [show attrPtr + 16#64 = attrPtr + 8#64 + BitVec.ofNat 64 8 by bv_solve,
              show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
          exact Entails.rfl
        refine (sepConj_mono_right _ (sepConj_mono_right _ hm1)).trans ?_
        refine (sepConj_mono_right _ hm2).trans ?_
        rw [show (56 : Nat) = 8 + 48 from rfl, ptsToUninit_add (by decide)]; exact Entails.rfl
      exact (by sep_perm : _ ⊢ ⌜rb'.x0 = 0#64⌝ ∗
        (ptsToUninit attrPtr 8 ∗ ptsToUninit (attrPtr + 8#64) 8 ∗
         ptsToUninit (attrPtr + 16#64) 8 ∗ ptsToUninit (attrPtr + 24#64) 32)).trans
        (sepConj_mono_right _ hjoin))
      hExact)

theorem pthread_attr_setstacksize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (attrPtr sz : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadAttrSetstacksizeAtomOf id) pl)
      (pthreadAttrSetstacksizeSpec attrPtr sz) :=
  pthread_attr_setstacksize_codeAtom_ok onExit (pthreadAttrSetstacksizeAtomOf id) pl attrPtr sz
    (matches_pthreadAttrSetstacksizeAtomOf id)

theorem pthread_attr_setstacksize_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_attr_setstacksize" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (attrPtr sz : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadAttrSetstacksizeCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_setstacksize") ctx
      (pthreadAttrSetstacksizeSpec attrPtr sz) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_attr_setstacksize_codeAtom_ok onExit atom pl attrPtr sz hMatch)

theorem pthread_attr_setstacksize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_attr_setstacksize" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadAttrSetstacksizeAtomOf id) pl) (attrPtr sz : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_setstacksize") ctx
      (pthreadAttrSetstacksizeSpec attrPtr sz) :=
  pthread_attr_setstacksize_codeAtom_sym_ok hsym hcode attrPtr sz
    (matches_pthreadAttrSetstacksizeAtomOf id)

theorem pthread_attr_destroy_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom pthreadAttrDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) pthreadAttrDestroySpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadAttrDestroyCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := pthreadAttrDestroy_ccTable) (flavor := .sysv)
    1 0 1 1 pthreadAttrDestroy_l2 [] 0
    (fun _ => emp) (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      pthreadAttrDestroy_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [_], _ =>
        prog_inline
        intro ab _
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)

theorem pthread_attr_destroy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadAttrDestroyAtomOf id) pl)
      pthreadAttrDestroySpec :=
  pthread_attr_destroy_codeAtom_ok onExit (pthreadAttrDestroyAtomOf id) pl
    (matches_pthreadAttrDestroyAtomOf id)

theorem pthread_attr_destroy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_attr_destroy" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom pthreadAttrDestroyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_destroy") ctx pthreadAttrDestroySpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (pthread_attr_destroy_codeAtom_ok onExit atom pl hMatch)

theorem pthread_attr_destroy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_attr_destroy" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadAttrDestroyAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "pthread_attr_destroy") ctx pthreadAttrDestroySpec :=
  pthread_attr_destroy_codeAtom_sym_ok hsym hcode (matches_pthreadAttrDestroyAtomOf id)

end

end VerifiedLibraries.Musl.Pthread
