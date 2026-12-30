/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.BV.MemEval
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.CxxAbi.Generated.CxaGuardAcquireDecomp
import VerifiedLibraries.CxxAbi.Generated.CxaGuardReleaseDecomp
import VerifiedLibraries.CxxAbi.Generated.CxaGuardAbortDecomp
import VerifiedLibraries.CxxAbi.Generated.CxaAtexitDecomp

/-!
# C++ ABI Static-Local Guard, Exit-Registration, & Abort Proofs (`VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort`)

Verifies the 6 runtime/guard atoms in `VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms` compiled
under `-fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors` via ProofLib V5
(`Generated/*Decomp.lean` + Tier 0 `MidProg` for the 4 guard/atexit leaves) and `ProofLib.Arm64.Core.ObjUnit` / `MemEval`
(for the 2 polymorphic `abort` wrappers):

1. `__cxa_guard_acquire` (`cxa_guard_acquireAtom`, 4 insns, `stackNeed := 0`)
2. `__cxa_guard_release` (`cxa_guard_releaseAtom`, 3 insns, `stackNeed := 0`)
3. `__cxa_guard_abort` (`cxa_guard_abortAtom`, 1 insn, `stackNeed := 0`)
4. `__cxa_atexit` (`cxa_atexitAtom`, 2 insns, `stackNeed := 0`)
5. `__cxa_pure_virtual` (`cxa_pure_virtualAtom`, 3 insns, `stackNeed := abortSpec.stackNeed + 16`)
6. `std::__1::__libcpp_verbose_abort` (`std_1_libcpp_verbose_abortAtom`, 3 insns,
   `stackNeed := abortSpec.stackNeed + 16`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi.Generated.CxaGuardAcquireDecomp
open VerifiedLibraries.CxxAbi.Generated.CxaGuardReleaseDecomp
open VerifiedLibraries.CxxAbi.Generated.CxaGuardAbortDecomp
open VerifiedLibraries.CxxAbi.Generated.CxaAtexitDecomp

private theorem atomVeneersLoaded_of_noRelocs {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (hRel : atom.relocs = [] := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs fun r hr _ => by rw [hRel] at hr; cases hr)

private theorem cxaGuardAcquire_cc_eq :
    cxaGuardAcquire_cc = aapcs64CallConv 1 1 0 0 false := by decide

private theorem cxaGuardAcquire_sn_eq :
    cxaGuardAcquire_hints.frameSize + cxaGuardAcquire_hints.maxCalleeStack = 0 := by decide

private theorem cxaGuardRelease_cc_eq :
    cxaGuardRelease_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem cxaGuardRelease_sn_eq :
    cxaGuardRelease_hints.frameSize + cxaGuardRelease_hints.maxCalleeStack = 0 := by decide

private theorem cxaGuardAbort_cc_eq :
    cxaGuardAbort_cc = aapcs64CallConv 0 0 0 0 false := by decide

private theorem cxaGuardAbort_sn_eq :
    cxaGuardAbort_hints.frameSize + cxaGuardAbort_hints.maxCalleeStack = 0 := by decide

private theorem cxaAtexit_cc_eq :
    cxaAtexit_cc = aapcs64CallConv 0 1 0 0 false := by decide

private theorem cxaAtexit_sn_eq :
    cxaAtexit_hints.frameSize + cxaAtexit_hints.maxCalleeStack = 0 := by decide

/-- Shared 3-instruction prologue-and-`bl abort` lifter (`stp x29, x30, [sp, #-16]!; mov x29, sp;
    bl abort`) over arbitrary polymorphic `abortSpec : AbiSpec` using `ProofLib.Core.ObjUnit` and
    `ProofLib.BV.MemEval` (zero legacy stepper imports). -/
private theorem abort_prologue_call_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (atom : CodeAtom) (abortCtx : SepProp) [SepPersistent abortCtx] (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' })
    (hven : pl.veneerAt atom.id 0x08 = none)
    (hlen : atom.bytes.length = 12 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw0 : word32OfBytesLE atom.bytes 0 = 0xa9bf7bfd#32 := by decide)
    (hw4 : word32OfBytesLE atom.bytes 4 = 0x910003fd#32 := by decide)
    (hw8 : (word32OfBytesLE atom.bytes 8) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hrel0 : relocSiteAt atom.relocs 0 = none := by decide)
    (hrel4 : relocSiteAt atom.relocs 4 = none := by decide)
    (hrel8 : relocSiteAt atom.relocs 8 =
      some { offset := 8, kind := .call26, target := .sym "abort" false, addend := 0 } := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ abortCtx)
      { stackNeed := abortSpec.stackNeed + 16
        pre := abortSpec.pre
        post := fun _ _ => ⌜False⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  have hAlloc := stackBelow_alloc (sp := rb0.sp) (cap := abortSpec.stackNeed + 16) (frame := 16) (by omega)
  rw [show abortSpec.stackNeed + 16 - 16 = abortSpec.stackNeed from by omega] at hAlloc
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hAlloc))) ?_
  refine Reaches.mono_pre
    (by sep_perm :
      ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb0 ∗
        (⌜16 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
          ptsToUninit (rb0.sp - 16#64) 16) ∗
        abortSpec.pre rb0) ⊢
      (⌜16 ≤ rb0.sp.toNat⌝ ∗
        ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb0 ∗
          StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
          ptsToUninit (rb0.sp - 16#64) 16 ∗ abortSpec.pre rb0))) ?_
  refine Reaches.assert_pure (sepConj_elim_left _ _) fun hspGe => ?_
  refine Reaches.mono_pre (sepConj_elim_right _ _) ?_
  have hSp16 : (rb0.sp - 16#64).toNat % 16 = 0 := by
    have hSub : (rb0.sp - 16#64).toNat = rb0.sp.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hspGe : (16#64 : BitVec 64).toNat ≤ rb0.sp.toNat))]
      rfl
    omega
  -- Step 1 (+0x00): `stp x29, x30, [sp, #-0x10]!`
  have hw0_load := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) (off := 0)
    (by decide) (by omega) hrel0 halign
  rw [hw0, BitVec.add_zero] at hw0_load
  have hcode0 : (CodeAtomLoaded atom pl ∗ abortCtx) ⊢
      codeAt (pl.atomAddr atom.id) (leBytes32 0xa9bf7bfd#32) :=
    Entails.trans (sepConj_elim_left _ _) (Entails.trans hw0_load (sepConj_elim_right _ _))
  have halign0_ent :
      ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb0 ∗
        StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗ abortSpec.pre rb0) ⊢
      ⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw0_load (sepConj_elim_left _ _)))
  refine Reaches.assert_pure halign0_ent fun halign0 => ?_
  have hdec0 : Arm64.decode 0xa9bf7bfd#32 =
      some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))) := by decide
  have hspCheck0 : checkMemSPAligned (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))) rb0 = true := by
    simp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg,
      MachineRegs.spAligned, beq_iff_eq]
    bv_solve
  have heval0 :
      evalMemWrite? (pl.atomAddr atom.id) (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))) rb0 =
        some (rb0.sp - 16#64, leBytes64 rb0.x29 ++ leBytes64 rb0.x30,
          pl.atomAddr atom.id + 4#64, { rb0 with sp := rb0.sp - 16#64 }) := by
    simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
      MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, BitVec.sub_eq_add_neg]
  refine Reaches.mono_pre
    (by sep_perm :
      ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb0 ∗
        StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗ abortSpec.pre rb0) ⊢
      ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗
        (StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗ abortSpec.pre rb0))) ?_
  refine Reaches.step_evalMemWrite_uninit_exact_in_ctx (totalLen := 16)
    hcode0 halign0 hdec0 hspCheck0 heval0 rfl (by simp [leBytes64]) ?_
  -- Step 2 (+0x04): `mov x29, sp`
  have hdec4 : Arm64.decode (word32OfBytesLE atom.bytes 4) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) := by
    rw [hw4]; decide
  have heval4 :
      evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 4)
        (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) { rb0 with sp := rb0.sp - 16#64 } =
      some (pl.atomAddr atom.id + 8#64, { rb0 with sp := rb0.sp - 16#64, x29 := rb0.sp - 16#64 }) := by
    have h44 : (4#64 : BitVec 64) + 4#64 = 8#64 := by decide
    have hpc8 : (pl.atomAddr atom.id + BitVec.ofNat 64 4) + 4#64 = pl.atomAddr atom.id + 8#64 := by
      rw [show BitVec.ofNat 64 4 = 4#64 from rfl, BitVec.add_assoc, h44]
    have hz : BitVec.zeroExtend 64 (0#12 : BitVec 12) = 0#64 := by decide
    have hw29 : ∀ (r : MachineRegs) (v : BitVec 64), r.writeGpr 29#5 v = { r with x29 := v } :=
      fun _ _ => rfl
    change some (evalAddSubImmPure (pl.atomAddr atom.id + BitVec.ofNat 64 4)
      .W64 .ADD (.gpr 29#5) .sp 0#12 false { rb0 with sp := rb0.sp - 16#64 }) = _
    simp only [evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64,
      hw29, Bool.false_eq_true, ↓reduceIte, hz, BitVec.add_zero, hpc8]
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded atom pl ∗ abortCtx)
    (off := 4) (sepConj_elim_left _ _) (by decide) (by omega) hrel4 halign hdec4 heval4 ?_
  -- Step 3 (+0x08): `bl abort`
  have hpre :
      abortSpec.pre rb0 ⊢
        abortSpec.pre { rb0 with
          sp := rb0.sp - 16#64
          x29 := rb0.sp - 16#64
          x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 8) + 4#64 } :=
    hpre_frame rb0 (rb0.sp - 16#64) (rb0.sp - 16#64) ((pl.atomAddr atom.id + BitVec.ofNat 64 8) + 4#64)
  refine Reaches.mono_pre
    (Entails.trans
      (by sep_perm :
        ((CodeAtomLoaded atom pl ∗ abortCtx) ∗
          regsOwn { rb0 with sp := rb0.sp - 16#64, x29 := rb0.sp - 16#64 } ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗ abortSpec.pre rb0) ⊢
        ((CodeAtomLoaded atom pl ∗ abortCtx) ∗
          regsOwn { rb0 with sp := rb0.sp - 16#64, x29 := rb0.sp - 16#64 } ∗
          StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
          abortSpec.pre rb0 ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpre))))) ?_
  have habort' :
      AbiCallOk onExit (pl.callTargetAddend atom.id 8 (.sym "abort" false) 0)
        (CodeAtomLoaded atom pl ∗ abortCtx) abortSpec := by
    rw [LinkPlacement.callTargetAddend_noVeneer pl atom.id 8 _ 0 hven]
    simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      AbiCallOk.mono_ctx (sepConj_elim_right _ _) habort
  refine step_atom_call26_addend (ctx := CodeAtomLoaded atom pl ∗ abortCtx)
    (off := 8) (r := { offset := 8, kind := .call26, target := .sym "abort" false, addend := 0 })
    (sepConj_elim_left _ _) hrel8 rfl rfl hw8 halign hSp16 (Nat.le_refl _) habort' ?_
  intro rb' _
  refine Reaches.mono_pre
    (Entails.trans
      (by sep_perm :
        ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb' ∗
          StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
          abortSpec.post { rb0 with
            sp := rb0.sp - 16#64
            x29 := rb0.sp - 16#64
            x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 8) + 4#64 } rb' ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)) ⊢
        (abortSpec.post { rb0 with
            sp := rb0.sp - 16#64
            x29 := rb0.sp - 16#64
            x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 8) + 4#64 } rb' ∗
          ((CodeAtomLoaded atom pl ∗ abortCtx) ∗ regsOwn rb' ∗
            StackBelow (rb0.sp - 16#64) abortSpec.stackNeed ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30))))
      (sepConj_mono_left _ (hpost _ rb'))) ?_
  simp only [pure_false_sepConj]
  exact Reaches.false_left _ _ _

public section

/-! ## 1. `__cxa_guard_acquire` -/

/-- AAPCS64 contract for single-threaded `__cxa_guard_acquire(uint64_t *guard)` (`stackNeed := 0`):
    reads the low guard byte `b` at `[x0]` and returns `1#64` iff `b = 0#8` (uninitialized) and
    `0#64` otherwise, leaving `[x0]` unchanged. -/
@[expose] def cxaGuardAcquireSpec (dq : Dfrac) (b : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU8 rb.x0 dq b
  post := fun rb rb' =>
    ⌜rb'.x0 = (if b = 0#8 then 1#64 else 0#64)⌝ ∗ ptsToU8 rb.x0 dq b

#derive_abi_frames cxaGuardAcquireSpec

/-- `cxa_guard_acquireAtom` satisfies `cxaGuardAcquireSpec`. -/
theorem cxa_guard_acquire_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_acquireAtom.id)
      (CodeAtomLoaded cxa_guard_acquireAtom pl)
      (cxaGuardAcquireSpec dq b) :=
  abiCallOk_of_midFn_ext (ccTable := cxaGuardAcquire_ccTable) 0 0 1 1 cxaGuardAcquire_l2 [] 0
    (fun | [p] => ptsToU8 p dq b | _ => ⌜False⌝)
    (fun | [p], [r] => ⌜r = (if b = 0#8 then 1#64 else 0#64)⌝ ∗ ptsToU8 p dq b | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ => by
      simpa [cxaGuardAcquire_cc_eq, cxaGuardAcquire_sn_eq] using
        cxaGuardAcquire_lowerSoundWith onExit pl _ envCtx (Entails.refl _)
          (atomVeneersLoaded_of_noRelocs cxa_guard_acquireAtom pl))
    (fun xs hLen => by
      rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
      dsimp only [List.map]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      prog_inline; intro ab _; prog_steps
      dsimp only [matchGprList]
      refine pure_sepConj_intro_left ?_ (Entails.refl _)
      by_cases hb : b = 0#8
      · subst hb; decide
      · have hne : (BitVec.zeroExtend 32 b != 0#32) = true := by bv_solve
        simp [hb, hne])

@[fn_spec "__cxa_guard_acquire"]
theorem cxa_guard_acquire_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (b : BitVec 8)
    (hsym : pl.symAddr "__cxa_guard_acquire" = pl.atomAddr cxa_guard_acquireAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_acquire")
      (CodeAtomLoaded cxa_guard_acquireAtom pl)
      (cxaGuardAcquireSpec dq b) := by
  rw [hsym]
  exact cxa_guard_acquire_atom_ok onExit pl dq b

/-! ## 2. `__cxa_guard_release` -/

/-- AAPCS64 contract for single-threaded `__cxa_guard_release(uint64_t *guard)` (`stackNeed := 0`):
    stores `1#8` into the low guard byte at `[x0]`. -/
@[expose] def cxaGuardReleaseSpec (old : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU8 rb.x0 .full old
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8

#derive_abi_frames cxaGuardReleaseSpec

/-- `cxa_guard_releaseAtom` satisfies `cxaGuardReleaseSpec`. -/
theorem cxa_guard_release_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (old : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_releaseAtom.id)
      (CodeAtomLoaded cxa_guard_releaseAtom pl)
      (cxaGuardReleaseSpec old) :=
  abiCallOk_of_midFn_ext (ccTable := cxaGuardRelease_ccTable) 0 0 1 0 cxaGuardRelease_l2 [] 0
    (fun | [p] => ptsToU8 p .full old | _ => ⌜False⌝)
    (fun | [p], [] => ptsToU8 p .full 1#8 | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ => by
      simpa [cxaGuardRelease_cc_eq, cxaGuardRelease_sn_eq] using
        cxaGuardRelease_lowerSoundWith onExit pl _ envCtx (Entails.refl _)
          (atomVeneersLoaded_of_noRelocs cxa_guard_releaseAtom pl))
    (fun xs hLen => by
      rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
      dsimp only [List.map]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      prog_inline; intro ab _; prog_steps
      dsimp only [matchGprList]
      rw [sepConj_emp]
      exact Entails.refl _)

@[fn_spec "__cxa_guard_release"]
theorem cxa_guard_release_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (old : BitVec 8)
    (hsym : pl.symAddr "__cxa_guard_release" = pl.atomAddr cxa_guard_releaseAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_release")
      (CodeAtomLoaded cxa_guard_releaseAtom pl)
      (cxaGuardReleaseSpec old) := by
  rw [hsym]
  exact cxa_guard_release_atom_ok onExit pl old

/-! ## 3. `__cxa_guard_abort` -/

/-- AAPCS64 contract for `__cxa_guard_abort(uint64_t *)` (`stackNeed := 0`): immediate `ret`
    no-op under `-fno-exceptions`. -/
@[expose] def cxaGuardAbortSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames cxaGuardAbortSpec

/-- `cxa_guard_abortAtom` satisfies `cxaGuardAbortSpec`. -/
theorem cxa_guard_abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_abortAtom.id)
      (CodeAtomLoaded cxa_guard_abortAtom pl)
      cxaGuardAbortSpec :=
  abiCallOk_of_midFn_ext (ccTable := cxaGuardAbort_ccTable) 0 0 0 0 cxaGuardAbort_l2 [] 0
    (fun | [] => emp | _ => ⌜False⌝)
    (fun | [], [] => emp | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ => by
      simpa [cxaGuardAbort_cc_eq, cxaGuardAbort_sn_eq] using
        cxaGuardAbort_lowerSoundWith onExit pl _ envCtx (Entails.refl _)
          (atomVeneersLoaded_of_noRelocs cxa_guard_abortAtom pl))
    (fun xs hLen => by
      rcases xs with _ | _ <;> try simp at hLen
      dsimp only [List.map]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      prog_inline; intro ab _; prog_steps
      dsimp only [matchGprList]
      exact Entails.refl _)

@[fn_spec "__cxa_guard_abort"]
theorem cxa_guard_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__cxa_guard_abort" = pl.atomAddr cxa_guard_abortAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_abort")
      (CodeAtomLoaded cxa_guard_abortAtom pl)
      cxaGuardAbortSpec := by
  rw [hsym]
  exact cxa_guard_abort_atom_ok onExit pl

/-! ## 4. `__cxa_atexit` -/

/-- AAPCS64 contract for `__cxa_atexit(...)` (`stackNeed := 0`): ignores its arguments and returns
    `0#64` (success) under `-fno-c++-static-destructors`. -/
@[expose] def cxaAtexitSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames cxaAtexitSpec

/-- `cxa_atexitAtom` satisfies `cxaAtexitSpec`. -/
theorem cxa_atexit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cxa_atexitAtom.id)
      (CodeAtomLoaded cxa_atexitAtom pl)
      cxaAtexitSpec :=
  abiCallOk_of_midFn_ext (ccTable := cxaAtexit_ccTable) 0 0 0 1 cxaAtexit_l2 [] 0
    (fun | [] => emp | _ => ⌜False⌝)
    (fun | [], [r] => ⌜r = 0#64⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ => by
      simpa [cxaAtexit_cc_eq, cxaAtexit_sn_eq] using
        cxaAtexit_lowerSoundWith onExit pl _ envCtx (Entails.refl _)
          (atomVeneersLoaded_of_noRelocs cxa_atexitAtom pl))
    (fun xs hLen => by
      rcases xs with _ | _ <;> try simp at hLen
      dsimp only [List.map]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      prog_inline; intro ab _; prog_steps
      dsimp only [matchGprList]
      exact pure_intro rfl)

@[fn_spec "__cxa_atexit"]
theorem cxa_atexit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__cxa_atexit" = pl.atomAddr cxa_atexitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_atexit")
      (CodeAtomLoaded cxa_atexitAtom pl)
      cxaAtexitSpec := by
  rw [hsym]
  exact cxa_atexit_atom_ok onExit pl

/-! ## 5. `__cxa_pure_virtual` & `std::__1::__libcpp_verbose_abort` -/

/-- Parametric non-returning AAPCS64 contract for C++ runtime abort wrappers
    (`__cxa_pure_virtual`, `std::__1::__libcpp_verbose_abort`) that push a 16-byte frame and
    invoke `abort()`. -/
@[expose] def cxxAbortCallSpec (abortPre : MachineRegs → SepProp) (stackNeed : Nat := 16) :
    AbiSpec where
  stackNeed := stackNeed
  pre := abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem cxxAbortCallSpec_frameX16 (abortPre : MachineRegs → SepProp)
    (stackNeed : Nat := 16)
    (hx16 : ∀ rb v, abortPre { rb with x16 := v } = abortPre rb := by intro _ _; rfl) :
    (cxxAbortCallSpec abortPre stackNeed).FrameX16 :=
  ⟨hx16, fun _ _ _ => rfl⟩

@[simp] theorem cxxAbortCallSpec_frameX30 (abortPre : MachineRegs → SepProp)
    (stackNeed : Nat := 16)
    (hx30 : ∀ rb v, abortPre { rb with x30 := v } = abortPre rb := by intro _ _; rfl) :
    (cxxAbortCallSpec abortPre stackNeed).FrameX30 :=
  ⟨hx30, fun _ _ _ => rfl⟩

/-- `cxa_pure_virtualAtom` lifts any non-returning `abort` contract with `+16` bytes of stack. -/
theorem cxa_pure_virtual_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _)
    (hven : pl.veneerAt cxa_pure_virtualAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr cxa_pure_virtualAtom.id)
      (CodeAtomLoaded cxa_pure_virtualAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) :=
  abort_prologue_call_atom_ok onExit pl cxa_pure_virtualAtom abortCtx abortSpec habort hpost
    hpre_frame hven

@[fn_spec "__cxa_pure_virtual"]
theorem cxa_pure_virtual_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hsym : pl.symAddr "__cxa_pure_virtual" = pl.atomAddr cxa_pure_virtualAtom.id)
    (hven : pl.veneerAt cxa_pure_virtualAtom.id 0x08 = none)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.symAddr "__cxa_pure_virtual")
      (CodeAtomLoaded cxa_pure_virtualAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  rw [hsym]
  exact cxa_pure_virtual_atom_ok onExit pl abortCtx abortSpec habort hpost hpre_frame hven

/-- `std_1_libcpp_verbose_abortAtom` lifts any non-returning `abort` contract with `+16` bytes
    of stack. -/
theorem libcpp_verbose_abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _)
    (hven : pl.veneerAt std_1_libcpp_verbose_abortAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr std_1_libcpp_verbose_abortAtom.id)
      (CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) :=
  abort_prologue_call_atom_ok onExit pl std_1_libcpp_verbose_abortAtom abortCtx abortSpec habort
    hpost hpre_frame hven

@[fn_spec "_ZNSt3__122__libcpp_verbose_abortEPKcz"]
theorem libcpp_verbose_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hsym : pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz" =
      pl.atomAddr std_1_libcpp_verbose_abortAtom.id)
    (hven : pl.veneerAt std_1_libcpp_verbose_abortAtom.id 0x08 = none)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
      (CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  rw [hsym]
  exact libcpp_verbose_abort_atom_ok onExit pl abortCtx abortSpec habort hpost hpre_frame hven

end

end VerifiedLibraries.CxxAbi
