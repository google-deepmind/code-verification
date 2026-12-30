/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.LseekDecomp

/-!
# Interactive Musl `lseek` / `__lseek` Contracts (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Lseek`)

Placement-generic ProofLib V5 (`MidProg` / `MuslAtomBridge`) verification of stock Rust 1.98.1 musl
`lseek` / `__lseek` (`lseekAtom`: `mov x8, #62; sxtw x0, w0; sxtw x2, w2; svc #0; b __syscall_ret`):
- Unified `LseekAtomPlacement pl`, `LseekPlacement pl` (`"lseek"`), `LseekInternalPlacement pl`
  (`"__lseek"`), and `lseekCtx pl`.
- Generic fast-path (`lseek_fast_atom_ok`, no `ErrnoOwn`) and full/error-path (`lseek_full_atom_ok`,
  with `ErrnoOwn`) V5 combinators.
- All 12 concrete `SYS_lseek` instantiations (`stdio_espipe_0`, `stdio_espipe_fd`,
  `stdio_regfile_cur_0`, `stdio_regfile_cur_0_back`, `stdio_regfile_cur_dup`,
  `stdio_regfile_cur_dup_back`, `file`, `dir_set`, `dir_cur`, `dir_einval`, `set_or_dir`,
  `cur_or_dir`) at atom, `"lseek"`, and `"__lseek"` entrypoints.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4

/-! ## 1. Unified Context & Placement Definitions -/

public section

/-- Loaded code atoms for `lseek` / `__lseek` together with `__syscall_ret` and `___errno_location`. -/
@[expose] def lseekCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded lseekAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance instSepPersistentLseekCtx (pl : LinkPlacement) :
    SepPersistent (lseekCtx pl) := by
  unfold lseekCtx; infer_instance

/-- Symbol-name-free placement hypotheses for `lseekAtom` and its `__syscall_ret` /
    `___errno_location` dependencies. -/
@[expose] def LseekAtomPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id ∧
  pl.veneerAt lseekAtom.id 0x10 = none ∧
  pl.veneerAt syscall_retAtom.id 0x24 = none

/-- Placement hypotheses for public `"lseek"` bound to `lseekAtom`. -/
@[expose] def LseekPlacement (pl : LinkPlacement) : Prop :=
  LseekAtomPlacement pl ∧ pl.symAddr "lseek" = pl.atomAddr lseekAtom.id

/-- Placement hypotheses for internal `"__lseek"` bound to `lseekAtom`. -/
@[expose] def LseekInternalPlacement (pl : LinkPlacement) : Prop :=
  LseekAtomPlacement pl ∧ pl.symAddr "__lseek" = pl.atomAddr lseekAtom.id

end -- public section

/-! ## 2. Private V5 Lowering & BitVec Helpers -/

private theorem errnoOwn_dup_tpidr :
    ErrnoOwn ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ErrnoOwn := by
  refine Entails.trans (Entails.of_eq (by unfold ErrnoOwn; rfl)) ?_
  refine sepExists_elim fun tp => sepExists_elim fun v => ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine Entails.trans (sepConj_mono_right _ ?_) (sepExists_intro (fun tp' => tpidrOwn .discarded tp' ∗ ErrnoOwn) tp)
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun errnoVal => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) v)
    (sepExists_intro (fun tp' => ∃ₛ errnoVal, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) tp)

private theorem shl32_ashr32_eq_sxtw (x : BitVec 64) :
    (x <<< (32 : Nat)).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  bv_solve

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val)
    (k : List (BitVec 64) → SepProp) (F Q : SepProp),
    (∀ xs : List (BitVec 64), xs.length = n → args = xs.map (Val.int .w64) → (k xs ∗ F) ⊢ Q) →
    (matchGprList n args k ∗ F) ⊢ Q
  | 0, [], _, _, _, h => h [] rfl rfl
  | n + 1, .int .w64 v :: rest, k, F, Q, h =>
      matchGprList_elim n rest (fun vs => k (v :: vs)) F Q fun vs hlen hEq => by
        subst hEq; exact h (v :: vs) (by simp [hlen]) rfl
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
      pure_sepConj_elim_left False.elim

private theorem ofNat64_lt_syscallErrThreshold_of_lt_2_63 {n : Nat} (h : n < 2 ^ 63) :
    BitVec.ofNat 64 n < syscallErrThreshold := by
  change (BitVec.ofNat 64 n).toNat < syscallErrThreshold.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hT : syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  omega

private theorem ofNat64_lt_syscallErrThreshold_of_lt_fsMax {n : Nat}
    (h : n < FS_SAFE_MAX_FILESIZE) : BitVec.ofNat 64 n < syscallErrThreshold :=
  ofNat64_lt_syscallErrThreshold_of_lt_2_63 (by unfold FS_SAFE_MAX_FILESIZE at h; omega)

private theorem lseek_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded lseekAtom pl)
    (hven10 : pl.veneerAt lseekAtom.id 0x10 = none)
    (hCallRet : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 9 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr lseekAtom.id) ctx envCtx cc3_1
      32 .sysv lseek_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded lseekAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [lseekAtom, List.mem_singleton] at hr; subst hr; exact hven10
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit lseekAtom pl ctx
    muslCcTable cc3_1 lseek_hints lseek_l1 envCtx
    rfl (fun _ h => h) hCode hVen lseek_cert1
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [lseek_hints, List.mem_singleton] at hMem; subst hMem
      have hCcEq : calleeCc = cc1_1 := by
        have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
        rw [hLk] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      have hSigEq : sig = CallSig.c 1 1 32 .sysv := Option.some.inj hSig.symm
      subst hSigEq
      exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
        by simpa [LinkPlacement.resolveTarget] using hCallRet spec hCall⟩)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [lseek_hints, List.mem_singleton] at hMem; subst hMem
      exact hSvc spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hExit
      simp only [lseek_hints, List.mem_singleton] at hMem; subst hMem; cases hExit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lseek_l2 lseek_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      lseek_l1 lseek_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      lseek_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := lseek_l1) rfl (Entails.refl _) hRef hLower1

private def lseekFixedPreFn (rb0 : MachineRegs) (φ : Prop) (P : SepProp) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2 ∧ φ⌝ ∗ P
  | _ => ⌜False⌝

private def lseekFixedPostFn (retVal : BitVec 64) (Q : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = retVal⌝ ∗ Q
  | _, _ => ⌜False⌝

private def lseekSvcPreFn (rb0 : MachineRegs) (φ : Prop) (P : SepProp) :
    List (BitVec 64) → SepProp
  | [x8, x0, x1, x2] =>
      ⌜x8 = SYS_LSEEK ∧ x0 = (rb0.x0.truncate 32).signExtend 64 ∧
        x1 = rb0.x1 ∧ x2 = (rb0.x2.truncate 32).signExtend 64 ∧ φ⌝ ∗ P
  | _ => ⌜False⌝

private def lseekSvcPostFn (retVal : BitVec 64) (Q : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = retVal⌝ ∗ Q
  | _, _ => ⌜False⌝

private def syscallRetOkV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1
    (fun xs => match xs with | [x0] => ⌜x0 < syscallErrThreshold⌝ | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = x0⌝ | _, _ => ⌜False⌝)

private def syscallRetFullV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1
    (fun xs => match xs with | [_] => ErrnoOwn | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ErrnoOwn ∗ ⌜r0 = (if x0 < syscallErrThreshold then x0 else -1#64)⌝
      | _, _ => ⌜False⌝)

private theorem lseek_fast_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (φ : Prop) (P Q : SepProp) (retVal : BitVec 64)
    [SepNoTpidr P] [SepNoTpidr Q]
    (hpl : LseekAtomPlacement pl)
    (hret_ok : φ → retVal < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 → φ →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb0.x1 →
      rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := retVal } ∗ Q))) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ φ⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗ Q } := by
  rcases hpl with ⟨hsym_ret, _, hven10, _⟩
  let ctx := lseekCtx pl
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 9 4 1 (lseekSvcPreFn rb0 φ P) (lseekSvcPostFn retVal Q)
  let topV4 : V4CallSpec SepProp :=
    mkV4GprSpec 7 3 1 (lseekFixedPreFn rb0 φ P) (lseekFixedPostFn retVal Q)
  haveI : ∀ xs, SepNoTpidr (lseekFixedPreFn rb0 φ P xs) := by
    intro xs; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    all_goals dsimp [lseekFixedPreFn]; infer_instance
  haveI : ∀ xs rs, SepNoTpidr (lseekFixedPostFn retVal Q xs rs) := by
    intro xs rs; rcases rs with _ | ⟨_, _ | _⟩
    all_goals dsimp [lseekFixedPostFn]; infer_instance
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetOkV4Spec).withCall 1 9 svcV4
  have hRetOk : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      (syscall_ret_sym_fast_ok hsym_ret)
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr lseekAtom.id) ctx envCtx cc3_1
      32 .sysv lseek_l2 := by
    refine lseek_lower_l2 pl ctx envCtx (sepConj_elim_left _ _) hven10 ?_ ?_
    · intro spec hCall
      rcases hCall with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases h0
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 32) (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, cc1_1, aapcs64CallConv, syscallRetOkSpec]; exact Entails.refl _)
          (fun _ _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, syscallRetOkSpec]; exact Entails.refl _)
          hRetOk
      · cases hEmpty
    · intro spec hCall pc0 rSvc tp0 hAlign
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩ | hEmpty
      · dsimp only [svcV4, mkV4GprSpec, matchGprList, lseekSvcPreFn, lseekSvcPostFn]
        refine Reaches.mono_pre (Entails.trans (sepConj_elim_right ctx _)
          (by sep_perm :
            (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
              (⌜rSvc.x8 = SYS_LSEEK ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
                rSvc.x1 = rb0.x1 ∧ rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 ∧ φ⌝ ∗ P)) ⊢
            (⌜rSvc.x8 = SYS_LSEEK ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
              rSvc.x1 = rb0.x1 ∧ rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 ∧ φ⌝ ∗
              ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P)) ∗
                tpidrOwn .discarded tp0)))) ?_
        refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hφ⟩ => ?_
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAlign hφ hx8 hx0 hx1 hx2))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans
          (by sep_perm :
            ((regsOwn { rSvc with x0 := retVal } ∗ Q) ∗ tpidrOwn .discarded tp0) ⊢
            (tpidrOwn .discarded tp0 ∗ (regsOwn { rSvc with x0 := retVal } ∗ Q)))
          (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ retVal)
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
      · cases h1
      · cases hEmpty
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr (spec := topV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 32) ?_ ?_ hAbi
    · intro rb; simp only [V4CallSpec.toAbiSpec, topV4, mkV4GprSpec,
        readCallConvArgs, cc3_1, aapcs64CallConv]; exact Entails.refl _
    · intro _ _; simp only [V4CallSpec.toAbiSpec, topV4, mkV4GprSpec,
        readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv]; exact Entails.refl _
  · intro tp args ab
    refine matchGprList_elim 3 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hLen
    dsimp only [allocaRes, allocaResAux, lseekFixedPreFn, lseek_l2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _))
      (pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, hφ⟩ => ?_)
    subst ha0; subst ha1; subst ha2
    prog_enter; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [SYS_LSEEK, (rb0.x0.truncate 32).signExtend 64, rb0.x1,
        (rb0.x2.truncate 32).signExtend 64])
      (hArgs := by
        simp [envGetList, envGet, shl32_ashr32_eq_sxtw, SYS_LSEEK])
      (hLen := rfl) (F := emp) ?_ ?_
    · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hφ⟩ (Entails.refl _))
    · intro r0
      refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
      rcases hr0 with rfl; prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased
        (A := arm64V4Arch) (spec := syscallRetOkV4Spec) (F := Q)
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)) ?_ ?_
      · change Q ⊢ (⌜r0 < syscallErrThreshold⌝ ∗ Q)
        exact pure_sepConj_intro_left (hret_ok hφ) (Entails.refl _)
      · intro retVals
        change (syscallRetOkV4Spec.post [.int .w64 r0] retVals ∗ Q) ⊢ _
        dsimp only [syscallRetOkV4Spec, mkV4GprSpec]
        refine matchGprList_elim 1 retVals _ _ _ fun rs hRLen hRs => ?_; subst hRs
        rcases rs with _ | ⟨r1, _ | _⟩ <;> simp at hRLen
        refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
        refine Entails.trans ?_ (bupd_intro _)
        dsimp only [allocaResAux, topV4, mkV4GprSpec, matchGprList, lseekFixedPostFn]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))))

private theorem lseek_full_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (φ : Prop) (P Q : SepProp) (rawRet : BitVec 64)
    (hpl : LseekAtomPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 → φ →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb0.x1 →
      rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := rawRet } ∗ Q))) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ φ⌝ ∗ ErrnoOwn ∗ P
        post := fun _ rb' =>
          ⌜rb'.x0 = (if rawRet < syscallErrThreshold then rawRet else -1#64)⌝ ∗ ErrnoOwn ∗ Q } := by
  rcases hpl with ⟨hsym_ret, hsym_errno, hven10, hven24⟩
  let ctx := lseekCtx pl
  let finalRet : BitVec 64 := if rawRet < syscallErrThreshold then rawRet else -1#64
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 9 4 1 (lseekSvcPreFn rb0 φ P) (lseekSvcPostFn rawRet Q)
  let topV4 : V4CallSpec SepProp :=
    mkV4GprSpec 7 3 1 (lseekFixedPreFn rb0 φ (ErrnoOwn ∗ P)) (lseekFixedPostFn finalRet (ErrnoOwn ∗ Q))
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetFullV4Spec).withCall 1 9 svcV4
  have hRetOk : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_full_ok hsym_ret hsym_errno hven24)
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr lseekAtom.id) ctx envCtx cc3_1
      32 .sysv lseek_l2 := by
    refine lseek_lower_l2 pl ctx envCtx (sepConj_elim_left _ _) hven10 ?_ ?_
    · intro spec hCall
      rcases hCall with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases h0
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 32) (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetFullV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, cc1_1, aapcs64CallConv, syscallRetSpec]; exact Entails.refl _)
          (fun _ _ => by dsimp only [syscallRetFullV4Spec, mkV4GprSpec, matchGprList,
            readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, syscallRetSpec]; exact Entails.refl _)
          hRetOk
      · cases hEmpty
    · intro spec hCall pc0 rSvc tp0 hAlign
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩ | hEmpty
      · dsimp only [svcV4, mkV4GprSpec, matchGprList, lseekSvcPreFn, lseekSvcPostFn]
        refine Reaches.mono_pre (Entails.trans (sepConj_elim_right ctx _)
          (by sep_perm :
            (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
              (⌜rSvc.x8 = SYS_LSEEK ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
                rSvc.x1 = rb0.x1 ∧ rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 ∧ φ⌝ ∗ P)) ⊢
            (⌜rSvc.x8 = SYS_LSEEK ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
              rSvc.x1 = rb0.x1 ∧ rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 ∧ φ⌝ ∗
              ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P)) ∗
                tpidrOwn .discarded tp0)))) ?_
        refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hφ⟩ => ?_
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAlign hφ hx8 hx0 hx1 hx2))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans
          (by sep_perm :
            ((regsOwn { rSvc with x0 := rawRet } ∗ Q) ∗ tpidrOwn .discarded tp0) ⊢
            (tpidrOwn .discarded tp0 ∗ (regsOwn { rSvc with x0 := rawRet } ∗ Q)))
          (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ rawRet)
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
      · cases h1
      · cases hEmpty
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr_tpidrPre (spec := topV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 32) ?_ ?_ hAbi
    · intro rb
      simp only [V4CallSpec.toAbiSpecTpidrPre, topV4, mkV4GprSpec,
        readCallConvArgs, cc3_1, aapcs64CallConv]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ errnoOwn_dup_tpidr)) ?_
      refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepExists_sepConj_left _ _))) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
      refine sepExists_elim fun tp => ?_
      change (⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ φ⌝ ∗ (tpidrOwn .discarded tp ∗ ErrnoOwn) ∗ P) ⊢
        ((∃ₛ tp', tpidrOwn .discarded tp') ∗
          (⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ φ⌝ ∗ (ErrnoOwn ∗ P)))
      refine Entails.trans (by sep_perm) (sepConj_mono_left _ (sepExists_intro _ tp))
    · intro _ _; simp only [V4CallSpec.toAbiSpecTpidrPre, topV4, mkV4GprSpec,
        readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv]
      exact Entails.refl _
  · intro tp args ab
    refine matchGprList_elim 3 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hLen
    dsimp only [allocaRes, allocaResAux, lseekFixedPreFn, lseek_l2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _))
      (pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, hφ⟩ => ?_)
    subst ha0; subst ha1; subst ha2
    prog_enter; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [SYS_LSEEK, (rb0.x0.truncate 32).signExtend 64, rb0.x1,
        (rb0.x2.truncate 32).signExtend 64])
      (hArgs := by
        simp [envGetList, envGet, shl32_ashr32_eq_sxtw, SYS_LSEEK])
      (hLen := rfl) (F := ErrnoOwn) ?_ ?_
    · exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hφ⟩ (Entails.refl _)))
    · intro r0
      refine Entails.trans (by sep_perm : ((⌜r0 = rawRet⌝ ∗ Q) ∗ ErrnoOwn) ⊢ (⌜r0 = rawRet⌝ ∗ (ErrnoOwn ∗ Q)))
        (pure_sepConj_elim_left fun hr0 => ?_)
      rcases hr0 with rfl; prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased
        (A := arm64V4Arch) (spec := syscallRetFullV4Spec) (F := Q)
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)) ?_ ?_
      · change (ErrnoOwn ∗ Q) ⊢ (ErrnoOwn ∗ Q)
        exact Entails.refl _
      · intro retVals
        change (syscallRetFullV4Spec.post [.int .w64 r0] retVals ∗ Q) ⊢ _
        dsimp only [syscallRetFullV4Spec, mkV4GprSpec]
        refine matchGprList_elim 1 retVals _ _ _ fun rs hRLen hRs => ?_; subst hRs
        rcases rs with _ | ⟨r1, _ | _⟩ <;> simp at hRLen
        change ((ErrnoOwn ∗ ⌜r1 = finalRet⌝) ∗ Q) ⊢ _
        refine Entails.trans (by sep_perm : ((ErrnoOwn ∗ ⌜r1 = finalRet⌝) ∗ Q) ⊢ (⌜r1 = finalRet⌝ ∗ (ErrnoOwn ∗ Q)))
          (pure_sepConj_elim_left fun hr1 => ?_)
        rcases hr1 with rfl
        refine Entails.trans ?_ (bupd_intro _)
        dsimp only [allocaResAux, topV4, mkV4GprSpec, matchGprList, lseekFixedPostFn]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))))

/-! ## 3. Generic Fast-Path & Full-Path V5 `lseek` Combinators -/

public section

/-- Generic ProofLib V5 combinator for `lseekAtom` on the non-error fast path (no `ErrnoOwn`). -/
theorem lseek_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop}
    {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64}
    {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : LseekAtomPlacement pl)
    (hret_ok : ∀ rb, Φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := retVal rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have hFix := lseek_fast_fixed_ok pl rb0 (Φ rb0) (P rb0) (Q rb0) (retVal rb0) hpl
    (hret_ok rb0) (fun pc rSvc => hsvc pc rb0 rSvc)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun hφ => ?_
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hφ⟩ (Entails.refl _)

/-- Symbol-addressed generic fast-path ProofLib V5 combinator at `"lseek"`. -/
theorem lseek_fast_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : LseekPlacement pl)
    (hret_ok : ∀ rb, Φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := retVal rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_fast_atom_ok hpl.1 hret_ok hsvc)

/-- Symbol-addressed generic fast-path ProofLib V5 combinator at `"__lseek"`. -/
theorem lseek_fast_internal_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : LseekInternalPlacement pl)
    (hret_ok : ∀ rb, Φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := retVal rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_fast_atom_ok hpl.1 hret_ok hsvc)

/-- Generic ProofLib V5 combinator for `lseekAtom` on the general / error path (with `ErrnoOwn`). -/
theorem lseek_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop}
    {P : MachineRegs → SepProp}
    {rawRet : MachineRegs → BitVec 64}
    {Q : MachineRegs → SepProp}
    (hpl : LseekAtomPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := rawRet rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ ErrnoOwn ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = (if rawRet rb < syscallErrThreshold then rawRet rb else -1#64)⌝ ∗
            ErrnoOwn ∗ Q rb } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have hFix := lseek_full_fixed_ok pl rb0 (Φ rb0) (P rb0) (Q rb0) (rawRet rb0) hpl
    (fun pc rSvc => hsvc pc rb0 rSvc)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun hφ => ?_
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hφ⟩ (Entails.refl _)

/-- Symbol-addressed generic full-path ProofLib V5 combinator at `"lseek"`. -/
theorem lseek_full_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {rawRet : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    (hpl : LseekPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := rawRet rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ ErrnoOwn ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = (if rawRet rb < syscallErrThreshold then rawRet rb else -1#64)⌝ ∗
            ErrnoOwn ∗ Q rb } :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_full_atom_ok hpl.1 hsvc)

/-- Symbol-addressed generic full-path ProofLib V5 combinator at `"__lseek"`. -/
theorem lseek_full_internal_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {Φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {rawRet : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    (hpl : LseekInternalPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb →
      rSvc.x8 = SYS_LSEEK →
      rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := rawRet rb } ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜Φ rb⌝ ∗ ErrnoOwn ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = (if rawRet rb < syscallErrThreshold then rawRet rb else -1#64)⌝ ∗
            ErrnoOwn ∗ Q rb } :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_full_atom_ok hpl.1 hsvc)

/-! ## 4. Concrete `SYS_lseek` Instantiations (All 12 Cases × Atom / `"lseek"` / `"__lseek"`) -/

/-- Contract for `lseek` on non-seekable `stdin` (`W0 = 0`, `.pipe` or `.tty`), returning `-1` (`ESPIPE`). -/
abbrev lseekStdioEspipe0Spec (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧ (kIn = .pipe ∨ kIn = .tty)⌝ ∗
    ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes

theorem lseek_stdio_espipe_0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioEspipe0Spec pos avail queue kIn kOut kErr closed allBytes) :=
  lseek_full_atom_ok (onExit := onExit) (rawRet := fun _ => -ESPIPE) hpl
    fun pc rb rSvc hAl ⟨hfd0, hopen, hnotreg⟩ hx8 hx0 _ _ =>
      Reaches.step_sys_lseek_stdio_espipe_0 hAl hx8
        (by rw [hx0, sxtw_truncate32_eq]; exact hfd0) hopen hnotreg allBytes

theorem lseek_stdio_espipe_0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioEspipe0Spec pos avail queue kIn kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_espipe_0_atom_ok pos avail queue kIn kOut kErr closed hpl.1 allBytes)

theorem lseek_stdio_espipe_0_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioEspipe0Spec pos avail queue kIn kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_espipe_0_atom_ok pos avail queue kIn kOut kErr closed hpl.1 allBytes)

/-- Contract for `lseek` on non-seekable `.stdio` `fd ≥ 1` (`.pipe` or `.tty`), returning `-1` (`ESPIPE`). -/
abbrev lseekStdioEspipeFdSpec (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .stdio ∧
      ((if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
       (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)⌝ ∗
    ErrnoOwn ∗ (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn ∗
    (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)

theorem lseek_stdio_espipe_fd_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioEspipeFdSpec fd dq desc pos avail queue kIn kOut kErr closed allBytes) :=
  lseek_full_atom_ok (onExit := onExit) (rawRet := fun _ => -ESPIPE) hpl
    fun pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hnotreg⟩ hx8 hx0 _ _ =>
      Reaches.step_sys_lseek_stdio_espipe_fd hAl hx8
        (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind hnotreg allBytes

theorem lseek_stdio_espipe_fd_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioEspipeFdSpec fd dq desc pos avail queue kIn kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_espipe_fd_atom_ok fd dq desc pos avail queue kIn kOut kErr closed hpl.1 allBytes)

theorem lseek_stdio_espipe_fd_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioEspipeFdSpec fd dq desc pos avail queue kIn kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_espipe_fd_atom_ok fd dq desc pos avail queue kIn kOut kErr closed hpl.1 allBytes)

/-- Contract for forward `SEEK_CUR` on `.regFile` `stdin` (`W0 = 0`). -/
abbrev lseekStdioRegfileCur0Spec (pos off : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧
      rb.x2.truncate 32 = SEEK_CUR_W32 ∧ rb.x1.toInt = (off : Int) ∧
      off ≤ avail.length + queue.flatten.length ∧
      pos + off < FS_SAFE_MAX_FILESIZE⌝ ∗
    stdinInteractive pos avail queue .regFile kOut kErr closed allBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (pos + off)⌝ ∗
    stdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes

theorem lseek_stdio_regfile_cur_0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioRegfileCur0Spec pos off avail queue kOut kErr closed allBytes) :=
  lseek_fast_atom_ok (retVal := fun _ => BitVec.ofNat 64 (pos + off)) hpl
    (fun _ ⟨_, _, _, _, _, hsafe⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax hsafe)
    fun pc rb rSvc hAl ⟨hfd0, hopen, hwhence, hoff, hinb, hsafe⟩ hx8 hx0 hx1 hx2 =>
      Reaches.step_sys_lseek_stdio_regfile_cur_0 hAl hx8
        (by rw [hx0, sxtw_truncate32_eq]; exact hfd0) hopen
        (by rw [hx2, sxtw_truncate32_eq]; exact hwhence)
        (by rw [hx1]; exact hoff) hinb hsafe allBytes

theorem lseek_stdio_regfile_cur_0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioRegfileCur0Spec pos off avail queue kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_0_atom_ok pos off avail queue kOut kErr closed hpl.1 allBytes)

theorem lseek_stdio_regfile_cur_0_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioRegfileCur0Spec pos off avail queue kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_0_atom_ok pos off avail queue kOut kErr closed hpl.1 allBytes)

/-- Contract for backward `SEEK_CUR` on `.regFile` `stdin` (`W0 = 0`) with full byte history `some allBytes`. -/
abbrev lseekStdioRegfileCur0BackSpec (pos off : Nat) (avail allBytes : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kOut kErr : StdioKind) (closed : BitVec 3) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧
      rb.x2.truncate 32 = SEEK_CUR_W32 ∧ rb.x1.toInt = -(off : Int) ∧
      off ≤ pos ∧ pos < FS_SAFE_MAX_FILESIZE⌝ ∗
    stdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (pos - off)⌝ ∗
    stdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes)

theorem lseek_stdio_regfile_cur_0_back_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioRegfileCur0BackSpec pos off avail allBytes queue kOut kErr closed) :=
  lseek_fast_atom_ok (retVal := fun _ => BitVec.ofNat 64 (pos - off)) hpl
    (fun _ ⟨_, _, _, _, _, hsafe⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax (by omega))
    fun pc rb rSvc hAl ⟨hfd0, hopen, hwhence, hoff, hinb, hsafe⟩ hx8 hx0 hx1 hx2 =>
      Reaches.step_sys_lseek_stdio_regfile_cur_0_back hAl hx8
        (by rw [hx0, sxtw_truncate32_eq]; exact hfd0) hopen
        (by rw [hx2, sxtw_truncate32_eq]; exact hwhence)
        (by rw [hx1]; exact hoff) hinb hsafe

theorem lseek_stdio_regfile_cur_0_back_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioRegfileCur0BackSpec pos off avail allBytes queue kOut kErr closed) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_0_back_atom_ok pos off avail allBytes queue kOut kErr closed hpl.1)

theorem lseek_stdio_regfile_cur_0_back_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioRegfileCur0BackSpec pos off avail allBytes queue kOut kErr closed) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_0_back_atom_ok pos off avail allBytes queue kOut kErr closed hpl.1)

/-- Contract for forward `SEEK_CUR` on dup'd `.regFile` `.stdio` `fd ≥ 3`. -/
abbrev lseekStdioRegfileCurDupSpec (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .stdio ∧ desc.accMode.canRead = true ∧ desc.offset ≤ allBytes.elim pos List.length ∧
      rb.x2.truncate 32 = SEEK_CUR_W32 ∧ rb.x1.toInt = (off : Int) ∧
      off ≤ avail.length + queue.flatten.length ∧
      pos + off < FS_SAFE_MAX_FILESIZE⌝ ∗
    (fdOwn fd .full desc ∗ stdinInteractive pos avail queue .regFile kOut kErr closed allBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (pos + off)⌝ ∗
    (fdOwn fd .full { desc with offset := pos + off } ∗
      stdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes)

theorem lseek_stdio_regfile_cur_dup_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioRegfileCurDupSpec fd desc pos off avail queue kOut kErr closed allBytes) :=
  lseek_fast_atom_ok (retVal := fun _ => BitVec.ofNat 64 (pos + off)) hpl
    (fun _ ⟨_, _, _, _, _, _, _, _, _, hsafe⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax hsafe)
    fun pc rb rSvc hAl ⟨hfd, hfd3, hfdLt, hkind, hread, _, hwhence, hoff, hinb, hsafe⟩ hx8 hx0 hx1 hx2 =>
      Reaches.step_sys_lseek_stdio_regfile_cur_dup hAl hx8
        (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfd3 hfdLt hkind hread
        (by rw [hx2, sxtw_truncate32_eq]; exact hwhence)
        (by rw [hx1]; exact hoff) hinb hsafe allBytes

theorem lseek_stdio_regfile_cur_dup_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioRegfileCurDupSpec fd desc pos off avail queue kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_dup_atom_ok fd desc pos off avail queue kOut kErr closed hpl.1 allBytes)

theorem lseek_stdio_regfile_cur_dup_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioRegfileCurDupSpec fd desc pos off avail queue kOut kErr closed allBytes) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_dup_atom_ok fd desc pos off avail queue kOut kErr closed hpl.1 allBytes)

/-- Contract for backward `SEEK_CUR` on dup'd `.regFile` `.stdio` `fd ≥ 3` with full byte history. -/
abbrev lseekStdioRegfileCurDupBackSpec (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .stdio ∧ desc.accMode.canRead = true ∧ desc.offset ≤ allBytes.length ∧
      rb.x2.truncate 32 = SEEK_CUR_W32 ∧ rb.x1.toInt = -(off : Int) ∧
      off ≤ pos ∧ pos < FS_SAFE_MAX_FILESIZE⌝ ∗
    (fdOwn fd .full desc ∗ stdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes))
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (pos - off)⌝ ∗
    (fdOwn fd .full { desc with offset := pos - off } ∗
      stdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes))

theorem lseek_stdio_regfile_cur_dup_back_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekStdioRegfileCurDupBackSpec fd desc pos off avail allBytes queue kOut kErr closed) :=
  lseek_fast_atom_ok (retVal := fun _ => BitVec.ofNat 64 (pos - off)) hpl
    (fun _ ⟨_, _, _, _, _, _, _, _, _, hsafe⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax (by omega))
    fun pc rb rSvc hAl ⟨hfd, hfd3, hfdLt, hkind, hread, _, hwhence, hoff, hinb, hsafe⟩ hx8 hx0 hx1 hx2 =>
      Reaches.step_sys_lseek_stdio_regfile_cur_dup_back hAl hx8
        (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfd3 hfdLt hkind hread
        (by rw [hx2, sxtw_truncate32_eq]; exact hwhence)
        (by rw [hx1]; exact hoff) hinb hsafe

theorem lseek_stdio_regfile_cur_dup_back_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekStdioRegfileCurDupBackSpec fd desc pos off avail allBytes queue kOut kErr closed) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_dup_back_atom_ok fd desc pos off avail allBytes queue kOut kErr closed hpl.1)

theorem lseek_stdio_regfile_cur_dup_back_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos off : Nat) (avail allBytes : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekStdioRegfileCurDupBackSpec fd desc pos off avail allBytes queue kOut kErr closed) :=
  AbiCallOk.of_sym_eq hpl.2
    (lseek_stdio_regfile_cur_dup_back_atom_ok fd desc pos off avail allBytes queue kOut kErr closed hpl.1)

/-- Contract for unified `lseek` (`SEEK_SET` / `SEEK_CUR` / `SEEK_END`) on `.localFile`. -/
abbrev lseekFileSpec (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (base : Nat) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .localFile ∧
      lseekBaseOffset tree desc (rb.x2.truncate 32) = some base ∧
      0 ≤ (base : Int) + rb.x1.toInt ∧
      (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)⌝ ∗
    (fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
  post := fun rb rb' =>
    let newPos := ((base : Int) + rb.x1.toInt).toNat
    ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
    (fdOwn fd .full { desc with offset := newPos } ∗ fsTreeOwn dqFs tree)

theorem lseek_file_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (base : Nat) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl)
      (lseekFileSpec fd dqFs desc tree base) := by
  refine lseek_fast_atom_ok (retVal := fun rb => BitVec.ofNat 64 ((base : Int) + rb.x1.toInt).toNat) hpl
    (fun _ ⟨_, _, _, _, _, hnn, hlt⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax (by omega)) ?_
  intro pc rb rSvc hAl ⟨hfd, hfdPos, hfdLt, hkind, hbase, hnn, hlt⟩ hx8 hx0 hx1 hx2
  rw [← hx1]
  exact Reaches.step_sys_lseek_file (onExit := onExit) (pc := pc) (rb := rSvc)
    (fd := fd) (dqFs := dqFs) (desc := desc) (tree := tree) (base := base)
    hAl hx8 (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdPos hfdLt hkind
    (by rw [hx2, sxtw_truncate32_eq]; exact hbase) (by rw [hx1]; exact hnn) (by rw [hx1]; exact hlt)

theorem lseek_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (base : Nat) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl)
      (lseekFileSpec fd dqFs desc tree base) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_file_atom_ok fd dqFs desc tree base hpl.1)

theorem lseek_file_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (base : Nat) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl)
      (lseekFileSpec fd dqFs desc tree base) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_file_atom_ok fd dqFs desc tree base hpl.1)

/-- Contract for `lseek` `SEEK_SET` on `.localDir`. -/
abbrev lseekDirSetSpec (fd : BitVec 64) (desc : FdEntry) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .localDir ∧ rb.x2.truncate 32 = SEEK_SET_W32 ∧
      rb.x1.toNat < 2 ^ 63⌝ ∗
    fdOwn fd .full desc
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 rb.x1.toNat⌝ ∗
    fdOwn fd .full
      { desc with
        offset := rb.x1.toNat
        dirSnapshot := if rb.x1.toNat == 0 then none else desc.dirSnapshot }

theorem lseek_dir_set_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl) (lseekDirSetSpec fd desc) := by
  refine lseek_fast_atom_ok (retVal := fun rb => BitVec.ofNat 64 rb.x1.toNat) hpl
    (fun _ ⟨_, _, _, _, hoff⟩ => ofNat64_lt_syscallErrThreshold_of_lt_2_63 hoff) ?_
  intro pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hwhence, hoff⟩ hx8 hx0 hx1 hx2
  rw [← hx1]
  exact Reaches.step_sys_lseek_dir_set (onExit := onExit) (pc := pc) (rb := rSvc)
    (fd := fd) (desc := desc)
    hAl hx8 (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind
    (by rw [hx2, sxtw_truncate32_eq]; exact hwhence) (by rw [hx1]; exact hoff)

theorem lseek_dir_set_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl) (lseekDirSetSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_set_atom_ok fd desc hpl.1)

theorem lseek_dir_set_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl) (lseekDirSetSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_set_atom_ok fd desc hpl.1)

/-- Contract for `lseek` `SEEK_CUR` on `.localDir`. -/
abbrev lseekDirCurSpec (fd : BitVec 64) (desc : FdEntry) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .localDir ∧ rb.x2.truncate 32 = SEEK_CUR_W32 ∧
      0 ≤ (desc.offset : Int) + rb.x1.toInt ∧
      (desc.offset : Int) + rb.x1.toInt < 2 ^ 63⌝ ∗
    fdOwn fd .full desc
  post := fun rb rb' =>
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
    fdOwn fd .full
      { desc with
        offset := newPos
        dirSnapshot := if newPos == 0 then none else desc.dirSnapshot }

theorem lseek_dir_cur_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl) (lseekDirCurSpec fd desc) := by
  refine lseek_fast_atom_ok (retVal := fun rb => BitVec.ofNat 64 ((desc.offset : Int) + rb.x1.toInt).toNat) hpl
    (fun _ ⟨_, _, _, _, hnn, hlt⟩ => ofNat64_lt_syscallErrThreshold_of_lt_2_63 (by omega)) ?_
  intro pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hwhence, hnn, hlt⟩ hx8 hx0 hx1 hx2
  rw [← hx1]
  exact Reaches.step_sys_lseek_dir_cur (onExit := onExit) (pc := pc) (rb := rSvc)
    (fd := fd) (desc := desc)
    hAl hx8 (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind
    (by rw [hx2, sxtw_truncate32_eq]; exact hwhence) (by rw [hx1]; exact hnn) (by rw [hx1]; exact hlt)

theorem lseek_dir_cur_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl) (lseekDirCurSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_cur_atom_ok fd desc hpl.1)

theorem lseek_dir_cur_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl) (lseekDirCurSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_cur_atom_ok fd desc hpl.1)

/-- Contract for `lseek` returning `-1` (`EINVAL`) on `.localDir`. -/
abbrev lseekDirEinvalSpec (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .localDir ∧
      ((rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toInt < 0) ∨
       (rb.x2.truncate 32 = SEEK_CUR_W32 ∧
         ((desc.offset : Int) + rb.x1.toInt < 0 ∨ (desc.offset : Int) + rb.x1.toInt ≥ 2 ^ 63)) ∨
       (rb.x2.truncate 32 ≠ 0#32 ∧ rb.x2.truncate 32 ≠ 1#32 ∧
        rb.x2.truncate 32 ≠ 2#32 ∧ rb.x2.truncate 32 ≠ 3#32 ∧
        rb.x2.truncate 32 ≠ 4#32))⌝ ∗
    ErrnoOwn ∗ fdOwn fd dq desc
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗ ErrnoOwn ∗ fdOwn fd dq desc

theorem lseek_dir_einval_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl) (lseekDirEinvalSpec fd dq desc) :=
  lseek_full_atom_ok (onExit := onExit) (rawRet := fun _ => -EINVAL) hpl
    fun pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hbad⟩ hx8 hx0 hx1 hx2 =>
      Reaches.step_sys_lseek_dir_einval hAl hx8
        (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind
        (by rw [hx2, sxtw_truncate32_eq, hx1]; exact hbad)

theorem lseek_dir_einval_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl) (lseekDirEinvalSpec fd dq desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_einval_atom_ok fd dq desc hpl.1)

theorem lseek_dir_einval_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl) (lseekDirEinvalSpec fd dq desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_dir_einval_atom_ok fd dq desc hpl.1)

/-- Contract for `lseek` `SEEK_SET` on `.localFile` or `.localDir`. -/
abbrev lseekSetOrDirSpec (fd : BitVec 64) (desc : FdEntry) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      (desc.kind = .localFile ∨ desc.kind = .localDir) ∧
      rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toNat < FS_SAFE_MAX_FILESIZE⌝ ∗
    fdOwn fd .full desc
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 rb.x1.toNat⌝ ∗
    fdOwn fd .full
      { desc with
        offset := rb.x1.toNat
        dirSnapshot :=
          if desc.kind == .localDir && rb.x1.toNat == 0 then none else desc.dirSnapshot }

theorem lseek_set_or_dir_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl) (lseekSetOrDirSpec fd desc) := by
  refine lseek_fast_atom_ok (retVal := fun rb => BitVec.ofNat 64 rb.x1.toNat) hpl
    (fun _ ⟨_, _, _, _, hoff⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax hoff) ?_
  intro pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hwhence, hoff⟩ hx8 hx0 hx1 hx2
  rw [← hx1]
  exact Reaches.step_sys_lseek_set_or_dir (onExit := onExit) (pc := pc) (rb := rSvc)
    (fd := fd) (desc := desc)
    hAl hx8 (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind
    (by rw [hx2, sxtw_truncate32_eq]; exact hwhence) (by rw [hx1]; exact hoff)

theorem lseek_set_or_dir_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl) (lseekSetOrDirSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_set_or_dir_atom_ok fd desc hpl.1)

theorem lseek_set_or_dir_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl) (lseekSetOrDirSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_set_or_dir_atom_ok fd desc hpl.1)

/-- Contract for `lseek` `SEEK_CUR` on `.localFile` or `.localDir`. -/
abbrev lseekCurOrDirSpec (fd : BitVec 64) (desc : FdEntry) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
      (desc.kind = .localFile ∨ desc.kind = .localDir) ∧
      rb.x2.truncate 32 = SEEK_CUR_W32 ∧
      0 ≤ (desc.offset : Int) + rb.x1.toInt ∧
      (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)⌝ ∗
    fdOwn fd .full desc
  post := fun rb rb' =>
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
    fdOwn fd .full
      { desc with
        offset := newPos
        dirSnapshot :=
          if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot }

theorem lseek_cur_or_dir_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekAtomPlacement pl) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) (lseekCtx pl) (lseekCurOrDirSpec fd desc) := by
  refine lseek_fast_atom_ok (retVal := fun rb => BitVec.ofNat 64 ((desc.offset : Int) + rb.x1.toInt).toNat) hpl
    (fun _ ⟨_, _, _, _, hnn, hlt⟩ => ofNat64_lt_syscallErrThreshold_of_lt_fsMax (by omega)) ?_
  intro pc rb rSvc hAl ⟨hfd, hfdLt, hkind, hwhence, hnn, hlt⟩ hx8 hx0 hx1 hx2
  rw [← hx1]
  exact Reaches.step_sys_lseek_cur_or_dir (onExit := onExit) (pc := pc) (rb := rSvc)
    (fd := fd) (desc := desc)
    hAl hx8 (by rw [hx0, zeroExtend_truncate_sxtw]; exact hfd) hfdLt hkind
    (by rw [hx2, sxtw_truncate32_eq]; exact hwhence) (by rw [hx1]; exact hnn) (by rw [hx1]; exact hlt)

theorem lseek_cur_or_dir_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekPlacement pl) :
    AbiCallOk onExit (pl.symAddr "lseek") (lseekCtx pl) (lseekCurOrDirSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_cur_or_dir_atom_ok fd desc hpl.1)

theorem lseek_cur_or_dir_internal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry) (hpl : LseekInternalPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__lseek") (lseekCtx pl) (lseekCurOrDirSpec fd desc) :=
  AbiCallOk.of_sym_eq hpl.2 (lseek_cur_or_dir_atom_ok fd desc hpl.1)

end -- public section

end VerifiedLibraries.MuslRust.Interactive
