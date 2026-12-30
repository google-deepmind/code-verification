/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.SyscallRetFastDecomp
import VerifiedLibraries.MuslRust.Generated.SyscallRetFullDecomp

/-!
# MuslRust `__syscall_ret` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet`)

Verifies GCC-compiled `syscall_retAtom` (`__syscall_ret`, `32`-byte stack frame) via ProofLib V5
(`MidProg`, `NoTpidr`) against both:
1. `syscallRetOkSpec`: non-error path (`rb.x0 < syscallErrThreshold`), requiring `0` callees and
   no `ErrnoOwn` resource.
2. `syscallRetSpec`: general contract across both non-error (`rb.x0 < syscallErrThreshold`) and
   negative-errno (`¬ rb.x0 < syscallErrThreshold`) returns, updating thread-local `ErrnoOwn` via
   `___errno_location` and returning `-1#64` on error.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SyscallRetFastDecomp
open VerifiedLibraries.MuslRust.Generated.SyscallRetFullDecomp

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem syscallRet_hi_cond_iff (r : BitVec 64) :
    (evalOvfPred .addU .w64 r 0x1000#64 &&
      evalCmpPred .ne .w64 (r + 0x1000#64) 0#64) = true ↔
      ¬ r < syscallErrThreshold := by
  simp only [evalOvfPred, evalCmpPred, syscallErrThreshold,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨hovf, hne⟩ hlt
    have hr := r.isLt
    have hlt_nat : r.toNat < (0xfffffffffffff001#64 : BitVec 64).toNat := hlt
    have hsum_ne : (r + 0x1000#64).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq h0)
    rw [BitVec.toNat_add] at hsum_ne
    change 2 ^ 64 ≤ r.toNat + 4096 at hovf
    change r.toNat < 18446744073709547521 at hlt_nat
    change (r.toNat + 4096) % 2 ^ 64 ≠ 0 at hsum_ne
    omega
  · intro hnlt
    have hr := r.isLt
    have hge : 18446744073709547521 ≤ r.toNat := by
      have : ¬ r.toNat < (0xfffffffffffff001#64 : BitVec 64).toNat := hnlt
      change ¬ r.toNat < 18446744073709547521 at this
      omega
    refine ⟨by change 2 ^ 64 ≤ r.toNat + 4096; omega, ?_⟩
    intro heq
    have h0 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add] at h0
    change (r.toNat + 4096) % 2 ^ 64 = 0 at h0
    omega

private theorem syscallRet_hi_cond_false_iff (r : BitVec 64) :
    (evalOvfPred .addU .w64 r 0x1000#64 &&
      evalCmpPred .ne .w64 (r + 0x1000#64) 0#64) = false ↔
      r < syscallErrThreshold := by
  rw [← Bool.not_eq_true, syscallRet_hi_cond_iff]
  exact Classical.not_not

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

private def syscallRetFastV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r] ∧ r < syscallErrThreshold⌝
  post := fun args rets => ⌜rets = args⌝

private def syscallRetFastEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr syscall_retAtom.id) syscallRetFast_ccTable

private def syscallRetFastProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := syscallRetFast_l2, cc := 0 }

private theorem wp_syscallRetFast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (args : List Val) :
    syscallRetFastV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased syscallRetFastProg (syscallRetFastEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 0 0 args (syscallRetFastV4Spec.post args) := by
  dsimp only [syscallRetFastV4Spec]
  refine pure_elim fun ⟨r, hargs, hlt⟩ => ?_
  subst hargs
  prog_inline
  intro ab _
  prog_steps_block
  split
  · rename_i htrue
    exact False.elim ((syscallRet_hi_cond_iff r).mp (by simpa [evalOvfPred, evalCmpPred] using htrue) hlt)
  · prog_steps
    exact pure_intro rfl

public section

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < syscallErrThreshold`, `32` B stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  have hVenLive : CodeAtomLoaded syscall_retAtom pl ⊢
      AtomLiveVeneersLoaded syscall_retAtom syscallRetFast_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      simp only [syscall_retAtom, List.mem_singleton] at hr
      subst hr
      simp [isLiveAtomOffset, syscallRetFast_hints] at hLive)
  have hNoTls : fnUsesTlsBase syscallRetFast_l1 = false := by decide
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (ext := syscallRetFastEnvCtx pl) (stackOf := fun _ => 32) (sym := 0) (ccId := 0)
    (spec := syscallRetFastV4Spec)
    (fun _ _ _ _ _ hCall => nomatch hCall)
    rfl (by change some (CallSig.c 1 1 32 .sysv) = some _; rfl)
    (fun envCtx _ _ _ _ =>
      Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := syscallRetFast_l2) (fnLo := syscallRetFast_l1)
        (hPers := (inferInstance : SepPersistent (CodeAtomLoaded syscall_retAtom pl)))
        rfl (Entails.refl _)
        (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased (CodeAtomLoaded syscall_retAtom pl)
          (inferInstance : SepPersistent (CodeAtomLoaded syscall_retAtom pl)) syscallRetFast_l1
          ProofLib.V4.L2.L2Hints.default
          (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch (CodeAtomLoaded syscall_retAtom pl))
          (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
        (arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit syscall_retAtom pl
          (CodeAtomLoaded syscall_retAtom pl)
          syscallRetFast_ccTable syscallRetFast_cc syscallRetFast_hints syscallRetFast_l1
          envCtx rfl (fun _ h => h) hNoTls (Entails.refl _) hVenLive syscallRetFast_atom_ok
          (fun _ _ _ _ h => nomatch h)))
    (wp_syscallRetFast onExit pl)
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ ?_ hOk
  · intro rb
    change ⌜rb.x0 < syscallErrThreshold⌝ ⊢
      ⌜∃ r : BitVec 64, [Val.int .w64 rb.x0] = [.int .w64 r] ∧ r < syscallErrThreshold⌝
    exact pure_elim fun hlt => pure_intro ⟨rb.x0, rfl, hlt⟩
  · intro rb rb'
    change ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]⌝ ⊢ ⌜rb'.x0 = rb.x0⌝
    exact pure_elim fun h => pure_intro (by simpa using h)

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]
  exact syscall_ret_ok_fast onExit pl

end -- public section

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

private def errnoCallV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets => tpidrOwn .discarded tp ∗ ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝

private def syscallRetFullEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.symAddr "___errno_location"
    else if s = 1 then pl.atomAddr syscall_retAtom.id
    else 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ ∃ tp : BitVec 64, spec = errnoCallV4Spec tp
  callsInd := fun _ _ _ => False
  callConvs := syscallRetFull_ccTable

private def syscallRetFullProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := syscallRetFull_l2, cc := 0 }

private def syscallRetFullV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r]⌝ ∗ ErrnoOwn
  post := fun args rets =>
    match args with
    | [.int .w64 r] =>
      ErrnoOwn ∗ ⌜rets = [.int .w64 (if r < syscallErrThreshold then r else -1#64)]⌝
    | _ => ⌜False⌝

private theorem wp_syscallRetFull (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (args : List Val) :
    syscallRetFullV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased syscallRetFullProg (syscallRetFullEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 1 0 args (syscallRetFullV4Spec.post args) := by
  dsimp only [syscallRetFullV4Spec]
  refine pure_sepConj_elim_left fun ⟨r, hargs⟩ => ?_
  subst hargs
  unfold ErrnoOwn
  refine sepExists_elim fun tp' => sepExists_elim fun errnoVal => ?_
  prog_inline
  intro ab _
  prog_steps_block
  split
  · rename_i hhi
    have hnlt : ¬ r < syscallErrThreshold :=
      (syscallRet_hi_cond_iff r).mp (by simpa [evalOvfPred, evalCmpPred] using hhi)
    prog_enter
    refine wpProgOps_call_ext (A := arm64V4Arch) (P := syscallRetFullProg)
      (ext := syscallRetFullEnvCtx pl) (spec := errnoCallV4Spec tp')
      (F := ptsToU32 (tp' - 0xa4#64) .full errnoVal)
      rfl ⟨rfl, rfl, tp', rfl⟩ (Entails.refl _) fun rets => ?_
    dsimp only [errnoCallV4Spec]
    refine Entails.trans (by sep_perm :
        ((tpidrOwn .discarded tp' ∗ ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝) ∗
          ptsToU32 (tp' - 0xa4#64) .full errnoVal) ⊢
        ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝ ∗
          (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ tpidrOwn .discarded tp')) ?_
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    prog_steps
    rw [ptsTo_encodeLE_w32]
    simp only [hnlt, ↓reduceIte]
    refine Entails.trans (by sep_perm :
        (ptsToU32 (tp' - 0xa4#64) .full (0#32 - BitVec.truncate 32 r) ∗ tpidrOwn .discarded tp') ⊢
        (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full (0#32 - BitVec.truncate 32 r)) ∗ emp) ?_
    exact sepConj_mono (errnoOwn_intro tp' _) (pure_intro rfl)
  · rename_i hhi
    have hlt : r < syscallErrThreshold :=
      (syscallRet_hi_cond_false_iff r).mp (by
        have hf : (evalOvfPred .addU .w64 r 0x1000#64 &&
            evalCmpPred .ne .w64 (r + 0x1000#64) 0#64) ≠ true := by
          simpa [evalOvfPred, evalCmpPred] using hhi
        exact Bool.eq_false_iff.mpr hf)
    prog_steps
    simp only [hlt, ↓reduceIte]
    refine Entails.trans (by sep_perm :
        (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ⊢
        (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗ emp) ?_
    exact sepConj_mono (errnoOwn_intro tp' errnoVal) (pure_intro trivial)

public section

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  let ctx := CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_retAtom pl := by
    refine Entails.trans (by sep_cancel : _ ⊢ emp) ?_
    refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
    have h24 : r.offset = 0x24 := by
      revert r hr; decide
    rw [h24]; exact hven_errno
  have hExt : ∀ s cId c sig sp,
      (syscallRetFullEnvCtx pl).calls s cId sp →
      (syscallRetFullEnvCtx pl).callConvs.lookup cId = some c →
      callConvToCallSig? c (if s = 0 then 0 else 32) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit ((syscallRetFullEnvCtx pl).symAddr s) (V4CallSpec.toCallSpec sig sp) := by
    intro s cId c sig sp ⟨hs, hccId, tp, hsp⟩ hLookup hSig
    subst hs hccId hsp
    change some (aapcs64CallConv 0 1 0 0 false) = some c at hLookup; cases hLookup
    change callConvToCallSig? (aapcs64CallConv 0 1 0 0 false) 0 .sysv = some sig at hSig
    have hSig0 : callConvToCallSig? (aapcs64CallConv 0 1 0 0 false) 0 .sysv =
        some (CallSig.c 0 1 0 .sysv) := rfl
    rw [hSig0] at hSig; cases hSig
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location") _
    exact Entails.trans (sepConj_elim_right _ _)
      (fnSpecAt_of_abiCallOk_v4 hSig0 rfl (Nat.le_refl 0)
        (fun _ => Entails.refl _)
        (fun _ rb' => by
          change (tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝) ⊢
            (tpidrOwn .discarded tp ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (tp - 0xa4#64)]⌝)
          exact sepConj_mono_right _ (pure_elim fun hx0 => pure_intro (by rw [hx0])))
        (errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno))
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (ext := syscallRetFullEnvCtx pl) (stackOf := fun s => if s = 0 then 0 else 32)
    (sym := 1) (ccId := 0) (spec := syscallRetFullV4Spec)
    hExt rfl (by change some (CallSig.c 1 1 32 .sysv) = some _; rfl)
    (fun envCtx hSym _ _ hCalls =>
      syscallRetFull_lowerSound onExit pl ctx envCtx (sepConj_elim_left _ _) hVen
        (fun desc calleeCc sig spec hMem hCc hSig hcall => by
          simp only [syscallRetFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          have hFn := hCalls 0 1 calleeCc sig spec hCc hSig hcall
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, hSym, syscallRetFullEnvCtx, ↓reduceIte] using hFn))
    (wp_syscallRetFull onExit pl)
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ ?_ hOk
  · intro rb
    change ErrnoOwn ⊢ (⌜∃ r : BitVec 64, [Val.int .w64 rb.x0] = [.int .w64 r]⌝ ∗ ErrnoOwn)
    exact pure_sepConj_intro_left ⟨rb.x0, rfl⟩ (Entails.refl _)
  · intro rb rb'
    change (ErrnoOwn ∗
        ⌜[Val.int .w64 rb'.x0] =
          [Val.int .w64 (if rb.x0 < syscallErrThreshold then rb.x0 else -1#64)]⌝) ⊢
      (ErrnoOwn ∗ ⌜rb'.x0 = if rb.x0 < syscallErrThreshold then rb.x0 else -1#64⌝)
    exact sepConj_mono_right _ (pure_elim fun h => pure_intro (by simpa using h))

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]
  exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end -- public section

end VerifiedLibraries.MuslRust
