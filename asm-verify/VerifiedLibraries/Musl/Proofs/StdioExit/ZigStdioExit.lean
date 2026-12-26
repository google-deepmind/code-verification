/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Exit
public import VerifiedLibraries.Musl.Proofs.StdioExit.Defs
public import VerifiedLibraries.Musl.Proofs.StdioExit.ZigAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import VerifiedLibraries.Musl.Proofs.UnderExit
import VerifiedLibraries.Musl.Generated.StdioExitZigOflLockV4
import VerifiedLibraries.Musl.Generated.StdioExitZigCloseFileV4
import VerifiedLibraries.Musl.Generated.StdioExitZigStdioExitV4

/-!
# ProofLib V5 Zig 0.17.1 Musl `__ofl_lock`, `close_file`, `__stdio_exit`, & `exit` Proofs
(`VerifiedLibraries.Musl.Proofs.StdioExit.ZigStdioExit`)

Layout-generic ProofLib V5 (`MidProg`) proofs for Zig 0.17.1-compiled musl 1.2.5 stdio shutdown
templates (`matchesCodeAtomTemplate` transport, zero `Generated` public imports):
1. `__ofl_lock` (`zigOflLockCanon`, `9` insns, `stackNeed = 16`).
2. `close_file` (`zigCloseFileCanon`, `30` insns): `null`, `untouched`, and `f->seek` tail-call
   (`closeFileSeekSpec`) contracts from a single V5 certificate with dead `__lockfile`/`f->write`.
3. `__stdio_exit` (`zigStdioExitCanon`, `24` insns): generic per-stream `stdioExitGenericSpec`
   plus turnkey `stdioExitUntouchedSpec` corollary and generic `zig_exit_sym_ok` combining
   `VerifiedLibraries.Musl.exitAtom` with arbitrary `__funcs_on_exit` / `__libc_exit_fini` /
   `__stdio_exit` contracts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.StdioExit

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.StdioExitZigOflLockV4
open VerifiedLibraries.Musl.Generated.StdioExitZigCloseFileV4
open VerifiedLibraries.Musl.Generated.StdioExitZigStdioExitV4

/-! ## 1. Private Helpers -/

private theorem readSlice_sub {bs : List (BitVec 8)} {off len subOff subLen : Nat}
    (hsub : subOff + subLen ≤ len) :
    AtomSep.Pure.readSlice bs (off + subOff) subLen =
      AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off len) subOff subLen := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem word32_readSlice_eq (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0 = word32OfBytesLE bs off := by
  unfold AtomSep.Pure.readSlice word32OfBytesLE
  simp [List.getD, List.getElem?_drop]

private theorem word64_readSlice_eq (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  unfold AtomSep.Pure.readSlice word64OfBytesLE word32OfBytesLE
  simp [List.getD, List.getElem?_drop]

private theorem decodeLE_w32_take_drop (bs : List (BitVec 8)) (off : Nat) :
    Val.decodeLE .w32 (List.take 4 (List.drop off bs)) = .int .w32 (word32OfBytesLE bs off) := by
  change Val.decodeLE .w32 (AtomSep.Pure.readSlice bs off 4) = .int .w32 (word32OfBytesLE bs off)
  simp only [Val.decodeLE, word32_readSlice_eq]

private theorem decodeLE_w64_take_drop (bs : List (BitVec 8)) (off : Nat) :
    Val.decodeLE .w64 (List.take 8 (List.drop off bs)) = .int .w64 (word64OfBytesLE bs off) := by
  change Val.decodeLE .w64 (AtomSep.Pure.readSlice bs off 8) = .int .w64 (word64OfBytesLE bs off)
  simp only [Val.decodeLE, word64_readSlice_eq]

private theorem as32_decodeLE_w32 (bs : List (BitVec 8)) (off : Nat) :
    Val.asInt .w32 (Val.decodeLE .w32 (List.take 4 (List.drop off bs))) =
      word32OfBytesLE bs off := by
  rw [decodeLE_w32_take_drop]; rfl

private theorem as64_decodeLE_w64 (bs : List (BitVec 8)) (off : Nat) :
    Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop off bs))) =
      word64OfBytesLE bs off := by
  rw [decodeLE_w64_take_drop]; rfl

private theorem matchGpr0_elim {P : List (BitVec 64) → SepProp} {Q : SepProp}
    {args : List Val} (h : args = [] → P [] ⊢ Q) :
    matchGprList 0 args P ⊢ Q := by
  cases args with
  | nil => exact h rfl
  | cons _ _ => exact pure_elim False.elim

private theorem matchGpr1_elim {P : List (BitVec 64) → SepProp} {Q : SepProp}
    {args : List Val} (h : ∀ x0 : BitVec 64, args = [.int .w64 x0] → P [x0] ⊢ Q) :
    matchGprList 1 args P ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons v0 rest =>
    cases v0 with
    | int w x0 =>
      cases w with
      | w64 =>
        cases rest with
        | nil => exact h x0 rfl
        | cons _ _ => exact pure_elim False.elim
      | w8 | w16 | w32 => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

private theorem bv32_zext64_msb_bit (w : BitVec 32) :
    ((BitVec.zeroExtend 64 w &&& 2147483648#64) != 0#64) = w.msb := by
  cases h : w.msb
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        show (31 : Nat) < 64 by decide, decide_true, Bool.true_and]
      rw [BitVec.msb_eq_getLsbD_last] at h
      have h' : w.getLsbD 31 = false := h
      rw [h']; rfl
    · have hm : (2147483648#64 : BitVec 64).getLsbD i = false := by
        have hall : ∀ k : Fin 64, k.val ≠ 31 → (2147483648#64 : BitVec 64).getLsbD k.val = false := by decide
        exact hall ⟨i, hi⟩ h31
      simp [hm]
  · simp only [bne_iff_ne, ne_eq]
    intro heq
    have h31 := congrArg (fun x => x.getLsbD 31) heq
    have hm : (2147483648#64 : BitVec 64).getLsbD 31 = true := by decide
    simp only [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (31 : Nat) < 64 by decide,
      decide_true, Bool.true_and] at h31
    rw [BitVec.msb_eq_getLsbD_last] at h
    have h' : w.getLsbD 31 = true := h
    rw [h'] at h31; exact Bool.noConfusion h31

private theorem truncate32_zeroExtend64_truncate32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

private theorem abiCallOk_wrap_arg0 {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} {stackLim : Nat} {ptr : BitVec 64} {Qpre Qpost R : SepProp}
    (hs : spec.stackNeed ≤ stackLim)
    (hOk : AbiCallOk onExit addr ctx spec)
    (hpre : ∀ rb_i, rb_i.x0 = ptr → Qpre ⊢ spec.pre rb_i ∗ R)
    (hpost : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (spec.post rb_i rb_o ∗ R) ⊢ Qpost) :
    AbiCallOk onExit addr ctx
      { stackNeed := stackLim
        pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ Qpre
        post := fun _ _ => Qpost } := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only []
  refine Reaches.assert_pure (φ := rb.x0 = ptr) (by sep_cancel) fun hx0 => ?_
  have hFrame := Reaches.frame (R := R) (hOk rb cap hsp (Nat.le_trans hs hcap))
  refine Reaches.conseq ?_ (fun pc' => ?_) hFrame
  · refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Qpre) (by sep_cancel) ?_
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb hx0)))) ?_
    sep_perm
  · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hcs => ?_)
    refine pure_sepConj_intro_left hcs ?_
    refine Entails.trans
      (Q := regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec.post rb rb' ∗ R)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs))

private theorem zigCloseFile_no_live_veneers (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded zigCloseFileCanonAtom zigCloseFile_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_
  have hnone : ∀ r ∈ zigCloseFileCanonAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset zigCloseFile_hints r.offset → False := by
    unfold isLiveAtomOffset; decide
  exact False.elim (hnone r hr hk hl)

private theorem zigCloseFile_lowerSound_max {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom pl)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ zigCloseFile_hints.indCalls →
      zigCloseFile_ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then zigCloseFile_hints.frameSize + maxCalleeStack
                    else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr zigCloseFileCanonAtom.id) ctx envCtx
      zigCloseFile_cc (zigCloseFile_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout zigCloseFile_hints.frameSize zigCloseFile_hints.chunks)
      zigCloseFile_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hVen : ctx ⊢ AtomLiveVeneersLoaded zigCloseFileCanonAtom zigCloseFile_hints pl :=
    Entails.trans (affine_elim _) (zigCloseFile_no_live_veneers pl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit zigCloseFileCanonAtom
    pl ctx zigCloseFile_ccTable zigCloseFile_cc zigCloseFile_hints zigCloseFile_l1 envCtx
    maxCalleeStack (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen
    zigCloseFile_atom_ok
    (fun _ hd => by simp [zigCloseFile_hints] at hd)
    (fun _ _ _ _ hd => by simp [zigCloseFile_hints] at hd)
    (hDataRefs := fun _ hd => by simp [zigCloseFile_hints] at hd)
    (hIndStackLe := fun _ hd => by simp [zigCloseFile_hints] at hd)
    (hCallsInd := fun _ _ _ _ _ hd => by simp [zigCloseFile_hints] at hd)
    (hIndCalls := hIndCalls)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers zigCloseFile_l2 zigCloseFile_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers
      zigCloseFile_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  have hAllocEq : zigCloseFile_l2.allocas = zigCloseFile_l1.allocas := by
    rw [zigCloseFile_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAllocEq (Entails.refl _) hRef hL1

/-! ## 2. Zig `__ofl_lock` (`zigOflLockCanon`, `9` insns, `stackNeed = 16`) -/

private theorem zig_ofl_lock_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac}
    (hcode : ctx ⊢ CodeAtomLoaded zigOflLockCanonAtom pl)
    (hven_lock : pl.veneerAt zigOflLockCanonAtom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc)) :
    AbiCallOk onExit (pl.atomAddr zigOflLockCanonAtom.id) ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc (pl.atomAddr zigOflHeadAtomId)) := by
  let lockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
  let oflV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 0 1
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ rs => match rs with
        | [r0] => ⌜r0 = pl.atomAddr zigOflHeadAtomId⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr zigOflLockVarAtomId
    else if s == 1 then pl.symAddr "__lock"
    else if s == 2 then pl.atomAddr zigOflHeadAtomId
    else if s == 10 then pl.atomAddr zigOflLockCanonAtom.id
    else 0#64
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigOflLock_ccTable
  let ext : Arm64EnvCtx := baseEnv.withCall 1 1 lockV4
  let stackOf : SymId → Nat := fun s => if s == 10 then 16 else 0
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      (arm64ExtSound_empty symAddr zigOflLock_ccTable stackOf)
      rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      hlock
  have hVen : ctx ⊢ AtomVeneersLoaded zigOflLockCanonAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ zigOflLockCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x10 := by decide
    rw [hall r hr hk]; exact hven_lock
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := zigOflLock_l2, cc := 0,
        abPred := FrameChunksAbLayout zigOflLock_hints.frameSize zigOflLock_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym _ hCc hCalls =>
        zigOflLock_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0) hcode hVen
          (fun _ _ => Nat.le_refl 0)
          (fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [zigOflLock_hints, List.mem_singleton] at hMem
            subst hMem
            refine ⟨rfl, ?_⟩
            have hRes := hCalls 1 1 calleeCc sig spec hCc' hSig hCall
            have hSym1 : ext.symAddr 1 = pl.symAddr "__lock" := rfl
            rw [hSym1] at hRes
            simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
              BitVec.add_zero] using hRes)
          (fun desc hMem => by
            simp only [zigOflLock_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp)))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := oflV4)
    hLinked rfl rfl (fun args => by
      dsimp only [oflV4, mkV4GprSpec]
      refine matchGpr0_elim fun hargs => ?_
      subst hargs
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! => _
      prog_steps
      dsimp only [matchGprList]
      refine Entails.trans (by sep_cancel : ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗ emp ⊢
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]) ?_
      refine pure_sepConj_intro_left rfl (Entails.refl _))
  exact AbiCallOk.conseq (Nat.le_refl 16)
    (fun _ => Entails.refl _)
    (fun _ rb' => by dsimp only [oflV4, mkV4GprSpec, matchGprList, oflLockSpec]; exact Entails.refl _)
    hAbi

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for Zig 0.17.1 musl `__ofl_lock`. -/
theorem zig_ofl_lock_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hMatch : matchesCodeAtomTemplate idMap zigOflLockCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc (pl.atomAddr (idMap zigOflHeadAtomId))) := by
  have hId : idMap zigOflLockCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded zigOflLockCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := zig_ofl_lock_canon_ok (pl := remapAtomPlacement idMap pl) hRemapCode
    (by simp [remapAtomPlacement, hId, hven_lock]) hlock
  simpa only [remapAtomPlacement, hId] using hRes

/-- Canonical-atom ProofLib V5 proof for Zig 0.17.1 musl `__ofl_lock`. -/
theorem zig_ofl_lock_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac}
    (hcode : ctx ⊢ CodeAtomLoaded zigOflLockCanon pl)
    (hven_lock : pl.veneerAt zigOflLockCanon.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc)) :
    AbiCallOk onExit (pl.atomAddr zigOflLockCanon.id) ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc (pl.atomAddr zigOflHeadAtomId)) :=
  zig_ofl_lock_canon_ok hcode hven_lock hlock

/-- Symbol-address ProofLib V5 proof for Zig 0.17.1 musl `__ofl_lock`. -/
theorem zig_ofl_lock_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__ofl_lock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hMatch : matchesCodeAtomTemplate idMap zigOflLockCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc (pl.atomAddr (idMap zigOflHeadAtomId))) := by
  rw [hsym]
  exact zig_ofl_lock_codeAtom_ok hcode hven_lock hlock hMatch

/-- Persistent-`ctx` symbol-address corollary for Zig 0.17.1 musl `__ofl_lock`. -/
theorem zig_ofl_lock_ctx_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__ofl_lock" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnl : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hven_lock : pl.veneerAt atom.id 0x10 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hMatch : matchesCodeAtomTemplate idMap zigOflLockCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockCtxSpec (pl.atomAddr (idMap zigOflHeadAtomId))) := by
  have h1 := zig_ofl_lock_sym_ok hsym hcode hven_lock hlock hMatch
  have h2 : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      { stackNeed := 16
        pre := fun _ => ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ emp
        post := fun _ rb' =>
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          ⌜rb'.x0 = pl.atomAddr (idMap zigOflHeadAtomId)⌝ } :=
    AbiCallOk.conseq (Nat.le_refl 16)
      (fun _ => by dsimp only [oflLockSpec]; sep_perm)
      (fun _ rb' => by dsimp only [oflLockSpec]; sep_perm) h1
  exact abiCallOk_absorb_pers_pre hnl h2

end

/-! ## 3. Zig `close_file` (`zigCloseFileCanon`, `30` insns): Null, Untouched, & Seek -/

private theorem zig_close_file_null_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanonAtom.id) ctx (closeFileNullSpec 32) := by
  let cfV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 1 0
      (fun xs => match xs with | [x0] => ⌜x0 = 0#64⌝ | _ => ⌜False⌝)
      (fun _ _ => emp)
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr zigCloseFileCanonAtom.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigCloseFile_ccTable
  let stackOf : SymId → Nat := fun _ => 32
  let prog : MidProg :=
    MidProg.add MidProg.empty 0
      { fn := zigCloseFile_l2, cc := 0,
        abPred := FrameChunksAbLayout zigCloseFile_hints.frameSize zigCloseFile_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty (arm64ExtSound_empty symAddr zigCloseFile_ccTable stackOf)).add rfl
      (fun envCtx _ hInd _ _ =>
        zigCloseFile_lowerSound_max pl ctx envCtx 0 hcode
          (fun _ _ _ _ _ _ hci => by simp [hInd, Arm64EnvCtx.empty] at hci))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 0) (ccId := 0) (tp := 0#64) (spec := cfV4)
    hLinked rfl rfl (fun args => by
      dsimp only [cfV4, mkV4GprSpec]
      refine matchGpr1_elim fun x0 hargs => ?_
      subst hargs
      dsimp only []
      refine pure_elim fun hx0 => ?_
      subst hx0
      prog_inline
      intro ab _
      prog_steps
      dsimp only [matchGprList]
      exact Entails.refl _)
  exact AbiCallOk.conseq (Nat.le_refl 32)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

private theorem zig_close_file_untouched_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanonAtom.id) ctx
      (closeFileUntouchedSpec fPtr dq fileBs) := by
  let cfV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 = fPtr ∧ fPtr ≠ 0#64 ∧ UntouchedFileBytes fileBs⌝ ∗ ptsTo fPtr dq fileBs
        | _ => ⌜False⌝)
      (fun _ _ => ptsTo fPtr dq fileBs)
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr zigCloseFileCanonAtom.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigCloseFile_ccTable
  let stackOf : SymId → Nat := fun _ => 32
  let prog : MidProg :=
    MidProg.add MidProg.empty 0
      { fn := zigCloseFile_l2, cc := 0,
        abPred := FrameChunksAbLayout zigCloseFile_hints.frameSize zigCloseFile_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty (arm64ExtSound_empty symAddr zigCloseFile_ccTable stackOf)).add rfl
      (fun envCtx _ hInd _ _ =>
        zigCloseFile_lowerSound_max pl ctx envCtx 0 hcode
          (fun _ _ _ _ _ _ hci => by simp [hInd, Arm64EnvCtx.empty] at hci))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 0) (ccId := 0) (tp := 0#64) (spec := cfV4)
    hLinked rfl rfl (fun args => by
      dsimp only [cfV4, mkV4GprSpec]
      refine matchGpr1_elim fun x0 hargs => ?_
      subst hargs
      dsimp only []
      refine pure_sepConj_elim_left fun ⟨hx0, hfne, ⟨hlen, hr08, hr28, hr38, hr8c⟩⟩ => ?_
      subst hx0
      have hr08_lo : AtomSep.Pure.readSlice fileBs 8 8 = List.replicate 8 0#8 := by
        have := readSlice_sub (bs := fileBs) (off := 8) (len := 16) (subOff := 0) (subLen := 8)
          (by omega)
        rw [hr08] at this; simpa [AtomSep.Pure.readSlice] using this
      have hr08_hi : AtomSep.Pure.readSlice fileBs 16 8 = List.replicate 8 0#8 := by
        have := readSlice_sub (bs := fileBs) (off := 8) (len := 16) (subOff := 8) (subLen := 8)
          (by omega)
        rw [hr08] at this; simpa [AtomSep.Pure.readSlice] using this
      have h8c : word32OfBytesLE fileBs 140 = 0xffffffff#32 := by
        rw [← word32_readSlice_eq fileBs 140, hr8c]; decide
      have h28 : word64OfBytesLE fileBs 40 = 0#64 := by
        rw [← word64_readSlice_eq fileBs 40, hr28]; decide
      have h38 : word64OfBytesLE fileBs 56 = 0#64 := by
        rw [← word64_readSlice_eq fileBs 56, hr38]; decide
      have h08 : word64OfBytesLE fileBs 8 = 0#64 := by
        rw [← word64_readSlice_eq fileBs 8, hr08_lo]; decide
      have h10 : word64OfBytesLE fileBs 16 = 0#64 := by
        rw [← word64_readSlice_eq fileBs 16, hr08_hi]; decide
      have hmsb : (0xffffffff#32 : BitVec 32).msb = true := rfl
      prog_inline
      intro ab _
      prog_steps
      prog_branch
      prog_steps
      change _ ⊢ if ((BitVec.zeroExtend 64 (Val.asInt .w32 (Val.decodeLE .w32 (List.take 4 (List.drop 140 fileBs)))) &&& 2147483648#64) != 0#64) = true then _ else _
      rw [as32_decodeLE_w32, h8c, bv32_zext64_msb_bit, hmsb]; simp only [↓reduceIte]
      prog_steps
      change _ ⊢ if (Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 40 fileBs))) == Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 56 fileBs)))) = true then _ else _
      rw [as64_decodeLE_w64, as64_decodeLE_w64, h28, h38, beq_self_eq_true]; simp only [↓reduceIte]
      prog_steps
      change _ ⊢ if (Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 8 fileBs))) == Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 16 fileBs)))) = true then _ else _
      rw [as64_decodeLE_w64, as64_decodeLE_w64, h08, h10, beq_self_eq_true]; simp only [↓reduceIte]
      prog_steps
      dsimp only [matchGprList]
      exact Entails.refl _)
  exact AbiCallOk.conseq (Nat.le_refl 32)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

private theorem zig_close_file_seek_core {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    {lockW : BitVec 32} {wpos wbase rpos rend seekTarget : BitVec 64}
    {seekStack : Nat} {seekPreP seekPostP : SepProp}
    (hWords : word32OfBytesLE fileBs 0x8c = lockW ∧
      word64OfBytesLE fileBs 0x28 = wpos ∧ word64OfBytesLE fileBs 0x38 = wbase ∧
      word64OfBytesLE fileBs 0x08 = rpos ∧ word64OfBytesLE fileBs 0x10 = rend ∧
      word64OfBytesLE fileBs 0x50 = seekTarget)
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom pl)
    (hSeekFn : ctx ⊢ FnSpecAt onExit seekTarget
      (V4CallSpec.toCallSpec (CallSig.c 3 0 seekStack .sysv)
        (mkV4GprSpec 1 3 0
          (fun xs => match xs with
            | [x0, x1, x2] => ⌜x0 = fPtr ∧ x1 = rpos - rend ∧ x2 = 1#64⌝ ∗ seekPreP
            | _ => ⌜False⌝)
          (fun _ _ => seekPostP)))) :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanonAtom.id) ctx
      { stackNeed := Nat.max 32 seekStack
        pre := fun rb =>
          ⌜rb.x0 = fPtr ∧ fPtr ≠ 0#64 ∧ fileBs.length = 232 ∧
            lockW.msb = true ∧ wpos = wbase ∧ rpos ≠ rend⌝ ∗
          ptsTo fPtr dq fileBs ∗ seekPreP
        post := fun _ _ => ptsTo fPtr dq fileBs ∗ seekPostP } := by
  let seekV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 3 0
      (fun xs => match xs with
        | [x0, x1, x2] => ⌜x0 = fPtr ∧ x1 = rpos - rend ∧ x2 = 1#64⌝ ∗ seekPreP
        | _ => ⌜False⌝)
      (fun _ _ => seekPostP)
  let cfV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 1 0
      (fun xs => match xs with
        | [x0] =>
          ⌜x0 = fPtr ∧ fPtr ≠ 0#64 ∧ fileBs.length = 232 ∧
            lockW.msb = true ∧ wpos = wbase ∧ rpos ≠ rend⌝ ∗
          ptsTo fPtr dq fileBs ∗ seekPreP
        | _ => ⌜False⌝)
      (fun _ _ => ptsTo fPtr dq fileBs ∗ seekPostP)
  let maxCs : Nat := seekStack - 32
  have hStackEq : 32 + maxCs = Nat.max 32 seekStack := by
    simp only [maxCs, Nat.max_def]; split <;> omega
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr zigCloseFileCanonAtom.id
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigCloseFile_ccTable
  let ext : Arm64EnvCtx := baseEnv.withCallInd seekTarget 1 seekV4
  let stackOf : SymId → Nat := fun _ => 32 + maxCs
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr zigCloseFile_ccTable stackOf
  let prog : MidProg :=
    MidProg.add MidProg.empty 0
      { fn := zigCloseFile_l2, cc := 0,
        abPred := FrameChunksAbLayout zigCloseFile_hints.frameSize zigCloseFile_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx _ hInd _ _ =>
        zigCloseFile_lowerSound_max pl ctx envCtx maxCs hcode
          (fun desc calleeCc targetPc spec hMem hCc hci => by
            simp only [zigCloseFile_hints, List.mem_singleton] at hMem
            subst hMem
            rw [hInd] at hci
            rcases hci with ⟨rfl, _, rfl⟩ | hfalse
            · change some (aapcs64CallConv 3 0 0 0 false) = some calleeCc at hCc
              cases hCc
              refine ⟨seekStack, CallSig.c 3 0 seekStack .sysv, ?_, rfl, hSeekFn⟩
              change seekStack ≤ 32 + maxCs
              dsimp only [maxCs]; omega
            · simp [baseEnv, Arm64EnvCtx.empty] at hfalse))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 0) (ccId := 0) (tp := 0#64) (spec := cfV4)
    hLinked rfl rfl (fun args => by
      dsimp only [cfV4, mkV4GprSpec]
      refine matchGpr1_elim fun x0 hargs => ?_
      subst hargs
      dsimp only []
      refine pure_sepConj_elim_left fun ⟨hx0, hfne, hlen, hlock, hw_eq, hr_ne⟩ => ?_
      subst hx0
      prog_inline
      intro ab _
      prog_steps
      rw [beq_eq_false_iff_ne.mpr hfne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      change _ ⊢ if ((BitVec.zeroExtend 64 (Val.asInt .w32 (Val.decodeLE .w32 (List.take 4 (List.drop 140 fileBs)))) &&& 2147483648#64) != 0#64) = true then _ else _
      rw [as32_decodeLE_w32, hWords.1, bv32_zext64_msb_bit, hlock]; simp only [↓reduceIte]
      prog_steps
      change _ ⊢ if (Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 40 fileBs))) == Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 56 fileBs)))) = true then _ else _
      rw [as64_decodeLE_w64, as64_decodeLE_w64, hWords.2.1, hWords.2.2.1, hw_eq, beq_self_eq_true]
      simp only [↓reduceIte]
      prog_steps
      change _ ⊢ if (Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 8 fileBs))) == Val.asInt .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 16 fileBs)))) = true then _ else _
      rw [as64_decodeLE_w64, as64_decodeLE_w64, hWords.2.2.2.1, hWords.2.2.2.2.1,
        beq_eq_false_iff_ne.mpr hr_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      simp only [decodeLE_w64_take_drop, dite_true, hWords.2.2.2.1, hWords.2.2.2.2.1,
        hWords.2.2.2.2.2]
      prog_ind_call! => _
      dsimp only [matchGprList]
      sep_perm)
  exact hAbi.conseq (by change 32 + maxCs ≤ Nat.max 32 seekStack; rw [hStackEq]; exact Nat.le_refl _)
    (fun _ => by dsimp only [cfV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)
    (fun _ _ => by dsimp only [cfV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)

private theorem zig_close_file_seek_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)} {seekSpec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom pl)
    (hseek : AbiCallOk onExit (word64OfBytesLE fileBs 0x50) ctx seekSpec)
    (hpre_reg : ∀ rb1 rb2, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.pre rb1 = seekSpec.pre rb2)
    (hpost_reg : ∀ rb1 rb2 rb1' rb2', rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.post rb1 rb1' = seekSpec.post rb2 rb2') :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanonAtom.id) ctx
      (closeFileSeekSpec fPtr dq fileBs seekSpec) := by
  let d0 : MachineRegs := default
  let seekDiff : BitVec 64 := word64OfBytesLE fileBs 0x08 - word64OfBytesLE fileBs 0x10
  let seekTarget : BitVec 64 := word64OfBytesLE fileBs 0x50
  let seekPreP : SepProp :=
    seekSpec.pre { d0 with x0 := fPtr, x1 := seekDiff, x2 := 1#64 }
  let seekPostP : SepProp :=
    seekSpec.post { d0 with x0 := fPtr, x1 := seekDiff, x2 := 1#64 } d0
  let seekWrapSpec : AbiSpec :=
    { stackNeed := seekSpec.stackNeed
      pre := fun rb => ⌜rb.x0 = fPtr ∧ rb.x1 = seekDiff ∧ rb.x2 = 1#64⌝ ∗ seekPreP
      post := fun _ _ => seekPostP }
  have hSeekWrap : AbiCallOk onExit seekTarget ctx seekWrapSpec := by
    rw [AbiCallOk.def_iff] at hseek ⊢
    intro rb cap hsp hcap
    dsimp only [seekWrapSpec]
    refine Reaches.assert_pure (φ := rb.x0 = fPtr ∧ rb.x1 = seekDiff ∧ rb.x2 = 1#64)
      (by sep_cancel) fun ⟨h0, h1, h2⟩ => ?_
    refine Reaches.conseq ?_ (fun pc' => ?_) (hseek rb cap hsp hcap)
    · dsimp only [seekPreP]
      rw [hpre_reg { d0 with x0 := fPtr, x1 := seekDiff, x2 := 1#64 } rb
        h0.symm h1.symm h2.symm]
      sep_cancel
    · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [seekPostP]
      rw [hpost_reg rb { d0 with x0 := fPtr, x1 := seekDiff, x2 := 1#64 } rb' d0 h0 h1 h2]
      exact Entails.refl _
  have hSeekFn : ctx ⊢ FnSpecAt onExit seekTarget
      (V4CallSpec.toCallSpec (CallSig.c 3 0 seekSpec.stackNeed .sysv)
        (mkV4GprSpec 1 3 0
          (fun xs => match xs with
            | [x0, x1, x2] => ⌜x0 = fPtr ∧ x1 = seekDiff ∧ x2 = 1#64⌝ ∗ seekPreP
            | _ => ⌜False⌝)
          (fun _ _ => seekPostP))) :=
    FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 3) (nRets := 0) (abiSpec := seekWrapSpec)
      (preFn := fun xs => match xs with
        | [x0, x1, x2] => ⌜x0 = fPtr ∧ x1 = seekDiff ∧ x2 = 1#64⌝ ∗ seekPreP
        | _ => ⌜False⌝)
      (postFn := fun _ _ => seekPostP)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hSeekWrap
  have hCore := zig_close_file_seek_core (dq := dq)
    (lockW := word32OfBytesLE fileBs 0x8c)
    (wpos := word64OfBytesLE fileBs 0x28) (wbase := word64OfBytesLE fileBs 0x38)
    (rpos := word64OfBytesLE fileBs 0x08) (rend := word64OfBytesLE fileBs 0x10)
    (seekTarget := seekTarget) (seekStack := seekSpec.stackNeed)
    (seekPreP := seekPreP) (seekPostP := seekPostP)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcode hSeekFn
  refine AbiCallOk.conseq (Nat.le_refl (Nat.max 32 seekSpec.stackNeed))
    (fun rb => by
      dsimp only [closeFileSeekSpec, seekPreP, seekDiff]
      rw [hpre_reg { rb with x0 := fPtr, x1 := word64OfBytesLE fileBs 8 - word64OfBytesLE fileBs 16, x2 := 1#64 }
        { d0 with x0 := fPtr, x1 := word64OfBytesLE fileBs 8 - word64OfBytesLE fileBs 16, x2 := 1#64 }
        rfl rfl rfl]
      exact Entails.refl _)
    (fun rb rb' => by
      dsimp only [closeFileSeekSpec, seekPostP, seekDiff]
      rw [hpost_reg { d0 with x0 := fPtr, x1 := word64OfBytesLE fileBs 8 - word64OfBytesLE fileBs 16, x2 := 1#64 }
        { rb with x0 := fPtr, x1 := word64OfBytesLE fileBs 8 - word64OfBytesLE fileBs 16, x2 := 1#64 }
        d0 rb' rfl rfl rfl]
      exact Entails.refl _)
    hCore

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for Zig 0.17.1 musl `close_file(NULL)`. -/
theorem zig_close_file_null_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) zigCloseFileCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (closeFileNullSpec 32) := by
  have hRemapCode :
      ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom (remapAtomPlacement (fun _ => atom.id) pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  simpa only [remapAtomPlacement] using
    zig_close_file_null_canon_ok (onExit := onExit)
      (pl := remapAtomPlacement (fun _ => atom.id) pl) hRemapCode

/-- Canonical-atom ProofLib V5 proof for Zig 0.17.1 musl `close_file(NULL)`. -/
theorem zig_close_file_null_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanon pl) :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanon.id) ctx (closeFileNullSpec 32) :=
  zig_close_file_null_canon_ok hcode

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for Zig 0.17.1 musl `close_file` on an untouched `FILE`. -/
theorem zig_close_file_untouched_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {atom : CodeAtom} {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) zigCloseFileCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (closeFileUntouchedSpec fPtr dq fileBs) := by
  have hRemapCode :
      ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom (remapAtomPlacement (fun _ => atom.id) pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  simpa only [remapAtomPlacement] using
    zig_close_file_untouched_canon_ok (onExit := onExit)
      (pl := remapAtomPlacement (fun _ => atom.id) pl) (fPtr := fPtr) (dq := dq) (fileBs := fileBs)
      hRemapCode

/-- Canonical-atom ProofLib V5 proof for Zig 0.17.1 musl `close_file` on an untouched `FILE`. -/
theorem zig_close_file_untouched_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanon pl) :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanon.id) ctx
      (closeFileUntouchedSpec fPtr dq fileBs) :=
  zig_close_file_untouched_canon_ok hcode

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for Zig 0.17.1 musl `close_file` when `rpos ≠ rend`
    (tail-calling `f->seek(f, rpos - rend, SEEK_CUR)`). -/
theorem zig_close_file_seek_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {atom : CodeAtom} {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)}
    {seekSpec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hseek : AbiCallOk onExit (word64OfBytesLE fileBs 0x50) ctx seekSpec)
    (hpre_reg : ∀ rb1 rb2, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.pre rb1 = seekSpec.pre rb2)
    (hpost_reg : ∀ rb1 rb2 rb1' rb2', rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.post rb1 rb1' = seekSpec.post rb2 rb2')
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) zigCloseFileCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (closeFileSeekSpec fPtr dq fileBs seekSpec) := by
  have hRemapCode :
      ctx ⊢ CodeAtomLoaded zigCloseFileCanonAtom (remapAtomPlacement (fun _ => atom.id) pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  simpa only [remapAtomPlacement] using
    zig_close_file_seek_canon_ok (onExit := onExit)
      (pl := remapAtomPlacement (fun _ => atom.id) pl) hRemapCode hseek hpre_reg hpost_reg

/-- Canonical-atom ProofLib V5 proof for Zig 0.17.1 musl `close_file` when `rpos ≠ rend`. -/
theorem zig_close_file_seek_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fPtr : BitVec 64} {dq : Dfrac} {fileBs : List (BitVec 8)} {seekSpec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded zigCloseFileCanon pl)
    (hseek : AbiCallOk onExit (word64OfBytesLE fileBs 0x50) ctx seekSpec)
    (hpre_reg : ∀ rb1 rb2, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.pre rb1 = seekSpec.pre rb2)
    (hpost_reg : ∀ rb1 rb2 rb1' rb2', rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1.x2 = rb2.x2 →
      seekSpec.post rb1 rb1' = seekSpec.post rb2 rb2') :
    AbiCallOk onExit (pl.atomAddr zigCloseFileCanon.id) ctx
      (closeFileSeekSpec fPtr dq fileBs seekSpec) :=
  zig_close_file_seek_canon_ok hcode hseek hpre_reg hpost_reg

end

/-! ## 4. Zig `__stdio_exit` (`zigStdioExitCanon`, `24` insns) -/

private theorem zig_stdio_exit_generic_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {sClose : Nat} {specIn specOut specErr : AbiSpec}
    {Q0 Q1 Q2 Q3 R0 R1 R2 : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded zigStdioExitCanonAtom pl)
    (hven_ofl : pl.veneerAt zigStdioExitCanonAtom.id 0x0c = none)
    (hven_c2 : pl.veneerAt zigStdioExitCanonAtom.id 0x34 = none)
    (hven_c3 : pl.veneerAt zigStdioExitCanonAtom.id 0x44 = none)
    (hven_c4 : pl.veneerAt zigStdioExitCanonAtom.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hsIn : specIn.stackNeed ≤ sClose)
    (hsOut : specOut.stackNeed ≤ sClose)
    (hsErr : specErr.stackNeed ≤ Nat.max 16 sClose)
    (hIn : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specIn)
    (hOut : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specOut)
    (hErr : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specErr)
    (hpre0 : ∀ rb_i, rb_i.x0 = inPtr → Q0 ⊢ specIn.pre rb_i ∗ R0)
    (hpost0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specIn.post rb_i rb_o ∗ R0) ⊢ Q1)
    (hpre1 : ∀ rb_i, rb_i.x0 = outPtr → Q1 ⊢ specOut.pre rb_i ∗ R1)
    (hpost1 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specOut.post rb_i rb_o ∗ R1) ⊢ Q2)
    (hpre2 : ∀ rb_i, rb_i.x0 = errPtr → Q2 ⊢ specErr.pre rb_i ∗ R2)
    (hpost2 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specErr.post rb_i rb_o ∗ R2) ⊢ Q3) :
    AbiCallOk onExit (pl.atomAddr zigStdioExitCanonAtom.id) ctx
      (stdioExitGenericSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr sClose Q0 Q3) := by
  let maxCs : Nat := Nat.max 16 sClose
  let oflV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 0 1
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ rs => match rs with
        | [r0] => ⌜r0 = oflHeadAddr⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]
        | _ => ⌜False⌝)
  let mkCfV4 (ptr : BitVec 64) (Qp Qq : SepProp) : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with | [x0] => ⌜x0 = ptr⌝ ∗ Qp | _ => ⌜False⌝)
      (fun _ _ => Qq)
  let inV4 := mkCfV4 inPtr Q0 Q1
  let outV4 := mkCfV4 outPtr Q1 Q2
  let errV4 := mkCfV4 errPtr Q2 Q3
  let seV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 0 0
      (fun _ =>
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
        ptsToU64 oflHeadAddr dqOfl 0#64 ∗
        ptsToU64 (pl.symAddr "__stdin_used") dqStdin inPtr ∗
        ptsToU64 (pl.symAddr "__stdout_used") dqStdout outPtr ∗
        ptsToU64 (pl.symAddr "__stderr_used") dqStderr errPtr ∗ Q0)
      (fun _ _ =>
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
        ptsToU64 oflHeadAddr dqOfl 0#64 ∗
        ptsToU64 (pl.symAddr "__stdin_used") dqStdin inPtr ∗
        ptsToU64 (pl.symAddr "__stdout_used") dqStdout outPtr ∗
        ptsToU64 (pl.symAddr "__stderr_used") dqStderr errPtr ∗ Q3)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "__ofl_lock"
    else if s == 1 then pl.symAddr "__stdin_used"
    else if s == 2 then pl.atomAddr zigCloseFileAtomId
    else if s == 3 then pl.symAddr "__stdout_used"
    else if s == 4 then pl.symAddr "__stderr_used"
    else if s == 10 then pl.atomAddr zigStdioExitCanonAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 16
    else if s == 2 then maxCs
    else if s == 10 then 32 + maxCs
    else 0
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigStdioExit_ccTable
  let ext : Arm64EnvCtx :=
    (((baseEnv.withCall 0 1 oflV4).withCall 2 2 inV4).withCall 2 2 outV4).withCall 2 2 errV4
  have hInWrap := abiCallOk_wrap_arg0 (Nat.le_trans hsIn (Nat.le_max_right 16 sClose))
    hIn hpre0 hpost0
  have hOutWrap := abiCallOk_wrap_arg0 (Nat.le_trans hsOut (Nat.le_max_right 16 sClose))
    hOut hpre1 hpost1
  have hErrWrap := abiCallOk_wrap_arg0 hsErr hErr hpre2 hpost2
  have hExt0 : Arm64ExtSound onExit ctx (baseEnv.withCall 0 1 oflV4) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 1)
      (arm64ExtSound_empty symAddr zigStdioExit_ccTable stackOf)
      rfl (Nat.le_refl 16)
      (fun _ => Entails.refl _)
      (fun _ rb' => by dsimp only [oflLockSpec, aapcs64GprVals]; exact Entails.refl _)
      hofl
  have hExt1 : Arm64ExtSound onExit ctx ((baseEnv.withCall 0 1 oflV4).withCall 2 2 inV4) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0) hExt0 rfl (Nat.le_refl maxCs)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hInWrap
  have hExt2 : Arm64ExtSound onExit ctx
      (((baseEnv.withCall 0 1 oflV4).withCall 2 2 inV4).withCall 2 2 outV4) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0) hExt1 rfl (Nat.le_refl maxCs)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOutWrap
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0) hExt2 rfl (Nat.le_refl maxCs)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hErrWrap
  have hVen : ctx ⊢ AtomLiveVeneersLoaded zigStdioExitCanonAtom zigStdioExit_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_)
    have hall : ∀ r ∈ zigStdioExitCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset zigStdioExit_hints r.offset →
        r.offset = 0x0c ∨ r.offset = 0x34 ∨ r.offset = 0x44 ∨ r.offset = 0x5c := by
      unfold isLiveAtomOffset; decide
    rcases hall r hr hk hl with h | h | h | h <;> rw [h]
    · exact hven_ofl
    · exact hven_c2
    · exact hven_c3
    · exact hven_c4
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := zigStdioExit_l2, cc := 0,
        abPred := FrameChunksAbLayout zigStdioExit_hints.frameSize zigStdioExit_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym _ hCc hCalls =>
        zigStdioExit_lowerSoundWith_liveVeneers onExit pl ctx envCtx maxCs
          (fun d => if d.sym == 0 then 16 else maxCs) hcode hVen
          (fun d hd => by
            simp only [zigStdioExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact Nat.le_max_left 16 sClose
            · exact Nat.le_refl maxCs)
          (fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [zigStdioExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 0 1 calleeCc sig spec hCc' hSig hCall
              have hSym0 : ext.symAddr 0 = pl.symAddr "__ofl_lock" := rfl
              rw [hSym0] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 2 2 calleeCc sig spec hCc' hSig hCall
              have hSym2 : ext.symAddr 2 = pl.atomAddr zigCloseFileAtomId := rfl
              rw [hSym2] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes)
          (fun desc hMem => by
            simp only [zigStdioExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp)))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := seV4)
    hLinked rfl rfl (fun args => by
      dsimp only [seV4, mkV4GprSpec]
      refine matchGpr0_elim fun hargs => ?_
      subst hargs
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! => rOfl
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hrOfl => ?_
      subst hrOfl
      prog_steps
      have hCallIn : ext.calls 2 2 inV4 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hCallOut : ext.calls 2 2 outV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      have hCallErr : ext.calls 2 2 errV4 := Or.inl ⟨rfl, rfl, rfl⟩
      prog_ext_call! hCallIn => _
      prog_steps
      prog_ext_call! hCallOut => _
      prog_steps
      prog_ext_call! hCallErr => _
      dsimp only [matchGprList]
      sep_perm)
  exact AbiCallOk.conseq (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for Zig 0.17.1 musl `__stdio_exit` with arbitrary
    per-stream `close_file` contracts `specIn`, `specOut`, `specErr`. -/
theorem zig_stdio_exit_generic_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {sClose : Nat} {specIn specOut specErr : AbiSpec}
    {Q0 Q1 Q2 Q3 R0 R1 R2 : SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_ofl : pl.veneerAt atom.id 0x0c = none)
    (hven_c2 : pl.veneerAt atom.id 0x34 = none)
    (hven_c3 : pl.veneerAt atom.id 0x44 = none)
    (hven_c4 : pl.veneerAt atom.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hsIn : specIn.stackNeed ≤ sClose)
    (hsOut : specOut.stackNeed ≤ sClose)
    (hsErr : specErr.stackNeed ≤ Nat.max 16 sClose)
    (hIn : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specIn)
    (hOut : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specOut)
    (hErr : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specErr)
    (hpre0 : ∀ rb_i, rb_i.x0 = inPtr → Q0 ⊢ specIn.pre rb_i ∗ R0)
    (hpost0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specIn.post rb_i rb_o ∗ R0) ⊢ Q1)
    (hpre1 : ∀ rb_i, rb_i.x0 = outPtr → Q1 ⊢ specOut.pre rb_i ∗ R1)
    (hpost1 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specOut.post rb_i rb_o ∗ R1) ⊢ Q2)
    (hpre2 : ∀ rb_i, rb_i.x0 = errPtr → Q2 ⊢ specErr.pre rb_i ∗ R2)
    (hpost2 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specErr.post rb_i rb_o ∗ R2) ⊢ Q3)
    (hMatch : matchesCodeAtomTemplate idMap zigStdioExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdioExitGenericSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr sClose Q0 Q3) := by
  have hId : idMap zigStdioExitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded zigStdioExitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := zig_stdio_exit_generic_canon_ok (pl := remapAtomPlacement idMap pl)
    (dqOfl := dqOfl) (dqStdin := dqStdin) (dqStdout := dqStdout) (dqStderr := dqStderr)
    hRemapCode
    (by simp [remapAtomPlacement, hId, hven_ofl])
    (by simp [remapAtomPlacement, hId, hven_c2])
    (by simp [remapAtomPlacement, hId, hven_c3])
    (by simp [remapAtomPlacement, hId, hven_c4])
    hofl hsIn hsOut hsErr hIn hOut hErr hpre0 hpost0 hpre1 hpost1 hpre2 hpost2
  simpa only [remapAtomPlacement, hId] using hRes

/-- Canonical-atom ProofLib V5 proof for Zig 0.17.1 musl `__stdio_exit`. -/
theorem zig_stdio_exit_generic_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {sClose : Nat} {specIn specOut specErr : AbiSpec}
    {Q0 Q1 Q2 Q3 R0 R1 R2 : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded zigStdioExitCanon pl)
    (hven_ofl : pl.veneerAt zigStdioExitCanon.id 0x0c = none)
    (hven_c2 : pl.veneerAt zigStdioExitCanon.id 0x34 = none)
    (hven_c3 : pl.veneerAt zigStdioExitCanon.id 0x44 = none)
    (hven_c4 : pl.veneerAt zigStdioExitCanon.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hsIn : specIn.stackNeed ≤ sClose)
    (hsOut : specOut.stackNeed ≤ sClose)
    (hsErr : specErr.stackNeed ≤ Nat.max 16 sClose)
    (hIn : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specIn)
    (hOut : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specOut)
    (hErr : AbiCallOk onExit (pl.atomAddr zigCloseFileAtomId) ctx specErr)
    (hpre0 : ∀ rb_i, rb_i.x0 = inPtr → Q0 ⊢ specIn.pre rb_i ∗ R0)
    (hpost0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specIn.post rb_i rb_o ∗ R0) ⊢ Q1)
    (hpre1 : ∀ rb_i, rb_i.x0 = outPtr → Q1 ⊢ specOut.pre rb_i ∗ R1)
    (hpost1 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specOut.post rb_i rb_o ∗ R1) ⊢ Q2)
    (hpre2 : ∀ rb_i, rb_i.x0 = errPtr → Q2 ⊢ specErr.pre rb_i ∗ R2)
    (hpost2 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specErr.post rb_i rb_o ∗ R2) ⊢ Q3) :
    AbiCallOk onExit (pl.atomAddr zigStdioExitCanon.id) ctx
      (stdioExitGenericSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr sClose Q0 Q3) :=
  zig_stdio_exit_generic_canon_ok hcode hven_ofl hven_c2 hven_c3 hven_c4 hofl
    hsIn hsOut hsErr hIn hOut hErr hpre0 hpost0 hpre1 hpost1 hpre2 hpost2

/-- Symbol-address ProofLib V5 proof for Zig 0.17.1 musl `__stdio_exit`. -/
theorem zig_stdio_exit_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {sClose : Nat} {specIn specOut specErr : AbiSpec}
    {Q0 Q1 Q2 Q3 R0 R1 R2 : SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_ofl : pl.veneerAt atom.id 0x0c = none)
    (hven_c2 : pl.veneerAt atom.id 0x34 = none)
    (hven_c3 : pl.veneerAt atom.id 0x44 = none)
    (hven_c4 : pl.veneerAt atom.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hsIn : specIn.stackNeed ≤ sClose)
    (hsOut : specOut.stackNeed ≤ sClose)
    (hsErr : specErr.stackNeed ≤ Nat.max 16 sClose)
    (hIn : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specIn)
    (hOut : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specOut)
    (hErr : AbiCallOk onExit (pl.atomAddr (idMap zigCloseFileAtomId)) ctx specErr)
    (hpre0 : ∀ rb_i, rb_i.x0 = inPtr → Q0 ⊢ specIn.pre rb_i ∗ R0)
    (hpost0 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specIn.post rb_i rb_o ∗ R0) ⊢ Q1)
    (hpre1 : ∀ rb_i, rb_i.x0 = outPtr → Q1 ⊢ specOut.pre rb_i ∗ R1)
    (hpost1 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specOut.post rb_i rb_o ∗ R1) ⊢ Q2)
    (hpre2 : ∀ rb_i, rb_i.x0 = errPtr → Q2 ⊢ specErr.pre rb_i ∗ R2)
    (hpost2 : ∀ rb_i rb_o, CalleeSavedPreserved rb_i rb_o → (specErr.post rb_i rb_o ∗ R2) ⊢ Q3)
    (hMatch : matchesCodeAtomTemplate idMap zigStdioExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx
      (stdioExitGenericSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr sClose Q0 Q3) := by
  rw [hsym]
  exact zig_stdio_exit_generic_codeAtom_ok hcode hven_ofl hven_c2 hven_c3 hven_c4 hofl
    hsIn hsOut hsErr hIn hOut hErr hpre0 hpost0 hpre1 hpost1 hpre2 hpost2 hMatch

private theorem zig_close_file_opt_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {cfAtom : CodeAtom} (ptr : BitVec 64) (opt : Option (Dfrac × List (BitVec 8)))
    (hcode : ctx ⊢ CodeAtomLoaded cfAtom pl)
    (hMatch : matchesCodeAtomTemplate (fun _ => cfAtom.id) zigCloseFileCanon cfAtom = true) :
    AbiCallOk onExit (pl.atomAddr cfAtom.id) ctx
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ UntouchedStreamOpt ptr opt
        post := fun _ _ => UntouchedStreamOpt ptr opt } := by
  cases opt with
  | none =>
    have hNull := zig_close_file_null_codeAtom_ok (onExit := onExit) hcode hMatch
    rw [AbiCallOk.def_iff] at hNull ⊢
    intro rb cap hsp hcap
    dsimp only [UntouchedStreamOpt]
    refine Reaches.assert_pure (φ := rb.x0 = ptr) (by sep_cancel) fun hx0 => ?_
    refine Reaches.assert_pure (φ := ptr = 0#64) (by sep_cancel) fun hptr => ?_
    refine Reaches.conseq ?_ (fun pc' => ?_) (hNull rb cap hsp hcap)
    · dsimp only [closeFileNullSpec]
      rw [hx0, hptr]
      sep_cancel
    · dsimp only [closeFileNullSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact pure_intro hptr
  | some p =>
    rcases p with ⟨dq, fileBs⟩
    have hUnt := zig_close_file_untouched_codeAtom_ok (onExit := onExit)
      (fPtr := ptr) (dq := dq) (fileBs := fileBs) hcode hMatch
    rw [AbiCallOk.def_iff] at hUnt ⊢
    intro rb cap hsp hcap
    dsimp only [UntouchedStreamOpt]
    refine Reaches.assert_pure (φ := rb.x0 = ptr) (by sep_cancel) fun hx0 => ?_
    refine Reaches.assert_pure (φ := ptr ≠ 0#64 ∧ UntouchedFileBytes fileBs)
      (by sep_cancel) fun ⟨hne, hunt⟩ => ?_
    refine Reaches.conseq ?_ (fun pc' => ?_) (hUnt rb cap hsp hcap)
    · dsimp only [closeFileUntouchedSpec]
      sep_cancel
    · dsimp only [closeFileUntouchedSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact pure_sepConj_intro_left (φ := ptr ≠ 0#64 ∧ UntouchedFileBytes fileBs)
        ⟨hne, hunt⟩ (Entails.refl _)

/-- Turnkey `CodeAtom` proof for Zig 0.17.1 musl `__stdio_exit` when `ofl_head = 0` and all
    three standard streams (`stdin`/`stdout`/`stderr`) are null or untouched `232`-byte `FILE`s
    (`stackNeed = 64`). -/
theorem zig_stdio_exit_untouched_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {inOpt outOpt errOpt : Option (Dfrac × List (BitVec 8))}
    {idMap : AtomId → AtomId} {atom cfAtom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcf_code : ctx ⊢ CodeAtomLoaded cfAtom pl)
    (hcf_id : idMap zigCloseFileAtomId = cfAtom.id)
    (hven_ofl : pl.veneerAt atom.id 0x0c = none)
    (hven_c2 : pl.veneerAt atom.id 0x34 = none)
    (hven_c3 : pl.veneerAt atom.id 0x44 = none)
    (hven_c4 : pl.veneerAt atom.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hMatch : matchesCodeAtomTemplate idMap zigStdioExitCanon atom = true := by decide)
    (hCfMatch : matchesCodeAtomTemplate (fun _ => cfAtom.id) zigCloseFileCanon cfAtom = true :=
      by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdioExitUntouchedSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr inOpt outOpt errOpt) := by
  have hIn := zig_close_file_opt_codeAtom_ok (onExit := onExit) inPtr inOpt hcf_code hCfMatch
  have hOut := zig_close_file_opt_codeAtom_ok (onExit := onExit) outPtr outOpt hcf_code hCfMatch
  have hErr := zig_close_file_opt_codeAtom_ok (onExit := onExit) errPtr errOpt hcf_code hCfMatch
  rw [← hcf_id] at hIn hOut hErr
  have hGen := zig_stdio_exit_generic_codeAtom_ok (sClose := 32)
    (dqOfl := dqOfl) (dqStdin := dqStdin) (dqStdout := dqStdout) (dqStderr := dqStderr)
    (Q0 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)
    (Q1 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)
    (Q2 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)
    (Q3 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt ∗
      UntouchedStreamOpt errPtr errOpt)
    (R0 := UntouchedStreamOpt outPtr outOpt ∗ UntouchedStreamOpt errPtr errOpt)
    (R1 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt errPtr errOpt)
    (R2 := UntouchedStreamOpt inPtr inOpt ∗ UntouchedStreamOpt outPtr outOpt)
    hcode hven_ofl hven_c2 hven_c3 hven_c4 hofl
    (Nat.le_refl 32) (Nat.le_refl 32) (Nat.le_max_right 16 32)
    hIn hOut hErr
    (fun _ hx => Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left hx (Entails.refl _))))
    (fun _ _ _ => by sep_perm)
    (fun _ hx => Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left hx (Entails.refl _))))
    (fun _ _ _ => by sep_perm)
    (fun _ hx => Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left hx (Entails.refl _))))
    (fun _ _ _ => by sep_perm)
    hMatch
  exact hGen.conseq (by dsimp only [stdioExitUntouchedSpec, stdioExitGenericSpec]; decide)
    (fun _ => by dsimp only [stdioExitUntouchedSpec, stdioExitGenericSpec]; sep_perm)
    (fun _ _ => by dsimp only [stdioExitUntouchedSpec, stdioExitGenericSpec]; sep_perm)

/-- Symbol-address turnkey proof for Zig 0.17.1 musl `__stdio_exit` on null/untouched streams. -/
theorem zig_stdio_exit_untouched_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc dqOfl dqStdin dqStdout dqStderr : Dfrac}
    {oflHeadAddr inPtr outPtr errPtr : BitVec 64}
    {inOpt outOpt errOpt : Option (Dfrac × List (BitVec 8))}
    {idMap : AtomId → AtomId} {atom cfAtom : CodeAtom}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcf_code : ctx ⊢ CodeAtomLoaded cfAtom pl)
    (hcf_id : idMap zigCloseFileAtomId = cfAtom.id)
    (hven_ofl : pl.veneerAt atom.id 0x0c = none)
    (hven_c2 : pl.veneerAt atom.id 0x34 = none)
    (hven_c3 : pl.veneerAt atom.id 0x44 = none)
    (hven_c4 : pl.veneerAt atom.id 0x5c = none)
    (hofl : AbiCallOk onExit (pl.symAddr "__ofl_lock") ctx
      (oflLockSpec (pl.symAddr "__libc") dqLibc oflHeadAddr))
    (hMatch : matchesCodeAtomTemplate idMap zigStdioExitCanon atom = true := by decide)
    (hCfMatch : matchesCodeAtomTemplate (fun _ => cfAtom.id) zigCloseFileCanon cfAtom = true :=
      by decide) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx
      (stdioExitUntouchedSpec (pl.symAddr "__libc") dqLibc oflHeadAddr
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        dqOfl dqStdin dqStdout dqStderr inPtr outPtr errPtr inOpt outOpt errOpt) := by
  rw [hsym]
  exact zig_stdio_exit_untouched_codeAtom_ok hcode hcf_code hcf_id
    hven_ofl hven_c2 hven_c3 hven_c4 hofl hMatch hCfMatch

/-! ## 4. Generic `exit` Combinator (`VerifiedLibraries.Musl.exitAtom`) -/

private theorem truncate32_zext64_truncate32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

/-- Generic `exit` combinator for `VerifiedLibraries.Musl.exitAtom` parameterized by arbitrary
    contracts for `__funcs_on_exit`, `__libc_exit_fini`, and `__stdio_exit`, finishing via
    `VerifiedLibraries.Musl.under_exit_sym_ok`. -/
theorem zig_exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {funcsSpec finiSpec stdioSpec : AbiSpec}
    {Pfuncs Pfini Pstdio : SepProp}
    (hsym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hcode_exit : ctx ⊢ CodeAtomLoaded exitAtom pl)
    (hcode_uexit : ctx ⊢ CodeAtomLoaded exit_exitAtom pl)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none)
    (hfuncs : AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx funcsSpec)
    (hfini : AbiCallOk onExit (pl.symAddr "__libc_exit_fini") ctx finiSpec)
    (hstdio : AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx stdioSpec)
    (hpre_funcs : ∀ rb, Pfuncs ⊢ funcsSpec.pre rb)
    (hpre_fini : ∀ rb, Pfini ⊢ finiSpec.pre rb)
    (hpre_stdio : ∀ rb, Pstdio ⊢ stdioSpec.pre rb) :
    AbiCallOk onExit (pl.symAddr "exit") ctx
      { stackNeed := 32 + Nat.max funcsSpec.stackNeed
          (Nat.max finiSpec.stackNeed stdioSpec.stackNeed)
        pre := fun rb =>
          ⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
                     signal := none,
                     stdout := outBytes,
                     stderr := errBytes,
                     fs := fs }⌝ ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries ∗
          Pfuncs ∗ Pfini ∗ Pstdio
        post := fun _ _ => ⌜False⌝ } := by
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  have hCallFuncs : AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx
      { stackNeed := funcsSpec.stackNeed, pre := fun _ => Pfuncs, post := fun _ _ => ⌜True⌝ } :=
    AbiCallOk.conseq (Nat.le_refl funcsSpec.stackNeed) hpre_funcs
      (fun _ _ => Entails.trans (affine_elim _) (pure_intro trivial)) hfuncs
  have hCallFini : AbiCallOk onExit (pl.symAddr "__libc_exit_fini") ctx
      { stackNeed := finiSpec.stackNeed, pre := fun _ => Pfini, post := fun _ _ => ⌜True⌝ } :=
    AbiCallOk.conseq (Nat.le_refl finiSpec.stackNeed) hpre_fini
      (fun _ _ => Entails.trans (affine_elim _) (pure_intro trivial)) hfini
  have hCallStdio : AbiCallOk onExit (pl.symAddr "__stdio_exit") ctx
      { stackNeed := stdioSpec.stackNeed, pre := fun _ => Pstdio, post := fun _ _ => ⌜True⌝ } :=
    AbiCallOk.conseq (Nat.le_refl stdioSpec.stackNeed) hpre_stdio
      (fun _ _ => Entails.trans (affine_elim _) (pure_intro trivial)) hstdio
  have hCallUnder : AbiCallOk onExit (pl.symAddr "_Exit") ctx
      (underExitSpec onExit outBytes errBytes dq entries) :=
    (under_exit_sym_ok (onExit := onExit) outBytes errBytes dq entries hunder_exit).mono_ctx
      hcode_uexit
  sep_rw [Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcode_exit)]
  refine Reaches.assert_pure
    (φ := ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none, stdout := outBytes, stderr := errBytes, fs := fs })
    (by sep_cancel) fun hexit => ?_
  sym_stack_alloc 32
  sym_steps
  sym_call hCallFuncs
  sym_call hCallFini
  sym_call hCallStdio
  sym_steps
  have hexit' :
      ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode :=
            ((BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                    BitVec.zeroExtend 64
                      (BitVec.truncate 32
                        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))))).truncate 32).signExtend 64 &&& 0xff#64,
                 signal := none, stdout := outBytes, stderr := errBytes, fs := fs } := by
    simpa [BitVec.zero_or, truncate32_zext64_truncate32] using hexit
  sym_call hCallUnder
  exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim

end

end VerifiedLibraries.Musl.StdioExit

