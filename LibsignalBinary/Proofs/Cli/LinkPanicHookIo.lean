/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase

import ProofLib.Arm64.V5
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp
import VerifiedLibraries.MuslRust.Generated.WriteDecomp
import GeneratedLean.VDec.CliV5PhStderrWriteAllDecomp
import GeneratedLean.VDec.CliV5PhDropIoResultDecomp
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# Syscall, `write`, `Stderr::write_all`, & `drop_glue` Proofs (`Cli.LinkPanicHookIo`)

ProofLib V5 (`v0.92.0`) machine-code proofs for the I/O leaves invoked by
`std::panicking::default_hook` in `libsignal-cli`:
1. Musl `syscall(SYS_gettid)` -> `SIM_TID`,
2. Musl `write(2, buf, count)` writing to `stderrStream`,
3. `<std::sys::stdio::unix::Stderr as Write>::write_all` loop over `write(2, ...)`,
4. `core::ptr::drop_in_place<Result<(), io::Error>>` on `Ok(())` (`x0 = 0`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookIo

open Arm64 (leBytes32 leBytes64 SYS_GETTID)
open Arm64.Process (ProcessOutcome)
open AsmCore (MAX_RW_COUNT SIM_TID)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches
  SepNoTpidr SepPersistent SepProp
  codeAt emp ptsTo ptsToU64 ptsToUninit pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro stderrStream svc0InstrWord tpidrOwn
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded GotSlotFrozen LinkPlacement
  codeAtomLoaded_rebindSym rebindPlSym
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig
  atomVeneersLoaded_of_relocs
)
open VerifiedLibraries.MuslRust (
  syscallAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom writeAtom
  syscallErrThreshold syscall_ret_sym_fast_ok
)
open VerifiedLibraries.RustStd (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
)

/-! ## Public Contracts -/

/-- Contract for Musl `syscall(SYS_gettid)` returning `SIM_TID`. -/
@[expose] def syscallGettidSpec : AbiSpec where
  stackNeed := 128
  pre := fun rb => ⌜rb.x0 = SYS_GETTID⌝
  post := fun _ rb' => ⌜rb'.x0 = SIM_TID⌝

#derive_abi_frames syscallGettidSpec

/-- Contract for `__syscall_cp(SYS_write, 2, buf, count, ...)` writing `ptsTo buf dq bs`
to `stderrStream errBytes`, clamped to `MAX_RW_COUNT`. -/
@[expose] def sccpWriteStderrSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x2 dq bs ∗ stderrStream errBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x2 dq bs ∗ stderrStream (errBytes ++ bs.take n)

#derive_abi_frames sccpWriteStderrSpec

/-- Contract for Musl `write(2, buf, count)` writing `ptsTo buf dq bs` to `stderrStream errBytes`,
clamped to `MAX_RW_COUNT`. -/
@[expose] def muslStderrWriteSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧
      rb.x2 < syscallErrThreshold ∧ (bs = [] → rb.x1.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗ stderrStream errBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗ stderrStream (errBytes ++ bs.take n)

#derive_abi_frames muslStderrWriteSpec

/-- Contract for `<std::sys::stdio::unix::Stderr as Write>::write_all(_self, bufPtr, bs.length)`
appending all bytes `bs` to `stderrStream errBytes` and returning `Ok(())` (`x0 = 0`). -/
@[expose] def unixStderrWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsTo bufPtr dq bs ∗ stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)

#derive_abi_frames unixStderrWriteAllSpec

/-- RustStd atom alias for `<std::sys::stdio::unix::Stderr as Write>::write_all`. -/
abbrev stderrWriteAllAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

/-- Contract for `core::ptr::drop_in_place<Result<(), io::Error>>` on `Ok(())` (`x0 = 0`). -/
@[expose] def dropIoResultOkSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ _ => ⌜True⌝

#derive_abi_frames dropIoResultOkSpec

/-! ## Private ProofLib V5 Helpers -/

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4 (
  MuslAtomHints cc1_1 cc7_1 checkMuslAtom muslCcTable
  muslAtomBridge_abiLowerSoundTermTpidr
  syscall_cp_c_l2 syscall_cp_c_lower_l2
  abiCallOk_of_v4_tpidr abiCallOk_of_v4_noTpidr_noAllocas fnSpecAt_of_abiCallOk_v4
  callConvToCallSig?_cc1_1 callConvToCallSig?_cc7_1
)
open VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp (
  syscallCp_cc syscallCp_hints syscallCp_l2 syscallCp_lowerSound
)
open VerifiedLibraries.MuslRust.Generated.WriteDecomp (
  write_cc write_hints write_l2 write_lowerSound
)
open GeneratedLean.VDec.CliV5PhStderrWriteAllDecomp (
  cliPhStderrWriteAll_cc cliPhStderrWriteAll_ccTable cliPhStderrWriteAll_hints
  cliPhStderrWriteAll_l1 cliPhStderrWriteAll_l2
)
open GeneratedLean.VDec.CliV5PhDropIoResultDecomp (
  cliPhDropIoResult_cc cliPhDropIoResult_ccTable
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin
  gotSlotFrozen_of_remap abiCallOk_of_twin_entry
)

private theorem ent_pure_sep {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro hφ) h)

private theorem ent_elim_pure_mid {φ : Prop} {P Q R : SepProp} (h : φ → (P ∗ Q ⊢ R)) :
    P ∗ ⌜φ⌝ ∗ Q ⊢ R :=
  Entails.trans (by sep_perm : P ∗ ⌜φ⌝ ∗ Q ⊢ ⌜φ⌝ ∗ (P ∗ Q)) (pure_sepConj_elim_left h)

private theorem ptsTo_uninit_of_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo a .full bs ⊢ |==> ptsToUninit a n :=
  h ▸ AtomSep.ptsTo_uninit_of_full a bs

private def killBlocksHints (h : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { h with blocks := h.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with insnsLen := 0, dead := true } else b }

private def killBlocksFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with ops := [], term := .unreachable } else b }

/-! ## Section 1: Musl `syscall(SYS_gettid)` (`MuslAtomBridge` V4/V5) -/

private def syscallHints : MuslAtomHints :=
  { frameSize := 96, maxCalleeStack := 32, chunks := [.saved, .saved, .localAlloca 0 80],
    callees := [{ sym := 0, target := .sym "__syscall_ret" false, ccId := 3, stackNeed := 32 }],
    svcCalls := [{ off := 76, sym := 1, ccId := 1, argLocs := [.x 8], exiting := false }],
    blocks := [{
      off := 0, insnsLen := 23,
      entryLocs := [(.x 6, 0), (.x 5, 1), (.x 4, 2), (.x 3, 3), (.x 2, 4), (.x 1, 5), (.x 0, 6)],
      spOff := 0,
      saved := [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg), (.x 23, .inReg),
        (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg), (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
        (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg), (.v 12, .inReg), (.v 13, .inReg),
        (.v 14, .inReg), (.v 15, .inReg)],
      retState := .inReg, freeSlots := [-96, -88] }] }

private def syscallL1 : V4Fn :=
  { cc := 12, entry := 0, allocas := [{ size := 80, align := 16 }],
    blocks := [{
      params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 7],
        .pure (.const .w32 0xfffffff8#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.allocaAddr 0 (-16)) [],
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 11],
        .pure (.allocaAddr 0 32) [], .pure (.allocaAddr 0 80) [],
        .pure (.allocaAddr 0 0) [], .store .w64 0 1,
        .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 0 3,
        .pure (.allocaAddr 0 16) [], .store .w64 0 5,
        .pure (.allocaAddr 0 24) [], .pure (.trunc .w64 .w32) [10], .pure (.const .w32 0x0#32) [],
        .store .w32 2 1, .pure (.const .w64 0x4#64) [], .pure (.bin .add .w64) [3, 0], .store .w32 0 2,
        .pure (.allocaAddr 0 32) [], .store .w64 0 24,
        .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 0 25,
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 26],
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 27],
        .pure (.allocaAddr 0 48) [], .store .w64 0 29,
        .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 0 30,
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 31],
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 32],
        .pure (.allocaAddr 0 64) [], .store .w64 0 34,
        .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 34],
        .pure (.allocaAddr 0 72) [], .store .w64 0 36,
        .call 1 1 [34],
        .call 0 3 [0]
      ],
      term := .ret [0] }] }

private theorem syscall_cert :
    checkMuslAtom syscallAtom muslCcTable syscallHints syscallL1 = true := by
  decide +kernel

private def svcGettidV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun | [.int .w64 nr] => ⌜nr = SYS_GETTID⌝ | _ => ⌜False⌝
  post := fun _ rets => match rets with | [.int .w64 r] => ⌜r = SIM_TID⌝ | _ => ⌜False⌝

private def syscallRetOkV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun | [.int .w64 x0] => ⌜x0 < syscallErrThreshold⌝ | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 x0], .int .w64 r => ⌜r = x0⌝
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private def syscallGettidV4Spec : V4CallSpec SepProp where
  cc := 12
  pre := fun
    | [.int .w64 a0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
      ⌜a0 = SYS_GETTID⌝
    | _ => ⌜False⌝
  post := fun _ rets => match rets with | [.int .w64 r] => ⌜r = SIM_TID⌝ | _ => ⌜False⌝

private instance instSepNoTpidr_syscallGettidV4_pre (args : List Val) :
    SepNoTpidr (syscallGettidV4Spec.pre args) := by
  dsimp only [syscallGettidV4Spec]; split <;> infer_instance

private instance instSepNoTpidr_syscallGettidV4_post (args rets : List Val) :
    SepNoTpidr (syscallGettidV4Spec.post args rets) := by
  dsimp only [syscallGettidV4Spec]; split <;> infer_instance

/-- Symbol-level proof of Musl `syscall(SYS_gettid)` returning `SIM_TID`. -/
theorem syscall_gettid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallAtom pl)
    (hret_code : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym : pl.symAddr "syscall" = pl.atomAddr syscallAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt syscallAtom.id 0x50 = none) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx syscallGettidSpec := by
  rw [hsym]
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 3 ∧ spec = syscallRetOkV4Spec 3) ∨
        (sym = 1 ∧ cc = 1 ∧ spec = svcGettidV4Spec)
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded syscallAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    have h50 : r.offset = 0x50 := by revert r hr; decide
    rw [h50]; exact hven_ret
  have hLower := muslAtomBridge_abiLowerSoundTermTpidr onExit syscallAtom pl ctx
    muslCcTable cc7_1 syscallHints syscallL1 envCtx rfl (fun _ h => h) hcode hVen syscall_cert
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [syscallHints, List.mem_singleton] at hMem; subst hMem
      change some cc1_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
      · refine ⟨rfl, ?_⟩
        simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
          BitVec.add_zero] using
          fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
            (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
            (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
            (AbiCallOk.mono_ctx hret_code (syscall_ret_sym_fast_ok hsym_ret))
      · cases h01)
    (hSvcCalls := fun desc spec hMem _ hCall pc0 rb tp0 hAl => by
      simp only [syscallHints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
      · cases h10
      · dsimp only [svcGettidV4Spec, List.map, Arm64Loc.readMachineRegs]
        refine Reaches.mono_pre
          (P' := ⌜rb.x8 = SYS_GETTID⌝ ∗
            ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb) ∗ (ctx ∗ tpidrOwn .discarded tp0)))
          (by sep_perm) (Reaches.pure_left fun hnr => ?_)
        have hStep := Reaches.frame (ctx ∗ tpidrOwn .discarded tp0)
          (Reaches.step_sys_tid (onExit := onExit) (pc := pc0) (rb := rb) hAl (Or.inr (Or.inr hnr)))
        refine Reaches.mono_post (fun pc' => ?_) hStep
        refine Entails.trans
          (Q := ctx ∗ (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            (regsOwn { rb with x0 := SIM_TID } ∗ ⌜SIM_TID = SIM_TID⌝)))
          (by
            refine Entails.trans (Q := (⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := SIM_TID }) ∗
              (ctx ∗ tpidrOwn .discarded tp0) ∗ emp) (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (pure_intro (rfl : SIM_TID = SIM_TID)))) ?_
            sep_perm)
          (Entails.trans (AtomSep.sepConj_elim_right _ _)
            (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗ ⌜r = SIM_TID⌝) SIM_TID)))))
    (hSvcExiting := fun desc _ hMem hExit => by
      simp only [syscallHints, List.mem_singleton] at hMem; subst hMem; cases hExit)
  refine abiCallOk_of_v4_tpidr (cc := cc7_1) (v4Spec := syscallGettidV4Spec) (Nat.le_refl 128)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro tp args ab
  dsimp only [syscallGettidV4Spec, syscallL1]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜a0 = SYS_GETTID⌝ ∗ allocaRes [{ size := 80, align := 16 }] ab)
      (pure_sepConj_elim_left fun ha0 => ?_)
    subst ha0
    have hSplit80 : (ab 0).toNat + 80 ≤ 2 ^ 64 →
        ptsToUninit (ab 0) 80 =
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 := fun hNw => by
      have h1 := AtomSep.ptsToUninit_split (ab 0) 8 72 (by omega)
      have h2 := AtomSep.ptsToUninit_split (ab 0 + 8#64) 8 64 (by bv_solve)
      have h3 := AtomSep.ptsToUninit_split (ab 0 + 16#64) 8 56 (by bv_solve)
      have h4 := AtomSep.ptsToUninit_split (ab 0 + 24#64) 4 52 (by bv_solve)
      have h5 := AtomSep.ptsToUninit_split (ab 0 + 28#64) 4 48 (by bv_solve)
      have h6 := AtomSep.ptsToUninit_split (ab 0 + 32#64) 8 40 (by bv_solve)
      have h7 := AtomSep.ptsToUninit_split (ab 0 + 40#64) 8 32 (by bv_solve)
      have h8 := AtomSep.ptsToUninit_split (ab 0 + 48#64) 8 24 (by bv_solve)
      have h9 := AtomSep.ptsToUninit_split (ab 0 + 56#64) 8 16 (by bv_solve)
      have h10 := AtomSep.ptsToUninit_split (ab 0 + 64#64) 8 8 (by bv_solve)
      have ha1 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_solve
      have ha2 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_solve
      have ha3 : (ab 0 + 24#64) + 4#64 = ab 0 + 28#64 := by bv_solve
      have ha4 : (ab 0 + 28#64) + 4#64 = ab 0 + 32#64 := by bv_solve
      have ha5 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by bv_solve
      have ha6 : (ab 0 + 40#64) + 8#64 = ab 0 + 48#64 := by bv_solve
      have ha7 : (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 := by bv_solve
      have ha8 : (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 := by bv_solve
      have ha9 : (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 := by bv_solve
      rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4; rw [ha4] at h5
      rw [ha5] at h6; rw [ha6] at h7; rw [ha7] at h8; rw [ha8] at h9; rw [ha9] at h10
      exact h1.trans (congrArg (ptsToUninit (ab 0) 8 ∗ ·)
        (h2.trans (congrArg (ptsToUninit (ab 0 + 8#64) 8 ∗ ·)
        (h3.trans (congrArg (ptsToUninit (ab 0 + 16#64) 8 ∗ ·)
        (h4.trans (congrArg (ptsToUninit (ab 0 + 24#64) 4 ∗ ·)
        (h5.trans (congrArg (ptsToUninit (ab 0 + 28#64) 4 ∗ ·)
        (h6.trans (congrArg (ptsToUninit (ab 0 + 32#64) 8 ∗ ·)
        (h7.trans (congrArg (ptsToUninit (ab 0 + 40#64) 8 ∗ ·)
        (h8.trans (congrArg (ptsToUninit (ab 0 + 48#64) 8 ∗ ·)
        (h9.trans (congrArg (ptsToUninit (ab 0 + 56#64) 8 ∗ ·) h10)))))))))))))))))
    dsimp only [allocaRes, allocaResAux, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
    refine pure_sepConj_elim_left fun hNw => ?_
    refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 80 ∗ emp ⊢ ptsToUninit (ab 0) 80) ?_
    refine Entails.trans (Entails.of_eq (hSplit80 hNw)) ?_
    wp_erased_enter
    wp_erased_steps
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcGettidV4Spec) (F := _)
      (postBody := fun r => ⌜r = SIM_TID⌝)
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by
        dsimp only [svcGettidV4Spec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
        rw [BitVec.zero_or]
        exact pure_sepConj_intro_left rfl (Entails.refl _))
      (fun r => by dsimp only [svcGettidV4Spec]; exact Entails.refl _)
      (fun rets hne => by
        dsimp only [svcGettidV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_elim False.elim
        · cases v with
          | int w _ => cases w <;> first | exact pure_elim False.elim | exact False.elim (hne _ rfl)
          | _ => exact pure_elim False.elim
        · cases v with
          | int w _ => cases w <;> exact pure_elim False.elim
          | _ => exact pure_elim False.elim)
      (fun r => ?_)
    refine pure_sepConj_elim_left fun hr => ?_; subst hr
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := syscallRetOkV4Spec 3) (F := _)
      (postBody := fun r => ⌜r = SIM_TID⌝)
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        dsimp only [syscallRetOkV4Spec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
        exact pure_sepConj_intro_left (by decide) (Entails.refl _))
      (fun r => by dsimp only [syscallRetOkV4Spec]; exact Entails.refl _)
      (fun rets hne => by
        dsimp only [syscallRetOkV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_elim False.elim
        · cases v with
          | int w _ => cases w <;> first | exact pure_elim False.elim | exact False.elim (hne _ rfl)
          | _ => exact pure_elim False.elim
        · cases v with
          | int w _ => cases w <;> exact pure_elim False.elim
          | _ => exact pure_elim False.elim)
      (fun r => ?_)
    refine pure_sepConj_elim_left fun hr => ?_; subst hr
    wp_erased_steps
    sep_apply (ptsTo_uninit_of_len (a := ab 0) (by simp [leBytes64] : (leBytes64 (ab 0 + 80#64)).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 8#64) (by simp [leBytes64] : (leBytes64 (ab 0 + 80#64)).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 16#64) (by simp [leBytes64] : (leBytes64 (ab 0 + 32#64)).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 24#64) (by simp [leBytes32] : (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 4294967288#32))).length = 4))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 28#64) (by simp [leBytes32] : (leBytes32 0#32).length = 4))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 32#64) (by simp [leBytes64] : (leBytes64 a1).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 40#64) (by simp [leBytes64] : (leBytes64 a2).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 48#64) (by simp [leBytes64] : (leBytes64 a3).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 56#64) (by simp [leBytes64] : (leBytes64 a4).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 64#64) (by simp [leBytes64] : (leBytes64 a5).length = 8))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 72#64) (by simp [leBytes64] : (leBytes64 a6).length = 8))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8)) ?_
    refine Entails.trans (Entails.of_eq (hSplit80 hNw).symm) ?_
    refine Entails.trans (ent_pure_sep hNw (Entails.refl _)) ?_
    refine Entails.trans (ent_pure_sep trivial (Entails.refl _)) ?_
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  · exact pure_sepConj_elim_left False.elim

/-! ## Section 2: Musl `write(2, buf, count)` to `stderrStream` (V4/V5) -/

private def sccpWriteStderrV4Spec (ccId : CallConvId) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 nr, .int .w64 fd, .int .w64 buf, .int .w64 cnt, .int .w64 _, .int .w64 _, .int .w64 _] =>
      ⌜nr = 64#64 ∧ fd.truncate 32 = 2#32 ∧ cnt.toNat = bs.length ∧
        (bs = [] → buf.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stderrStream errBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 _, .int .w64 buf, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _],
      [.int .w64 r] =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stderrStream (errBytes ++ bs.take n)
    | _, _ => ⌜False⌝

private instance instSepNoTpidr_sccpStderr_pre (ccId : CallConvId) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((sccpWriteStderrV4Spec ccId dq bs errBytes).pre args) := by
  dsimp only [sccpWriteStderrV4Spec]; split <;> infer_instance

private instance instSepNoTpidr_sccpStderr_post (ccId : CallConvId) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((sccpWriteStderrV4Spec ccId dq bs errBytes).post args rets) := by
  dsimp only [sccpWriteStderrV4Spec]; split <;> infer_instance

private def writeStderrV4Spec (ccId : CallConvId) (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
      ⌜fd.truncate 32 = 2#32 ∧ cnt.toNat = bs.length ∧ cnt < syscallErrThreshold ∧
        (bs = [] → buf.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stderrStream errBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 buf, .int .w64 _], [.int .w64 r] =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stderrStream (errBytes ++ bs.take n)
    | _, _ => ⌜False⌝

private theorem shl32_ashr32_eq_two (fd : BitVec 64) (hfd : fd.truncate 32 = 2#32) :
    (fd <<< 32).sshiftRight 32 = 2#64 := by
  bv_solve

private theorem sccp_c_write_stderr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx (sccpWriteStderrSpec dq bs errBytes) := by
  let v4Spec := sccpWriteStderrV4Spec 12 dq bs errBytes
  let svcSpec := sccpWriteStderrV4Spec 1 dq bs errBytes
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 1 ∧ cc = 1 ∧ spec = svcSpec
      callsInd := fun _ _ _ => False }
  have hLower := syscall_cp_c_lower_l2 (onExit := onExit) pl ctx envCtx hcp_c
    (fun spec ⟨_, _, hEq⟩ pc0 rb tp0 hAl => by
      subst hEq; dsimp only [svcSpec, sccpWriteStderrV4Spec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x8 = 64#64 ∧ rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧
            (bs = [] → rb.x1.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
          ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
            ptsTo rb.x1 dq bs ∗ stderrStream errBytes) ∗ (ctx ∗ tpidrOwn .discarded tp0)))
        (by sep_perm) (Reaches.pure_left fun ⟨hnr, hfd, hlen, hzero⟩ => ?_)
      have hStep := Reaches.frame (ctx ∗ tpidrOwn .discarded tp0)
        (Reaches.step_sys_write_stderr_clamped (onExit := onExit) (dq := dq) (bs := bs)
          (errBytes := errBytes) hAl hnr hfd hlen hzero)
      refine Reaches.mono_post (fun pc' => ?_) hStep
      let n := min bs.length MAX_RW_COUNT
      refine Entails.trans
        (Q := ctx ∗ (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
            (⌜BitVec.ofNat 64 n = BitVec.ofNat 64 n⌝ ∗ ptsTo rb.x1 dq bs ∗
              stderrStream (errBytes ++ bs.take n)))))
        (by
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))))))
          sep_perm)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗
              ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo rb.x1 dq bs ∗ stderrStream (errBytes ++ bs.take n))
              (BitVec.ofNat 64 n))))))
  refine abiCallOk_of_v4_tpidr (cc := cc7_1) (v4Spec := v4Spec) (Nat.zero_le _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro tp args ab
  dsimp only [v4Spec, sccpWriteStderrV4Spec]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    dsimp only [allocaRes]
    wp_erased_enter; wp_erased_steps
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec) (F := emp)
      (postBody := fun r =>
        let n := min bs.length MAX_RW_COUNT
        ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo a2 dq bs ∗ stderrStream (errBytes ++ bs.take n))
      ⟨rfl, rfl, rfl⟩
      (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, svcSpec, sccpWriteStderrV4Spec]
        exact Entails.refl _)
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, svcSpec, sccpWriteStderrV4Spec]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, svcSpec, sccpWriteStderrV4Spec]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    wp_erased_steps
    dsimp only [syscall_cp_c_l2, allocaResAux]
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  · exact pure_sepConj_elim_left False.elim

private theorem sccp_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx (sccpWriteStderrSpec dq bs errBytes) := by
  rw [hsym_cp]
  let v4Spec := sccpWriteStderrV4Spec 0 dq bs errBytes
  let calleeSpec := sccpWriteStderrV4Spec 1 dq bs errBytes
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ spec = calleeSpec
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    have h0 : r.offset = 0x00 := by revert r hr; decide
    rw [h0]; exact hven_cp_c
  have hLower := syscallCp_lowerSound onExit pl ctx envCtx hcp hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [syscallCp_hints, List.mem_singleton] at hMem; subst hMem
      change some cc7_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨hndef_cp_c, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero, hsym_cp_c] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
          (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
          (sccp_c_write_stderr_atom_ok dq bs errBytes hcp_c))
  have hAlloc : syscallCp_l2.allocas = [] := by
    rw [syscallCp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := syscallCp_cc) (v4Spec := v4Spec) hAlloc
    (Nat.zero_le _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, sccpWriteStderrV4Spec]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    wp_erased_enter; wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := calleeSpec) (F := emp)
      ⟨rfl, rfl, rfl⟩ (Entails.of_eq (sepConj_emp _).symm) (fun _ => Entails.of_eq (sepConj_emp _))
  · exact pure_elim False.elim

/-- Symbol-level proof of Musl `write(2, buf, count)` writing to `stderrStream`. -/
theorem write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hw : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hret_c : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_w : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes) := by
  rw [hsym_w]
  let cpSpec := sccpWriteStderrV4Spec 1 dq bs errBytes
  let retSpec := syscallRetOkV4Spec 2
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ writeAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x28 ∨ r.offset = 0x30 := by decide
    rcases hall r hr hk with h28 | h30
    · rw [h28]; exact hven_cp
    · rw [h30]; exact hven_ret
  have hLower := write_lowerSound onExit pl ctx envCtx hw hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [write_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · change some cc7_1 = some calleeCc at hCc; cases hCc
        rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
        · refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero] using
            fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
              (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
              (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (sccp_write_stderr_sym_ok dq bs errBytes hcp hcp_c hsym_cp hsym_cp_c hndef_cp_c hven_cp_c)
        · cases h01
      · change some cc1_1 = some calleeCc at hCc; cases hCc
        rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
        rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
        · cases h10
        · refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero] using
            fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
              (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
              (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (AbiCallOk.mono_ctx hret_c (syscall_ret_sym_fast_ok hsym_ret)))
  have hAlloc : write_l2.allocas = [] := by
    rw [write_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := write_cc)
    (v4Spec := writeStderrV4Spec 0 dq bs errBytes) hAlloc (Nat.le_refl 32)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [writeStderrV4Spec]
  split
  · rename_i fd buf cnt
    refine pure_sepConj_elim_left fun ⟨hfd, hlen, _hcnt, hzero⟩ => ?_
    wp_erased_enter; wp_erased_steps
    let n := min bs.length MAX_RW_COUNT
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec) (F := emp)
      (postBody := fun r =>
        ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stderrStream (errBytes ++ bs.take n))
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteStderrV4Spec]
        rw [shl32_ashr32_eq_two fd hfd]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono_left emp (pure_sepConj_intro_left ⟨trivial, by decide, hlen, hzero⟩ (Entails.refl _))))
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteStderrV4Spec]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteStderrV4Spec]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
    subst hr
    have hlt_ret : BitVec.ofNat 64 n < syscallErrThreshold := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)) (by decide)
    wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := retSpec)
      (F := ptsTo buf dq bs ∗ stderrStream (errBytes ++ bs.take n))
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by simp only [retSpec, syscallRetOkV4Spec]; exact pure_sepConj_intro_left hlt_ret (Entails.refl _))
      (fun rets => by
        simp only [retSpec, syscallRetOkV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_sepConj_elim_left False.elim
        · cases v with
          | int w rv =>
            cases w
            · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left fun hrv => pure_sepConj_intro_left hrv (Entails.refl _)
          | _ => exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim)
  · exact pure_elim False.elim

/-! ## Section 3: `<std::sys::stdio::unix::Stderr as Write>::write_all` (V5 Tier 0 `MidProg`) -/

private def phStderrWriteAllAtom : CodeAtom :=
  LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

private def stderrTwinRemap : PlRemap where
  atoms := [
    ({ unit := "std_ph", idx := 63 }, .atom { unit := "std", idx := 90 } 0),
    ({ unit := "std_ph", idx := 102 }, .atom { unit := "std", idx := 173 } 0),
    ({ unit := "std_ph", idx := 77 }, .atom { unit := "std", idx := 124 } 0),
    ({ unit := "std_ph", idx := 108 }, .atom { unit := "std", idx := 207 } 0),
    ({ unit := "std_ph", idx := 8 }, .atom { unit := "std", idx := 15 } 0)
  ]
  syms := []

private theorem stderrTwin_ok :
    checkTwinCodeAtom stderrTwinRemap stderrWriteAllAtom phStderrWriteAllAtom = true := by
  decide +kernel

private def stderrLiveHints : Arm64AtomHints :=
  killBlocksHints cliPhStderrWriteAll_hints [7, 8, 9, 10, 13, 14, 15, 16, 17]

private def stderrLiveL1 : V4Fn :=
  killBlocksFn cliPhStderrWriteAll_l1 [7, 8, 9, 10, 13, 14, 15, 16, 17]

private def stderrLiveL2 : V4Fn :=
  killBlocksFn cliPhStderrWriteAll_l2 [7, 8, 9, 10, 13, 14, 15, 16, 17]

private theorem stderrLive_atom_ok :
    checkArm64Atom phStderrWriteAllAtom cliPhStderrWriteAll_ccTable stderrLiveHints stderrLiveL1 = true := by
  decide +kernel

private theorem stderrLive_l2_ok :
    ProofLib.V4.L2.checkRaise .erased stderrLiveL1 ProofLib.V4.L2.L2Hints.default stderrLiveL2 = true := by
  decide +kernel

private theorem stderrLive_noTls : fnUsesTlsBase stderrLiveL1 = false := by decide +kernel

private theorem gotSlotFrozen_ptsToU64 {pl : LinkPlacement} (sym : String) :
    GotSlotFrozen pl (.sym sym false) ⊢
      ptsToU64 (pl.gotSlot (.sym sym false)) .discarded (pl.symAddr sym) := by
  unfold GotSlotFrozen ptsToU64
  have heq : Arm64.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = leBytes64 (pl.symAddr sym) := by
    simp only [LinkPlacement.targetBase]
    generalize pl.symAddr sym = v
    simp only [Arm64.Obj.bytesLE, leBytes64]
    congr 1 <;> bv_omega
  rw [heq]; exact Entails.refl _

private theorem ptsTo_split_at_len (a : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (hNoWrap : xs.length + ys.length ≤ 2 ^ 64) :
    ptsTo a dq (xs ++ ys) ⊢ ptsTo a dq xs ∗ ptsTo (a + BitVec.ofNat 64 xs.length) dq ys := by
  rw [AtomSep.ptsTo_append hNoWrap]; exact Entails.refl _

private theorem ptsTo_join_at_len (a : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (hNoWrap : xs.length + ys.length ≤ 2 ^ 64) :
    ptsTo a dq xs ∗ ptsTo (a + BitVec.ofNat 64 xs.length) dq ys ⊢ ptsTo a dq (xs ++ ys) := by
  rw [AtomSep.ptsTo_append hNoWrap]; exact Entails.refl _

private def writeStderrAtV4Spec (ccId : CallConvId) (buf : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    ⌜∃ fd cnt, args = [.int .w64 fd, .int .w64 buf, .int .w64 cnt] ∧
      BitVec.truncate 32 fd = 2#32 ∧ cnt.toNat = bs.length ∧
      cnt < syscallErrThreshold ∧ (bs = [] → buf.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
    ptsTo buf dq bs ∗ stderrStream errBytes
  post := fun _ rets =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
    ptsTo buf dq bs ∗ stderrStream (errBytes ++ bs.take n)

/-- Placement-generic ProofLib V5 proof of `<std::sys::stdio::unix::Stderr as Write>::write_all`
looping over Musl `write(2, ...)`. -/
theorem unix_stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl)
    (hgot_osf : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hven_write : pl.veneerAt stderrWriteAllAtom.id 0x64 = none)
    (hwrite : ∀ (s err : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq s err)) :
    AbiCallOk onExit (pl.atomAddr stderrWriteAllAtom.id) ctx
      (unixStderrWriteAllSpec bufPtr dq bs errBytes) := by
  let pl' := stderrTwinRemap.apply pl
  refine abiCallOk_of_twin_entry (m := stderrTwinRemap) (aSrc := stderrWriteAllAtom)
    (aDst := phStderrWriteAllAtom) (by decide) ?_
  have hCode' : ctx ⊢ CodeAtomLoaded phStderrWriteAllAtom pl' :=
    ctx_codeAtomLoaded_of_checkTwin hcode stderrTwin_ok
  have hGot' : ctx ⊢ GotSlotFrozen pl' (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false) :=
    Entails.trans hgot_osf (gotSlotFrozen_of_remap (by decide))
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded phStderrWriteAllAtom stderrLiveHints pl' := by
    refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hLive => ?_)
    have hAll : ∀ r ∈ phStderrWriteAllAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        r.offset = 100 ∨ r.offset ∈ ([136, 164, 192, 264, 276, 284, 288] : List Nat) := by decide
    rcases hAll r hr hk with h100 | hCold
    · rw [h100]
      exact (stderrTwinRemap.apply_idMapsTo_veneer (dstId := phStderrWriteAllAtom.id)
        (srcId := stderrWriteAllAtom.id) (by decide) 0x64).trans hven_write
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCold
      rcases hCold with h | h | h | h | h | h | h <;> rw [h] at hLive <;>
        simp [isLiveAtomOffset, stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hLive
  let osfSym := "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"
  let osfGot := pl'.gotSlot (.sym osfSym false)
  let osfAddr := pl'.symAddr osfSym
  let symAddr : SymId → BitVec 64 := fun
    | 0 => osfGot
    | 1 => pl'.atomAddr { unit := "std_ph", idx := 102 }
    | 2 => pl'.atomAddr { unit := "std_ph", idx := 77 }
    | 3 => pl'.symAddr "write"
    | 4 => pl'.symAddr "__errno_location"
    | 5 => pl'.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions"
    | 6 => pl'.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner"
    | 7 => pl'.atomAddr { unit := "std_ph", idx := 108 }
    | 8 => pl'.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"
    | 9 => pl'.atomAddr { unit := "std_ph", idx := 8 }
    | 10 => pl'.symAddr "_Unwind_Resume"
    | 11 => pl'.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup"
    | 12 => pl'.atomAddr phStderrWriteAllAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s => if s == 3 then 32 else if s == 12 then 144 else 0
  let ext : arm64V4Arch.EnvCtx :=
    { symAddr := symAddr
      callConvs := cliPhStderrWriteAll_ccTable
      calls := fun sym cc spec => sym = 3 ∧ cc = 1 ∧ ∃ b s err, spec = writeStderrAtV4Spec 1 b dq s err
      callsInd := fun _ _ _ => False }
  have hWritePl' : pl'.symAddr "write" = pl.symAddr "write" :=
    stderrTwinRemap.apply_symAddr_of_none pl "write" rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId calleeCc sig spec hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, b, s, err, rfl⟩
    rw [show ext.callConvs.lookup 1 = some cliPhStderrWriteAll_cc from rfl] at hLk
    injection hLk with hCc; subst hCc
    have hSigEq : callConvToCallSig? cliPhStderrWriteAll_cc 32 .sysv = some (CallSig.c 3 1 32 .sysv) := rfl
    change callConvToCallSig? cliPhStderrWriteAll_cc 32 .sysv = some sig at hSig
    rw [hSigEq] at hSig; injection hSig with hS; subst hS
    change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl'.symAddr "write") _
    rw [hWritePl']
    have hWriteB : AbiCallOk onExit (pl.symAddr "write") ctx
        { stackNeed := 32
          pre := fun rb => ⌜rb.x1 = b ∧ BitVec.truncate 32 rb.x0 = 2#32 ∧ rb.x2.toNat = s.length ∧
            rb.x2 < syscallErrThreshold ∧ (s = [] → b.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗
            ptsTo b dq s ∗ stderrStream err
          post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (min s.length MAX_RW_COUNT)⌝ ∗
            ptsTo b dq s ∗ stderrStream (err ++ s.take (min s.length MAX_RW_COUNT)) } := by
      intro rb sp0 hsp hframe
      dsimp only at hframe ⊢
      refine Reaches.mono_pre (P' := ⌜rb.x1 = b ∧ BitVec.truncate 32 rb.x0 = 2#32 ∧
        rb.x2.toNat = s.length ∧ rb.x2 < syscallErrThreshold ∧
        (s = [] → b.toNat ≤ Arm64.USER_VA_LIMIT)⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun ⟨hEq, hfd, hlen, hthr, hzero⟩ => ?_)
      have hW := hwrite s err rb sp0 hsp hframe
      dsimp only [muslStderrWriteSpec] at hW
      rw [hEq] at hW
      refine Reaches.mono_pre ?_ hW
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_elim fun ⟨_, h⟩ => pure_intro h))))
    exact fnSpecAt_of_abiCallOk_v4 (cc := cliPhStderrWriteAll_cc) (stackNeed := 32)
      hSigEq rfl (Nat.le_refl 32)
      (fun rb => by
        dsimp only [writeStderrAtV4Spec, readCallConvArgs, cliPhStderrWriteAll_cc]
        refine pure_sepConj_elim_left fun ⟨fd, cnt, hEq, hfd, hlen, hthr, hzero⟩ => ?_
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _ at hEq
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        exact ent_pure_sep ⟨rfl, hfd, hlen, hthr, hzero⟩ (Entails.refl _))
      (fun _ rb' => by
        dsimp only [writeStderrAtV4Spec, readCallConvRets, cliPhStderrWriteAll_cc]
        exact pure_sepConj_elim_left fun hr =>
          ent_pure_sep (by change [Val.int .w64 rb'.x0] = _; rw [hr]) (Entails.refl _))
      hWriteB
  let mf : MidFn :=
    { fn := stderrLiveL2, cc := 0,
      abPred := FrameChunksAbLayout stderrLiveHints.frameSize stderrLiveHints.chunks }
  have hLower : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 12 mf) ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym hIndEq _ hEnv => by
      have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit phStderrWriteAllAtom
        pl' ctx cliPhStderrWriteAll_ccTable cliPhStderrWriteAll_cc stderrLiveHints stderrLiveL1
        envCtx 32 (fun d => stackOf d.sym) rfl (fun _ h => h) stderrLive_noTls hCode' hVenLive
        stderrLive_atom_ok (by decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hRes : pl'.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv ∧
              pl'.resolveTarget desc.target desc.addend = ext.symAddr desc.sym := by
            simp only [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints,
              List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, by
                dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, symAddr]
                simp; try rfl⟩
          rw [hRes.2.1] at hSig
          exact ⟨hRes.1, hRes.2.2.symm ▸ hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall⟩)
        (hDataRefs := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hIndStackLe := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hCallsInd := fun d _ _ _ _ hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hGotPairs := fun desc hMem => by
          rw [hSym]
          simp only [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints,
            List.mem_singleton] at hMem
          subst hMem
          exact ⟨by dsimp only [ext, symAddr, osfGot, osfSym]; simp [BitVec.add_zero], hGot'⟩)
        (hTlsDescRefs := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hIndCalls := fun _ _ _ _ _ _ h3 => by rw [hIndEq] at h3; exact False.elim h3)
        (hGotRefs := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hSyms := fun desc hMem => by
          rw [hSym]
          simp only [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;>
            (dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, symAddr]; simp; try rfl))
        (hNoTailAlloc := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hNoIndExt := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
        (hNoTailInd := rfl)
        (hJumpTablesExt := fun d hMem => by
          simp [stderrLiveHints, killBlocksHints, cliPhStderrWriteAll_hints] at hMem)
      exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := stderrLiveL1) rfl (Entails.refl _)
        (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx
          (inferInstance : SepPersistent ctx) stderrLiveL1 stderrLiveL2 ProofLib.V4.L2.L2Hints.default
          (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
          (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
          stderrLive_l2_ok)
        hL1
  let v4Spec : V4CallSpec SepProp :=
    ⟨0, fun args =>
        ⌜∃ a0, args = [.int .w64 a0, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsTo bufPtr dq bs ∗ stderrStream errBytes,
      fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)⟩
  have hBase := abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLower (sym := 12) (ccId := 0)
    (cc := cliPhStderrWriteAll_cc) (spec := v4Spec) (by rfl) (by rfl) fun args => by
    have hGotPts : ctx ⊢ ptsToU64 osfGot .discarded osfAddr :=
      Entails.trans hGot' (gotSlotFrozen_ptsToU64 osfSym)
    dsimp only [v4Spec]
    refine Entails.trans (sepConj_mono_left _ hGotPts) (ent_elim_pure_mid fun ⟨a0, hArgs, hNw, hThr⟩ => ?_)
    subst hArgs
    prog_inline; intro ab _hAb
    prog_enter; prog_steps_block
    by_cases hNil : bs = []
    · subst hNil
      rw [show (BitVec.ofNat 64 ([] : List (BitVec 8)).length == 0#64) = true from rfl]
      split
      · prog_enter; prog_steps_block; prog_enter; prog_steps_block
        refine Entails.trans (ent_pure_sep (by decide : [Val.int .w64 (0#64 ||| 0#64)] = [Val.int .w64 0#64]) (Entails.refl _)) ?_
        exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
      · rename_i hF; exact absurd rfl hF
    · have hPos0 : 0 < bs.length := List.length_pos_iff.mpr hNil
      have hNe0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
        have hLt64 : bs.length < 2 ^ 64 := by
          have : syscallErrThreshold.toNat < 2 ^ 64 := by decide
          omega
        bv_solve
      rw [hNe0]
      split
      · rename_i hT; cases hT
      prog_enter; prog_steps_block
      let cfg : arm64V4Arch.CallCfg := ({} : Arm64CallCfg)
      have hLoop : ∀ (fuel : Nat) (acc rem : List (BitVec 8)),
          acc ++ rem = bs → 0 < rem.length → rem.length ≤ fuel →
          (ptsToU64 osfGot .discarded osfAddr ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ acc)) ∗
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep stderrLiveL2.allocas ab ⊢
          wpBlockTerm (progArch arm64V4Arch .erased (MidProg.empty.add 12 mf) ext cfg (fun o _ => onExit o))
            .erased ext cfg stderrLiveL2 ab
            (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep stderrLiveL2.allocas ab ∗
              ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)))
            (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep stderrLiveL2.allocas ab ∗
              ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)))
            (fun o _ => onExit o)
            3 [.int .w64 ((progArch arm64V4Arch .erased (MidProg.empty.add 12 mf) ext cfg (fun o _ => onExit o)).symAddr ext 1),
               .int .w64 (BitVec.ofNat 64 rem.length),
               .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
               .int .w64 ((progArch arm64V4Arch .erased (MidProg.empty.add 12 mf) ext cfg (fun o _ => onExit o)).symAddr ext 2),
               .int .w64 (ab 0),
               .int .w64 (BitVec.zeroExtend W.w64.bits 2#32),
               .int .w64 osfAddr,
               .int .w64 (BitVec.zeroExtend W.w64.bits 1#32)] := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ hPos hLe; omega
        | succ fuel ih =>
          intro acc rem hSplit hPos hLe
          have hAccLen : acc.length + rem.length = bs.length := by
            rw [← List.length_append, hSplit]
          have hThrLt64 : syscallErrThreshold.toNat < 2 ^ 64 := by decide
          have hSplitNoWrap : acc.length + rem.length ≤ 2 ^ 64 := by omega
          have hRemToNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hRemThr : BitVec.ofNat 64 rem.length < syscallErrThreshold := by
            rw [BitVec.lt_def, hRemToNat]; omega
          have hPtsSplit : ptsTo bufPtr dq bs ⊢
              ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem := by
            rw [← hSplit]; exact ptsTo_split_at_len bufPtr dq acc rem hSplitNoWrap
          sep_apply hPtsSplit
          prog_enter; prog_steps_block
          let n := min rem.length MAX_RW_COUNT
          have hMaxPos : 0 < MAX_RW_COUNT := by decide
          have hMaxLt64 : MAX_RW_COUNT + 1 < 2 ^ 64 := by decide
          have hnPos : 0 < n := Nat.lt_min.mpr ⟨hPos, hMaxPos⟩
          have hnLeRem : n ≤ rem.length := Nat.min_le_left _ _
          have hnLeMax : n ≤ MAX_RW_COUNT := Nat.min_le_right _ _
          have hPackWrite : ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗
              stderrStream (errBytes ++ acc) ⊢
              (writeStderrAtV4Spec 1 (bufPtr + BitVec.ofNat 64 acc.length) dq rem (errBytes ++ acc)).pre
                [.int .w64 2#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
                 .int .w64 (BitVec.ofNat 64 rem.length)] := by
            dsimp only [writeStderrAtV4Spec]
            exact ent_pure_sep ⟨2#64, BitVec.ofNat 64 rem.length, rfl, rfl, hRemToNat, hRemThr,
              fun hN => by simp [hN] at hPos⟩ (Entails.refl _)
          sep_apply hPackWrite
          refine arm64WpProgOps_call_ext (spec := writeStderrAtV4Spec 1 (bufPtr + BitVec.ofNat 64 acc.length) dq rem (errBytes ++ acc))
            (by rfl) ⟨rfl, rfl, bufPtr + BitVec.ofNat 64 acc.length, rem, errBytes ++ acc, rfl⟩ (Entails.refl _) fun retsW => ?_
          dsimp only [writeStderrAtV4Spec]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜retsW = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗ _)
            (pure_sepConj_elim_left fun hrW => ?_)
          subst hrW
          have hPtsJoin : ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ⊢
              ptsTo bufPtr dq bs := by
            rw [← hSplit]; exact ptsTo_join_at_len bufPtr dq acc rem hSplitNoWrap
          sep_apply hPtsJoin
          prog_steps_block
          have hNeM1 : (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by bv_solve
          rw [hNeM1]; split; · rename_i hT; cases hT
          prog_enter; prog_steps_block
          have hNeZ : (BitVec.ofNat 64 n == 0#64) = false := by bv_solve
          rw [hNeZ]; split; · rename_i hT; cases hT
          prog_enter; prog_steps_block
          have hNotLt : evalCmpPred (ProofLib.V4.L2.cmpPredInvert CmpPred.uge) W.w64
              (BitVec.ofNat 64 rem.length) (BitVec.ofNat 64 n) = false := by
            dsimp only [ProofLib.V4.L2.cmpPredInvert, evalCmpPred, W.bits]
            rw [BitVec.ult, decide_eq_false_iff_not, hRemToNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hNotLt]; split; · rename_i hT; cases hT
          dsimp only [ProofLib.V4.L2.Fact.resolveAlias, ProofLib.V4.L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
          prog_enter; prog_steps_block
          dsimp only [ProofLib.V4.L2.Fact.resolveAlias, ProofLib.V4.L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
          prog_enter; prog_steps_block
          have hSubEq : BitVec.ofNat 64 rem.length - BitVec.ofNat 64 n =
              BitVec.ofNat 64 (rem.drop n).length := by
            rw [List.length_drop]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def, hRemToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hnLeRem),
              hRemToNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hPtrEq : (bufPtr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 n =
              bufPtr + BitVec.ofNat 64 (acc ++ rem.take n).length := by
            rw [List.length_append, List.length_take, Nat.min_eq_left hnLeRem,
              BitVec.ofNat_add, BitVec.add_assoc]
          have hErrEq : (errBytes ++ acc) ++ rem.take n = errBytes ++ (acc ++ rem.take n) := by
            rw [List.append_assoc]
          rw [hSubEq, hPtrEq, hErrEq]
          by_cases hDone : (rem.drop n).length = 0
          · rw [hDone, show (BitVec.ofNat 64 0 == 0#64) = true from rfl]
            split
            · have hDropNil : rem.drop n = [] := List.eq_nil_of_length_eq_zero hDone
              have hTakeAll : rem.take n = rem := by
                have := List.take_append_drop n rem
                rw [hDropNil, List.append_nil] at this; exact this
              rw [hTakeAll, hSplit]
              prog_enter; prog_steps_block; prog_enter; prog_steps_block
              refine Entails.trans (ent_pure_sep (by decide : [Val.int .w64 (0#64 ||| 0#64)] = [Val.int .w64 0#64]) (Entails.refl _)) ?_
              exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            · rename_i hF; exact absurd rfl hF
          · have hDropPos : 0 < (rem.drop n).length := Nat.pos_of_ne_zero hDone
            have hDropLen : (rem.drop n).length = rem.length - n := List.length_drop
            have hDropNe0 : (BitVec.ofNat 64 (rem.drop n).length == 0#64) = false := by
              have : (rem.drop n).length < 2 ^ 64 := by omega
              bv_solve
            rw [hDropNe0]; split; · rename_i hT; cases hT
            have hSplit' : (acc ++ rem.take n) ++ rem.drop n = bs := by
              rw [List.append_assoc, List.take_append_drop, hSplit]
            exact Entails.trans (by sep_perm) (ih (acc ++ rem.take n) (rem.drop n) hSplit' hDropPos (by omega))
      have hStart := hLoop bs.length [] bs rfl hPos0 (Nat.le_refl _)
      rw [show BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 from rfl,
        BitVec.add_zero, List.append_nil] at hStart
      exact hStart
  dsimp only [ext, symAddr, stackOf] at hBase
  refine AbiCallOk.conseq (Nat.le_refl 144) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [unixStderrWriteAllSpec, v4Spec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, hNw, hThr⟩ =>
      ent_pure_sep ⟨rb.x0, by
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
        rw [h1, h2], hNw, hThr⟩ (Entails.refl _)
  · dsimp only [unixStderrWriteAllSpec, v4Spec, readCallConvRets, cliPhStderrWriteAll_cc]
    refine pure_sepConj_elim_left fun hret => ?_
    change [Val.int .w64 rb'.x0] = _ at hret
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hret
    exact ent_pure_sep hret (Entails.refl _)

/-! ## Section 4: `drop_glue<Result<(), io::Error>>` on `Ok(())` (V5 Tier 1 `BufReaches`) -/

private def phDropIoAtom : CodeAtom :=
  LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom

private def dropIoLiveHints : Arm64AtomHints :=
  let s := [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg), (.x 23, .inReg),
    (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg), (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
    (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg), (.v 12, .inReg), (.v 13, .inReg),
    (.v 14, .inReg), (.v 15, .inReg)]
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [],
    blocks := [
      { off := 0, insnsLen := 1, entryLocs := [(.x 0, 0)], spOff := 0, saved := s, retState := .inReg, freeSlots := [] },
      { off := 4, insnsLen := 0, entryLocs := [], spOff := 0, saved := s, retState := .inReg, freeSlots := [], dead := true },
      { off := 72, insnsLen := 1, entryLocs := [(.x 0, 0)], spOff := 0, saved := s, retState := .inReg, freeSlots := [] }
    ] }

private def dropIoLiveL1 : V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks := [
      { params := [.int .w64], ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 2 [2] 1 [] },
      { params := [], ops := [], term := .unreachable },
      { params := [.int .w64], ops := [], term := .ret [0] }
    ] }

private theorem dropIoLive_atom_ok :
    checkArm64Atom phDropIoAtom cliPhDropIoResult_ccTable dropIoLiveHints dropIoLiveL1 = true := by
  decide +kernel

private theorem dropIoLive_noTls : fnUsesTlsBase dropIoLiveL1 = false := by decide +kernel

private theorem dropIo_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) :
    BufReaches (promoteFn dropIoLiveL1 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 0#64] nrs) ∧ m' = [])
      dropIoLiveL1.entry [.int .w64 0#64] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_pure 2; buf_branch
  · buf_enter; buf_ret; exact ⟨⟨_, rfl⟩, rfl⟩
  · rename_i hCond; exact False.elim (hCond rfl)

/-- Placement-generic ProofLib V5 proof of `core::ptr::drop_in_place<Result<(), io::Error>>`
on `Ok(())` (`x0 = 0`). -/
theorem drop_io_result_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id)
      ctx dropIoResultOkSpec := by
  let rustAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom
  let pl' := rebindPlSym pl rustAtom.id phDropIoAtom.id
  rw [show pl.atomAddr rustAtom.id = pl'.atomAddr phDropIoAtom.id from
    (AtomSep.ObjLink.rebindPlSym_atomAddr_self pl rustAtom.id phDropIoAtom.id).symm]
  have hCode' : ctx ⊢ CodeAtomLoaded phDropIoAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindSym (by decide) (by decide) (by decide))
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded phDropIoAtom dropIoLiveHints pl' := by
    refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => ?_)
    simp only [phDropIoAtom, LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom,
      List.mem_singleton] at hr
    subst hr
    exfalso; simp [isLiveAtomOffset, dropIoLiveHints] at hLive
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr phDropIoAtom.id) ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) cliPhDropIoResult_ccTable) cliPhDropIoResult_cc
      dropIoLiveHints.frameSize .sysv dropIoLiveL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit phDropIoAtom pl' ctx
      cliPhDropIoResult_ccTable cliPhDropIoResult_cc dropIoLiveHints dropIoLiveL1
      (Arm64EnvCtx.empty (fun _ => 0#64) cliPhDropIoResult_ccTable)
      rfl (fun _ h => h) dropIoLive_noTls hCode' hVenLive dropIoLive_atom_ok
      (fun _ _ _ _ _ _ _ h => False.elim h)
  let v4Spec : V4CallSpec SepProp :=
    ⟨0, fun args => ⌜args = [.int .w64 0#64]⌝, fun _ _ => ⌜True⌝⟩
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty dropIoLiveL1) rfl (Nat.le_refl 0) hLower v4Spec ?_ (fun _ _ => Entails.refl _) ?_
  · intro rb; dsimp only [dropIoResultOkSpec, v4Spec, readCallConvArgs, cliPhDropIoResult_cc]
    exact pure_elim fun hx0 => pure_intro (by change [Val.int .w64 rb.x0] = _; rw [hx0])
  · intro args ab; dsimp only [v4Spec]
    refine pure_elim fun hargs => ?_; subst hargs
    refine bufWitness_intro (ab := ab) (F := emp) (dropIo_bufReaches _ ab)
      (by dsimp only [interpBufMem, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm)
      (by dsimp only [interpBufMem, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; exact Entails.trans (AtomSep.affine_elim _) (pure_intro trivial))

end LibsignalBinary.Proofs.Cli.LinkPanicHookIo
