/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Generated.FreeDecomp
public import VerifiedLibraries.Mallocng.Generated.V4.LibcFreeV4
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Core.V5.MidProg.Semantics

import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Certificates & `MidProg` Definitions for `__libc_free` and `free` (`FreeV4`)

Placement-generic `Arm64AbiLowerSoundTermNoTpidrWith` lowering certificates and V5 `MidProg`
descriptors assembling out-of-source generated IR (`V4Fn`) and Cert 1+2 certificates for:
1. `freeAtom` (`free`, 1-instruction `b __libc_free` tail-call wrapper) + `free_wrap_v4_ok_withErrno`
   (proved via V5 `MidProg` + `Arm64ProgLinked` + `abiCallOk_of_wpProgCall`).
2. `libc_freeAtom` (`__libc_free`, 215 instructions / 60 blocks, shrink-wrapped 48-byte frame,
   19 `brk` dead blocks, standalone `ADRP`/`ADD`/`LDR` relocations, `DMB` + `LDAXR w` + `STLXR w`,
   5 direct callees), lowered through generated Cert 1 (`Generated/V4/LibcFreeV4`) + Cert 2.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5

public section

/-! ## 1. `SymId` Tables -/

@[expose] def lfSymMallocContext : SymId := 0
@[expose] def lfSymSizeClasses : SymId := 1
@[expose] def lfSymLibc : SymId := 2
@[expose] def lfSymMallocLock : SymId := 3

@[expose] def lfCallNontrivialFree : SymId := 10
@[expose] def lfCallUnlock : SymId := 11
@[expose] def lfCallErrno : SymId := 12
@[expose] def lfCallMunmap : SymId := 13
@[expose] def lfCallLock : SymId := 14
@[expose] def lfSymSelf : SymId := 15

abbrev freeWrapCallLibcFree : SymId := 0
abbrev freeWrapCcLibcFree : CallConvId := 1

/-- V5 `MidFn` descriptor for `libcFreeV4Fn` (`__libc_free`, `48`-byte shrink-wrapped frame). -/
@[expose] def libcFreeMidFn : MidFn where
  fn := libcFreeV4Fn
  cc := ccId1_0
  abPred := FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .pad 8]

/-- Single-function V5 `MidProg` containing `__libc_free`. -/
@[expose] def libcFreeProg : MidProg :=
  MidProg.add MidProg.empty lfSymSelf libcFreeMidFn

/-- V5 `progArch` specialization for `libcFreeProg`. -/
abbrev libcFreeArch (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) : V4Arch SepProp :=
  progArch arm64V4Arch .erased libcFreeProg envCtx cfg onExit

/-- Per-symbol stack needs for `libcFreeProg` and its external callees. -/
@[expose] def libcFreeStackOf : SymId → Nat
  | 10 => 1568
  | 11 => 1632
  | 12 => 1632
  | 13 => 1632
  | 14 => 1632
  | 15 => 1680
  | _ => 0

/-! ## 2. `freeAtom` (`free`) Generated V4 `NoTpidrWith` Lowering & Tail-Call Lift (`FreeDecomp`) -/

abbrev freeV4Fn : V4Fn := Generated.FreeDecomp.free_l2

/-- Placement-generic V4 `NoTpidrWith` lowering certificate for `freeAtom` (`0x0: b __libc_free`),
    parameterized by the callee's `stackNeed`. -/
theorem free_v4_lower {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (envCtx : Arm64EnvCtx) (stackNeed : Nat)
    (hCall : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 stackNeed .sysv = some sig →
      envCtx.calls freeWrapCallLibcFree freeWrapCcLibcFree spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_free") (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr freeAtom.id) ctx envCtx
      cc1_0 stackNeed .sysv (FrameChunksAbLayout 0 []) freeV4Fn := by
  have hven : ctx ⊢ AtomVeneersLoaded freeAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr _ => by
      have hoff : r.offset = 0x0 := by revert r hr; decide
      rw [hoff]; exact hpl.ven_free)
  have hLower := Generated.FreeDecomp.free_lowerSoundWith onExit pl ctx envCtx
    stackNeed (fun _ => stackNeed) hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [Generated.FreeDecomp.free_hints, List.mem_singleton] at hmem
      subst hmem
      have hcc_eq : calleeCc = cc1_0 := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall sig spec hsig hcall)
  have hcc : Generated.FreeDecomp.free_cc = cc1_0 := rfl
  rw [hcc] at hLower
  simpa [Generated.FreeDecomp.free_hints, Nat.zero_add] using hLower

/-- ProofLib V5 `MidProg` tail-call lift across `freeAtom` (`0x0: b __libc_free`) for any `AbiSpec`
    whose precondition/postcondition depend only on `x0` (`_hPreSplit` kept for signature compat). -/
theorem free_wrap_v4_ok_withErrno {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (_hPreSplit : ∀ rb : MachineRegs,
      spec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ spec.pre rb)
    (hPreX0 : ∀ rb : MachineRegs,
      spec.pre (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)) ⊢ spec.pre rb)
    (hPreBack : ∀ rb : MachineRegs,
      spec.pre rb ⊢ spec.pre (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)))
    (hPostX0 : ∀ rb rb' : MachineRegs,
      spec.post rb rb' ⊢
        spec.post (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb))
                  (writeCallConvLocs {} cc1_0.retLocs (readCallConvRets cc1_0 rb')))
    (hPostBack : ∀ rb rb' : MachineRegs,
      spec.post (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb))
                (writeCallConvLocs {} cc1_0.retLocs (readCallConvRets cc1_0 rb')) ⊢
        spec.post rb rb')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "free") ctx spec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := freeWrapCcLibcFree
    pre := fun args =>
      match args with
      | [.int .w64 x0] => spec.pre (writeCallConvLocs {} cc1_0.argLocs [.int .w64 x0])
      | _ => ⌜False⌝
    post := fun args rets =>
      spec.post (writeCallConvLocs {} cc1_0.argLocs args)
                (writeCallConvLocs {} cc1_0.retLocs rets)
  }
  have hFnSpec : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_free")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 spec.stackNeed .sysv) v4Spec) :=
    fnSpecAt_of_abiCallOk_seam (callConvToCallSig?_cc1_0 spec.stackNeed)
      (Nat.le_refl _) (fun rb => hPreX0 rb) (fun rb rb' _ => hPostX0 rb rb') hok
  let wrapSelfSym : SymId := 1
  let wrapMidFn : MidFn := {
    fn := freeV4Fn
    cc := freeWrapCcLibcFree
    abPred := FrameChunksAbLayout 0 []
  }
  let wrapProg : MidProg := MidProg.add MidProg.empty wrapSelfSym wrapMidFn
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s = wrapSelfSym then pl.atomAddr freeAtom.id else pl.symAddr "__libc_free"
    calls := fun sym ccId s => sym = freeWrapCallLibcFree ∧ ccId = freeWrapCcLibcFree ∧ s = v4Spec
    callsInd := fun _ _ _ => False
    callConvs := { lookup := fun c => if c = freeWrapCcLibcFree then some cc1_0 else none }
  }
  have hLinked : Arm64ProgLinked onExit ctx wrapProg envCtx (fun _ => spec.stackNeed) .sysv := {
    extSound := fun sym ccId calleeCc sig s _hNone hCall hLookup hSig => by
      rcases hCall with ⟨rfl, rfl, rfl⟩
      have hCcEq : calleeCc = cc1_0 := Option.some.inj (hLookup.symm.trans rfl)
      subst hCcEq
      have hSigEq : sig = CallSig.c 1 0 spec.stackNeed .sysv := by
        rw [callConvToCallSig?_cc1_0] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      exact hFnSpec
    fnLower := fun s mf cc envCtx' hLk hCc _hSym _hInd _hCcs hEnv => by
      by_cases hEq : s = wrapSelfSym
      · subst hEq
        rw [MidProg.lookup_add_eq] at hLk; cases hLk
        have hCcEq : cc = cc1_0 := Option.some.inj (hCc.symm.trans rfl)
        subst hCcEq
        exact free_v4_lower hpl hcode_wrap envCtx' spec.stackNeed
          (fun sig sp hSig hCall =>
            hEnv freeWrapCallLibcFree freeWrapCcLibcFree cc1_0 sig sp rfl hSig hCall)
      · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLk
        cases hLk
  }
  have hWrapOk : AbiCallOk onExit (envCtx.symAddr wrapSelfSym) ctx
      (V4CallSpec.toAbiSpec cc1_0 spec.stackNeed v4Spec) .sysv :=
    abiCallOk_of_wpProgCall (tp := 0#64) (sym := wrapSelfSym) (ccId := freeWrapCcLibcFree)
      hLinked rfl (callConvToCallSig?_cc1_0 spec.stackNeed) fun args => by
      cases args with
      | nil => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
      | cons a rest =>
        cases a with
        | int w x0 =>
          cases w with
          | w64 =>
            cases rest with
            | nil =>
              prog_inline
              intro ab _hab
              prog_enter
              exact wpOps_nil_erased
                (A := progArch arm64V4Arch .erased wrapProg envCtx { tlsBase := 0#64 } (fun o _ => onExit o))
                (wpProgTerm_tailCall_ext_noFrame (A := arm64V4Arch) (lm := .erased)
                  (spec := v4Spec) rfl ⟨rfl, rfl, rfl⟩ (Entails.refl _) (fun _ => Entails.refl _))
            | cons _ _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
          | _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
        | _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
  rw [hpl.sym_free]
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc1_0 spec.stackNeed v4Spec)
    (Nat.le_refl _) (fun rb => hPreBack rb) (fun rb rb' => hPostBack rb rb') hWrapOk

/-! ## 3. `libc_freeAtom` (`__libc_free`) V4 `NoTpidrWith` Lowering -/

private theorem libcFree_noTls : fnUsesTlsBase libcFreeV4L1 = false := by
  decide +kernel

private theorem libcFree_noSvc : fnUsesSyscall libcFreeV4L1 = false := by
  decide +kernel

private theorem libcFree_llscBlocksOk :
    checkArm64AtomLlscBlocks libc_freeAtom mallocngCallConvs libcFreeV4Hints libcFreeV4L1 = true := by
  decide +kernel

private theorem libcFree_staticMonOk :
    V5Helpers.fnStaticMonOk libcFreeV4L1
      (fun b => (V5Helpers.inferEntryMonList libcFreeV4L1)[b]?.join) = true := by
  decide +kernel

/-- Placement-generic V4 L2 `NoTpidrWith` lowering certificate for `libc_freeAtom` (`__libc_free`,
    `stackNeed = 1680`). -/
theorem libc_free_v4_lower {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (envCtx : Arm64EnvCtx)
    (hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc")
    (hSymLock : envCtx.symAddr lfSymMallocLock = pl.atomAddr malloc_lockAtom.id)
    (hNf : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_2 1568 .sysv = some sig →
      envCtx.calls lfCallNontrivialFree ccId2_2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "nontrivial_free") (V4CallSpec.toCallSpec sig spec))
    (hUnlock : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 1632 .sysv = some sig →
      envCtx.calls lfCallUnlock ccId1_0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__unlock") (V4CallSpec.toCallSpec sig spec))
    (hErrno : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc0_1 1632 .sysv = some sig →
      envCtx.calls lfCallErrno ccId0_1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location") (V4CallSpec.toCallSpec sig spec))
    (hMunmap : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 1632 .sysv = some sig →
      envCtx.calls lfCallMunmap ccId2_1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "munmap") (V4CallSpec.toCallSpec sig spec))
    (hLock : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 1632 .sysv = some sig →
      envCtx.calls lfCallLock ccId1_0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__lock") (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr libc_freeAtom.id) ctx envCtx
      cc1_0 1680 .sysv
      (FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .pad 8]) libcFreeV4Fn := by
  have hven : ctx ⊢ AtomVeneersLoaded libc_freeAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x2c0 ∨ r.offset = 0x2d0 ∨ r.offset = 0x2d8 ∨
          r.offset = 0x2ec ∨ r.offset = 0x2fc := by
        revert r hr hkind; decide
      rcases hoff with h | h | h | h | h <;> rw [h]
      · exact hpl.ven_lf_nf
      · exact hpl.ven_lf_unlock
      · exact hpl.ven_lf_errno
      · exact hpl.ven_lf_munmap
      · exact hpl.ven_lf_lock)
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr libc_freeAtom.id) ctx envCtx
      cc1_0 1680 .sysv
      (FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .pad 8]) libcFreeV4L1 := by
    refine V5Helpers.arm64AbiLowerSoundTermNoTpidrWith_of_mon
      (fun b => (V5Helpers.inferEntryMonList libcFreeV4L1)[b]?.join) libcFree_staticMonOk ?_
    simpa only [show libcFreeV4Hints.frameSize = 48 from rfl,
        show libcFreeV4Hints.chunks = [.saved, .saved, .saved, .saved, .saved, .pad 8] from rfl] using
      arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith_noTls onExit libc_freeAtom pl ctx
        mallocngCallConvs cc1_0 libcFreeV4Hints libcFreeV4L1 envCtx
        1632 (fun d => d.stackNeed)
        rfl (fun _ hl => hl) hcode hven libcFreeV4_cert1 libcFree_noTls libcFree_noSvc
        (fun d hd => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hcc hsig hcall ⊢
          · have hcc_eq : calleeCc = cc2_2 := by
              have : mallocngCallConvs.lookup 7 = some cc2_2 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            change ctx ⊢ FnSpecAt onExit (pl.atomAddr nontrivial_freeAtom.id) (V4CallSpec.toCallSpec sig spec)
            rw [← hpl.sym_nontrivial_free]
            exact hNf sig spec hsig hcall
          · have hcc_eq : calleeCc = cc1_0 := by
              have : mallocngCallConvs.lookup 2 = some cc1_0 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hUnlock sig spec hsig hcall
          · have hcc_eq : calleeCc = cc0_1 := by
              have : mallocngCallConvs.lookup 0 = some cc0_1 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, hpl.sym_errno_alias] using hErrno sig spec hsig hcall
          · have hcc_eq : calleeCc = cc2_1 := by
              have : mallocngCallConvs.lookup 3 = some cc2_1 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hMunmap sig spec hsig hcall
          · have hcc_eq : calleeCc = cc1_0 := by
              have : mallocngCallConvs.lookup 2 = some cc1_0 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hLock sig spec hsig hcall)
        (fun desc hmem => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only
          · change envCtx.symAddr lfSymMallocContext + 0#64 = pl.resolveTarget (.sym "__malloc_context" false) 0
            simp [LinkPlacement.resolveTarget, hSymCtx, hpl.sym_malloc_context]
          · change envCtx.symAddr lfSymSizeClasses + 0#64 = pl.resolveTarget (.sym "__malloc_size_classes" false) 0
            simp [LinkPlacement.resolveTarget, hSymSc, hpl.sym_size_classes]
          · change envCtx.symAddr lfSymLibc + 0#64 = pl.resolveTarget (.sym "__libc" false) 0
            simp [LinkPlacement.resolveTarget, hSymLibc]
          · change envCtx.symAddr lfSymMallocLock + 0#64 = pl.resolveTarget (.sym "__malloc_lock" false) 0
            simp [LinkPlacement.resolveTarget, hSymLock, hpl.sym_malloc_lock])
        (hMonOk := libcFree_llscBlocksOk)
  have hPersEmp : arm64V4Arch.logic.Persistent emp := by
    change SepPersistent emp; infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp libcFreeV4Fn libcFreeV4L1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPersEmp
      libcFreeV4L1 libcFreeV4Fn L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) libcFreeV4_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (show libcFreeV4Fn.allocas = libcFreeV4L1.allocas from rfl)
    (by sep_frame : ctx ⊢ emp) hRef hL1

end

end VerifiedLibraries.Mallocng
