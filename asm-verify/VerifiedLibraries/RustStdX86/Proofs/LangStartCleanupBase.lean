/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ABI.RodataRelocCore
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCall
public import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
public import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.MakeHandler
public import VerifiedLibraries.RustStdX86.Proofs.DropHandler
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.V4.L1StateRel
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
/-!
# Turnkey `std::rt::lang_start_internal` Dependencies & End-to-End Composition

Closes Gap 4 of `RustStdX86`:
1. `stdoutCleanupInit_end_to_end_fnSpecAt`: composes `OnceLockInit.onceLockInitStdoutCleanup_fnSpecAt`
   with `OnceCall.onceCall_cold_fnSpecAt` (`ignorePoisoning = true`), `OnceCallTail.roData_vtable_slot20`,
   and `OnceLeaves.stdoutCleanupInitClosure_fnSpecAt`.
2. `rtCleanupClosure_fnSpecAt`: placement-generic symbolic execution of the `std::rt::cleanup`
   `Once::call_once` closure for both cold (`STDOUT.once = 3#32`) and warm (`STDOUT.once = 0#32`)
   `STDOUT` states, using `TlsGd.step_tlsgd_le16_w5`, `RuntimeLeaves.dropGlueLineWriterStdout_fnSpecAt`,
   and `DropHandler.dropHandler_fnSpecAt`.
3. `rtCleanupOnceCall_fnSpecAt`: composes `OnceCall.onceCall_cold_fnSpecAt` (`ignorePoisoning = false`)
   with `OnceCallTail.roData_vtable_slot20` and `rtCleanupClosure_fnSpecAt` to discharge
   `LangStart.lsOnceCallFnSpec`.
4. `lang_start_internal_end_to_end_fnSpecAt`: turnkey whole-entry `FnSpecAt` for
   `std::rt::lang_start_internal` discharging `TlsGdSliceSpec` via `TlsGd.langStart_tlsGdSliceSpec`,
   `make_handler` via `MakeHandler.makeHandler_{active,install}_fnSpecAt`, and `rt::cleanup`
   via `rtCleanupOnceCall_fnSpecAt`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

public section

/-- Code atom for the `std::rt::cleanup` `Once::call_once` closure. -/
public abbrev rtCleanupClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom

/-- `FnOnce` vtable data atom for the `STDOUT` cleanup initializer closure. -/
public abbrev stdoutCleanupVtableAtom : ObjDataAtom :=
  lanon_0563f8ce440dee261f897387ebbb08db_6Atom

/-- `FnOnce` vtable data atom for the `std::rt::cleanup` closure. -/
public abbrev rtCleanupVtableAtom : ObjDataAtom :=
  lanon_0563f8ce440dee261f897387ebbb08db_10Atom

/-- `CodeAtom` for `drop_glue<LineWriter<StdoutRaw>>`. -/
public abbrev dropGlueLineWriterStdoutAtom : CodeAtom :=
  rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKAtom

/-- `CodeAtom` for the `STDOUT` cleanup `OnceLock::initialize` closure. -/
public abbrev stdoutCleanupInitClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcAtom

/-- `STDOUT` state resource before `rt::cleanup`:
    - Cold (`onceVal = 3#32`): uninitialized payload `stdoutLockUninitFields` + `Once = 3#32` + 7-byte pad.
    - Warm (`onceVal = 0#32`): initialized `stdoutLockInitFields` + `Once = 0#32` + 7-byte pad. -/
@[expose] def rtCleanupStdoutPre (pl : LinkPlacement) (stdoutOnceVal : BitVec 32)
    (cap bufPtr : BitVec 64) (pad7 : List (BitVec 8)) : X86.SepProp :=
  ⌜pad7.length = 7⌝ ∗
  X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full stdoutOnceVal ∗
  X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗
  if stdoutOnceVal = 0#32 then
    stdoutLockInitFields (stdoutGlobalAddr pl) cap bufPtr
  else
    stdoutLockUninitFields (stdoutGlobalAddr pl)

/-- `STDOUT` state resource after `rt::cleanup`: dummy initialized `LineWriter` (`cap = 0`, `ptr = 1`),
    `Once = 0#32`, and 7 uninitialized padding bytes at `+0x31..+0x38`. -/
@[expose] def rtCleanupStdoutPost (pl : LinkPlacement) : X86.SepProp :=
  X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
  X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7 ∗
  stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64

/-- `FnSpec` for the `std::rt::cleanup` `Once::call_once` closure (`rdi = argPtr`,
    `[argPtr] = flagPtr`, `[flagPtr] = 1#8`). -/
@[expose] def rtCleanupClosureFnSpec (argPtr flagPtr : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = argPtr⌝ ∗
          X86.ptsToU64 argPtr .full flagPtr ∗
          X86.ptsTo flagPtr .full [1#8] ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 argPtr .full flagPtr ∗
        X86.ptsTo flagPtr .full [0#8] ∗ Q }

end

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Turnkey `STDOUT` Cleanup `OnceLock::initialize` Composition
-- ═════════════════════════════════════════════════════════════════════════════

public theorem stdoutCleanupInit_end_to_end_fnSpecAt {runCfg : X86.RunCfg}
    {tls : Option (BitVec 64)} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (flagPtr : BitVec 64) (flag0 : BitVec 8)
    (hFlagNe : flagPtr ≠ 0#64)
    (hOnceCallAddr : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitCleanupAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hCodeClosure : ctx ⊢ CodeAtomLoaded stdoutCleanupInitClosureAtom pl)
    (hVtable : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hErrDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false)) :
    FnSpecAt runCfg (pl.atomAddr onceLockInitCleanupAtom.id) ctx
      (onceLockInitCleanupFnSpec pl flagPtr flag0 3#32
        (stdoutLockUninitFields (stdoutGlobalAddr pl))
        (X86.ptsTo flagPtr .full [1#8] ∗
         stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
        432 tls) := by
  have hVt20 : ctx ⊢ X86.ptsToU64 (pl.atomAddr stdoutCleanupVtableAtom.id + 0x20#64) .discarded
      (pl.atomAddr stdoutCleanupInitClosureAtom.id) :=
    X86.Entails.trans hVtable (roData_vtable_slot20 stdoutCleanupVtableAtom pl stdoutCleanupInitClosureAtom.id)
  refine onceLockInitStdoutCleanup_fnSpecAt flagPtr flag0 3#32
    (stdoutLockUninitFields (stdoutGlobalAddr pl))
    (X86.ptsTo flagPtr .full [1#8] ∗
     stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
    368 hCodeInit hNoExt hOnceCallDef hOnceCallGot
    (fun h0 => absurd h0 (by decide))
    (fun _ => ⟨rfl, fun tuplePtr argPtr p3 => ?_⟩)
  rw [hOnceCallAddr]
  have hClo := stdoutCleanupInitClosure_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    argPtr tuplePtr flagPtr (stdoutGlobalAddr pl) flag0 hCodeClosure hNoExt hUnwrapDef hUnwrapGot
  have hCloFramed : FnSpecAt runCfg (pl.atomAddr stdoutCleanupInitClosureAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 256
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ =>
                ⌜a0 = argPtr⌝ ∗
                (X86.ptsToU64 argPtr .full tuplePtr ∗
                 X86.ptsToU64 tuplePtr .full flagPtr ∗
                 X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
                 X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗
                 X86.ptsTo flagPtr .full [flag0] ∗
                 stdoutLockUninitFields (stdoutGlobalAddr pl))
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU64 argPtr .full tuplePtr ∗
              X86.ptsToU64 tuplePtr .full 0#64 ∗
              X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
              X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗
              X86.ptsTo flagPtr .full [1#8] ∗
              stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64 } } := by
    intro rb retAddr cap hAlign hDf hCap
    have h1 := hClo rb retAddr cap hAlign hDf hCap
    dsimp only [stdoutCleanupInitClosureFnSpec] at h1 ⊢
    rw [Helpers.readCallConvArgs_sysv6] at h1 ⊢
    dsimp only at h1 ⊢
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = argPtr⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun hEq => ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              (X86.ptsToU64 argPtr .full tuplePtr ∗ X86.ptsToU64 tuplePtr .full flagPtr ∗
               X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
               X86.ptsTo flagPtr .full [flag0] ∗ stdoutLockUninitFields (stdoutGlobalAddr pl))) ∗
             X86.ptsToU64 (tuplePtr + 0x10#64) .full p3)) ?_
      refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left ⟨hEq, hFlagNe⟩ X86.Entails.rfl))))))))
      (X86.Reaches.mono_post (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (tuplePtr + 0x10#64) .full p3) h1))
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    sep_perm
  have hOc := onceCall_cold_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    (stdoutGlobalAddr pl + 0x38#64) argPtr (pl.atomAddr stdoutCleanupVtableAtom.id)
    (pl.atomAddr stdoutCleanupInitClosureAtom.id) true
    (X86.ptsToU64 argPtr .full tuplePtr ∗
     X86.ptsToU64 tuplePtr .full flagPtr ∗
     X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
     X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗
     X86.ptsTo flagPtr .full [flag0] ∗
     stdoutLockUninitFields (stdoutGlobalAddr pl))
    (X86.ptsToU64 argPtr .full tuplePtr ∗
     X86.ptsToU64 tuplePtr .full 0#64 ∗
     X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
     X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗
     X86.ptsTo flagPtr .full [1#8] ∗
     stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
    256 hCodeOnceCall hNoExt hVt20
    (fun _ => ⟨hSysDef, hErrDef, hSysGot, hErrGot⟩)
    (fun h => absurd h (by decide))
    hCloFramed
  intro rb retAddr cap hAlign hDf hCap
  have h1 := hOc rb retAddr cap hAlign hDf hCap
  dsimp only [onceCallColdFnSpec] at h1 ⊢
  refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) h1)
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
    X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
  sep_perm

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Private Step, Decode, & Relocation Helpers for `rt::cleanup` Closure
-- ═════════════════════════════════════════════════════════════════════════════

public theorem elim_agree0_lsd {rb : X86Regs} {P : X86.SepProp} :
    ((∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ P) ⊢
      (X86.regsOwn rb ∗ P) := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [← X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

public theorem step_bind_lsd {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C0 P1 Q1 R P0 : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc (C0 ∗ P1) (fun pc' => ⌜pc' = nextPc⌝ ∗ C0 ∗ Q1))
    (hpre : P0 ⊢ (C0 ∗ P1) ∗ R)
    (hk : X86.Reaches cfg nextPc (Q1 ∗ R) Q) :
    X86.Reaches cfg pc P0 Q :=
  X86.Reaches.mono_pre hpre
    (X86.Reaches.trans (X86.Reaches.frame R hstep) fun pc' =>
      X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = nextPc⌝ ∗ (C0 ∗ (Q1 ∗ R))))
        (X86.reaches_pure_elim fun hpc => by
          subst hpc
          exact X86.Reaches.mono_pre (X86.sepConj_elim_right C0 (Q1 ∗ R)) hk))

public theorem step_bind_exists_lsd {cfg : RunCfg} {pc nextPc : BitVec 64} {α : Type}
    {C0 C P1 R P0 : X86.SepProp} [X86.SepPersistent C0] {Q1 : α → X86.SepProp} {p : α → Prop}
    {Q : BitVec 64 → X86.SepProp}
    (hcode : C0 ⊢ C)
    (hstep : X86.Reaches cfg pc (C ∗ P1) (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q1 x))
    (hpre : P0 ⊢ (C0 ∗ P1) ∗ R)
    (hk : ∀ x : α, p x → X86.Reaches cfg nextPc (Q1 x ∗ R) Q) :
    X86.Reaches cfg pc P0 Q := by
  have h1 := step_with_code hcode hstep
  refine X86.Reaches.mono_pre hpre (X86.Reaches.trans (X86.Reaches.frame R h1) fun pc' => ?_)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = nextPc⌝ ∗ _))
    (X86.reaches_pure_elim fun hpc => ?_)
  subst hpc
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ x : α, ⌜p x⌝ ∗ Q1 x) ∗ (C0 ∗ R))) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun x => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜p x⌝ ∗ (C0 ∗ (Q1 x ∗ R)))) ?_
  refine X86.reaches_pure_elim fun hx => ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_right C0 (Q1 x ∗ R)) (hk x hx)

public theorem rflags_df_of_agree_af_lsd {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) : rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

public theorem rflags_zf_of_agree_af_lsd {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) : rb1.rflags.zf = rb2.rflags.zf :=
  h.2.2.1.2.2.2.1 (by decide)

public theorem readReg64_of_agree0_lsd {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg64) :
    rb1.readReg64 r = rb2.readReg64 r :=
  h.1 r (by simp [BitVec.getLsbD_zero])

public theorem bv64_and_mask64_lsd (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

public theorem bv8_and_mask8_trunc8_lsd (imm : BitVec 64) :
    (imm &&& 0xff#64).truncate 8 = imm.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have : (0xff#64 : BitVec 64).getLsbD i = true := by
    have hNat : (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
    rw [BitVec.getLsbD, hNat]; exact (Nat.testBit_two_pow_sub_one 8 i).trans (by simp [hi])
  simp [this]

public theorem mem_write8_eq_writeBytes_lsd (m : AsmCore.Memory) (a : BitVec 64) (b : BitVec 8) :
    m.write8 a b = m.writeBytes a [b] := by
  simp [AsmCore.Mem.writeBytes]

public theorem mem_read64_of_leBytes64_lsd {m : AsmCore.Memory} {a v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (a + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 a = v := by
  have hb : ∀ i : Nat, i < 8 → m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes64]; omega)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes64] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read64, BitVec.add_zero,
    show m.read8 a = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

public theorem mem_read32_of_leBytes32_lsd {m : AsmCore.Memory} {a : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (a + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 a = v := by
  have hb : ∀ i : Nat, i < 4 → m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes32]; omega)
    rcases i with _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes32] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read32, BitVec.add_zero,
    show m.read8 a = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

public theorem le128_pow64_lsd : 16 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide))

public theorem le64_pow64_lsd : 64 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by decide))

/-- `mov BYTE PTR [base + disp], imm8` overwriting an initialized 1-byte cell. -/
public theorem step_mov_mem8_imm_ptsTo_lsd {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs} {oldB : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let newB := imm.truncate 8
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full [oldB])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [newB]) := by
  intro addr newB
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := [oldB]) (bsNew := [newB])
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec rfl fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite addr 1 = true := hWr
  have hMask : (imm &&& 0xff#64).truncate 8 = newB := bv8_and_mask8_trunc8_lsd imm
  have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [newB])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr1' : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hWr1
    rw [hWr1']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write8_eq_writeBytes_lsd, hMask]; rfl
  dsimp only; rw [hres]
  have hlen1 : ([newB] : List (BitVec 8)).length ≤ 2 ^ 64 := Nat.le_trans (by simp) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen1,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen1 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov BYTE PTR [base + disp], imm8` into an uninitialized 1-byte slot. -/
public theorem step_mov_mem8_imm_uninit_lsd {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let newB := imm.truncate 8
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [newB]) := by
  intro addr newB
  have hLen1 : ([newB] : List (BitVec 8)).length = 1 := rfl
  refine X86.Reaches.mono_pre (by rw [hLen1]; exact X86.Entails.rfl)
    (X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
      (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
        (addr := addr) (rb' := rb) (bsNew := [newB])
        (ug := 0#16) (uf := RFlagsMask.none)
        hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_))
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite addr 1 = true := hWr
  have hMask : (imm &&& 0xff#64).truncate 8 = newB := bv8_and_mask8_trunc8_lsd imm
  have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [newB])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr1' : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hWr1
    rw [hWr1']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write8_eq_writeBytes_lsd, hMask]; rfl
  dsimp only; rw [hres]
  have hlen1 : ([newB] : List (BitVec 8)).length ≤ 2 ^ 64 := Nat.le_trans (by simp) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen1,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen1 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `cmp r8, imm8` (`al/cl/dl/bl`). -/
public theorem step_cmp_reg8_imm_lsd {cfg : RunCfg} {pc imm : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg8} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg8 r) (.imm imm), bs.length)) :
    let rf := (computeSub .B8 ((rb.readReg8 r).zeroExtend 64) (imm &&& 0xff#64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _
    (X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hAg => by
      rw [← X86Regs.agreeExcept_zero_iff.mp hAg]; exact X86.Entails.rfl))
    (X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := rb.setRFlags rf) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_)
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .cmp .B8 (.reg8 r) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, opSizeMask, rf]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mov [rip + disp], src64` overwriting an 8-byte RIP-relative global. -/
public theorem step_mov_rip_mem64_reg64_lsd {cfg : RunCfg} {pc disp oldVal : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (ripAddrDh disp)) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let v := rb.readReg64 src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full v) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (ripAddrDh disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 v))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, writeOpSize, CpuState.readRegSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 v).length ≤ 2 ^ 64 := Nat.le_trans (by simp [AsmCore.leBytes64]) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `mov [rip + disp], src32` overwriting a 4-byte RIP-relative global. -/
public theorem step_mov_rip_mem32_reg32_lsd {cfg : RunCfg} {pc disp : BitVec 64} {oldVal : BitVec 32}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (ripAddrDh disp)) (.reg src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let v := (rb.readReg64 src).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full v) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hTrunc : ((s.readReg32 src).zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v, CpuState.readReg32, X86Regs.readReg64, X86Regs.ofState,
      BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hi64 : i < 64 := by omega
    simp [hi64]
  have hres : X86.execInstPure (.mov .D32 (.mem (ripAddrDh disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 v))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, writeOpSize, CpuState.readRegSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    rw [hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write32_eq_writeBytes]
    rw [hTrunc]
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 v).length ≤ 2 ^ 64 := Nat.le_trans (by simp [AsmCore.leBytes32]) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `cmp QWORD PTR [rip + disp], imm64` when `[addr] = imm` (existentialized flags with `zf = true`). -/
public theorem step_cmp_rip_mem64_imm_eq_lsd {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} {dq : Dfrac}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (ripAddrDh disp)) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr dq imm)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rb.rflags.df⌝ ∗
          X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr dq imm) := by
  intro addr
  let rf := (computeSub .Q64 imm imm false rb.rflags.df).2
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  have hdf : rf.df = rb.rflags.df := by simp [rf, computeSub]
  refine X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans elim_agree0_lsd
      (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨hzf, hdf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rf' : RFlags =>
          ⌜rf'.zf = true ∧ rf'.df = rb.rflags.df⌝ ∗
            X86.regsOwn (rb.setRFlags rf') ∗ X86.ptsToU64 addr dq imm) rf))))
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := dq) (memBs := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = imm := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (ripAddrDh disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, evalAddr,
      evalEffectiveOffset, ripAddrDh, readOpSize, OpSize.bytes, opSizeMask, rf]
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_lsd]
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = imm := hVal
    rw [hRd8', hVal']; rfl
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem mem_read128_of_leBytes128_lsd {m : AsmCore.Memory} {addr : BitVec 64} {v : BitVec 128}
    (h : ∀ i (hi : i < (AsmCore.leBytes128 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes128 v)[i]'hi) :
    m.read128 addr = v := by
  have hlen128 : (AsmCore.leBytes128 v).length = 16 := rfl
  have hlo : m.read64 addr = v.extractLsb' 0 64 := by
    apply mem_read64_of_leBytes64_lsd; intro i hi
    have hlen64 : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl
    have hi16 : i < (AsmCore.leBytes128 v).length := by rw [hlen128]; omega
    rw [h i hi16]; unfold AsmCore.leBytes128; exact List.getElem_append_left hi
  have hhi : m.read64 (addr + 8#64) = v.extractLsb' 64 64 := by
    apply mem_read64_of_leBytes64_lsd; intro i hi
    have hlen64a : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl
    have hlen64b : (AsmCore.leBytes64 (v.extractLsb' 64 64)).length = 8 := rfl
    have hi16 : 8 + i < (AsmCore.leBytes128 v).length := by rw [hlen128]; omega
    rw [show addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) by bv_omega, h (8 + i) hi16]
    have hApp : (AsmCore.leBytes128 v)[8 + i]'hi16 =
        (AsmCore.leBytes64 (v.extractLsb' 0 64) ++ AsmCore.leBytes64 (v.extractLsb' 64 64))[8 + i]'(by
          simp only [List.length_append, hlen64a, hlen64b]; omega) := rfl
    rw [hApp, List.getElem_append_right (by rw [hlen64a]; omega)]
    simp only [hlen64a, Nat.add_sub_cancel_left]
  unfold AsmCore.Mem.read128
  rw [hlo, hhi]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : k < 64
  · simp [h64]
  · have h64' : k - 64 < 64 := by omega
    have hAdd : 64 + (k - 64) = k := by omega
    simp [h64, h64', hAdd]

/-- `movups dst, [base + disp]` (unaligned 128-bit SSE load). -/
public theorem step_movups_xmm_mem128_lsd {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 128}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.xmm dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU128 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst v) ∗ X86.ptsToU128 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeXmm dst v) (q := q) (memBs := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  have hBase : s.readReg64 base = rb.readReg64 base := congrArg (fun r : X86Regs => r.readReg64 base) hrb
  have hRd16 : s.mem.canRead addr 16 = true := hRd
  have hVal : s.mem.read128 addr = v := mem_read128_of_leBytes128_lsd hRdBs
  have hres : X86.execInstPure (.sseMove128 .movups (.xmm dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeXmm dst v).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128,
      evalAddr, evalEffectiveOffset, baseDispAddr]
    have hnotal : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := by decide
    simp only [hnotal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [hBase, hrip]
    have hRd16' : s.mem.canRead (rb.readReg64 base + disp) 16 = true := hRd16
    have hVal' : s.mem.read128 (rb.readReg64 base + disp) = v := hVal
    rw [hRd16', hVal']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

public theorem mem_write_pure_obligations_lsd {s : X86.State} {nextPc addr : BitVec 64}
    {rb' : X86Regs} {bs : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hreg : X86Regs.ofState s = rb')
    (hlen : bs.length ≤ 2 ^ 64) :
    let res := EvalResult.pure ((s.setMem (s.mem.writeBytes addr bs)).setRip nextPc)
    res.state.status = .Running ∧ res.state.rip = nextPc ∧
    X86Regs.ofState res.state = rb' ∧
    (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
    (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
    (∀ (i : Nat) (hi : i < bs.length),
      res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < bs.length → res.state.mem.cells a = s.mem.cells a) ∧
    res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
    res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none :=
  ⟨hrun, rfl, hreg, fun a => X86.mem_writeBytes_perm s.mem addr bs a,
   fun a => X86.mem_writeBytes_anon s.mem addr bs a,
   X86.mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => X86.mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

/-- `movups [rip + disp], src` (unaligned 128-bit RIP-relative SSE store). -/
public theorem step_movups_rip_mem128_xmm_lsd {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : XmmReg} {rb : X86Regs} {vOld : BitVec 128}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem (ripAddrDh disp)) (.xmm src), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let v := rb.readXmm src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU128 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU128 addr .full v) := by
  intro addr v
  have hlenOld : (AsmCore.leBytes128 vOld).length = 16 := rfl
  have hlenNew : (AsmCore.leBytes128 v).length = 16 := rfl
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb := rb) (rb' := rb)
      (bsOld := AsmCore.leBytes128 vOld) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by rw [hlenOld, hlenNew])
      fun s hrun hrip hrb hWr _ _ => ?_)
  have hSrc : s.readXmm src = v := congrArg (fun r : X86Regs => r.readXmm src) hrb
  rw [hlenNew] at hWr
  have haddrS : evalAddr s (ripAddrDh disp) bs.length = addr := by
    dsimp only [evalAddr, evalEffectiveOffset, ripAddrDh, addr]
    simp only [Bool.false_eq_true, ↓reduceIte, hrip]
  have hres : X86.execInstPure (.sseMove128 .movups (.mem (ripAddrDh disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hSrc, haddrS, hWr, hrip]
    have hnotal : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := by decide
    simp only [hnotal, Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      X86.mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_lsd hrun hrb (by rw [hlenNew]; exact Nat.le_trans (by decide) le128_pow64_lsd)

/-- `inc QWORD PTR [rip + disp]` (existentialized flags preserving `df`). -/
public theorem step_inc_rip_mem64_lsd {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc .Q64 (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rf : RFlags, ⌜rf.df = rb.rflags.df⌝ ∗
          X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr .full (v + 1#64)) := by
  intro addr
  let p := computeAdd .Q64 v 1#64 false rb.rflags.df
  let rf : RFlags := { p.2 with cf := rb.rflags.cf }
  have hRes : p.1 = v + 1#64 := by
    simp only [p, computeAdd, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      bv64_and_mask64_lsd]
    bv_omega
  have hdf : rf.df = rb.rflags.df := by simp [rf, p, computeAdd]
  refine X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans elim_agree0_lsd
      (X86.Entails.trans (X86.pure_sepConj_intro_left hdf X86.Entails.rfl)
        (X86.sepExists_intro (fun rf' : RFlags =>
          ⌜rf'.df = rb.rflags.df⌝ ∗
            X86.regsOwn (rb.setRFlags rf') ∗ X86.ptsToU64 addr .full (v + 1#64)) rf))))
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes64 v) (bsNew := AsmCore.leBytes64 (v + 1#64))
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.unary .inc .Q64 (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 (v + 1#64)))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := hVal
    rw [hRd8', hVal', hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (computeAdd .Q64 v 1#64 false s.rflags.df).1 = v + 1#64 := hRes
    rw [h1, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (v + 1#64)).length ≤ 2 ^ 64 :=
    Nat.le_trans (by simp [AsmCore.leBytes64]) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `dec DWORD PTR [rip + disp]` when value is `1#32` (writes `0#32`, `zf = true`, preserves `df`). -/
public theorem step_dec_rip_mem32_one_lsd {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .D32 (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full 1#32)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rb.rflags.df⌝ ∗
          X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full 0#32) := by
  intro addr
  let p := computeSub .D32 ((1#32 : BitVec 32).zeroExtend 64) 1#64 false rb.rflags.df
  let rf : RFlags := { p.2 with cf := rb.rflags.cf }
  have hRes : p.1.truncate 32 = 0#32 := by
    simp only [p, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide
  have hzf : rf.zf = true := by
    simp only [rf, p, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide
  have hdf : rf.df = rb.rflags.df := by simp [rf, p, computeSub]
  refine X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans elim_agree0_lsd
      (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨hzf, hdf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rf' : RFlags =>
          ⌜rf'.zf = true ∧ rf'.df = rb.rflags.df⌝ ∗
            X86.regsOwn (rb.setRFlags rf') ∗ X86.ptsToU32 addr .full 0#32) rf))))
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes32 1#32) (bsNew := AsmCore.leBytes32 0#32)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = 1#32 := mem_read32_of_leBytes32_lsd hRdBs
  have hres : X86.execInstPure (.unary .dec .D32 (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 0#32))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = 1#32 := hVal
    rw [hRd4', hVal', hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (computeSub .D32 ((1#32 : BitVec 32).zeroExtend 64) 1#64 false s.rflags.df).1.truncate 32 = 0#32 := hRes
    rw [h1, X86.mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 0#32).length ≤ 2 ^ 64 :=
    Nat.le_trans (by simp [AsmCore.leBytes32]) le64_pow64_lsd
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

public theorem bv32_append_eq_word32OfBytesLE_lsd (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [X86.Obj.word32OfBytesLE]

public theorem decode_call_rel32_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_eax_rip32_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rax) (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rax_rip64_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rdi_rip64_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x3d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rdi) (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_lock_cmpxchg_rip32_ecx_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .D32 (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)) (.reg .rcx), 8) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rip64_rdx_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x15#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.reg .rdx), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rip32_ecx_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x89#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .D32 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.reg .rcx), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_cmp_rip64_imm0_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x83#8, 0x3d#8, b0, b1, b2, b3, 0x00#8] =
      some (.alu .cmp .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.imm 0#64), 8) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rip64_immNeg1_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] =
      some (.mov .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.imm 0xffffffffffffffff#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_mov_rip64_imm0_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.imm 0#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_lea_rdi_rip_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8d#8, 0x3d#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rdi (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_movups_rip_xmm1_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0x11#8, 0x0d#8, b0, b1, b2, b3] =
      some (.sseMove128 .movups (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.xmm .xmm1), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_movups_rip_xmm0_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x0f#8, 0x11#8, 0x05#8, b0, b1, b2, b3] =
      some (.sseMove128 .movups (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.xmm .xmm0), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_inc_rip64_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xff#8, 0x05#8, b0, b1, b2, b3] =
      some (.unary .inc .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_dec_rip32_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xff#8, 0x0d#8, b0, b1, b2, b3] =
      some (.unary .dec .D32 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem decode_xchg_rip32_eax_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x87#8, 0x05#8, b0, b1, b2, b3] =
      some (.xchgMem .D32 (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)) (.reg .rax), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

public theorem rc_notTlsPaired (r : RelocSite)
    (hCheck : rtCleanupClosureAtom.relocs.all (fun r1 =>
      (!(r1.kind == .tlsgd) || r.offset != r1.offset + 8) &&
      (!(r1.kind == .tlsld) || (r.offset != r1.offset + 5 && r.offset != r1.offset + 6))) = true) :
    notTlsPaired rtCleanupClosureAtom.relocs r := by
  intro r1 hr1
  have h1 := List.all_eq_true.mp hCheck r1 hr1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    bne_iff_ne] at h1
  exact ⟨fun hg => h1.1.resolve_left (fun h => h hg),
    fun hl => h1.2.resolve_left (fun h => h hl)⟩

public theorem rc_pc32_step_prep {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (r : RelocSite) (off len : Nat) (preBytes sufBytes : List (BitVec 8))
    (targetAddr : BitVec 64)
    (hr : r ∈ rtCleanupClosureAtom.relocs := by decide)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32 := by left; decide)
    (hnotTls : notTlsPaired rtCleanupClosureAtom.relocs r := by exact rc_notTlsPaired _ (by decide))
    (hpre : off ≤ r.offset := by decide)
    (hsuf : r.offset + 4 ≤ off + len := by decide)
    (hoff : off + len ≤ rtCleanupClosureAtom.bytes.length := by decide)
    (hnoPre : sliceHasNoReloc rtCleanupClosureAtom.relocs off (r.offset - off) = true := by decide)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc rtCleanupClosureAtom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true := by left; decide)
    (hPreEq : (rtCleanupClosureAtom.bytes.drop off).take (r.offset - off) = preBytes := by decide)
    (hSufEq : (rtCleanupClosureAtom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4)) = sufBytes := by decide)
    (hTarget : pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) = targetAddr := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase, stdoutGlobalAddr]; try rfl; try bv_omega) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      pl.atomAddr rtCleanupClosureAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = targetAddr ∧
      X86.codeAt (pl.atomAddr rtCleanupClosureAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr rtCleanupClosureAtom.id + BitVec.ofNat 64 off)
          (preBytes ++ [b0, b1, b2, b3] ++ sufBytes) := by
  obtain ⟨hlen, hAddrEq, hCode⟩ := codeAt_pc32_bytes hreal hr hkind hnotTls hpre hsuf hoff hnoPre hnoSuf
  rw [hPreEq, hSufEq] at hCode
  obtain ⟨b0, b1, b2, b3, hW⟩ := list_eq_four hlen
  refine ⟨b0, b1, b2, b3, ?_, ?_⟩
  · rw [hW] at hAddrEq
    have hAdd : pl.atomAddr rtCleanupClosureAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) := by
      rw [← hAddrEq]
      have h1 : pl.atomAddr rtCleanupClosureAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
          pl.atomAddr rtCleanupClosureAtom.id + BitVec.ofNat 64 (off + len) := by bv_omega
      rw [h1]
    rw [hAdd, hTarget]
  · rw [hW] at hCode; exact hCode

/-- Execute a 5-byte `call rel32` (`.plt32`) inside `rtCleanupClosureAtom`. -/
public theorem step_plt_call_rc {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (off : Nat) (fnAtomId : AtomId) (fnSpec : FnSpec)
    (rb : X86Regs) (cap : Nat)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hr : { offset := off + 1, kind := .plt32, target := .atom fnAtomId 0, addend := -4 } ∈
      rtCleanupClosureAtom.relocs := by decide)
    (hnotTls : notTlsPaired rtCleanupClosureAtom.relocs
      { offset := off + 1, kind := .plt32, target := .atom fnAtomId 0, addend := -4 } := by
      exact rc_notTlsPaired _ (by decide))
    (hoff : off + 5 ≤ rtCleanupClosureAtom.bytes.length := by decide)
    (hnoPre : sliceHasNoReloc rtCleanupClosureAtom.relocs off 1 = true := by decide)
    (hPreEq : (rtCleanupClosureAtom.bytes.drop off).take 1 = [0xe8#8] := by decide)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCapLe64 : cap ≤ 2 ^ 64)
    (hFn : FnSpecAt runCfg (pl.atomAddr fnAtomId) ctx fnSpec)
    (hLm : fnSpec.lm = .erased := by rfl) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let rsp := rb.readReg64 .rsp
    let retPc := base + BitVec.ofNat 64 (off + 5)
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes rsp cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' => ⌜pc' = retPc⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rsp ∧
           SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rsp - 8#64)) rb'⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb' ∗ X86.stackBytes rsp cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base rsp retPc
  have hSufEq : (rtCleanupClosureAtom.bytes.drop (off + 1 + 4)).take (off + 5 - (off + 1 + 4)) = [] := by
    simp
  obtain ⟨b0, b1, b2, b3, hAddr, hCode⟩ := rc_pc32_step_prep hreal
    { offset := off + 1, kind := .plt32, target := .atom fnAtomId 0, addend := -4 }
    off 5 [0xe8#8] [] (pl.atomAddr fnAtomId)
    hr (Or.inr rfl) hnotTls (by dsimp only; omega) (by dsimp only; omega) hoff
    (by dsimp only; rw [show off + 1 - off = 1 by omega]; exact hnoPre)
    (Or.inl rfl)
    (by dsimp only; rw [show off + 1 - off = 1 by omega]; exact hPreEq)
    hSufEq
    (by
      have hInt : (-4 : Int) + (((off : Int) + 5) - ((off : Int) + 1)) = 0 := by omega
      simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase, hInt])
  have hCallStep := X86.step_call_rel (cfg := runCfg) (pc := base + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb)
    (hNoExt _) (by simp) (by simp) (decode_call_rel32_lsd b0 b1 b2 b3)
  dsimp only [List.length] at hCallStep
  have hNextEq : base + BitVec.ofNat 64 off + BitVec.ofNat 64 5 = retPc := by
    dsimp only [retPc]; bv_omega
  rw [hAddr, hNextEq] at hCallStep
  have hSub8 : (rsp - 8#64) + 8#64 = rsp := by bv_omega
  have hAlignEntry : X86.rspAlignedEntry (rsp - 8#64) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hArgsEq : readCallConvArgs fnSpec.cc (rb.writeReg64 .rsp (rsp - 8#64)) =
      readCallConvArgs fnSpec.cc rb := by
    simp only [readCallConvArgs]
    refine List.map_congr_left fun loc hloc => ?_
    cases loc with
    | gpr r =>
      have hne : r ≠ .rsp := fun h => hNoRsp (h ▸ hloc)
      simp only [x86LocEnv]
      rw [readReg64_writeReg64_of_ne rb hne.symm (rsp - 8#64)]
    | xmm _ => rfl
    | flag f => cases f <;> rfl
  have hCallee := hFn (rb.writeReg64 .rsp (rsp - 8#64)) retPc (cap - 8)
    (by rw [readReg64_writeReg64_self]; exact hAlignEntry) hDf (by omega)
  rw [readReg64_writeReg64_self, hArgsEq] at hCallee
  have hStkSplit : X86.stackBytes rsp cap ⊢ X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.stackBytes (rsp - 8#64) (cap - 8) :=
    X86.Entails.trans (X86.stackBytes_split (rsp := rsp) (cap := cap) (frame := 8) (by omega)) (by sep_perm)
  have hStkJoin : (X86.ptsToU64 (rsp - 8#64) .full retPc ∗ X86.stackBytes (rsp - 8#64) (cap - 8)) ⊢
      |==> X86.stackBytes rsp cap := by
    have h1 := X86.ptsTo_to_uninit (addr := rsp - 8#64) (bs := AsmCore.leBytes64 retPc)
    have hlen8 : (AsmCore.leBytes64 retPc).length = 8 := by simp [AsmCore.leBytes64]
    rw [hlen8] at h1
    refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8)) ?_)
    exact X86.Entails.of_eq (X86.stackBytes_join (rsp := rsp) (cap := cap) (frame := 8) (by omega) hCapLe64)
  have hPreStep :
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes rsp cap ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ⊢
      ((X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗
       (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rsp - 8#64) (cap - 8) ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))) := by
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStkSplit) ?_
    sep_perm
  have hStepWithCode := step_with_code (by simpa using hCode) hCallStep
  refine step_bind_lsd hStepWithCode hPreStep ?_
  have hDitPers : X86.SepPersistent (x86V4Arch.ditInv fnSpec.lm) := by
    rw [hLm]; exact X86.sepPersistent_emp
  have hPersDup : (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ⊢
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) :=
    X86.Entails.of_eq (X86.pers_dup _)
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hPersDup) ?_
    dsimp only [X86.retSlot]
    sep_perm :
    _ ⊢ ((ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn (rb.writeReg64 .rsp (rsp - 8#64)) ∗
          X86.retSlot (rsp - 8#64) retPc ∗
          X86.stackBytes (rsp - 8#64) (cap - 8) ∗
          fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ∗
         (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm))) ?_
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) hCallee))
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ ?_) (X86.bupd_frame_l _ _)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rsp - 8#64)) rb'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspOut : rb'.readReg64 .rsp = rsp := by
    have h1 := hPres.1; rw [readReg64_writeReg64_self] at h1; rw [h1, hSub8]
  refine X86.Entails.trans (by
    dsimp only [X86.retSlot]
    sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp - 8#64) .full retPc ∗ X86.stackBytes (rsp - 8#64) (cap - 8)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hStkJoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left ⟨hRspOut, hPres⟩ ?_
  sep_perm

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `std::rt::cleanup` Closure Machine Proof (`rtCleanupClosure_fnSpecAt`)
-- ═════════════════════════════════════════════════════════════════════════════

public theorem rc_frame_split_56 (rsp0 : BitVec 64) :
    let rbp := rsp0 - 8#64
    X86.ptsToUninit (rsp0 - 56#64) 56 =
      X86.ptsToUninit (rbp - 0x30#64) 8 ∗
      X86.ptsToUninit (rbp - 0x28#64) 8 ∗
      X86.ptsToUninit (rbp - 0x20#64) 8 ∗
      X86.ptsToUninit (rbp - 0x18#64) 1 ∗
      X86.ptsToUninit (rbp - 0x17#64) 7 ∗
      X86.ptsToUninit (rbp - 0x10#64) 7 ∗
      X86.ptsToUninit (rbp - 9#64) 1 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro rbp
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 8) (m := 48) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h2 := X86.ptsToUninit_add (addr := rbp - 0x28#64) (n := 8) (m := 40) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h3 := X86.ptsToUninit_add (addr := rbp - 0x20#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h4 := X86.ptsToUninit_add (addr := rbp - 0x18#64) (n := 1) (m := 31) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h5 := X86.ptsToUninit_add (addr := rbp - 0x17#64) (n := 7) (m := 24) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h6 := X86.ptsToUninit_add (addr := rbp - 0x10#64) (n := 7) (m := 17) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h7 := X86.ptsToUninit_add (addr := rbp - 9#64) (n := 1) (m := 16) (Nat.le_trans (by decide) le64_pow64_lsd)
  have h8 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le64_pow64_lsd)
  rw [show rsp0 - 56#64 = rbp - 0x30#64 by dsimp only [rbp]; bv_omega,
    show rbp - 0x30#64 + BitVec.ofNat 64 8 = rbp - 0x28#64 by bv_omega] at h1
  rw [show rbp - 0x28#64 + BitVec.ofNat 64 8 = rbp - 0x20#64 by bv_omega] at h2
  rw [show rbp - 0x20#64 + BitVec.ofNat 64 8 = rbp - 0x18#64 by bv_omega] at h3
  rw [show rbp - 0x18#64 + BitVec.ofNat 64 1 = rbp - 0x17#64 by bv_omega] at h4
  rw [show rbp - 0x17#64 + BitVec.ofNat 64 7 = rbp - 0x10#64 by bv_omega] at h5
  rw [show rbp - 0x10#64 + BitVec.ofNat 64 7 = rbp - 9#64 by bv_omega] at h6
  rw [show rbp - 9#64 + BitVec.ofNat 64 1 = rsp0 - 16#64 by dsimp only [rbp]; bv_omega] at h7
  rw [show rsp0 - 16#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 by bv_omega] at h8
  rw [show rsp0 - 56#64 = rbp - 0x30#64 by dsimp only [rbp]; bv_omega, h1, h2, h3, h4, h5, h6, h7, h8]

public theorem rc_ptsToU128_of_8_1_7 (addr : BitVec 64) (q : Dfrac) (v64 : BitVec 64)
    (b : BitVec 8) (pad7 : List (BitVec 8)) (hlen : pad7.length = 7) :
    ∃ v128 : BitVec 128,
      (X86.ptsToU64 addr q v64 ∗ X86.ptsTo (addr + 8#64) q [b] ∗ X86.ptsTo (addr + 9#64) q pad7) =
        X86.ptsToU128 addr q v128 ∧
      AsmCore.leBytes128 v128 = AsmCore.leBytes64 v64 ++ [b] ++ pad7 := by
  let bs : List (BitVec 8) := AsmCore.leBytes64 v64 ++ [b] ++ pad7
  have hBsLen : bs.length = 16 := by simp [bs, AsmCore.leBytes64, hlen]
  refine ⟨AsmCore.word128OfBytesLE bs 0, ?_, ProofLib.X86.V4.leBytes128_word128OfBytesLE hBsLen⟩
  unfold X86.ptsToU128 X86.ptsToU64
  rw [ProofLib.X86.V4.leBytes128_word128OfBytesLE hBsLen]
  dsimp only [bs]
  have h1 := X86.ptsTo_append (addr := addr) (q := q) (bs1 := AsmCore.leBytes64 v64) (bs2 := [b] ++ pad7)
    (by simp [AsmCore.leBytes64, hlen])
  have h2 := X86.ptsTo_append (addr := addr + 8#64) (q := q) (bs1 := [b]) (bs2 := pad7)
    (by simp [hlen])
  rw [show (AsmCore.leBytes64 v64).length = 8 by simp [AsmCore.leBytes64]] at h1
  rw [show ([b] : List (BitVec 8)).length = 1 by rfl,
    show addr + 8#64 + BitVec.ofNat 64 1 = addr + 9#64 by bv_omega] at h2
  rw [List.append_assoc, h1, h2]

public theorem rc_ptsToU128_to_8_1_7 (addr : BitVec 64) (q : Dfrac) (v128 : BitVec 128)
    (v64 : BitVec 64) (b : BitVec 8) (pad7 : List (BitVec 8))
    (hlen : pad7.length = 7)
    (heq : AsmCore.leBytes128 v128 = AsmCore.leBytes64 v64 ++ [b] ++ pad7) :
    X86.ptsToU128 addr q v128 =
      (X86.ptsToU64 addr q v64 ∗ X86.ptsTo (addr + 8#64) q [b] ∗ X86.ptsTo (addr + 9#64) q pad7) := by
  unfold X86.ptsToU128 X86.ptsToU64
  rw [heq]
  have h1 := X86.ptsTo_append (addr := addr) (q := q) (bs1 := AsmCore.leBytes64 v64) (bs2 := [b] ++ pad7)
    (by simp [AsmCore.leBytes64, hlen])
  have h2 := X86.ptsTo_append (addr := addr + 8#64) (q := q) (bs1 := [b]) (bs2 := pad7)
    (by simp [hlen])
  rw [show (AsmCore.leBytes64 v64).length = 8 by simp [AsmCore.leBytes64]] at h1
  rw [show ([b] : List (BitVec 8)).length = 1 by rfl,
    show addr + 8#64 + BitVec.ofNat 64 1 = addr + 9#64 by bv_omega] at h2
  rw [List.append_assoc, h1, h2]

public theorem rc_ptsToU128_u64x2 (addr : BitVec 64) (q : Dfrac) (v0 v1 : BitVec 64) :
    ∃ v128 : BitVec 128,
      (X86.ptsToU64 addr q v0 ∗ X86.ptsToU64 (addr + 8#64) q v1) = X86.ptsToU128 addr q v128 ∧
      v128.extractLsb' 0 64 = v0 ∧ v128.extractLsb' 64 64 = v1 := by
  let v128 : BitVec 128 := v1 ++ v0
  have hLo : v128.extractLsb' 0 64 = v0 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show v128 = v1 ++ v0 from rfl, BitVec.getLsbD_append]
    simp [hk]
  have hHi : v128.extractLsb' 64 64 = v1 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk' : ¬ 64 + k < 64 := by omega
    rw [BitVec.getLsbD_extractLsb', show v128 = v1 ++ v0 from rfl, BitVec.getLsbD_append]
    simp [hk, hk']
  refine ⟨v128, ?_, hLo, hHi⟩
  rw [ptsToU128_iff_ptsToU64x2, hLo, hHi]

public theorem bupd_sepConj_lsd {P1 Q1 P2 Q2 : X86.SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj Q1 Q2)

public theorem ptsToU64_to_uninit_lsd (addr v : BitVec 64) :
    X86.ptsToU64 addr .full v ⊢ |==> X86.ptsToUninit addr 8 := by
  have h := X86.ptsTo_to_uninit (addr := addr) (bs := AsmCore.leBytes64 v)
  have hlen : (AsmCore.leBytes64 v).length = 8 := by simp [AsmCore.leBytes64]
  rw [hlen] at h; exact h

/-- Common epilogue `0x148..0x15a` of `rtCleanupClosureAtom`:
    `mov rdi, [MAIN_ALTSTACK.0]; call drop_handler; add rsp, 0x28; pop rbx; pop rbp; ret`. -/
public theorem rc_epilogue_148 {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rb148 : X86Regs} {retAddr mainAltVal : BitVec 64} {qMainAlt : Dfrac}
    {PDropPre PDropPost PRest : X86.SepProp} {dropStackNeed cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hCap56 : 56 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (_hRsp0Ge56 : 56 ≤ (rb0.readReg64 .rsp).toNat)
    (hDropCap : dropStackNeed + 8 ≤ cap - 56)
    (hAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 56#64))
    (hRspGe8 : 8 ≤ (rb0.readReg64 .rsp - 56#64).toNat)
    (hRsp148 : rb148.readReg64 .rsp = rb0.readReg64 .rsp - 56#64)
    (hDf148 : rb148.rflags.df = false)
    (hDf0 : rb0.rflags.df = false)
    (hR12 : rb148.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13 : rb148.readReg64 .r13 = rb0.readReg64 .r13)
    (hR14 : rb148.readReg64 .r14 = rb0.readReg64 .r14)
    (hR15 : rb148.readReg64 .r15 = rb0.readReg64 .r15)
    (hDrop : FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec mainAltVal PDropPre PDropPost dropStackNeed tls)) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rsp := rsp0 - 56#64
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x148#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
        X86.regsOwn rb148 ∗ X86.stackBytes rsp (cap - 56) ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToUninit (rbp - 0x30#64) 8 ∗
        X86.ptsToUninit (rbp - 0x28#64) 8 ∗
        X86.ptsToUninit (rbp - 0x20#64) 8 ∗
        X86.ptsToUninit (rbp - 0x18#64) 1 ∗
        X86.ptsToUninit (rbp - 0x17#64) 7 ∗
        X86.ptsToUninit (rbp - 0x10#64) 7 ∗
        X86.ptsToUninit (rbp - 9#64) 1 ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
        PDropPre ∗ PRest)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
          PDropPost ∗ PRest) := by
  intro base rsp0 rsp rbp
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x148 (7B): mov rdi, [MAIN_ALTSTACK.0]
  obtain ⟨m0, m1, m2, m3, hAddr148, hCode148⟩ := rc_pc32_step_prep hreal
    { offset := 0x14b, kind := .pc32, target := .atom lsMainAltstackAtomId 0, addend := -4 }
    0x148 7 [0x48#8, 0x8b#8, 0x3d#8] [] (pl.atomAddr lsMainAltstackAtomId)
  have h148 := step_mov_reg64_rip_mem64_w5 (cfg := runCfg) (pc := base + 0x148#64)
    (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
    (bs := [0x48#8, 0x8b#8, 0x3d#8, m0, m1, m2, m3]) (dst := .rdi) (rb := rb148)
    (dq := qMainAlt) (v := mainAltVal)
    (hNoExt _) (by simp) (by simp) (decode_mov_rdi_rip64_lsd m0 m1 m2 m3)
  have hlen7m : ([0x48#8, 0x8b#8, 0x3d#8, m0, m1, m2, m3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7m, hAddr148] at h148
  refine step_bind_lsd (step_with_code (by simpa using hCode148) h148) (by sep_perm) ?_
  rw [show base + 0x148#64 + BitVec.ofNat 64 7 = base + 0x14f#64 by bv_omega]
  let rb14f := rb148.writeReg64 .rdi mainAltVal
  have hRsp14f : rb14f.readReg64 .rsp = rsp := by
    simp [rb14f, readReg64_writeReg64_of_ne, hRsp148, rsp, rsp0]
  -- 0x14f (5B): call drop_handler
  have hCallDrop := step_plt_call_rc (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    0x14f dropHandlerAtom.id (dropHandlerFnSpec mainAltVal PDropPre PDropPost dropStackNeed tls)
    rb14f (cap - 56) hNoExt hreal (by decide) (rc_notTlsPaired _ (by decide)) (by decide) (by decide) (by decide)
    rsp_not_in_sysv6Cc_argLocs (by rw [hRsp14f]; exact hAlign) (by rw [hRsp14f]; exact hRspGe8)
    hDf148 hDropCap (by omega) hDrop
  refine step_call_bind_frame_w5
    (PFrame := X86.retSlot rsp0 retAddr ∗
      X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
      X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
      X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
      X86.ptsToUninit (rbp - 9#64) 1 ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗ PRest)
    (by
      dsimp only [dropHandlerFnSpec]
      rw [Helpers.readCallConvArgs_sysv6, hRsp14f]
      dsimp only
      have hRdi14f : rb14f.readReg64 .rdi = mainAltVal := readReg64_writeReg64_self _ _ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb14f ∗ X86.stackBytes rsp (cap - 56) ∗ PDropPre) ∗
             (X86.retSlot rsp0 retAddr ∗
              X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
              X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
              X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
              X86.ptsToUninit (rbp - 9#64) 1 ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗ PRest))) ?_
      refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hRdi14f X86.Entails.rfl))))))))
    hCallDrop fun rb154 => ?_
  dsimp only [dropHandlerFnSpec]
  rw [hRsp14f]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb154.readReg64 .rsp = rsp ∧
          SysvPreserved sysv6Cc (rb14f.writeReg64 .rsp (rsp - 8#64)) rb154⌝ ∗
         ⌜readCallConvRets sysv6Cc rb154 = [Val.int .w64 1#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp154, hPres154⟩ => X86.reaches_pure_elim fun _ => ?_
  rw [show base + BitVec.ofNat 64 (0x14f + 5) = base + 0x154#64 by bv_omega]
  have hDf154 : rb154.rflags.df = false := by rw [hPres154.2.1]; exact hDf148
  -- 0x154 (4B): add rsp, 0x28
  have h154 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x154#64) (imm := 0x28#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x28#8]) (r := .rsp) (rb := rb154)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRsp154, show rsp + 0x28#64 = rsp0 - 16#64 by dsimp only [rsp]; bv_omega] at h154
  dsimp only [List.length] at h154
  refine step_bind_lsd (step_with_code (hcode 0x154 4 _ (by decide) (by decide) (by decide)) h154) (by sep_perm) ?_
  rw [show base + 0x154#64 + BitVec.ofNat 64 4 = base + 0x158#64 by bv_omega]
  let rf158 := (computeAdd .Q64 rsp 0x28#64 false rb154.rflags.df).2
  let rb158 := (rb154.writeReg64 .rsp (rsp0 - 16#64)).setRFlags rf158
  -- 0x158 (1B): pop rbx
  have h158 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x158#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb158) (v := rb0.readReg64 .rbx) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h158
  rw [show rb158.readReg64 .rsp = rsp0 - 16#64 by simp [rb158, readReg64_setRFlags, readReg64_writeReg64_self],
    show rsp0 - 16#64 + 8#64 = rsp0 - 8#64 by bv_omega] at h158
  refine step_bind_lsd (step_with_code (hcode 0x158 1 _ (by decide) (by decide) (by decide)) h158) (by sep_perm) ?_
  rw [show base + 0x158#64 + BitVec.ofNat 64 1 = base + 0x159#64 by bv_omega]
  let rb159 := (rb158.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  -- 0x159 (1B): pop rbp
  have h159 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x159#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rb159) (v := rb0.readReg64 .rbp) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h159
  rw [show rb159.readReg64 .rsp = rsp0 - 8#64 by simp [rb159, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    show rsp0 - 8#64 + 8#64 = rsp0 by bv_omega] at h159
  refine step_bind_lsd (step_with_code (hcode 0x159 1 _ (by decide) (by decide) (by decide)) h159) (by sep_perm) ?_
  rw [show base + 0x159#64 + BitVec.ofNat 64 1 = base + 0x15a#64 by bv_omega]
  let rb15a := (rb159.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
  -- 0x15a (1B): ret
  have h15a := X86.step_ret (cfg := runCfg) (pc := base + 0x15a#64) (retAddr := retAddr)
    (rb := rb15a) (q := .full) (hNoExt _)
  rw [show rb15a.readReg64 .rsp = rsp0 by simp [rb15a, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at h15a
  refine step_bind_lsd (step_with_code (hcode 0x15a 1 _ (by decide) (by decide) (by decide)) h15a)
    (by dsimp only [X86.retSlot]; sep_perm) ?_
  let rbFin := rb15a.writeReg64 .rsp (rsp0 + 8#64)
  have hPresFin : SysvPreserved sysv6Cc rb0 rbFin := by
    have hSysvReg : ∀ r : Reg64, X86Loc.gpr r ∈ sysv6Cc.preservedLocs →
        rb154.readReg64 r = (rb14f.writeReg64 .rsp (rsp - 8#64)).readReg64 r := fun r hr => by
      have h := hPres154.2.2 (.gpr r) hr; simp only [x86LocEnv] at h; injection h
    refine sysvPreserved_of_same_calleeSaved
      (readReg64_writeReg64_self _ _ _)
      (by
        change rf158.df = rb0.rflags.df
        rw [show rf158.df = rb154.rflags.df by simp [rf158, computeAdd], hDf154, hDf0])
      (by simp [rbFin, rb15a, rb159, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb15a, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by
        have h := hSysvReg .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        simpa [rbFin, rb15a, rb159, rb158, rb14f, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR12] using h)
      (by
        have h := hSysvReg .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        simpa [rbFin, rb15a, rb159, rb158, rb14f, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR13] using h)
      (by
        have h := hSysvReg .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        simpa [rbFin, rb15a, rb159, rb158, rb14f, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14] using h)
      (by
        have h := hSysvReg .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        simpa [rbFin, rb15a, rb159, rb158, rb14f, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR15] using h)
  have hBupdStack :
      (X86.stackBytes rsp (cap - 56) ∗
       X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
       X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
       X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
       X86.ptsToUninit (rbp - 9#64) 1 ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢ |==> X86.stackBytes rsp0 cap := by
    have hU := bupd_sepConj_lsd
      (ptsToU64_to_uninit_lsd (rsp0 - 16#64) (rb0.readReg64 .rbx))
      (ptsToU64_to_uninit_lsd (rsp0 - 8#64) (rb0.readReg64 .rbp))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hU) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.Entails.trans (by
      rw [rc_frame_split_56 rsp0]
      sep_perm : _ ⊢ (X86.stackBytes rsp (cap - 56) ∗ X86.ptsToUninit (rsp0 - 56#64) 56)) ?_
    exact X86.Entails.of_eq (X86.stackBytes_join (rsp := rsp0) (cap := cap) (frame := 56) hCap56 hCapLe64)
  refine X86.Reaches.bupd_left ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.stackBytes rsp (cap - 56) ∗
          X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
          X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
          X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
          X86.ptsToUninit (rbp - 9#64) 1 ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hBupdStack) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFin)
  refine X86.pure_sepConj_intro_left hPresFin ?_
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.regsOwn rbFin ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
          PDropPost ∗ PRest) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _


end VerifiedLibraries.RustStdX86
