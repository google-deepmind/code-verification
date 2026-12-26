/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86RuntimeCerts

/-!
# Verified Runtime, `Once`, and `drop_glue` Leaves (`VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves`)

Placement-generic ProofLib V5 proofs for x86-64 Rust standard library runtime and destructor leaves:
- `Once` vtable thunks (`onceLockFileInitVtable_fnSpecAt`, `rtCleanupVtable_fnSpecAt`):
  unbox a closure payload word onto the stack and forward to the underlying `Once` closure.
- Fast-path `drop_glue`s (`dropGlueResultSocketAddrError_fnSpecAt`, `dropGlueResultUnitError_fnSpecAt`,
  `dropGlueAdapterVec_fnSpecAt`, `dropGlueIoError_fnSpecAt`): no-op destructors for `Ok` and
  non-`Custom` `io::Error` representations (`errWord &&& 3#64 ≠ 1#64`).
- `drop_glue<LineWriter<StdoutRaw>>` (`dropGlueLineWriterStdout_fnSpecAt`): flushes when
  `panicked = 0` and deallocates the heap buffer when `cap ≠ 0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86RuntimeCerts
open scoped X86.SepNotation

private theorem lookup_x86CallConv_ccSysv6 :
    x86CallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6 :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

/-- Pure bitvector reduction for Rust's `io::Error` tag check:
    for any non-`Custom` `io::Error` word (`w &&& 3 ≠ 1`), either `(w & 3) = 0` (`Os`) or
    `(w & 3) - 2 <ᵤ 2` (`Simple` / `SimpleMessage`). -/
private theorem ioError_nonCustom_cases {w : BitVec 64} (h : w &&& 3#64 ≠ 1#64) :
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w &&& 3#32) +
        0xfffffffffffffffe#64)).ult (BitVec.truncate 32 2#64) = true) ∨
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w &&& 3#32) +
        0xfffffffffffffffe#64)).ult (BitVec.truncate 32 2#64) = false ∧
      BitVec.zeroExtend 64 (BitVec.truncate 32 w &&& 3#32) = 0#64) := by
  have hNe1 : (w.truncate 32 &&& 3#32).toNat ≠ 1 := by
    intro h1
    apply h
    apply BitVec.eq_of_toNat_eq
    have hLow : (w.truncate 32 &&& 3#32).toNat = (w &&& 3#64).toNat := by
      rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      change (w.toNat % 2 ^ 32) &&& (2 ^ 2 - 1) = w.toNat &&& (2 ^ 2 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [← hLow, h1]; rfl
  have hLt4 : (w.truncate 32 &&& 3#32).toNat < 4 := by
    rw [BitVec.toNat_and]
    change (w.truncate 32).toNat &&& (2 ^ 2 - 1) < 4
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hCases : (w.truncate 32 &&& 3#32) = 0#32 ∨ (w.truncate 32 &&& 3#32) = 2#32 ∨
      (w.truncate 32 &&& 3#32) = 3#32 := by
    by_cases h0 : (w.truncate 32 &&& 3#32).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · by_cases h2 : (w.truncate 32 &&& 3#32).toNat = 2
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simpa using h2)))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by
          change (w.truncate 32 &&& 3#32).toNat = 3; omega)))
  rcases hCases with h0 | h2 | h3
  · rw [h0]; exact Or.inr ⟨by decide, by decide⟩
  · rw [h2]; exact Or.inl (by decide)
  · rw [h3]; exact Or.inl (by decide)

public section

/-- Symbol name for `core::io::error::CustomOwner::drop`. -/
abbrev customOwnerDropSym : String :=
  "_RNvXsd_NtNtCs9L9tuJX2du2_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"

/-- Symbol name for `__rustc::__rust_dealloc`. -/
abbrev rustDeallocGotSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `Once` Vtable Thunks (`OnceLock<File>::initialize` & `rt::cleanup`)
-- ═════════════════════════════════════════════════════════════════════════════

/-- Generic `FnSpec` for a `Once` vtable call shim: reads `word` from `closurePtr`, copies it
    to a stack slot `slotPtr`, invokes the underlying closure with `(slotPtr, ...)`, and
    returns `retVal`. -/
@[expose] def onceVtableThunkFnSpec (closurePtr word retVal : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜x0 = closurePtr⌝ ∗ X86.ptsToU64 closurePtr .full word ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 retVal]⌝ ∗ X86.ptsToU64 closurePtr .full word ∗ Q }

/-- Underlying closure `FnSpec` expected by a `Once` vtable thunk when passed a stack slot
    containing `word`. -/
@[expose] def onceClosureSlotFnSpec (slotPtr word retVal : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 s0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜s0 = slotPtr⌝ ∗ X86.ptsToU64 slotPtr .full word ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 retVal]⌝ ∗ X86.ptsToU64 slotPtr .full word ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of the `OnceLock<File>::initialize` vtable shim. -/
theorem onceLockFileInitVtable_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (closurePtr word retVal : BitVec 64) (P Q : X86.SepProp) (calleeStackNeed : Nat)
    (hStack : calleeStackNeed + 32 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCallee : ∀ slotPtr : BitVec 64,
      FnSpecAt runCfg
        (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtBc_2fs4FileE10initializeNCNvNtNtNtBc_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0BcAtomId) ctx
        (onceClosureSlotFnSpec slotPtr word retVal P Q calleeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtomId) ctx
      (onceVtableThunkFnSpec closurePtr word retVal P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtomId
        else
          pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtBc_2fs4FileE10initializeNCNvNtNtNtBc_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0BcAtomId
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧
        ∃ slotPtr : BitVec 64, sp = (onceClosureSlotFnSpec slotPtr word retVal P Q calleeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else calleeStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_x86CallConv_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, slotPtr, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_x86CallConv_ccSysv6] at hLk
      cases hLk
      exact hCallee slotPtr
    · exact rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert,
              List.mem_singleton] at hc
            subst hc; exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert,
              List.mem_singleton] at hc
            subst hc; simpa [env,
              rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert] using hStack
          dataRefAddrs := fun _ hd => by
            simp [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_x86CallConv_ccSysv6 fun args => ?_
  dsimp only [onceVtableThunkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hEq => ?_; rcases hEq.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtBh_2fs4FileE10initializeNCNvNtNtNtBh_3sys6random5linux9getrandom0NtNtNtCs9L9tuJX2du2_4core2io5error5ErrorE0E0INtNtNtB2Y_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert.toMidFn.fn.allocas =
        [{ size := 16, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 closurePtr .full word ∗ P) ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 closurePtr .full word ∗ P ∗ X86.ptsToUninit (ab 0) 16))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit16 : X86.ptsToUninit (ab 0) 16 =
        (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) := by
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit16]
    unfold X86.ptsToU64
    prog_steps 6
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       (X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ P ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased
      (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (w := .w64) (a := ab 0 + 8#64)
      (F := X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ P ∗ X86.ptsToUninit (ab 0) 8) rfl ?_
    change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 word) ∗ _) ⊢ _
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (onceClosureSlotFnSpec (ab 0 + 8#64) word retVal P Q calleeStackNeed tls).spec)
      (F := X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word))
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 8#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [onceClosureSlotFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 word) ∗ P) ∗
         (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word)))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left trivial (by unfold X86.ptsToU64; exact X86.Entails.rfl)
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [onceClosureSlotFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 retVal]⌝ ∗
         (X86.ptsToU64 (ab 0 + 8#64) .full word ∗ Q ∗
          X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word)))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      unfold X86.ptsToU64
      prog_steps
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      rw [show (AsmCore.leBytes64 word).length = 8 from rfl]
      change _ ⊢ ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, hSplit16]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) ∗
         (X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ Q))) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of the `std::rt::cleanup` `Once` vtable shim. -/
theorem rtCleanupVtable_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (closurePtr word retVal : BitVec 64) (P Q : X86.SepProp) (calleeStackNeed : Nat)
    (hStack : calleeStackNeed + 32 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCallee : ∀ slotPtr : BitVec 64,
      FnSpecAt runCfg
        (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtomId) ctx
        (onceClosureSlotFnSpec slotPtr word retVal P Q calleeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtomId) ctx
      (onceVtableThunkFnSpec closurePtr word retVal P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtomId
        else
          pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtomId
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧
        ∃ slotPtr : BitVec 64, sp = (onceClosureSlotFnSpec slotPtr word retVal P Q calleeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else calleeStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_x86CallConv_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, slotPtr, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_x86CallConv_ccSysv6] at hLk
      cases hLk
      exact hCallee slotPtr
    · exact rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert,
              List.mem_singleton] at hc
            subst hc; exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert,
              List.mem_singleton] at hc
            subst hc; simpa [env,
              rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert] using hStack
          dataRefAddrs := fun _ hd => by
            simp [rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_x86CallConv_ccSysv6 fun args => ?_
  dsimp only [onceVtableThunkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hEq => ?_; rcases hEq.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNSNvYNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs9L9tuJX2du2_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhCert.toMidFn.fn.allocas =
        [{ size := 16, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 closurePtr .full word ∗ P) ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 closurePtr .full word ∗ P ∗ X86.ptsToUninit (ab 0) 16))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit16 : X86.ptsToUninit (ab 0) 16 =
        (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) := by
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit16]
    unfold X86.ptsToU64
    prog_steps 6
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       (X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ P ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased
      (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (w := .w64) (a := ab 0 + 8#64)
      (F := X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ P ∗ X86.ptsToUninit (ab 0) 8) rfl ?_
    change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 word) ∗ _) ⊢ _
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (onceClosureSlotFnSpec (ab 0 + 8#64) word retVal P Q calleeStackNeed tls).spec)
      (F := X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word))
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 8#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [onceClosureSlotFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 word) ∗ P) ∗
         (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word)))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left trivial (by unfold X86.ptsToU64; exact X86.Entails.rfl)
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [onceClosureSlotFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 retVal]⌝ ∗
         (X86.ptsToU64 (ab 0 + 8#64) .full word ∗ Q ∗
          X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo closurePtr .full (AsmCore.leBytes64 word)))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      unfold X86.ptsToU64
      prog_steps
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      rw [show (AsmCore.leBytes64 word).length = 8 from rfl]
      change _ ⊢ ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, hSplit16]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) ∗
         (X86.ptsTo closurePtr .full (AsmCore.leBytes64 word) ∗ Q))) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. Fast-path `drop_glue`s (`Ok` / non-heap `io::Error`)
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for `drop_glue<Result<SocketAddr, io::Error>>` on `Ok` (`tagWord.truncate 32 = 0`)
    or any non-`Custom` `io::Error` (`errWord &&& 3 ≠ 1`). -/
@[expose] def dropGlueResultSocketAddrErrorFnSpec (tagWord errWord : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 8192
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = tagWord ∧ a1 = errWord ∧ (tagWord.truncate 32 = 0#32 ∨ errWord &&& 3#64 ≠ 1#64)⌝
        | _ => ⌜False⌝
      post := fun _ _ => X86.emp }

/-- `FnSpec` for `drop_glue<Result<(), io::Error>>` on `Ok` (`errWord = 0`)
    or any non-`Custom` `io::Error` (`errWord &&& 3 ≠ 1`). -/
@[expose] def dropGlueResultUnitErrorFnSpec (errWord : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 8192
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = errWord ∧ (errWord = 0#64 ∨ errWord &&& 3#64 ≠ 1#64)⌝
        | _ => ⌜False⌝
      post := fun _ _ => X86.emp }

/-- `FnSpec` for `drop_glue<Adapter<Vec<u8>>>` when `*(adapterPtr + 8)` is `Ok` (`0`) or any
    non-`Custom` `io::Error` (`errWord &&& 3 ≠ 1`). -/
@[expose] def dropGlueAdapterVecFnSpec (adapterPtr errWord : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 8192
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ (errWord = 0#64 ∨ errWord &&& 3#64 ≠ 1#64)⌝ ∗
          X86.ptsToU64 (adapterPtr + 8#64) .full errWord
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 (adapterPtr + 8#64) .full errWord }

/-- `FnSpec` for `drop_glue<io::Error>` on any non-`Custom` error (`errWord &&& 3 ≠ 1`). -/
@[expose] def dropGlueIoErrorFnSpec (errPtr errWord : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 8192
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = errPtr ∧ errWord &&& 3#64 ≠ 1#64⌝ ∗
          X86.ptsToU64 errPtr .full errWord
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 errPtr .full errWord }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `drop_glue<Result<SocketAddr, io::Error>>`. -/
theorem dropGlueResultSocketAddrError_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tagWord errWord : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17AtomId) ctx
      (dropGlueResultSocketAddrErrorFnSpec tagWord errWord tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17AtomId
        else pl.symAddr customOwnerDropSym
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    exact rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17LowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert,
            List.mem_singleton] at hc
          subst hc; exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert,
            List.mem_singleton] at hc
          subst hc
          have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
              AsmCore.leBytes64 (envCtx.symAddr 1) := by
            rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
          have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
              (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
          rw [hBytes] at hGot; exact hGot
        calleeStacks := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert,
            List.mem_singleton] at hc
          subst hc; simp [env,
            rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert]
        dataRefAddrs := fun _ hd => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert] at hd
        dataRefGotSlots := fun _ hd _ => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultNtNtNtNtNtCsiaXzZB6mOEP_3std2os4unix3net4addr10SocketAddrNtNtNtB4_2io5error5ErrorEEB17Cert] at hd
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [dropGlueResultSocketAddrErrorFnSpec]; split
  · refine X86.pure_elim fun ⟨h0, h1, hCond⟩ => ?_; rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    prog_steps; norm_l2
    by_cases hTag : tagWord.truncate 32 = 0#32
    · have hEq : ((tagWord.truncate 32 &&& tagWord.truncate 32) == 0#32) = true := by
        simp [hTag]
      rw [hEq]; simp only [↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
    · have hErr : errWord &&& 3#64 ≠ 1#64 := hCond.resolve_left hTag
      have hNe : ((tagWord.truncate 32 &&& tagWord.truncate 32) == 0#32) = false := by
        simp [beq_eq_false_iff_ne, hTag]
      rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      rcases ioError_nonCustom_cases hErr with hUltT | ⟨hUltF, hTag0⟩
      · rw [hUltT]; simp only [↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
      · rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps; norm_l2
        rw [hTag0]; simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `drop_glue<Result<(), io::Error>>`. -/
theorem dropGlueResultUnitError_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (errWord : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdAtomId) ctx
      (dropGlueResultUnitErrorFnSpec errWord tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdAtomId
        else pl.symAddr customOwnerDropSym
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    exact rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc; exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc
          have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
              AsmCore.leBytes64 (envCtx.symAddr 1) := by
            rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
          have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
              (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
          rw [hBytes] at hGot; exact hGot
        calleeStacks := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc; simp [env,
            rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert]
        dataRefAddrs := fun _ hd => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert] at hd
        dataRefGotSlots := fun _ hd _ => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiaXzZB6mOEP_3stdCert] at hd
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [dropGlueResultUnitErrorFnSpec]; split
  · refine X86.pure_elim fun ⟨h0, hCond⟩ => ?_; rcases h0.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    prog_steps; norm_l2
    by_cases hZero : errWord = 0#64
    · have hEq : ((errWord &&& errWord) == 0#64) = true := by simp [hZero]
      rw [hEq]; simp only [↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
    · have hErr : errWord &&& 3#64 ≠ 1#64 := hCond.resolve_left hZero
      have hNe : ((errWord &&& errWord) == 0#64) = false := by
        simp [beq_eq_false_iff_ne, hZero]
      rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      rcases ioError_nonCustom_cases hErr with hUltT | ⟨hUltF, hTag0⟩
      · rw [hUltT]; simp only [↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
      · rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps; norm_l2
        rw [hTag0]; simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `drop_glue<Adapter<Vec<u8>>>`. -/
theorem dropGlueAdapterVec_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr errWord : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBIAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBIAtomId) ctx
      (dropGlueAdapterVecFnSpec adapterPtr errWord tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBIAtomId
        else pl.symAddr customOwnerDropSym
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    exact rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBILowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert,
            List.mem_singleton] at hc
          subst hc; exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert,
            List.mem_singleton] at hc
          subst hc
          have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
              AsmCore.leBytes64 (envCtx.symAddr 1) := by
            rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
          have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
              (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
          rw [hBytes] at hGot; exact hGot
        calleeStacks := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert,
            List.mem_singleton] at hc
          subst hc; simp [env,
            rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert]
        dataRefAddrs := fun _ hd => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert] at hd
        dataRefGotSlots := fun _ hd _ => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEEEBICert] at hd
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [dropGlueAdapterVecFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, hCond⟩ => ?_; rcases h0.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    unfold X86.ptsToU64
    prog_steps
    by_cases hZero : errWord = 0#64
    · rw [hZero]; simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
    · have hErr : errWord &&& 3#64 ≠ 1#64 := hCond.resolve_left hZero
      have hNe : (errWord == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
      rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      rcases ioError_nonCustom_cases hErr with hUltT | ⟨hUltF, hTag0⟩
      · rw [hUltT]; simp only [↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
      · rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps; norm_l2
        rw [hTag0]; simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `drop_glue<io::Error>`. -/
theorem dropGlueIoError_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (errPtr errWord : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdAtomId) ctx
      (dropGlueIoErrorFnSpec errPtr errWord tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdAtomId
        else pl.symAddr customOwnerDropSym
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    exact rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc; exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc
          have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
              AsmCore.leBytes64 (envCtx.symAddr 1) := by
            rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
          have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
              (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
          rw [hBytes] at hGot; exact hGot
        calleeStacks := fun c hc => by
          simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert,
            List.mem_singleton] at hc
          subst hc; simp [env,
            rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert]
        dataRefAddrs := fun _ hd => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert] at hd
        dataRefGotSlots := fun _ hd _ => by
          simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdCert] at hd
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [dropGlueIoErrorFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, hErr⟩ => ?_; rcases h0.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    unfold X86.ptsToU64
    prog_steps
    rcases ioError_nonCustom_cases hErr with hUltT | ⟨hUltF, hTag0⟩
    · rw [hUltT]; simp only [↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
    · rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      rw [hTag0]; simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 4. `drop_glue<LineWriter<StdoutRaw>>`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Callee `FnSpec` for `BufWriter<StdoutRaw>::flush_buf(selfPtr)` returning `0` (`Ok`). -/
@[expose] def flushBufOkFnSpec (selfPtr : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, _, _, _, _, _] =>
          ⌜a0 = selfPtr⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- Callee `FnSpec` for `__rust_dealloc(bufPtr, cap, 1)` freeing a byte buffer. -/
@[expose] def rustDeallocBytesFnSpec (bufPtr cap : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = bufPtr ∧ a1 = cap ∧ a2 = 1#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => Q }

/-- `FnSpec` for `drop_glue<LineWriter<StdoutRaw>>`:
    - If `panicked = 0#8`, flushes via `flush_buf(selfPtr)` (transforming `PFlush → QFlush`).
    - If `cap ≠ 0#64`, deallocates `(bufPtr, cap, 1)` (transforming `QDeallocIn → QOut`). -/
@[expose] def dropGlueLineWriterStdoutFnSpec (selfPtr cap bufPtr : BitVec 64) (panicked : BitVec 8)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = selfPtr⌝ ∗
          X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
          X86.ptsToU64 selfPtr .full cap ∗
          X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
          P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
        X86.ptsToU64 selfPtr .full cap ∗
        X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `drop_glue<LineWriter<StdoutRaw>>` covering both
    `panicked = 0` (flush + optional dealloc) and `panicked ≠ 0` (skip flush + optional dealloc). -/
theorem dropGlueLineWriterStdout_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfPtr cap bufPtr : BitVec 64) (panicked : BitVec 8)
    (P Pmid Q : X86.SepProp) (flushStackNeed deallocStackNeed : Nat)
    (hFlushStack : flushStackNeed + 48 ≤ 8192)
    (hDeallocStack : deallocStackNeed + 48 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocGotSym false) = false)
    (hDeallocGot : ctx ⊢ GotSlotFrozen pl (.sym rustDeallocGotSym false))
    (hFlush : panicked = 0#8 →
      FnSpecAt runCfg
        (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
        (flushBufOkFnSpec selfPtr
          (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
           X86.ptsToU64 selfPtr .full cap ∗
           X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ P)
          (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
           X86.ptsToU64 selfPtr .full cap ∗
           X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Pmid)
          flushStackNeed tls))
    (hSkipFlush : panicked ≠ 0#8 → P ⊢ Pmid)
    (hDealloc : cap ≠ 0#64 →
      FnSpecAt runCfg (pl.symAddr rustDeallocGotSym) ctx
        (rustDeallocBytesFnSpec bufPtr cap Pmid Q deallocStackNeed tls))
    (hSkipDealloc : cap = 0#64 → Pmid ⊢ Q) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKAtomId) ctx
      (dropGlueLineWriterStdoutFnSpec selfPtr cap bufPtr panicked P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKAtomId
        else if s = 1 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId
        else if s = 2 then pl.symAddr customOwnerDropSym
        else pl.symAddr rustDeallocGotSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6 ∧ panicked = 0#8 ∧
          sp = (flushBufOkFnSpec selfPtr
            (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
             X86.ptsToU64 selfPtr .full cap ∗
             X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ P)
            (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
             X86.ptsToU64 selfPtr .full cap ∗
             X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Pmid)
            flushStackNeed tls).spec) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ cap ≠ 0#64 ∧
          sp = (rustDeallocBytesFnSpec bufPtr cap Pmid Q deallocStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then 8192 else if s = 1 then flushStackNeed else if s = 2 then 0 else deallocStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hp0, rfl⟩ | ⟨rfl, rfl, hcNe, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hFlush hp0
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hDealloc hcNe
    · exact rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDeallocDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustDeallocGotSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 3) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustDeallocGotSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustDeallocGotSym false))) := hDeallocGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env,
                rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert] using hFlushStack
            · simp [env,
                rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert]
            · simpa [env,
                rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert] using hDeallocStack
          dataRefAddrs := fun _ hd => by
            simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [dropGlueLineWriterStdoutFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hSelf => ?_; rcases hSelf.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    let allocaR : X86.SepProp := midAllocaRes x86V4Arch.logic
      rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert.toMidFn.fn.allocas ab
    prog_steps
    -- Helper tail for block 5 (dealloc check on `cap`)
    have hBlk5 : ∀ (p0 p1 p3 p4 : Val),
        (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
         X86.ptsToU64 selfPtr .full cap ∗
         X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         Pmid ∗ allocaR) ⊢
        wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          .erased env.toV4 env.callCfg
          rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueINtNtNtNtCsiaXzZB6mOEP_3std2io8buffered10linewriter10LineWriterNtNtBI_5stdio9StdoutRawEEBKCert.toMidFn.fn ab
          (fun _ => |==> (allocaR ∗
            (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
             X86.ptsToU64 selfPtr .full cap ∗
             X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Q)))
          (fun _ => |==> (allocaR ∗
            (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
             X86.ptsToU64 selfPtr .full cap ∗
             X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Q)))
          (fun o _ => runCfg.onExit o) 5 [p0, p1, .int .w64 selfPtr, p3, p4] := by
      intro p0 p1 p3 p4
      unfold X86.ptsToU64
      prog_steps
      by_cases hCap : cap = 0#64
      · rw [hCap]; simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps
        refine X86.Entails.trans ?_ (X86.bupd_intro _)
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (Pmid ∗ (allocaR ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
           X86.ptsTo selfPtr .full (AsmCore.leBytes64 0#64) ∗
           X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (hSkipDealloc hCap)) ?_
        sep_perm
      · have hNe : (cap == 0#64) = false := beq_eq_false_iff_ne.mpr hCap
        rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 3) (cc := ccSysv6)
          (spec := (rustDeallocBytesFnSpec bufPtr cap Pmid Q deallocStackNeed tls).spec)
          (F := X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗ allocaR)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr ⟨rfl, rfl, hCap, rfl⟩) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [rustDeallocBytesFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (Pmid ∗ (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                     X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                     X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗ allocaR))) ?_
          refine X86.sepConj_mono_left _ ?_
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [rustDeallocBytesFnSpec]
          prog_steps
          refine X86.Entails.trans ?_ (X86.bupd_intro _); sep_perm
    norm_l2
    by_cases hPan : panicked = 0#8
    · rw [hPan]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 1) (cc := ccSysv6)
        (spec := (flushBufOkFnSpec selfPtr
          (X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
           X86.ptsToU64 selfPtr .full cap ∗
           X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ P)
          (X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
           X86.ptsToU64 selfPtr .full cap ∗
           X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Pmid)
          flushStackNeed tls).spec)
        (F := allocaR)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inl ⟨rfl, rfl, hPan, by rw [hPan]⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [flushBufOkFnSpec, envGetList, envGet]
        norm_l2
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
            X86.ptsToU64 selfPtr .full cap ∗
            X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ P) ∗ allocaR)) ?_
        refine X86.sepConj_mono_left _ ?_
        exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
      · intro rets
        change (_ ∗ _) ⊢ _
        dsimp only [flushBufOkFnSpec]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜rets = [.int .w64 0#64]⌝ ∗
           (X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗
            X86.ptsToU64 selfPtr .full cap ∗
            X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Pmid ∗ allocaR))) ?_
        refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
        prog_steps
        simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
          List.length_nil, List.getD, List.getElem?_cons_zero,
          Option.getD_some, ↓reduceDIte, BitVec.and_self, beq_self_eq_true,
          ↓reduceIte]
        rw [← hPan]
        exact hBlk5 _ _ _ _
    · have hCond : (panicked != 0#8) = true := bne_iff_ne.mpr hPan
      simp only [hCond, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (P ∗ (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
              X86.ptsToU64 selfPtr .full cap ∗
              X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ allocaR))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (hSkipFlush hPan)) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
         X86.ptsToU64 selfPtr .full cap ∗
         X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗ Pmid ∗ allocaR)) ?_
      exact hBlk5 _ _ _ _
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
