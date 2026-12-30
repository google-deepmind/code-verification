/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeAtoms
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorWhatDecomp
import VerifiedLibraries.Libcxx.Generated.LogicErrorWhatDecomp
import VerifiedLibraries.Libcxx.Generated.ExceptionDtorDecomp
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorCopyCtorDecomp

/-!
# LLVM `libc++` `<stdexcept>` & `<exception>` Runtime Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdExcept`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`AbiCallOk`, `FnSpecAt`, and
`@[fn_spec]` symbol theorems) for 4 `stdexcept.cpp` / `exception.cpp` runtime atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`:

1. **`std::runtime_error::what() const`** (`std_runtime_error_whatAtom` /
   `_ZNKSt13runtime_error4whatEv`, `8` B, `2` insns, `0` relocs, `stackNeed = 0`), plus canonical
   zero-reloc byte-matcher `isRuntimeErrorWhatAtom` and `libcxx_runtime_error_what_codeAtom_ok`.
2. **`std::logic_error::what() const`** (`std_logic_error_whatAtom` /
   `_ZNKSt11logic_error4whatEv`, `8` B, `2` insns, `0` relocs, `stackNeed = 0`).
3. **`std::exception::~exception()`** (`std_bad_typeid_bad_typeidAtom` /
   `_ZNSt9exceptionD2Ev` & `_ZNSt9exceptionD1Ev`, `4` B, `1` insn, `0` relocs, `stackNeed = 0`),
   plus canonical zero-reloc byte-matcher `isExceptionDtorAtom` and
   `libcxx_exception_dtor_codeAtom_ok`.
4. **`std::runtime_error::runtime_error(const std::runtime_error&)`**
   (`stdexcept_std_runtime_error_runtime_error_s7Atom` / `_ZNSt13runtime_errorC2ERKS_` &
   `_ZNSt13runtime_errorC1ERKS_`, `32` B, `8` insns, `_ZTVSt13runtime_error + 16` reloc,
   `stackNeed = 0`), with both minimal 3-slice core contract (`runtimeErrorCopyCtorCoreSpec`) and
   full `LibcppRefstringAt` / `RuntimeErrorAt` contract (`runtimeErrorCopyCtorSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorWhatDecomp
open VerifiedLibraries.Libcxx.Generated.LogicErrorWhatDecomp
open VerifiedLibraries.Libcxx.Generated.ExceptionDtorDecomp
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorCopyCtorDecomp

/-! ## Internal Helpers -/

private theorem atomVeneersLoaded_of_noCall {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
    (h : ∀ r ∈ atom.relocs, r.kind ≠ .call26 ∧ r.kind ≠ .jump26) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hk => by
    have ⟨h1, h2⟩ := h r hr
    rcases hk with hk | hk
    · exact absurd hk h1
    · exact absurd hk h2)

private theorem fn2_readArg0 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 0 = rb.x0 := rfl

private theorem fn2_readArg1 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 1 = rb.x1 := rfl

private theorem runtimeErrorWhat_cc_eq :
    runtimeErrorWhat_cc = aapcs64CallConv 1 1 0 0 false := by decide

private theorem runtimeErrorWhat_lk0 :
    runtimeErrorWhat_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem runtimeErrorWhat_sn_eq :
    runtimeErrorWhat_hints.frameSize + runtimeErrorWhat_hints.maxCalleeStack = 0 := by decide

private theorem logicErrorWhat_cc_eq :
    logicErrorWhat_cc = aapcs64CallConv 1 1 0 0 false := by decide

private theorem logicErrorWhat_lk0 :
    logicErrorWhat_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem logicErrorWhat_sn_eq :
    logicErrorWhat_hints.frameSize + logicErrorWhat_hints.maxCalleeStack = 0 := by decide

private theorem exceptionDtor_cc_eq :
    exceptionDtor_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem exceptionDtor_lk0 :
    exceptionDtor_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem exceptionDtor_sn_eq :
    exceptionDtor_hints.frameSize + exceptionDtor_hints.maxCalleeStack = 0 := by decide

private theorem runtimeErrorCopyCtor_cc_eq :
    runtimeErrorCopyCtor_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem runtimeErrorCopyCtor_lk0 :
    runtimeErrorCopyCtor_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem runtimeErrorCopyCtor_sn_eq :
    runtimeErrorCopyCtor_hints.frameSize + runtimeErrorCopyCtor_hints.maxCalleeStack = 0 := by decide

private def copyCtorSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_ZTVSt13runtime_error" + 16#64
  | _ => pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id

public section

/-! ## 1. `std::runtime_error::what() const` (`_ZNKSt13runtime_error4whatEv`) -/

/-- V2 `CallSpec` for `std::runtime_error::what() const` (`_ZNKSt13runtime_error4whatEv`,
    `stackNeed = 0`): loads and returns the `__libcpp_refstring` pointer at `[this + 8]`. -/
@[expose] def runtimeErrorWhatSpec (dq : Dfrac) (msgPtr : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun objPtr => ptsToU64 (objPtr + 8#64) dq msgPtr)
    (post := fun objPtr ret0 => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr)

/-- Decidable (`by decide`) byte, relocation, and alignment matcher for any carved `CodeAtom`
    realizing `ldr x0, [x0, #8]; ret` (`std::runtime_error::what()` / `std::logic_error::what()`). -/
@[expose] def isRuntimeErrorWhatAtom (atom : CodeAtom) : Bool :=
  atom.bytes == std_runtime_error_whatAtom.bytes &&
  atom.relocs.isEmpty &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic ProofLib V5 `AbiCallOk` contract for `std_runtime_error_whatAtom`. -/
theorem std_runtime_error_what_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_runtime_error_whatAtom.id) ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_runtime_error_whatAtom.id) runtimeErrorWhat_ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := runtimeErrorWhat_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      runtimeErrorWhat_lk0
      fun envCtx _ _ _ _ => by
        simpa [runtimeErrorWhat_cc_eq, runtimeErrorWhat_sn_eq, ext, Arm64EnvCtx.empty] using
          runtimeErrorWhat_lowerSound onExit pl ctx envCtx hcode
            (atomVeneersLoaded_of_noCall (by decide))
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked runtimeErrorWhat_lk0 (Nat.le_refl 0)
    (fun xs => match xs with | [objPtr] => ptsToU64 (objPtr + 8#64) dq msgPtr | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [objPtr], [ret0] => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨objPtr, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Placement-generic ProofLib V2/V5 `FnSpecAt` contract for `std_runtime_error_whatAtom`. -/
theorem std_runtime_error_what_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_runtime_error_whatAtom.id)
      (runtimeErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (std_runtime_error_what_abi_ok dq msgPtr hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::what() const`. -/
@[fn_spec "_ZNKSt13runtime_error4whatEv"]
theorem std_runtime_error_what_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hsym : pl.symAddr "_ZNKSt13runtime_error4whatEv" = pl.atomAddr std_runtime_error_whatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt13runtime_error4whatEv") ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec :=
  hsym ▸ std_runtime_error_what_abi_ok dq msgPtr hcode

/-- Byte-matched `AbiCallOk` contract for any carved zero-relocation `CodeAtom` matching
    `isRuntimeErrorWhatAtom` (`ldr x0, [x0, #8]; ret`). -/
theorem libcxx_runtime_error_what_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hMatch : isRuntimeErrorWhatAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec := by
  unfold isRuntimeErrorWhatAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id std_runtime_error_whatAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_zeroReloc_match atom std_runtime_error_whatAtom pl
      hBytes hRel rfl rfl hAlign)
  have hOk := std_runtime_error_what_abi_ok (onExit := onExit) (pl := pl') dq msgPtr hcode'
  rwa [remapAtomPl_atomAddr_self] at hOk

/-- Byte-matched `FnSpecAt` contract for any carved zero-relocation `CodeAtom` matching
    `isRuntimeErrorWhatAtom`. -/
theorem libcxx_runtime_error_what_codeAtom_fnSpecAt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hMatch : isRuntimeErrorWhatAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (runtimeErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (libcxx_runtime_error_what_codeAtom_ok dq msgPtr hMatch hcode)

/-! ## 2. `std::logic_error::what() const` (`_ZNKSt11logic_error4whatEv`) -/

/-- V2 `CallSpec` for `std::logic_error::what() const` (`_ZNKSt11logic_error4whatEv`,
    `stackNeed = 0`): loads and returns the `__libcpp_refstring` pointer at `[this + 8]`. -/
@[expose] def logicErrorWhatSpec (dq : Dfrac) (msgPtr : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun objPtr => ptsToU64 (objPtr + 8#64) dq msgPtr)
    (post := fun objPtr ret0 => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr)

/-- Placement-generic ProofLib V5 `AbiCallOk` contract for `std_logic_error_whatAtom`. -/
theorem std_logic_error_what_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_logic_error_whatAtom.id) ctx
      (logicErrorWhatSpec dq msgPtr).toAbiSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_logic_error_whatAtom.id) logicErrorWhat_ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := logicErrorWhat_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      logicErrorWhat_lk0
      fun envCtx _ _ _ _ => by
        simpa [logicErrorWhat_cc_eq, logicErrorWhat_sn_eq, ext, Arm64EnvCtx.empty] using
          logicErrorWhat_lowerSound onExit pl ctx envCtx hcode
            (atomVeneersLoaded_of_noCall (by decide))
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked logicErrorWhat_lk0 (Nat.le_refl 0)
    (fun xs => match xs with | [objPtr] => ptsToU64 (objPtr + 8#64) dq msgPtr | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [objPtr], [ret0] => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨objPtr, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Placement-generic ProofLib V2/V5 `FnSpecAt` contract for `std_logic_error_whatAtom`. -/
theorem std_logic_error_what_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_logic_error_whatAtom.id)
      (logicErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (std_logic_error_what_abi_ok dq msgPtr hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::logic_error::what() const`. -/
@[fn_spec "_ZNKSt11logic_error4whatEv"]
theorem std_logic_error_what_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hsym : pl.symAddr "_ZNKSt11logic_error4whatEv" = pl.atomAddr std_logic_error_whatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt11logic_error4whatEv") ctx
      (logicErrorWhatSpec dq msgPtr).toAbiSpec :=
  hsym ▸ std_logic_error_what_abi_ok dq msgPtr hcode

/-! ## 3. `std::exception::~exception()` (`_ZNSt9exceptionD2Ev` / `_ZNSt9exceptionD1Ev`) -/

/-- V2 `CallSpec` for `std::exception::~exception()` (`_ZNSt9exceptionD2Ev` / `D1`,
    `stackNeed = 0`): 1-instruction `ret` no-op. -/
@[expose] def exceptionDtorSpec : CallSpec :=
  .fn1_void (stackNeed := 0) (pre := fun _ => emp) (post := fun _ => emp)

/-- Decidable (`by decide`) byte, relocation, and alignment matcher for any carved `CodeAtom`
    realizing `ret` (`std::exception::~exception()`). -/
@[expose] def isExceptionDtorAtom (atom : CodeAtom) : Bool :=
  atom.bytes == std_bad_typeid_bad_typeidAtom.bytes &&
  atom.relocs.isEmpty &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic ProofLib V5 `AbiCallOk` contract for `std_bad_typeid_bad_typeidAtom`
    (`std::exception::~exception()` D2/D1 and identically folded standard exception destructors). -/
theorem std_exception_dtor_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) ctx
      exceptionDtorSpec.toAbiSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_bad_typeid_bad_typeidAtom.id) exceptionDtor_ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := exceptionDtor_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      exceptionDtor_lk0
      fun envCtx _ _ _ _ => by
        simpa [exceptionDtor_cc_eq, exceptionDtor_sn_eq, ext, Arm64EnvCtx.empty] using
          exceptionDtor_lowerSound onExit pl ctx envCtx hcode
            (atomVeneersLoaded_of_noCall (by decide))
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
    hLinked exceptionDtor_lk0 (Nat.le_refl 0)
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨_, _ | _⟩ <;> try simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  exact Entails.refl _

/-- Placement-generic ProofLib V2/V5 `FnSpecAt` contract for `std_bad_typeid_bad_typeidAtom`. -/
theorem std_exception_dtor_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) exceptionDtorSpec :=
  fnSpecAt_of_abiCallOk (std_exception_dtor_abi_ok hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::exception::~exception()` (D2 base destructor). -/
@[fn_spec "_ZNSt9exceptionD2Ev"]
theorem std_exception_dtor_d2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt9exceptionD2Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec :=
  hsym ▸ std_exception_dtor_abi_ok hcode

/-- Symbol-addressed `@[fn_spec]` theorem for `std::exception::~exception()` (D1 complete destructor). -/
@[fn_spec "_ZNSt9exceptionD1Ev"]
theorem std_exception_dtor_d1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt9exceptionD1Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD1Ev") ctx exceptionDtorSpec.toAbiSpec :=
  hsym ▸ std_exception_dtor_abi_ok hcode

/-- Byte-matched `AbiCallOk` contract for any carved zero-relocation `CodeAtom` matching
    `isExceptionDtorAtom` (`ret`). -/
theorem libcxx_exception_dtor_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isExceptionDtorAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx exceptionDtorSpec.toAbiSpec := by
  unfold isExceptionDtorAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id std_bad_typeid_bad_typeidAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_zeroReloc_match atom std_bad_typeid_bad_typeidAtom pl
      hBytes hRel rfl rfl hAlign)
  have hOk := std_exception_dtor_abi_ok (onExit := onExit) (pl := pl') hcode'
  rwa [remapAtomPl_atomAddr_self] at hOk

/-- Byte-matched `FnSpecAt` contract for any carved zero-relocation `CodeAtom` matching
    `isExceptionDtorAtom`. -/
theorem libcxx_exception_dtor_codeAtom_fnSpecAt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isExceptionDtorAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) exceptionDtorSpec :=
  fnSpecAt_of_abiCallOk (libcxx_exception_dtor_codeAtom_ok hMatch hcode)

/-! ## 4. `std::runtime_error::runtime_error(const std::runtime_error&)` (`C2` / `C1`) -/

/-- Minimal 3-slice V2 `CallSpec` for `std::runtime_error(const std::runtime_error&)`
    (`stackNeed = 0`): writes `[dst + 0] := vtbl + 16`, `[dst + 8] := msgPtr`, and increments
    `[msgPtr - 8]` by `1#32`. -/
@[expose] def runtimeErrorCopyCtorCoreSpec (pl : LinkPlacement) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) : CallSpec :=
  .fn2_void (stackNeed := 0)
    (pre := fun dstPtr srcPtr =>
      ptsToUninit dstPtr 16 ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full rc)
    (post := fun dstPtr srcPtr =>
      RuntimeErrorAt pl dstPtr msgPtr ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (rc + 1#32))

/-- V2 `CallSpec` for `std::runtime_error::runtime_error(const std::runtime_error&)`
    (`_ZNSt13runtime_errorC2ERKS_` / `C1`, `stackNeed = 0`) over `LibcppRefstringAt` and
    `RuntimeErrorAt`. Increments the `__libcpp_refstring` refcount `[msgPtr - 8]` by `1#32`. -/
@[expose] def runtimeErrorCopyCtorSpec (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) : CallSpec :=
  .fn2_void (stackNeed := 0)
    (pre := fun dstPtr srcPtr =>
      ⌜dstPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dstPtr 16 ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      LibcppRefstringAt block msgPtr rc bs)
    (post := fun dstPtr srcPtr =>
      RuntimeErrorAt pl dstPtr msgPtr ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      LibcppRefstringAt block msgPtr (rc + 1#32) bs)

/-- Minimal-footprint ProofLib V5 `AbiCallOk` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` (`std::runtime_error` copy constructor). -/
theorem std_runtime_error_copy_ctor_core_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqSrc : Dfrac) (msgPtr : BitVec 64) (rc : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) ctx
      (runtimeErrorCopyCtorCoreSpec pl dqSrc msgPtr rc).toAbiSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (copyCtorSymAddr pl) runtimeErrorCopyCtor_ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 1 { fn := runtimeErrorCopyCtor_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      runtimeErrorCopyCtor_lk0
      fun envCtx hSym _ _ _ => by
        have hLo := runtimeErrorCopyCtor_lowerSound onExit pl ctx envCtx hcode
          (atomVeneersLoaded_of_noCall (by decide))
          fun d hd => by
            simp only [runtimeErrorCopyCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd
            rw [hSym]
            simp [ext, Arm64EnvCtx.empty, copyCtorSymAddr, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase]
        simpa [runtimeErrorCopyCtor_cc_eq, runtimeErrorCopyCtor_sn_eq, ext, Arm64EnvCtx.empty,
          copyCtorSymAddr] using hLo
  change AbiCallOk onExit (ext.symAddr 1) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 2) (nRets := 0)
    hLinked runtimeErrorCopyCtor_lk0 (Nat.le_refl 0)
    (fun xs => match xs with
      | [dstPtr, srcPtr] =>
          ptsToUninit dstPtr 16 ∗
          ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
          ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full rc
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [dstPtr, srcPtr] =>
          RuntimeErrorAt pl dstPtr msgPtr ∗
          ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
          ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (rc + 1#32)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨dstPtr, _ | ⟨srcPtr, _ | _⟩⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  have hSplit : ptsToUninit dstPtr 16 =
      (ptsToUninit dstPtr 8 ∗ ptsToUninit (dstPtr + 8#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ← ptsToUninit_add (by omega)]
  rw [hSplit]
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  unfold RuntimeErrorAt ptsToU64 ptsToU32
  change (ptsTo (msgPtr + 0xfffffffffffffff8#64) .full (AsmCore.leBytes32 (rc + 1#32)) ∗
    ptsTo (dstPtr + 8#64) .full (AsmCore.leBytes64 msgPtr) ∗
    ptsTo dstPtr .full (AsmCore.leBytes64 (pl.symAddr "_ZTVSt13runtime_error" + 16#64)) ∗
    ptsTo (srcPtr + 8#64) dqSrc (AsmCore.leBytes64 msgPtr)) ⊢ _
  sep_perm

/-- Placement-generic ProofLib V5 `AbiCallOk` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` over `LibcppRefstringAt` and
    `RuntimeErrorAt`, derived from `std_runtime_error_copy_ctor_core_abi_ok` + `Reaches.frame`. -/
theorem std_runtime_error_copy_ctor_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec := by
  have hCore := std_runtime_error_copy_ctor_core_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    dqSrc msgPtr rc hcode
  intro rb cap hsp hcap
  let R : SepProp :=
    ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
    ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
    ptsTo msgPtr .full (bs ++ [0#8]) ∗
    block (msgPtr - 24#64) (bs.length + 25)
  have hfr := Reaches.frame (R := R) (hCore rb cap hsp hcap)
  refine Reaches.conseq ?_ ?_ hfr
  · dsimp only [runtimeErrorCopyCtorSpec, runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec,
      CallSpec.fn2_void]
    rw [fn2_readArg0, fn2_readArg1]
    unfold LibcppRefstringAt
    rw [libcppRefstring_rc_addr msgPtr]
    dsimp only [R]
    refine Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (affine_elim _) Entails.rfl)))) (by sep_perm)
  · intro pc'
    dsimp only [runtimeErrorCopyCtorSpec, runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec,
      CallSpec.fn2_void]
    rw [fn2_readArg0, fn2_readArg1]
    unfold LibcppRefstringAt
    rw [libcppRefstring_rc_addr msgPtr]
    dsimp only [R]
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepExists_sepConj_left]
    exact sepExists_mono fun _ => by sep_perm

/-- Placement-generic ProofLib V2/V5 `FnSpecAt` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` (`std::runtime_error` copy constructor). -/
theorem std_runtime_error_copy_ctor_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs) :=
  fnSpecAt_of_abiCallOk (std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error(const std::runtime_error&)`
    (C2 base constructor). -/
@[fn_spec "_ZNSt13runtime_errorC2ERKS_"]
theorem std_runtime_error_copy_ctor_c2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt13runtime_errorC2ERKS_" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2ERKS_") ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error(const std::runtime_error&)`
    (C1 complete constructor). -/
@[fn_spec "_ZNSt13runtime_errorC1ERKS_"]
theorem std_runtime_error_copy_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt13runtime_errorC1ERKS_" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1ERKS_") ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode

end

end VerifiedLibraries.Libcxx
