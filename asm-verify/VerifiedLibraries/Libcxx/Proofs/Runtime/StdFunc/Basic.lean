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
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdFuncFnptrCloneInplaceDecomp
import VerifiedLibraries.Libcxx.Generated.StdFuncDestroyNoopDecomp
import VerifiedLibraries.Libcxx.Generated.StdFuncFnptrDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.StdFuncFnptrCall2x8Decomp
import VerifiedLibraries.Libcxx.Generated.StdFuncDestroyDeallocateDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::__function` Basic Vtable Method Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Basic`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt` and `AbiCallOk`)
for the five basic LLVM `22.1.8` `libc++` `-fno-exceptions -fno-rtti` `std::__1::__function`
vtable methods via `pullPlacement0` byte-matched transport from
`VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Atoms`:

1. `stdFuncFnptrCloneInplaceCanonAtom` (`20` B, `5` insns): SBO function-pointer `__clone(__base*)`.
2. `stdFuncDestroyNoopCanonAtom` (`4` B, `1` insn): trivial SBO `destroy()` (`ret`).
3. `stdFuncFnptrDtorD0CanonAtom` (`8` B, `2` insns): 16-byte `__func<FnPtr>::~__func()` `D0`
   deleting destructor tail-calling `_ZdlPvm(p, 16)`, with an optional `CxxAbiIface` wrapper.
4. `stdFuncFnptrCall2x8CanonAtom` (`20` B, `5` insns): polymorphic 2x8B-by-ref function-pointer
   `operator()` tail-calling any indirect target `fnAddr(a, b)`.
5. `stdFuncDestroyDeallocateCanonAtom` (`12` B, `3` insns): universal `destroy_deallocate()`
   tail-calling vtable slot `+8` (`D0`).
-/

namespace VerifiedLibraries.Libcxx.StdFunc

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng
open VerifiedLibraries.Libcxx.Generated.StdFuncFnptrCloneInplaceDecomp
open VerifiedLibraries.Libcxx.Generated.StdFuncDestroyNoopDecomp
open VerifiedLibraries.Libcxx.Generated.StdFuncFnptrDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.StdFuncFnptrCall2x8Decomp
open VerifiedLibraries.Libcxx.Generated.StdFuncDestroyDeallocateDecomp

/-! ## 1. Public Specifications -/

public section

/-- V2 `CallSpec` for SBO function-pointer `__clone(__base*)`:
    reads `fnPtr` from `[src + 8]` and writes `[dst] = vtableAddr`, `[dst + 8] = fnPtr`. -/
@[expose] def stdFuncFnptrCloneInplaceCallSpec (vtableAddr fnPtr : BitVec 64)
    (dq : Dfrac := .full) : CallSpec :=
  .fn2_void (stackNeed := 0)
    (pre := fun src dst =>
      ptsToU64 (src + 8#64) dq fnPtr ∗
      ptsToUninit dst 16)
    (post := fun src dst =>
      ptsToU64 (src + 8#64) dq fnPtr ∗
      ptsToU64 dst .full vtableAddr ∗
      ptsToU64 (dst + 8#64) .full fnPtr)

/-- `AbiSpec` for SBO function-pointer `__clone(__base*)`. -/
@[expose] def stdFuncFnptrCloneInplaceSpec (vtableAddr fnPtr : BitVec 64)
    (dq : Dfrac := .full) : AbiSpec :=
  (stdFuncFnptrCloneInplaceCallSpec vtableAddr fnPtr dq).toAbiSpec

/-- V2 `CallSpec` for trivial SBO `destroy()` (single `ret` instruction). -/
@[expose] def stdFuncDestroyNoopCallSpec : CallSpec :=
  .fn0_void (stackNeed := 0) (pre := emp) (post := emp)

/-- `AbiSpec` for trivial SBO `destroy()`. -/
@[expose] def stdFuncDestroyNoopSpec : AbiSpec :=
  stdFuncDestroyNoopCallSpec.toAbiSpec

/-- Minimal `_ZdlPvm(p, 16)` `AbiSpec` consumed by 16-byte `D0` deleting destructors. -/
@[expose] def stdFuncDelete16Spec (pre post : BitVec 64 → SepProp) (delStack : Nat) : AbiSpec where
  stackNeed := delStack
  pre := fun rb => ⌜rb.x1 = 16#64⌝ ∗ pre rb.x0
  post := fun rb _ => post rb.x0

/-- V2 `CallSpec` for 16-byte `__func<FnPtr>::~__func()` `D0` deleting destructor
    (`stackNeed := delStack`), parametric in the delete precondition/postcondition. -/
@[expose] def stdFuncFnptrDtorD0CallSpec (pre post : BitVec 64 → SepProp)
    (delStack : Nat) : CallSpec :=
  .fn1_void (stackNeed := delStack) (pre := pre) (post := post)

/-- `AbiSpec` for 16-byte `__func<FnPtr>::~__func()` `D0` deleting destructor. -/
@[expose] def stdFuncFnptrDtorD0Spec (pre post : BitVec 64 → SepProp)
    (delStack : Nat) : AbiSpec :=
  (stdFuncFnptrDtorD0CallSpec pre post delStack).toAbiSpec

/-- Minimal 2x8B-value target `AbiSpec` for indirect targets invoked by
    `stdFuncFnptrCall2x8CanonAtom`: receives `x0 = a`, `x1 = b` and returns `x0 = r`. -/
@[expose] def stdFuncTarget2x8Spec (a b : BitVec 64) (P : SepProp) (Q : BitVec 64 → SepProp)
    (calleeStack : Nat) : AbiSpec where
  stackNeed := calleeStack
  pre := fun rb => ⌜rb.x0 = a ∧ rb.x1 = b⌝ ∗ P
  post := fun _ rb' => Q rb'.x0

/-- V2 `CallSpec` for 2x8B-by-ref function-pointer `operator()(this, pA, pB)`:
    loads `a = *pA`, `b = *pB`, and `fnAddr = *(this + 8)` and tail-calls `fnAddr(a, b)`.
    Polymorphic over any target address `fnAddr`, precondition `P`, return postcondition `Q`,
    and callee stack budget `calleeStack`. -/
@[expose] def stdFuncFnptrCall2x8CallSpec (fnAddr a b : BitVec 64)
    (P : SepProp) (Q : BitVec 64 → SepProp) (calleeStack : Nat)
    (dqObj : Dfrac := .full) (dqA : Dfrac := .full) (dqB : Dfrac := .full) : CallSpec :=
  .fn3 (stackNeed := calleeStack)
    (pre := fun thisPtr pA pB =>
      ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
      ptsToU64 pA dqA a ∗
      ptsToU64 pB dqB b ∗
      P)
    (post := fun thisPtr pA pB ret =>
      ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
      ptsToU64 pA dqA a ∗
      ptsToU64 pB dqB b ∗
      Q ret)

/-- `AbiSpec` for 2x8B-by-ref function-pointer `operator()(this, pA, pB)`. -/
@[expose] def stdFuncFnptrCall2x8Spec (fnAddr a b : BitVec 64)
    (P : SepProp) (Q : BitVec 64 → SepProp) (calleeStack : Nat)
    (dqObj : Dfrac := .full) (dqA : Dfrac := .full) (dqB : Dfrac := .full) : AbiSpec :=
  (stdFuncFnptrCall2x8CallSpec fnAddr a b P Q calleeStack dqObj dqA dqB).toAbiSpec

/-- V2 `CallSpec` for universal `destroy_deallocate(this)`:
    reads `vtableAddr = *this` and `dtorD0Addr = *(vtableAddr + 8)` and tail-calls
    `dtorD0Addr(this)`. The object's vptr slot `[this]` is passed to `dtorD0Addr` so deleting
    destructors can reclaim the entire object; `[vtableAddr + 8]` is framed across the call. -/
@[expose] def stdFuncDestroyDeallocateCallSpec (vtableAddr dtorD0Addr : BitVec 64)
    (P Q : BitVec 64 → SepProp) (dtorStack : Nat)
    (dqObj : Dfrac := .full) (dqVt : Dfrac := .discarded) : CallSpec :=
  .fn1_void (stackNeed := dtorStack)
    (pre := fun thisPtr =>
      ptsToU64 thisPtr dqObj vtableAddr ∗
      ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr ∗
      P thisPtr)
    (post := fun thisPtr =>
      ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr ∗
      Q thisPtr)

/-- `AbiSpec` for universal `destroy_deallocate(this)`. -/
@[expose] def stdFuncDestroyDeallocateSpec (vtableAddr dtorD0Addr : BitVec 64)
    (P Q : BitVec 64 → SepProp) (dtorStack : Nat)
    (dqObj : Dfrac := .full) (dqVt : Dfrac := .discarded) : AbiSpec :=
  (stdFuncDestroyDeallocateCallSpec vtableAddr dtorD0Addr P Q dtorStack dqObj dqVt).toAbiSpec

end

/-! ## 2. SBO Function-Pointer `__clone(__base*)` (`stdFuncFnptrCloneInplaceCanonAtom`) -/

private theorem cloneInplace_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCloneInplaceId atomId)
      (stdFuncFnptrVtableSymMap vtableSym)).atomAddr stdFuncFnptrCloneInplaceCanonAtom.id =
      pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncFnptrCloneInplaceCanonAtom,
    canonStdFuncFnptrCloneInplaceId]

private theorem cloneInplace_cc_eq :
    stdFuncFnptrCloneInplace_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem cloneInplace_lk0 :
    stdFuncFnptrCloneInplace_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem cloneInplace_stack_eq :
    stdFuncFnptrCloneInplace_hints.frameSize + stdFuncFnptrCloneInplace_hints.maxCalleeStack = 0 := by
  decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any SBO function-pointer
    `__clone(__base*)` `CodeAtom` matching `stdFuncFnptrCloneInplaceCanonAtom`. -/
theorem libcxx_stdFunc_fnptr_clone_inplace_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {vtableSym : String} {fnPtr : BitVec 64} {dq : Dfrac}
    (hMatch : isStdFuncFnptrCloneInplaceAtom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncFnptrCloneInplaceCallSpec (pl.symAddr vtableSym + 16#64) fnPtr dq) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCloneInplaceId atom.id)
    (stdFuncFnptrVtableSymMap vtableSym)
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncFnptrCloneInplaceCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncFnptrCloneInplace_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncFnptrCloneInplaceCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncFnptrCloneInplace_match hMatch)
  let vtableAddr := pl.symAddr vtableSym + 16#64
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then entry
    else if s = 0 then vtableAddr
    else 0#64
  let stackOf : SymId → Nat := fun _ => 0
  let ext := Arm64EnvCtx.empty symAddr stdFuncFnptrCloneInplace_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncFnptrCloneInplace_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 10) .sysv stdFuncFnptrCloneInplace_l2 := by
    intro envCtx hSym _ _ _
    have hLo := stdFuncFnptrCloneInplace_lowerSound onExit pl' ctx envCtx hCode' hVen'
      (fun desc hMem => by
        rw [hSym]
        simp only [stdFuncFnptrCloneInplace_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        simp [ext, Arm64EnvCtx.empty, symAddr, vtableAddr, LinkPlacement.resolveTarget, pl',
          stdFuncFnptrVtableSym, stdFuncFnptrVtableSymMap])
    have hEntryEq : pl'.atomAddr stdFuncFnptrCloneInplaceCanonAtom.id = ext.symAddr 10 :=
      cloneInplace_pull_atomAddr pl atom.id vtableSym
    simpa [hEntryEq, cloneInplace_cc_eq, cloneInplace_stack_eq, stackOf] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 0)
    (fn := stdFuncFnptrCloneInplace_l2)
    (spec := stdFuncFnptrCloneInplaceCallSpec vtableAddr fnPtr dq)
    hExt cloneInplace_lk0 rfl (Nat.le_refl _) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 src
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 dst
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (ptsToU64 (src + 8#64) dq fnPtr ∗ ptsToUninit dst 16) ⊢
          wpProgCall arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncFnptrCloneInplace_l2, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 [Val.int .w64 src, Val.int .w64 dst]
            (fun rs => matchGprList 0 rs fun _ =>
              ptsToU64 (src + 8#64) dq fnPtr ∗ ptsToU64 dst .full vtableAddr ∗
                ptsToU64 (dst + 8#64) .full fnPtr)
        rw [ptsToUninit_split dst 8 8 (by omega)]
        prog_inline; intro ab _
        prog_steps
        change ptsToU64 (dst + 8#64) .full fnPtr ∗ ptsToU64 dst .full vtableAddr ∗
          ptsToU64 (src + 8#64) dq fnPtr ⊢
          ptsToU64 (src + 8#64) dq fnPtr ∗ ptsToU64 dst .full vtableAddr ∗
          ptsToU64 (dst + 8#64) .full fnPtr
        sep_perm

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any SBO function-pointer
    `__clone(__base*)` `CodeAtom` matching `stdFuncFnptrCloneInplaceCanonAtom`. -/
theorem libcxx_stdFunc_fnptr_clone_inplace_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {vtableSym : String} {fnPtr : BitVec 64} {dq : Dfrac}
    (hMatch : isStdFuncFnptrCloneInplaceAtom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncFnptrCloneInplaceSpec (pl.symAddr vtableSym + 16#64) fnPtr dq) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_fnptr_clone_inplace_fnSpecAt hMatch hCode hVen)

end

/-! ## 3. Trivial SBO `destroy()` (`stdFuncDestroyNoopCanonAtom`) -/

private theorem destroyNoop_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyNoopId atomId) id).atomAddr
      stdFuncDestroyNoopCanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncDestroyNoopCanonAtom, canonStdFuncDestroyNoopId]

private theorem destroyNoop_cc_eq :
    stdFuncDestroyNoop_cc = aapcs64CallConv 0 0 0 0 false := by decide

private theorem destroyNoop_lk0 :
    stdFuncDestroyNoop_ccTable.lookup 0 = some (aapcs64CallConv 0 0 0 0 false) := by decide

private theorem destroyNoop_stack_eq :
    stdFuncDestroyNoop_hints.frameSize + stdFuncDestroyNoop_hints.maxCalleeStack = 0 := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any trivial SBO `destroy()`
    `CodeAtom` matching `stdFuncDestroyNoopCanonAtom`. -/
theorem libcxx_stdFunc_destroy_noop_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hMatch : isStdFuncDestroyNoopAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) stdFuncDestroyNoopCallSpec := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyNoopId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncDestroyNoopCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncDestroyNoop_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncDestroyNoopCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncDestroyNoop_match hMatch)
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun _ => 0
  let ext := Arm64EnvCtx.empty symAddr stdFuncDestroyNoop_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncDestroyNoop_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 0 0 0 0 false) (stackOf 10) .sysv stdFuncDestroyNoop_l2 := by
    intro envCtx _ _ _ _
    have hLo := stdFuncDestroyNoop_lowerSound onExit pl' ctx envCtx hCode' hVen'
    have hEntryEq : pl'.atomAddr stdFuncDestroyNoopCanonAtom.id = ext.symAddr 10 :=
      destroyNoop_pull_atomAddr pl atom.id
    simpa [hEntryEq, destroyNoop_cc_eq, destroyNoop_stack_eq, stackOf] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 0) (nRets := 0) (sn := 0)
    (fn := stdFuncDestroyNoop_l2)
    (spec := stdFuncDestroyNoopCallSpec)
    hExt destroyNoop_lk0 rfl (Nat.le_refl _) hLower ?_
  intro args
  cases args with
  | cons _ _ => exact pure_elim False.elim
  | nil =>
    change emp ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 10 { fn := stdFuncDestroyNoop_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 []
        (fun rs => matchGprList 0 rs fun _ => emp)
    prog_inline; intro ab _
    prog_steps
    exact Entails.rfl

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any trivial SBO `destroy()`
    `CodeAtom` matching `stdFuncDestroyNoopCanonAtom`. -/
theorem libcxx_stdFunc_destroy_noop_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hMatch : isStdFuncDestroyNoopAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx stdFuncDestroyNoopSpec :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_destroy_noop_fnSpecAt hMatch hCode hVen)

end

/-! ## 4. 16-Byte `__func<FnPtr>::~__func()` `D0` (`stdFuncFnptrDtorD0CanonAtom`) -/

private theorem fnptrDtorD0_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrDtorD0Id atomId) id).atomAddr
      stdFuncFnptrDtorD0CanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncFnptrDtorD0CanonAtom, canonStdFuncFnptrDtorD0Id]

private theorem fnptrDtorD0_pull_symAddr (pl : LinkPlacement) (atomId : AtomId) (sym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrDtorD0Id atomId) id).symAddr sym =
      pl.symAddr sym := rfl

private theorem fnptrDtorD0_cc_eq :
    stdFuncFnptrDtorD0_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem fnptrDtorD0_lk0 :
    stdFuncFnptrDtorD0_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem fnptrDtorD0_lk1 :
    stdFuncFnptrDtorD0_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem fnptrDtorD0_frame_eq :
    stdFuncFnptrDtorD0_hints.frameSize = 0 := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any 16-byte
    `__func<FnPtr>::~__func()` `D0` deleting destructor matching `stdFuncFnptrDtorD0CanonAtom`,
    parametric in the `_ZdlPvm(p, 16)` contract. -/
theorem libcxx_stdFunc_fnptr_dtor_d0_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {pre post : BitVec 64 → SepProp} {delStack : Nat}
    (hMatch : isStdFuncFnptrDtorD0Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDel : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (stdFuncDelete16Spec pre post delStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncFnptrDtorD0CallSpec pre post delStack) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrDtorD0Id atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncFnptrDtorD0CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncFnptrDtorD0_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncFnptrDtorD0CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncFnptrDtorD0_match hMatch)
  let entry := pl.atomAddr atom.id
  let delAddr := pl.symAddr "_ZdlPvm"
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then entry
    else if s = 0 then delAddr
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s = 10 then delStack
    else if s = 0 then delStack
    else 0
  let delV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [p, sz] => ⌜sz = 16#64⌝ ∗ pre p
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [p, _] => post p
        | _ => ⌜False⌝)
  let ext := (Arm64EnvCtx.empty symAddr stdFuncFnptrDtorD0_ccTable).withCall 0 1 delV4
  have hDelFn : ctx ⊢ FnSpecAt onExit delAddr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 delStack .sysv) delV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := delStack) (flavor := .sysv)
      (abiSpec := stdFuncDelete16Spec pre post delStack) (v4Spec := delV4)
      rfl (Nat.le_refl _)
      (fun rb => by
        change (⌜rb.x1 = 16#64⌝ ∗ pre rb.x0) ⊢ (⌜rb.x1 = 16#64⌝ ∗ pre rb.x0)
        exact Entails.rfl)
      (fun rb _ => by
        change post rb.x0 ⊢ post rb.x0
        exact Entails.rfl)
      hDel
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    dsimp only [ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hCall hLk
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hFalse
    · rw [fnptrDtorD0_lk1] at hLk; injection hLk with hCc; subst hCc
      dsimp only [stackOf] at hSig
      simp only [show (0 : SymId) ≠ 10 by decide, ↓reduceIte] at hSig
      injection hSig with hSigEq; subst hSigEq
      exact hDelFn
    · exact False.elim hFalse
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 10) .sysv stdFuncFnptrDtorD0_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := stdFuncFnptrDtorD0_lowerSoundWith onExit pl' ctx envCtx delStack
      (fun _ => delStack) hCode' hVen'
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [stdFuncFnptrDtorD0_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        simpa [ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, delAddr,
          LinkPlacement.resolveTarget, pl', fnptrDtorD0_pull_symAddr] using hSpec)
    have hEntryEq : pl'.atomAddr stdFuncFnptrDtorD0CanonAtom.id = ext.symAddr 10 :=
      fnptrDtorD0_pull_atomAddr pl atom.id
    have hSnEq : stdFuncFnptrDtorD0_hints.frameSize + delStack = stackOf 10 := by
      rw [fnptrDtorD0_frame_eq]; simp [stackOf]
    simpa [hEntryEq, fnptrDtorD0_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := delStack)
    (fn := stdFuncFnptrDtorD0_l2)
    (spec := stdFuncFnptrDtorD0CallSpec pre post delStack)
    hExt fnptrDtorD0_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | cons _ _ => exact pure_elim False.elim
    | nil =>
      change pre p ⊢
        wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 10 { fn := stdFuncFnptrDtorD0_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 [Val.int .w64 p]
          (fun rs => matchGprList 0 rs fun _ => post p)
      prog_inline; intro ab _
      prog_steps_block
      have hDelExt : ext.calls 0 1 delV4 := Arm64EnvCtx.withCall_self _ _ _ _
      refine wpProgTerm_tailCall_ext
        (A := arm64V4Arch)
        (P := MidProg.add MidProg.empty 10 { fn := stdFuncFnptrDtorD0_l2, cc := 0 })
        (ext := ext) (sym := 0) (spec := delV4) (F := emp)
        (by rfl) hDelExt ?_ ?_
      · change pre p ⊢ (⌜16#64 = 16#64⌝ ∗ pre p) ∗ emp
        rw [sepConj_emp]
        exact pure_sepConj_intro_left rfl Entails.rfl
      · intro rets
        dsimp only [delV4, mkV4GprSpec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, matchGprList]
        cases rets with
        | nil =>
          change post p ∗ emp ⊢ post p
          rw [sepConj_emp]
          exact Entails.rfl
        | cons _ _ => exact pure_sepConj_elim_left False.elim

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any 16-byte
    `__func<FnPtr>::~__func()` `D0` deleting destructor matching `stdFuncFnptrDtorD0CanonAtom`. -/
theorem libcxx_stdFunc_fnptr_dtor_d0_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {pre post : BitVec 64 → SepProp} {delStack : Nat}
    (hMatch : isStdFuncFnptrDtorD0Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDel : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (stdFuncDelete16Spec pre post delStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncFnptrDtorD0Spec pre post delStack) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_fnptr_dtor_d0_fnSpecAt hMatch hCode hVen hDel)

/-- Convenience `CxxAbiIface` wrapper for `libcxx_stdFunc_fnptr_dtor_d0_fnSpecAt`: frees any
    non-null 16-byte heap block `(p, 16)` through `c.delete_sized_ok`. -/
theorem libcxx_stdFunc_fnptr_dtor_d0_cxxAbi_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (c : CxxAbiIface onExit pl) (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat)
    (hMatch : isStdFuncFnptrDtorD0Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncFnptrDtorD0CallSpec
        (fun p => ⌜p ≠ 0#64⌝ ∗ ptsToUninit p 16 ∗ c.Block p 16 ∗ c.Heap physAvail slotsAvail)
        (fun _ => c.Heap (physAvail + VerifiedLibraries.Mallocng.Pure.freePhysRefund 16) slotsAvail)
        c.deleteStackNeed) := by
  have hDel : AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (stdFuncDelete16Spec
        (fun p => ⌜p ≠ 0#64⌝ ∗ ptsToUninit p 16 ∗ c.Block p 16 ∗ c.Heap physAvail slotsAvail)
        (fun _ => c.Heap (physAvail + VerifiedLibraries.Mallocng.Pure.freePhysRefund 16) slotsAvail)
        c.deleteStackNeed) := by
    have hBase := AbiCallOk.mono_ctx hctx
      (c.delete_sized_ok (VerifiedLibraries.Mallocng.Pure.freePhysRefund 16) physAvail slotsAvail)
    refine AbiCallOk.conseq
      (spec := freeBudgetSpec c.Heap c.Block (VerifiedLibraries.Mallocng.Pure.freePhysRefund 16)
        physAvail slotsAvail c.deleteStackNeed)
      (spec' := stdFuncDelete16Spec
        (fun p => ⌜p ≠ 0#64⌝ ∗ ptsToUninit p 16 ∗ c.Block p 16 ∗ c.Heap physAvail slotsAvail)
        (fun _ => c.Heap (physAvail + VerifiedLibraries.Mallocng.Pure.freePhysRefund 16) slotsAvail)
        c.deleteStackNeed)
      (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hBase
    intro rb
    dsimp only [stdFuncDelete16Spec, freeBudgetSpec]
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_elim_left fun hNe => ?_
    refine Entails.trans (by sep_perm :
        (ptsToUninit rb.x0 16 ∗ c.Block rb.x0 16 ∗ c.Heap physAvail slotsAvail) ⊢
        (c.Heap physAvail slotsAvail ∗ (ptsToUninit rb.x0 16 ∗ c.Block rb.x0 16))) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ 16)
    exact pure_sepConj_intro_left ⟨hNe, rfl⟩ Entails.rfl
  exact libcxx_stdFunc_fnptr_dtor_d0_fnSpecAt hMatch hCode hVen hDel

/-- Convenience `CxxAbiIface` wrapper for `libcxx_stdFunc_fnptr_dtor_d0_abi_ok`. -/
theorem libcxx_stdFunc_fnptr_dtor_d0_cxxAbi_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (c : CxxAbiIface onExit pl) (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat)
    (hMatch : isStdFuncFnptrDtorD0Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncFnptrDtorD0Spec
        (fun p => ⌜p ≠ 0#64⌝ ∗ ptsToUninit p 16 ∗ c.Block p 16 ∗ c.Heap physAvail slotsAvail)
        (fun _ => c.Heap (physAvail + VerifiedLibraries.Mallocng.Pure.freePhysRefund 16) slotsAvail)
        c.deleteStackNeed) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_fnptr_dtor_d0_cxxAbi_fnSpecAt c hctx physAvail slotsAvail hMatch hCode hVen)

end

/-! ## 5. Polymorphic 2x8B-by-Ref Function-Pointer `operator()` (`stdFuncFnptrCall2x8CanonAtom`) -/

private theorem fnptrCall2x8_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCall2x8Id atomId) id).atomAddr
      stdFuncFnptrCall2x8CanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncFnptrCall2x8CanonAtom, canonStdFuncFnptrCall2x8Id]

private theorem fnptrCall2x8_cc_eq :
    stdFuncFnptrCall2x8_cc = aapcs64CallConv 3 1 0 0 false := by decide

private theorem fnptrCall2x8_lk0 :
    stdFuncFnptrCall2x8_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem fnptrCall2x8_frame_eq :
    stdFuncFnptrCall2x8_hints.frameSize = 0 := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any 2x8B-by-ref function-pointer
    `operator()` `CodeAtom` matching `stdFuncFnptrCall2x8CanonAtom`, polymorphic over any target
    address `fnAddr`, precondition `P`, return postcondition `Q`, and stack budget `calleeStack`. -/
theorem libcxx_stdFunc_fnptr_call_2x8_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {fnAddr a b : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp} {calleeStack : Nat}
    {dqObj dqA dqB : Dfrac}
    (hMatch : isStdFuncFnptrCall2x8Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hTarget : AbiCallOk onExit fnAddr ctx (stdFuncTarget2x8Spec a b P Q calleeStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncFnptrCall2x8CallSpec fnAddr a b P Q calleeStack dqObj dqA dqB) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCall2x8Id atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncFnptrCall2x8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncFnptrCall2x8_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncFnptrCall2x8CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncFnptrCall2x8_match hMatch)
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then calleeStack else 0
  let tgtV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1
      (fun xs => match xs with
        | [x, y, _] => ⌜x = a ∧ y = b⌝ ∗ P
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r] => Q r
        | _ => ⌜False⌝)
  let ext := (Arm64EnvCtx.empty symAddr stdFuncFnptrCall2x8_ccTable).withCallInd fnAddr 0 tgtV4
  have hTgtFn : ctx ⊢ FnSpecAt onExit fnAddr
      (V4CallSpec.toCallSpec (CallSig.c 3 1 calleeStack .sysv) tgtV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 1 0 0 false)
      (stackNeed := calleeStack) (flavor := .sysv)
      (abiSpec := stdFuncTarget2x8Spec a b P Q calleeStack) (v4Spec := tgtV4)
      rfl (Nat.le_refl _)
      (fun rb => by
        change (⌜rb.x0 = a ∧ rb.x1 = b⌝ ∗ P) ⊢ (⌜rb.x0 = a ∧ rb.x1 = b⌝ ∗ P)
        exact Entails.rfl)
      (fun _ rb' => by
        change Q rb'.x0 ⊢ Q rb'.x0
        exact Entails.rfl)
      hTarget
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncFnptrCall2x8_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 10) .sysv stdFuncFnptrCall2x8_l1 := by
    intro envCtx _ hInd _ _
    have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncFnptrCall2x8CanonAtom pl' ctx stdFuncFnptrCall2x8_ccTable stdFuncFnptrCall2x8_cc
      stdFuncFnptrCall2x8_hints stdFuncFnptrCall2x8_l1 envCtx calleeStack (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen' stdFuncFnptrCall2x8_atom_ok stdFuncFnptrCall2x8_no_tpidr
      (by intro d h; cases h)
      (by intro d _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc sp hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        dsimp only [ext] at hCallInd
        rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
        · dsimp only [stdFuncFnptrCall2x8_hints] at hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [fnptrCall2x8_lk0] at hLk; injection hLk with hCc; subst hCc
          exact ⟨calleeStack, CallSig.c 3 1 calleeStack .sysv, by
            dsimp only [stdFuncFnptrCall2x8_hints]; simp only [↓reduceIte]; omega, rfl, hTgtFn⟩
        · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncFnptrCall2x8CanonAtom.id = ext.symAddr 10 :=
      fnptrCall2x8_pull_atomAddr pl atom.id
    have hSnEq : stdFuncFnptrCall2x8_hints.frameSize + calleeStack = stackOf 10 := by
      rw [fnptrCall2x8_frame_eq]; simp [stackOf]
    simpa [hEntryEq, fnptrCall2x8_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := calleeStack)
    (fn := stdFuncFnptrCall2x8_l1)
    (spec := stdFuncFnptrCall2x8CallSpec fnAddr a b P Q calleeStack dqObj dqA dqB)
    hExt fnptrCall2x8_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 thisPtr
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 pA
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | nil => exact pure_elim False.elim
      | cons a2 tl2 =>
        cases a2 <;> try exact pure_elim False.elim
        rename_i w2 pB
        cases w2 <;> try exact pure_elim False.elim
        cases tl2 with
        | cons _ _ => exact pure_elim False.elim
        | nil =>
          change (ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
              ptsToU64 pA dqA a ∗ ptsToU64 pB dqB b ∗ P) ⊢ _
          prog_inline; intro ab _
          prog_steps_block
          have hInd : (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 10 { fn := stdFuncFnptrCall2x8_l1, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext fnAddr 0 tgtV4 :=
            Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
          refine wpTerm_tailCallInd_mid
            (A := progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 10 { fn := stdFuncFnptrCall2x8_l1, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o))
            (spec := tgtV4)
            (F := ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
              ptsToU64 pA dqA a ∗ ptsToU64 pB dqB b)
            hInd ?_ ?_
          · change _ ⊢ (⌜a = a ∧ b = b⌝ ∗ P) ∗ _
            refine Entails.trans ?_
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
            sep_perm
          · intro rets
            dsimp only [tgtV4, mkV4GprSpec, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, matchGprList]
            cases rets with
            | nil => exact pure_sepConj_elim_left False.elim
            | cons r0 tr =>
              cases r0 <;> try exact pure_sepConj_elim_left False.elim
              rename_i wr rv
              cases wr <;> try exact pure_sepConj_elim_left False.elim
              cases tr with
              | cons _ _ => exact pure_sepConj_elim_left False.elim
              | nil =>
                change (Q rv ∗ (ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
                  ptsToU64 pA dqA a ∗ ptsToU64 pB dqB b)) ⊢
                  (ptsToU64 (thisPtr + 8#64) dqObj fnAddr ∗
                    ptsToU64 pA dqA a ∗ ptsToU64 pB dqB b ∗ Q rv)
                sep_perm

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any 2x8B-by-ref function-pointer
    `operator()` `CodeAtom` matching `stdFuncFnptrCall2x8CanonAtom`. -/
theorem libcxx_stdFunc_fnptr_call_2x8_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {fnAddr a b : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp} {calleeStack : Nat}
    {dqObj dqA dqB : Dfrac}
    (hMatch : isStdFuncFnptrCall2x8Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hTarget : AbiCallOk onExit fnAddr ctx (stdFuncTarget2x8Spec a b P Q calleeStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncFnptrCall2x8Spec fnAddr a b P Q calleeStack dqObj dqA dqB) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_fnptr_call_2x8_fnSpecAt hMatch hCode hVen hTarget)

end

/-! ## 6. Universal `destroy_deallocate()` (`stdFuncDestroyDeallocateCanonAtom`) -/

private theorem destroyDealloc_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyDeallocateId atomId) id).atomAddr
      stdFuncDestroyDeallocateCanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncDestroyDeallocateCanonAtom,
    canonStdFuncDestroyDeallocateId]

private theorem destroyDealloc_cc_eq :
    stdFuncDestroyDeallocate_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem destroyDealloc_lk0 :
    stdFuncDestroyDeallocate_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem destroyDealloc_lk1 :
    stdFuncDestroyDeallocate_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem destroyDealloc_frame_eq :
    stdFuncDestroyDeallocate_hints.frameSize = 0 := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any universal
    `destroy_deallocate()` `CodeAtom` matching `stdFuncDestroyDeallocateCanonAtom`. -/
theorem libcxx_stdFunc_destroy_deallocate_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vtableAddr dtorD0Addr : BitVec 64} {P Q : BitVec 64 → SepProp} {dtorStack : Nat}
    {dqObj dqVt : Dfrac}
    (hMatch : isStdFuncDestroyDeallocateAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDtor : AbiCallOk onExit dtorD0Addr ctx
      { stackNeed := dtorStack
        pre := fun rb => ptsToU64 rb.x0 dqObj vtableAddr ∗ P rb.x0
        post := fun rb _ => Q rb.x0 }) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncDestroyDeallocateCallSpec vtableAddr dtorD0Addr P Q dtorStack dqObj dqVt) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyDeallocateId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncDestroyDeallocateCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncDestroyDeallocate_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncDestroyDeallocateCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncDestroyDeallocate_match hMatch)
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then dtorStack else 0
  let dtorV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [p, _] => ptsToU64 p dqObj vtableAddr ∗ P p
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [p, _] => Q p
        | _ => ⌜False⌝)
  let ext := (Arm64EnvCtx.empty symAddr stdFuncDestroyDeallocate_ccTable).withCallInd dtorD0Addr 1 dtorV4
  have hDtorFn : ctx ⊢ FnSpecAt onExit dtorD0Addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 dtorStack .sysv) dtorV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := dtorStack) (flavor := .sysv)
      (abiSpec := { stackNeed := dtorStack
                    pre := fun rb => ptsToU64 rb.x0 dqObj vtableAddr ∗ P rb.x0
                    post := fun rb _ => Q rb.x0 })
      (v4Spec := dtorV4)
      rfl (Nat.le_refl _)
      (fun rb => by
        change (ptsToU64 rb.x0 dqObj vtableAddr ∗ P rb.x0) ⊢
          (ptsToU64 rb.x0 dqObj vtableAddr ∗ P rb.x0)
        exact Entails.rfl)
      (fun rb _ => by
        change Q rb.x0 ⊢ Q rb.x0
        exact Entails.rfl)
      hDtor
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncDestroyDeallocate_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 10) .sysv stdFuncDestroyDeallocate_l1 := by
    intro envCtx _ hInd _ _
    have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncDestroyDeallocateCanonAtom pl' ctx stdFuncDestroyDeallocate_ccTable
      stdFuncDestroyDeallocate_cc stdFuncDestroyDeallocate_hints stdFuncDestroyDeallocate_l1
      envCtx dtorStack (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen' stdFuncDestroyDeallocate_atom_ok
      stdFuncDestroyDeallocate_no_tpidr
      (by intro d h; cases h)
      (by intro d _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc sp hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        dsimp only [ext] at hCallInd
        rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
        · dsimp only [stdFuncDestroyDeallocate_hints] at hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [destroyDealloc_lk1] at hLk; injection hLk with hCc; subst hCc
          exact ⟨dtorStack, CallSig.c 2 0 dtorStack .sysv, by
            dsimp only [stdFuncDestroyDeallocate_hints]; simp only [↓reduceIte]; omega, rfl, hDtorFn⟩
        · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncDestroyDeallocateCanonAtom.id = ext.symAddr 10 :=
      destroyDealloc_pull_atomAddr pl atom.id
    have hSnEq : stdFuncDestroyDeallocate_hints.frameSize + dtorStack = stackOf 10 := by
      rw [destroyDealloc_frame_eq]; simp [stackOf]
    simpa [hEntryEq, destroyDealloc_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := dtorStack)
    (fn := stdFuncDestroyDeallocate_l1)
    (spec := stdFuncDestroyDeallocateCallSpec vtableAddr dtorD0Addr P Q dtorStack dqObj dqVt)
    hExt destroyDealloc_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 thisPtr
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | cons _ _ => exact pure_elim False.elim
    | nil =>
      change (ptsToU64 thisPtr dqObj vtableAddr ∗
          ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr ∗ P thisPtr) ⊢
        wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 10 { fn := stdFuncDestroyDeallocate_l1, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 [Val.int .w64 thisPtr]
          (fun rs => matchGprList 0 rs fun _ =>
            ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr ∗ Q thisPtr)
      prog_inline; intro ab _
      prog_steps_block
      have hInd : (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 10 { fn := stdFuncDestroyDeallocate_l1, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext dtorD0Addr 1 dtorV4 :=
        Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
      refine wpTerm_tailCallInd_mid
        (A := progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 10 { fn := stdFuncDestroyDeallocate_l1, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o))
        (spec := dtorV4)
        (F := ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr)
        hInd ?_ ?_
      · change _ ⊢ (ptsToU64 thisPtr dqObj vtableAddr ∗ P thisPtr) ∗
          ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr
        sep_perm
      · intro rets
        dsimp only [dtorV4, mkV4GprSpec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, matchGprList]
        cases rets with
        | nil =>
          change (Q thisPtr ∗ ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr) ⊢
            (ptsToU64 (vtableAddr + 8#64) dqVt dtorD0Addr ∗ Q thisPtr)
          sep_perm
        | cons _ _ => exact pure_sepConj_elim_left False.elim

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any universal
    `destroy_deallocate()` `CodeAtom` matching `stdFuncDestroyDeallocateCanonAtom`. -/
theorem libcxx_stdFunc_destroy_deallocate_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vtableAddr dtorD0Addr : BitVec 64} {P Q : BitVec 64 → SepProp} {dtorStack : Nat}
    {dqObj dqVt : Dfrac}
    (hMatch : isStdFuncDestroyDeallocateAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDtor : AbiCallOk onExit dtorD0Addr ctx
      { stackNeed := dtorStack
        pre := fun rb => ptsToU64 rb.x0 dqObj vtableAddr ∗ P rb.x0
        post := fun rb _ => Q rb.x0 }) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncDestroyDeallocateSpec vtableAddr dtorD0Addr P Q dtorStack dqObj dqVt) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_destroy_deallocate_fnSpecAt hMatch hCode hVen hDtor)

end

end VerifiedLibraries.Libcxx.StdFunc
