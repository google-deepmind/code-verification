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
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Libcxx.Generated.StdFuncNestedDtorD2Decomp
import VerifiedLibraries.Libcxx.Generated.StdFuncNestedDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.StdFuncNestedCall2x8Decomp

/-!
# ProofLib V5 Proofs for Nested `std::__1::__function::__func` Vtable Methods

Verifies three placement-generic LLVM 22 `libc++` `-fno-exceptions -fno-rtti` vtable methods for
96-byte heap-allocated `std::__1::__function::__func` objects wrapping a nested 48-byte
`std::function` at `[p + 32..79]`:
1. `stdFuncNestedDtorD2CanonAtom` (`16` insns): `D2`/`D1` complete-object destructor, restoring
   `[p] = vtableAddr` and dispatching empty / SBO (`[vtInner + 32]`) / heap (`[vtInner + 40]`)
   cleanup on `[p + 64]`.
2. `stdFuncNestedDtorD0CanonAtom` (`23` insns): `D0` deleting destructor, performing the same
   empty / SBO / heap inner cleanup and tail-calling `_ZdlPvm(p, 96)`.
3. `stdFuncNestedCall2x8CanonAtom` (`17` insns): type-erased `operator()` forwarding two 8-byte
   by-reference arguments through a 16-byte stack spill to `[vtInner + 48]`, with dead
   `__throw_bad_function_call` relocation at offset `0x40`.

All proofs run on ProofLib V5 Tier 0 (`MidProg`) and transport onto arbitrary carved `CodeAtom`s
via `pullPlacement0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.StdFunc

open Arm64 Arm64.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.StdFuncNestedDtorD2Decomp
open VerifiedLibraries.Libcxx.Generated.StdFuncNestedDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.StdFuncNestedCall2x8Decomp

/-! ## 1. Shared Representation & Spec Helpers -/

/-- Target pointer stored in `[p + 64]` (the inner `__value_func::__f_` slot at `(p + 32) + 32`)
    for a given `StdFuncStorage`. -/
@[expose] public def stdFuncNestedInnerPtr (p : BitVec 64) : StdFuncStorage → BitVec 64
  | .empty => 0#64
  | .sbo => p + 32#64
  | .heap q => q

/-- Inner storage precondition at `p` for nested `D2`/`D1` destruction:
    - `.empty`: `p + 32 ≠ 0`, `[p + 64] = 0`, `innerPre 0`.
    - `.sbo`: `[p + 64] = p + 32`, `[p + 32] = innerVt`, `innerPre (p + 32)`.
    - `.heap q`: `q ≠ 0 ∧ q ≠ p + 32`, `[p + 64] = q`, `[q] = innerVt`, `innerPre q`. -/
@[expose] public def stdFuncNestedInnerPre (innerVt : BitVec 64) (innerPre : BitVec 64 → SepProp)
    (p : BitVec 64) : StdFuncStorage → SepProp
  | .empty =>
    ⌜p + 32#64 ≠ 0#64⌝ ∗
    ptsToU64 (p + 64#64) .full 0#64 ∗
    innerPre 0#64
  | .sbo =>
    ptsToU64 (p + 64#64) .full (p + 32#64) ∗
    ptsToU64 (p + 32#64) .full innerVt ∗
    innerPre (p + 32#64)
  | .heap q =>
    ⌜q ≠ 0#64 ∧ q ≠ p + 32#64⌝ ∗
    ptsToU64 (p + 64#64) .full q ∗
    ptsToU64 q .full innerVt ∗
    innerPre q

/-- Inner storage postcondition at `p` for nested `D2`/`D1` destruction:
    preserves `[p + 64]` and yields `innerPost (stdFuncNestedInnerPtr p innerSt)`. -/
@[expose] public def stdFuncNestedInnerPost (innerPost : BitVec 64 → SepProp)
    (p : BitVec 64) (innerSt : StdFuncStorage) : SepProp :=
  ptsToU64 (p + 64#64) .full (stdFuncNestedInnerPtr p innerSt) ∗
  innerPost (stdFuncNestedInnerPtr p innerSt)

/-- Allocator-parametric `CallSpec` for sized deallocation `_ZdlPvm(p, 96)` releasing a 96-byte
    aligned user-space block. -/
@[expose] public def stdFuncNestedDelete96CallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := deleteStack)
    (pre := fun p sz =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT ∧ sz = 96#64⌝ ∗
      ptsToUninit p 96 ∗
      block p 96 ∗
      allocPre)
    (post := fun _ _ => allocPost)

private theorem bupd_step_chain {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : (B ∗ C) ⊢ |==> D) :
    (A ∗ C) ⊢ |==> D :=
  Entails.trans (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))
    (by rw [← bupd_trans D]; exact bupd_mono h2)

private theorem ptsToUninit_96_nested_split (p : BitVec 64) :
    ptsToUninit p 96 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 8#64) 24 ∗
       ptsToUninit (p + 32#64) 32 ∗
       ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 1 ∗
       ptsToUninit (p + 81#64) 15) := by
  rw [ptsToUninit_split p 8 88 (by omega)]
  rw [ptsToUninit_split_at p 8 24 64 (by omega)]
  rw [ptsToUninit_split_at p 32 32 32 (by omega)]
  rw [ptsToUninit_split_at p 64 8 24 (by omega)]
  rw [ptsToUninit_split_at p 72 8 16 (by omega)]
  rw [ptsToUninit_split_at p 80 1 15 (by omega)]

private theorem add_32_add_32 (p : BitVec 64) : p + 32#64 + 32#64 = p + 64#64 := by bv_omega
private theorem add_32_add_40 (p : BitVec 64) : p + 32#64 + 40#64 = p + 72#64 := by bv_omega

private theorem nestedDtorD2_noVeneers (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded stdFuncNestedDtorD2CanonAtom pl := by
  unfold AtomVeneersLoaded
  rw [← pers_emp]
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _⟩ => ?_
  exfalso
  simp only [stdFuncNestedDtorD2CanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl <;> cases hKind <;> simp at *

private theorem nestedCall2x8_liveVeneers_emp (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded stdFuncNestedCall2x8CanonAtom stdFuncNestedCall2x8_hints pl := by
  unfold AtomLiveVeneersLoaded
  rw [← pers_emp]
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, _, hLive, _⟩ => ?_
  exfalso
  simp only [stdFuncNestedCall2x8CanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl
  rcases hLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
  simp only [stdFuncNestedCall2x8_hints, List.mem_cons, List.not_mem_nil, or_false] at hbMem
  rcases hbMem with rfl | rfl | rfl <;> simp at hbDead hbLo hbHi

private theorem pullPlacement_nestedDtorD2_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD2Id atomId)
      (stdFuncNestedVtableSymMap vtableSym)).atomAddr stdFuncNestedDtorD2CanonAtom.id =
    pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncNestedDtorD2CanonAtom, canonStdFuncNestedDtorD2Id]

private theorem pullPlacement_nestedDtorD2_vtable (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD2Id atomId)
      (stdFuncNestedVtableSymMap vtableSym)).resolveTarget (.sym stdFuncNestedVtableSym true) 16 =
    pl.symAddr vtableSym + 16#64 := by
  simp [pullPlacement0, stdFuncNestedVtableSymMap, LinkPlacement.resolveTarget]

private theorem pullPlacement_nestedDtorD0_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD0Id atomId)
      (stdFuncNestedVtableSymMap vtableSym)).atomAddr stdFuncNestedDtorD0CanonAtom.id =
    pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncNestedDtorD0CanonAtom, canonStdFuncNestedDtorD0Id]

private theorem pullPlacement_nestedDtorD0_vtable (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD0Id atomId)
      (stdFuncNestedVtableSymMap vtableSym)).resolveTarget (.sym stdFuncNestedVtableSym true) 16 =
    pl.symAddr vtableSym + 16#64 := by
  simp [pullPlacement0, stdFuncNestedVtableSymMap, LinkPlacement.resolveTarget]

private theorem pullPlacement_nestedDtorD0_delete (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD0Id atomId)
      (stdFuncNestedVtableSymMap vtableSym)).resolveTarget (.sym "_ZdlPvm" false) 0 =
    pl.symAddr "_ZdlPvm" := by
  simp [pullPlacement0, stdFuncNestedVtableSymMap, stdFuncNestedVtableSym,
    LinkPlacement.resolveTarget]

private theorem pullPlacement_nestedCall2x8_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (throwSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedCall2x8Id atomId)
      (stdFuncThrowBadCallSymMap throwSym)).atomAddr stdFuncNestedCall2x8CanonAtom.id =
    pl.atomAddr atomId := by
  simp [pullPlacement0, stdFuncIdMap1, stdFuncNestedCall2x8CanonAtom, canonStdFuncNestedCall2x8Id]

private theorem fnSpecAt_1_to_2_void {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat}
    {pre1 post1 : BitVec 64 → SepProp}
    (hFn : ctx ⊢ FnSpecAt onExit addr (CallSpec.fn1_void (stackNeed := sn) (pre := pre1) (post := post1))) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (mkV4GprSpec 1 2 0
          (fun xs => match xs with | [f, _] => pre1 f | _ => ⌜False⌝)
          (fun xs _ => match xs with | [f, _] => post1 f | _ => ⌜False⌝))) := by
  have hOk := abiCallOk_of_fnSpecAt_exact rfl hFn
  refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
    (stackNeed := sn) (flavor := .sysv)
    (abiSpec := (CallSpec.fn1_void (stackNeed := sn) (pre := pre1) (post := post1)).toAbiSpec)
    (v4Spec := mkV4GprSpec 1 2 0
      (fun xs => match xs with | [f, _] => pre1 f | _ => ⌜False⌝)
      (fun xs _ => match xs with | [f, _] => post1 f | _ => ⌜False⌝))
    rfl (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]; omega)
    (fun rb => by
      change pre1 rb.x0 ⊢ pre1 rb.x0
      exact Entails.rfl)
    (fun rb _ => by
      change post1 rb.x0 ⊢ post1 rb.x0
      exact Entails.rfl)
    hOk

private theorem matchGprList_ctx_elim1 {ctx : SepProp} {P : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ x0, (ctx ∗ P [x0]) ⊢ Q [.int .w64 x0]) :
    (ctx ∗ matchGprList 1 args P) ⊢ Q args :=
  Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans
      (sepConj_mono_left _ (matchGprList_elim1 (Q := fun a => ctx -∗ Q a) fun x0 =>
        sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (h x0))))
      (sepImp_mp _ _))

private theorem matchGprList_ctx_elim3 {ctx : SepProp} {P : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ x0 x1 x2, (ctx ∗ P [x0, x1, x2]) ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2]) :
    (ctx ∗ matchGprList 3 args P) ⊢ Q args :=
  Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans
      (sepConj_mono_left _ (matchGprList_elim3 (Q := fun a => ctx -∗ Q a) fun x0 x1 x2 =>
        sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (h x0 x1 x2))))
      (sepImp_mp _ _))

private theorem fnSpecAt_of_singleMidFn_ctx {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {fn : V4Fn} {spec : CallSpec}
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn .sysv) (hStack : stackOf sym ≤ sn)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) .sysv fn)
    (hWp : ∀ args, (ctx ∗ (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec := by
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId })
      ext stackOf .sysv :=
    arm64ProgLinked_single hExt hLookup hLower
  have hOk := abiCallOk_of_wpProgCall_ctx hLinked hLookup
    (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) .sysv hA hR) hWp
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack hOk hA hR

/-! ## 2. `stdFuncNestedDtorD2` (`D2`/`D1` Destructor, `16` insns) -/

/-- `CallSpec` for LLVM 22 `libc++` nested `std::__1::__function::__func` `D2`/`D1` destructor
    (`16` insns): writes `vtableAddr` to `[p]` and runs empty / SBO (`[vtInner + 32]`) / heap
    (`[vtInner + 40]`) cleanup on the inner `std::function` at `[p + 32..79]`. -/
@[expose] public def stdFuncNestedDtorD2CallSpec
    (vtableAddr oldVt innerVt : BitVec 64) (innerSt : StdFuncStorage)
    (innerPre innerPost : BitVec 64 → SepProp) (stackNeed : Nat) : CallSpec :=
  .fn1_void (stackNeed := stackNeed)
    (pre := fun p =>
      ptsToU64 p .full oldVt ∗
      stdFuncNestedInnerPre innerVt innerPre p innerSt)
    (post := fun p =>
      ptsToU64 p .full vtableAddr ∗
      stdFuncNestedInnerPost innerPost p innerSt)

/-- `AbiSpec` for LLVM 22 `libc++` nested `std::__1::__function::__func` `D2`/`D1` destructor. -/
@[expose] public def stdFuncNestedDtorD2Spec
    (vtableAddr oldVt innerVt : BitVec 64) (innerSt : StdFuncStorage)
    (innerPre innerPost : BitVec 64 → SepProp) (stackNeed : Nat) : AbiSpec :=
  (stdFuncNestedDtorD2CallSpec vtableAddr oldVt innerVt innerSt innerPre innerPost stackNeed).toAbiSpec

/-- Placement-generic `FnSpecAt` proof for `stdFuncNestedDtorD2CanonAtom` (`16` insns) on
    ProofLib V5 Tier 0 (`MidProg`). Covers all three inner `StdFuncStorage` states
    (`.empty`, `.sbo`, `.heap q`). -/
public theorem libcxx_stdFunc_nested_dtor_d2_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (oldVt innerVt innerDestroyFn : BitVec 64) (innerSt : StdFuncStorage)
    (innerPre innerPost : BitVec 64 → SepProp) (innerStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    {atom : CodeAtom}
    (hStack : innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedDtorD2Atom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hEmpty : innerSt = .empty → innerPre 0#64 ⊢ innerPost 0#64)
    (hVtSbo : innerSt = .sbo → ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hVtHeap : ∀ q, innerSt = .heap q → ctx ⊢ ptsToU64 (innerVt + 40#64) .discarded innerDestroyFn)
    (hInnerCall : innerSt ≠ .empty →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => ptsToU64 f .full innerVt ∗ innerPre f) (post := innerPost))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncNestedDtorD2CallSpec (pl.symAddr vtableSym + 16#64) oldVt innerVt innerSt
        innerPre innerPost stackNeed) := by
  let idMap := stdFuncIdMap1 canonStdFuncNestedDtorD2Id atom.id
  let symMap := stdFuncNestedVtableSymMap vtableSym
  let pl' := pullPlacement0 pl idMap symMap
  let vtAddr := pl.symAddr vtableSym + 16#64
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncNestedDtorD2CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncNestedDtorD2_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncNestedDtorD2CanonAtom pl' :=
    Entails.trans (affine_elim ctx) (nestedDtorD2_noVeneers pl')
  have hLookup0 : stdFuncNestedDtorD2_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLookup1 : stdFuncNestedDtorD2_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then vtAddr else pl.atomAddr atom.id
  let innerV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [f, _] => ptsToU64 f .full innerVt ∗ innerPre f
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [f, _] => innerPost f
        | _ => ⌜False⌝)
  let ext :=
    if innerSt = .empty then Arm64EnvCtx.empty symAddr stdFuncNestedDtorD2_ccTable
    else (Arm64EnvCtx.empty symAddr stdFuncNestedDtorD2_ccTable).withCallInd innerDestroyFn 1 innerV4
  let stackOf : SymId → Nat := fun _ => innerStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    dsimp only [ext]; split <;> exact arm64ExtSound_empty symAddr stdFuncNestedDtorD2_ccTable stackOf
  have hSym0Eq : ext.symAddr 0 = vtAddr := by dsimp only [ext]; split <;> rfl
  have hSym1Eq : ext.symAddr 1 = pl.atomAddr atom.id := by dsimp only [ext]; split <;> rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 1) .sysv stdFuncNestedDtorD2_l2 := by
    intro envCtx hSymAddr hInd _ _
    have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncNestedDtorD2CanonAtom pl' ctx stdFuncNestedDtorD2_ccTable stdFuncNestedDtorD2_cc
      stdFuncNestedDtorD2_hints stdFuncNestedDtorD2_l1 envCtx innerStack (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen'
      stdFuncNestedDtorD2_atom_ok stdFuncNestedDtorD2_no_tpidr
      (fun _ h => by cases h)
      (fun _ _ _ _ h => by cases h)
      (hSyms := fun desc hMem => by
        simp only [stdFuncNestedDtorD2_hints, List.mem_singleton] at hMem
        subst hMem
        rw [hSymAddr, hSym0Eq]
        exact (pullPlacement_nestedDtorD2_vtable pl atom.id vtableSym).symm)
      (hIndCalls := fun desc calleeCc targetPc spec hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        dsimp only [ext] at hCallInd
        by_cases hEmp : innerSt = .empty
        · simp only [hEmp, ↓reduceIte] at hCallInd
          exact False.elim hCallInd
        · simp only [hEmp, ↓reduceIte] at hCallInd
          rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
          · simp only [stdFuncNestedDtorD2_hints, List.mem_singleton] at hMem
            subst hMem
            have hCcEq : calleeCc = aapcs64CallConv 2 0 0 0 false := by
              rw [hLookup1] at hLk; injection hLk with hLk; exact hLk.symm
            subst hCcEq
            exact ⟨innerStack, CallSig.c 2 0 innerStack .sysv, by simp, rfl,
              fnSpecAt_1_to_2_void (hInnerCall hEmp)⟩
          · exact False.elim hFalse)
    have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp
        (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
        stdFuncNestedDtorD2_l2 stdFuncNestedDtorD2_l1 :=
      ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
        (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
        stdFuncNestedDtorD2_l1 (ProofLib.V4.L2.L2Hints.canonical .erased [] [])
        (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.canonical])
        (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup,
          ProofLib.V4.L2.L2Hints.canonical])
    have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := stdFuncNestedDtorD2_l2)
      (fnLo := stdFuncNestedDtorD2_l1) rfl (affine_elim ctx) hRef hLo1
    have hEntryEq : pl'.atomAddr stdFuncNestedDtorD2CanonAtom.id = ext.symAddr 1 := by
      rw [hSym1Eq]
      exact pullPlacement_nestedDtorD2_atomAddr pl atom.id vtableSym
    have hCcEq : stdFuncNestedDtorD2_cc = aapcs64CallConv 1 0 0 0 false := by decide
    have hSnEq : stdFuncNestedDtorD2_hints.frameSize + innerStack = stackOf 1 := by
      simp [stdFuncNestedDtorD2_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo2.forget
  have hMain := fnSpecAt_of_singleMidFn_ctx
    (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := stackNeed)
    (fn := stdFuncNestedDtorD2_l2)
    (spec := stdFuncNestedDtorD2CallSpec vtAddr oldVt innerVt innerSt innerPre innerPost stackNeed)
    hExt (by dsimp only [ext]; split <;> exact hLookup0) rfl hStack hLower ?_
  · simpa [hSym1Eq] using hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDtorD2CallSpec,
      CallSpec.fn1_void]
    refine matchGprList_ctx_elim1 (Q := fun a =>
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 1 a fun xs => matchGprList 0 rets fun _ =>
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0) .full vtAddr ∗
          stdFuncNestedInnerPost innerPost (CallSpec.a64 (xs.map AbiVal.gpr) 0) innerSt))
      fun p => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
      fun _ _ => rfl
    have hPArchSym0 : (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 0 = vtAddr := hSym0Eq
    cases hSt : innerSt with
    | empty =>
      dsimp only [stdFuncNestedInnerPre, stdFuncNestedInnerPost, stdFuncNestedInnerPtr]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜p + 32#64 ≠ 0#64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hP32Ne => ?_
      prog_inline; intro ab _
      prog_steps_block
      have hBeq : (0#64 == p + 32#64) = false := beq_false_of_ne (Ne.symm hP32Ne)
      rw [hBeq, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      prog_steps_block
      dsimp only [matchGprList]
      simp only [hEnc64, hPArchSym0]
      refine Entails.trans (by sep_perm : _ ⊢
          innerPre 0#64 ∗ (ptsToU64 p .full vtAddr ∗ ptsToU64 (p + 64#64) .full 0#64 ∗ ctx)) ?_
      refine Entails.trans (sepConj_mono_left _ (hEmpty hSt)) ?_
      sep_frame
    | sbo =>
      dsimp only [stdFuncNestedInnerPre, stdFuncNestedInnerPost, stdFuncNestedInnerPtr]
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hVtSbo hSt)) ?_
      prog_inline; intro ab _
      prog_steps_block
      rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      prog_steps_block
      prog_steps_block
      have hInd : (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerDestroyFn 1 innerV4 := by
        dsimp only [ext]; simp only [hSt, reduceCtorEq, ↓reduceIte]
        exact Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
      refine wpTerm_tailCallInd_mid
        (A := progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o))
        (spec := innerV4)
        (F := ptsToU64 p .full vtAddr ∗ ptsToU64 (p + 64#64) .full (p + 32#64) ∗
          ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
        hInd ?_ ?_
      · change _ ⊢ (ptsToU64 (p + 32#64) .full innerVt ∗ innerPre (p + 32#64)) ∗ _
        simp only [hEnc64, hPArchSym0]
        sep_perm
      · intro rets
        dsimp only [innerV4, mkV4GprSpec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, matchGprList]
        change _ ∗ _ ⊢ _
        cases rets with
        | nil => dsimp only [matchGprList]; sep_frame
        | cons _ _ => exact pure_sepConj_elim_left False.elim
    | heap q =>
      dsimp only [stdFuncNestedInnerPre, stdFuncNestedInnerPost, stdFuncNestedInnerPtr]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜q ≠ 0#64 ∧ q ≠ p + 32#64⌝ ∗ (ctx ∗ _)) ?_
      refine pure_sepConj_elim_left fun ⟨hQNe0, hQNeSbo⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ (hVtHeap q hSt)) ?_
      prog_inline; intro ab _
      prog_steps_block
      have hBeqSbo : (q == p + 32#64) = false := beq_false_of_ne hQNeSbo
      have hBeq0 : (q == 0#64) = false := beq_false_of_ne hQNe0
      rw [hBeqSbo, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      rw [hBeq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      prog_steps_block
      have hInd : (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerDestroyFn 1 innerV4 := by
        dsimp only [ext]; simp only [hSt, reduceCtorEq, ↓reduceIte]
        exact Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
      refine wpTerm_tailCallInd_mid
        (A := progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdFuncNestedDtorD2_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o))
        (spec := innerV4)
        (F := ptsToU64 p .full vtAddr ∗ ptsToU64 (p + 64#64) .full q ∗
          ptsToU64 (innerVt + 40#64) .discarded innerDestroyFn)
        hInd ?_ ?_
      · change _ ⊢ (ptsToU64 q .full innerVt ∗ innerPre q) ∗ _
        simp only [hEnc64, hPArchSym0]
        sep_perm
      · intro rets
        dsimp only [innerV4, mkV4GprSpec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, matchGprList]
        change _ ∗ _ ⊢ _
        cases rets with
        | nil => dsimp only [matchGprList]; sep_frame
        | cons _ _ => exact pure_sepConj_elim_left False.elim

/-- Placement-generic `AbiCallOk` proof for `stdFuncNestedDtorD2CanonAtom` (`16` insns). -/
public theorem libcxx_stdFunc_nested_dtor_d2_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (oldVt innerVt innerDestroyFn : BitVec 64) (innerSt : StdFuncStorage)
    (innerPre innerPost : BitVec 64 → SepProp) (innerStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    {atom : CodeAtom}
    (hStack : innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedDtorD2Atom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hEmpty : innerSt = .empty → innerPre 0#64 ⊢ innerPost 0#64)
    (hVtSbo : innerSt = .sbo → ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hVtHeap : ∀ q, innerSt = .heap q → ctx ⊢ ptsToU64 (innerVt + 40#64) .discarded innerDestroyFn)
    (hInnerCall : innerSt ≠ .empty →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => ptsToU64 f .full innerVt ∗ innerPre f) (post := innerPost))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncNestedDtorD2Spec (pl.symAddr vtableSym + 16#64) oldVt innerVt innerSt
        innerPre innerPost stackNeed) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_nested_dtor_d2_fnSpecAt oldVt innerVt innerDestroyFn innerSt
      innerPre innerPost innerStack stackNeed vtableSym hStack hMatch hCode
      hEmpty hVtSbo hVtHeap hInnerCall)

/-! ## 3. `stdFuncNestedDtorD0` (`D0` Deleting Destructor, `23` insns) -/

/-- `CallSpec` for LLVM 22 `libc++` 96-byte heap nested `std::__1::__function::__func` `D0`
    deleting destructor (`23` insns): destroys the nested 48-byte `std::function` at `[p + 32..79]`
    (empty / SBO / heap) and tail-calls `_ZdlPvm(p, 96)`. -/
@[expose] public def stdFuncNestedDtorD0CallSpec
    (block : BitVec 64 → Nat → SepProp) (oldVt : BitVec 64)
    (sboRep heapRep : BitVec 64 → SepProp) (innerSt : StdFuncStorage)
    (allocPre allocPost : SepProp) (stackNeed : Nat) : CallSpec :=
  .fn1_void (stackNeed := stackNeed)
    (pre := fun p =>
      StdFuncNestedHeap96 block oldVt (fun f => StdFuncAt sboRep heapRep f innerSt) p ∗
      allocPre)
    (post := fun _ => allocPost)

/-- `AbiSpec` for LLVM 22 `libc++` 96-byte heap nested `std::__1::__function::__func` `D0`
    deleting destructor. -/
@[expose] public def stdFuncNestedDtorD0Spec
    (block : BitVec 64 → Nat → SepProp) (oldVt : BitVec 64)
    (sboRep heapRep : BitVec 64 → SepProp) (innerSt : StdFuncStorage)
    (allocPre allocPost : SepProp) (stackNeed : Nat) : AbiSpec :=
  (stdFuncNestedDtorD0CallSpec block oldVt sboRep heapRep innerSt allocPre allocPost stackNeed).toAbiSpec

/-- Placement-generic `FnSpecAt` proof for `stdFuncNestedDtorD0CanonAtom` (`23` insns) on
    ProofLib V5 Tier 0 (`MidProg`). Handles all three inner `StdFuncStorage` states
    (`.empty`, `.sbo`, `.heap q`) and tail-calls `_ZdlPvm(p, 96)`. -/
public theorem libcxx_stdFunc_nested_dtor_d0_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (oldVt innerVt innerDestroyFn : BitVec 64)
    (sboRep sboPost heapRep : BitVec 64 → SepProp) (innerSt : StdFuncStorage)
    (allocPre allocMid allocPost : SepProp)
    (innerStack deleteStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    {atom : CodeAtom}
    (hStack : 32 + Nat.max innerStack deleteStack ≤ stackNeed)
    (hMatch : isStdFuncNestedDtorD0Atom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hEmptyAlloc : innerSt = .empty → allocPre ⊢ allocMid)
    (hSboOpen : innerSt = .sbo →
      ∀ f, sboRep f ⊢ ptsToU64 f .full innerVt ∗ (ptsToU64 f .full innerVt -∗ sboRep f))
    (hSboReclaim : innerSt = .sbo → ∀ f, sboPost f ⊢ |==> ptsToUninit f 32)
    (hHeapOpen : ∀ q, innerSt = .heap q →
      heapRep q ⊢ ptsToU64 q .full innerVt ∗ (ptsToU64 q .full innerVt -∗ heapRep q))
    (hVtSbo : innerSt = .sbo → ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hVtHeap : ∀ q, innerSt = .heap q → ctx ⊢ ptsToU64 (innerVt + 40#64) .discarded innerDestroyFn)
    (hInnerSbo : innerSt = .sbo →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => sboRep f ∗ allocPre)
          (post := fun f => sboPost f ∗ allocMid)))
    (hInnerHeap : ∀ q, innerSt = .heap q →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => heapRep f ∗ allocPre)
          (post := fun _ => allocMid)))
    (hDelete : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (stdFuncNestedDelete96CallSpec block allocMid allocPost deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncNestedDtorD0CallSpec block oldVt sboRep heapRep innerSt allocPre allocPost stackNeed) := by
  let idMap := stdFuncIdMap1 canonStdFuncNestedDtorD0Id atom.id
  let symMap := stdFuncNestedVtableSymMap vtableSym
  let pl' := pullPlacement0 pl idMap symMap
  let vtAddr := pl.symAddr vtableSym + 16#64
  let maxCallee := Nat.max innerStack deleteStack
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncNestedDtorD0CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncNestedDtorD0_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncNestedDtorD0CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncNestedDtorD0_match hMatch)
  have hLookup0 : stdFuncNestedDtorD0_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLookup1 : stdFuncNestedDtorD0_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLookup2 : stdFuncNestedDtorD0_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then vtAddr
    else if s == 1 then pl.symAddr "_ZdlPvm"
    else pl.atomAddr atom.id
  let delV4 : V4CallSpec SepProp :=
    V4CallSpec.ofCallSpecExact 2 2 0
      (stdFuncNestedDelete96CallSpec block allocMid allocPost deleteStack)
  let innerV4Of : StdFuncStorage → V4CallSpec SepProp := fun st =>
    match st with
    | .empty => mkV4GprSpec 1 1 0 (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
    | .sbo =>
      mkV4GprSpec 1 1 0
        (fun xs => match xs with | [f] => sboRep f ∗ allocPre | _ => ⌜False⌝)
        (fun xs _ => match xs with | [f] => sboPost f ∗ allocMid | _ => ⌜False⌝)
    | .heap _ =>
      mkV4GprSpec 1 1 0
        (fun xs => match xs with | [f] => heapRep f ∗ allocPre | _ => ⌜False⌝)
        (fun xs _ => match xs with | [_] => allocMid | _ => ⌜False⌝)
  let innerV4 : V4CallSpec SepProp := innerV4Of innerSt
  let extBase :=
    (Arm64EnvCtx.empty symAddr stdFuncNestedDtorD0_ccTable).withCall 1 2 delV4
  let ext :=
    if innerSt = .empty then extBase
    else extBase.withCallInd innerDestroyFn 1 innerV4
  let stackOf : SymId → Nat := fun s =>
    if s == 1 then deleteStack else 32 + maxCallee
  have hExtBase : Arm64ExtSound onExit ctx extBase stackOf .sysv :=
    arm64ExtSound_withCall_callSpec
      (arm64ExtSound_empty symAddr stdFuncNestedDtorD0_ccTable stackOf)
      hLookup2 rfl (by simp [stackOf]) hDelete
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    dsimp only [ext]; split <;> exact hExtBase
  have hSym0Eq : ext.symAddr 0 = vtAddr := by dsimp only [ext]; split <;> rfl
  have hSym1Eq : ext.symAddr 1 = pl.symAddr "_ZdlPvm" := by dsimp only [ext]; split <;> rfl
  have hSym2Eq : ext.symAddr 2 = pl.atomAddr atom.id := by dsimp only [ext]; split <;> rfl
  have hCallConvsEq : ext.callConvs = stdFuncNestedDtorD0_ccTable := by dsimp only [ext]; split <;> rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 2) .sysv stdFuncNestedDtorD0_l2 := by
    intro envCtx hSymAddr hInd _ hEnvCalls
    have hLo := stdFuncNestedDtorD0_lowerSoundWith onExit pl' ctx envCtx maxCallee
      (fun _ => deleteStack) hCode' hVen'
      (fun _ _ => Nat.le_max_right _ _)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdFuncNestedDtorD0_hints, List.mem_singleton] at hMem
        subst hMem
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec (hCallConvsEq.symm ▸ hLk)
          (by simpa [stackOf] using hSig) hCall
        have hTgt : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = ext.symAddr 1 := by
          rw [hSym1Eq]
          exact pullPlacement_nestedDtorD0_delete pl atom.id vtableSym
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym "_ZdlPvm" false) 0)
          (V4CallSpec.toCallSpec sig spec)
        rw [hTgt]
        exact hSpec)
      (by
        intro desc hMem
        simp only [stdFuncNestedDtorD0_hints, List.mem_singleton] at hMem
        subst hMem
        rw [hSymAddr, hSym0Eq]
        exact (pullPlacement_nestedDtorD0_vtable pl atom.id vtableSym).symm)
      (by
        intro desc calleeCc targetPc spec hMem hLk hCallInd
        rw [hInd] at hCallInd
        dsimp only [ext] at hCallInd
        cases hSt : innerSt with
        | empty =>
          simp only [hSt, ↓reduceIte] at hCallInd
          exact False.elim hCallInd
        | sbo =>
          simp only [hSt, reduceCtorEq, ↓reduceIte] at hCallInd
          rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
          · simp only [stdFuncNestedDtorD0_hints, List.mem_singleton] at hMem
            subst hMem
            have hCcEq : calleeCc = aapcs64CallConv 1 0 0 0 false := by
              rw [hLookup1] at hLk; injection hLk with hLk; exact hLk.symm
            subst hCcEq
            exact ⟨innerStack, CallSig.c 1 0 innerStack .sysv, Nat.le_max_left _ _, rfl,
              by
                dsimp only [innerV4]; rw [hSt]; dsimp only [innerV4Of]
                have hOk := abiCallOk_of_fnSpecAt_exact rfl (hInnerSbo hSt)
                exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
                  (stackNeed := innerStack) (flavor := .sysv) rfl
                  (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]; omega)
                  (fun rb => by change (sboRep rb.x0 ∗ allocPre) ⊢ _; exact Entails.rfl)
                  (fun rb _ => by change (sboPost rb.x0 ∗ allocMid) ⊢ _; exact Entails.rfl)
                  hOk⟩
          · exact False.elim hFalse
        | heap q =>
          simp only [hSt, reduceCtorEq, ↓reduceIte] at hCallInd
          rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
          · simp only [stdFuncNestedDtorD0_hints, List.mem_singleton] at hMem
            subst hMem
            have hCcEq : calleeCc = aapcs64CallConv 1 0 0 0 false := by
              rw [hLookup1] at hLk; injection hLk with hLk; exact hLk.symm
            subst hCcEq
            exact ⟨innerStack, CallSig.c 1 0 innerStack .sysv, Nat.le_max_left _ _, rfl,
              by
                dsimp only [innerV4]; rw [hSt]; dsimp only [innerV4Of]
                have hOk := abiCallOk_of_fnSpecAt_exact rfl (hInnerHeap q hSt)
                exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
                  (stackNeed := innerStack) (flavor := .sysv) rfl
                  (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]; omega)
                  (fun rb => by change (heapRep rb.x0 ∗ allocPre) ⊢ _; exact Entails.rfl)
                  (fun _ _ => by change allocMid ⊢ allocMid; exact Entails.rfl)
                  hOk⟩
          · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncNestedDtorD0CanonAtom.id = ext.symAddr 2 := by
      rw [hSym2Eq]
      exact pullPlacement_nestedDtorD0_atomAddr pl atom.id vtableSym
    have hCcEq : stdFuncNestedDtorD0_cc = aapcs64CallConv 1 0 0 0 false := by decide
    have hSnEq : stdFuncNestedDtorD0_hints.frameSize + maxCallee = stackOf 2 := by
      simp [stdFuncNestedDtorD0_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  have hMain := fnSpecAt_of_singleMidFn_ctx
    (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := stackNeed)
    (fn := stdFuncNestedDtorD0_l2)
    (spec := stdFuncNestedDtorD0CallSpec block oldVt sboRep heapRep innerSt allocPre allocPost stackNeed)
    hExt (by dsimp only [ext]; split <;> exact hLookup0) rfl (by simp [stackOf, maxCallee, hStack]) hLower ?_
  · simpa [hSym2Eq] using hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDtorD0CallSpec,
      CallSpec.fn1_void]
    refine matchGprList_ctx_elim1 (Q := fun a =>
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 a
        (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ => allocPost))
      fun p => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
      fun _ _ => rfl
    have hDelExt : ext.calls 1 2 delV4 := by
      dsimp only [ext]; split <;> exact Arm64EnvCtx.withCall_self _ _ _ _
    unfold StdFuncNestedHeap96
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hP => ?_
    -- Helper to finish `_ZdlPvm(p, 96)` once `[p + 32..63]` is `ptsToUninit (p + 32) 32`
    -- and we hold `ptsToU64 p .full v1`, `ptsToU64 (p + 64) .full v2`, `[p + 80] = ph`, and `allocMid`.
    have hTailDel : ∀ (v1 v2 : BitVec 64) (F : SepProp),
        (ptsToU64 p .full v1 ∗ ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 32 ∗
         ptsToU64 (p + 64#64) .full v2 ∗ ptsToUninit (p + 72#64) 8 ∗
         (∃ₛ ph : BitVec 8, ptsTo (p + 80#64) .full [ph]) ∗
         ptsToUninit (p + 81#64) 15 ∗ block p 96 ∗ allocMid ∗ F) ⊢
        |==> ((⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT ∧ 96#64 = 96#64⌝ ∗
          ptsToUninit p 96 ∗ block p 96 ∗ allocMid) ∗ F) := by
      intro v1 v2 F
      refine Entails.trans (by sep_perm : _ ⊢
          (∃ₛ ph : BitVec 8, ptsTo (p + 80#64) .full [ph]) ∗
          (ptsToU64 p .full v1 ∗ ptsToU64 (p + 64#64) .full v2 ∗
           ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 32 ∗
           ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 81#64) 15 ∗
           block p 96 ∗ allocMid ∗ F)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ph => ?_
      have hu0 : ptsTo (p + 80#64) .full [ph] ⊢ |==> ptsToUninit (p + 80#64) 1 :=
        stackFrame_ptsTo_to_uninit_len rfl
      have hu1 : ptsToU64 p .full v1 ⊢ |==> ptsToUninit p 8 :=
        stackFrame_ptsTo_to_uninit_len rfl
      have hu2 : ptsToU64 (p + 64#64) .full v2 ⊢ |==> ptsToUninit (p + 64#64) 8 :=
        stackFrame_ptsTo_to_uninit_len rfl
      refine bupd_step_chain hu0 (Entails.trans (by sep_perm)
        (bupd_step_chain hu1 (Entails.trans (by sep_perm)
          (bupd_step_chain hu2 ?_))))
      refine Entails.trans ?_ (bupd_intro _)
      rw [ptsToUninit_96_nested_split p]
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 32 ∗
           ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 1 ∗
           ptsToUninit (p + 81#64) 15) ∗ block p 96 ∗ allocMid ∗ F) ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hP.1, hP.2.1, hP.2.2, rfl⟩ Entails.rfl))
      sep_perm
    cases hSt : innerSt with
    | empty =>
      dsimp only [StdFuncAt, StdFuncEmptyAt]
      rw [add_32_add_32, add_32_add_40]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜p + 32#64 ≠ 0#64 ∧ (p + 32#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hP32Ne, _⟩ => ?_
      prog_inline; intro ab _
      prog_steps_block
      have hBeq : (0#64 == p + 32#64) = false := beq_false_of_ne (Ne.symm hP32Ne)
      rw [hBeq, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      prog_steps_block
      simp only [hEnc64]
      refine Entails.trans (by sep_perm : _ ⊢ allocPre ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hEmptyAlloc hSt)) ?_
      refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch)
        (P := MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
        (ext := ext) (sym := 1) (spec := delV4) (F := emp) rfl hDelExt ?_ ?_
      · refine Entails.trans (by sep_frame) (Entails.trans (hTailDel _ 0#64 emp) (bupd_mono ?_))
        dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
          CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map,
          envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, matchGprList]
        exact Entails.rfl
      · intro rets
        dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
          CallSpec.fn2_void, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, matchGprList]
        change _ ∗ _ ⊢ _
        cases rets with
        | nil => dsimp only [matchGprList]; sep_frame
        | cons _ _ => exact pure_sepConj_elim_left False.elim
    | sbo =>
      dsimp only [StdFuncAt, StdFuncSboAt]
      rw [add_32_add_32, add_32_add_40]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜p + 32#64 ≠ 0#64 ∧ (p + 32#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ (ctx ∗ _)) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (sepConj_mono_left _ (hVtSbo hSt)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ sboRep (p + 32#64) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hSboOpen hSt (p + 32#64))) ?_
      prog_inline; intro ab _
      prog_steps_block
      rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      prog_steps_block
      prog_steps_block
      -- Close `sboRep (p + 32#64)` back via the wand before `blr x8`.
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (p + 32#64) .full innerVt ∗ (ptsToU64 (p + 32#64) .full innerVt -∗ sboRep (p + 32#64))) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
      have hInd : (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerDestroyFn 1
          (innerV4Of .sbo) := by
        dsimp only [ext]; simp only [hSt, reduceCtorEq, ↓reduceIte]
        have hEq : innerV4 = innerV4Of .sbo := by dsimp only [innerV4]; rw [hSt]
        rw [← hEq]
        exact Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
      prog_ind_call! hInd
      intro drRets
      dsimp only [innerV4Of, mkV4GprSpec, matchGprList]
      cases drRets with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
        dsimp only [matchGprList]
        prog_steps_block
        simp only [hEnc64]
        refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch)
          (P := MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
          (ext := ext) (sym := 1) (spec := delV4) (F := emp) rfl hDelExt ?_ ?_
        · refine Entails.trans (by sep_perm : _ ⊢ sboPost (p + 32#64) ∗ _)
            (bupd_step_chain (hSboReclaim hSt (p + 32#64))
              (Entails.trans (by sep_frame) (Entails.trans (hTailDel _ (p + 32#64) emp) (bupd_mono ?_))))
          dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
            CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map,
            envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, matchGprList]
          exact Entails.rfl
        · intro rets
          dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
            CallSpec.fn2_void, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, matchGprList]
          change _ ∗ _ ⊢ _
          cases rets with
          | nil => dsimp only [matchGprList]; sep_frame
          | cons _ _ => exact pure_sepConj_elim_left False.elim
    | heap q =>
      dsimp only [StdFuncAt, StdFuncHeapAt]
      rw [add_32_add_32, add_32_add_40]
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜p + 32#64 ≠ 0#64 ∧ (p + 32#64).toNat + 48 ≤ 2 ^ 64 ∧ q ≠ 0#64 ∧ q ≠ p + 32#64⌝ ∗ (ctx ∗ _)) ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hQNe0, hQNeSbo⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ (hVtHeap q hSt)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ heapRep q ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hHeapOpen q hSt)) ?_
      prog_inline; intro ab _
      prog_steps_block
      have hBeqSbo : (q == p + 32#64) = false := beq_false_of_ne hQNeSbo
      have hBeq0 : (q == 0#64) = false := beq_false_of_ne hQNe0
      rw [hBeqSbo, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      rw [hBeq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      prog_steps_block
      -- Close `heapRep q` back via the wand before `blr x8`.
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 q .full innerVt ∗ (ptsToU64 q .full innerVt -∗ heapRep q)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
      have hInd : (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerDestroyFn 1
          (innerV4Of (.heap q)) := by
        dsimp only [ext]; simp only [hSt, reduceCtorEq, ↓reduceIte]
        have hEq : innerV4 = innerV4Of (.heap q) := by dsimp only [innerV4]; rw [hSt]
        rw [← hEq]
        exact Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
      prog_ind_call! hInd
      intro drRets
      dsimp only [innerV4Of, mkV4GprSpec, matchGprList]
      cases drRets with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
        dsimp only [matchGprList]
        prog_steps_block
        simp only [hEnc64]
        refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch)
          (P := MidProg.add MidProg.empty 2 { fn := stdFuncNestedDtorD0_l2, cc := 0 })
          (ext := ext) (sym := 1) (spec := delV4) (F := emp) rfl hDelExt ?_ ?_
        · refine Entails.trans (by sep_frame) (Entails.trans (hTailDel _ q emp) (bupd_mono ?_))
          dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
            CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map,
            envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, matchGprList]
          exact Entails.rfl
        · intro rets
          dsimp only [delV4, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedDelete96CallSpec,
            CallSpec.fn2_void, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, matchGprList]
          change _ ∗ _ ⊢ _
          cases rets with
          | nil => dsimp only [matchGprList]; sep_frame
          | cons _ _ => exact pure_sepConj_elim_left False.elim

/-- Placement-generic `AbiCallOk` proof for `stdFuncNestedDtorD0CanonAtom` (`23` insns). -/
public theorem libcxx_stdFunc_nested_dtor_d0_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (oldVt innerVt innerDestroyFn : BitVec 64)
    (sboRep sboPost heapRep : BitVec 64 → SepProp) (innerSt : StdFuncStorage)
    (allocPre allocMid allocPost : SepProp)
    (innerStack deleteStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    {atom : CodeAtom}
    (hStack : 32 + Nat.max innerStack deleteStack ≤ stackNeed)
    (hMatch : isStdFuncNestedDtorD0Atom atom vtableSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hEmptyAlloc : innerSt = .empty → allocPre ⊢ allocMid)
    (hSboOpen : innerSt = .sbo →
      ∀ f, sboRep f ⊢ ptsToU64 f .full innerVt ∗ (ptsToU64 f .full innerVt -∗ sboRep f))
    (hSboReclaim : innerSt = .sbo → ∀ f, sboPost f ⊢ |==> ptsToUninit f 32)
    (hHeapOpen : ∀ q, innerSt = .heap q →
      heapRep q ⊢ ptsToU64 q .full innerVt ∗ (ptsToU64 q .full innerVt -∗ heapRep q))
    (hVtSbo : innerSt = .sbo → ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hVtHeap : ∀ q, innerSt = .heap q → ctx ⊢ ptsToU64 (innerVt + 40#64) .discarded innerDestroyFn)
    (hInnerSbo : innerSt = .sbo →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => sboRep f ∗ allocPre)
          (post := fun f => sboPost f ∗ allocMid)))
    (hInnerHeap : ∀ q, innerSt = .heap q →
      ctx ⊢ FnSpecAt onExit innerDestroyFn
        (CallSpec.fn1_void (stackNeed := innerStack)
          (pre := fun f => heapRep f ∗ allocPre)
          (post := fun _ => allocMid)))
    (hDelete : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (stdFuncNestedDelete96CallSpec block allocMid allocPost deleteStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncNestedDtorD0Spec block oldVt sboRep heapRep innerSt allocPre allocPost stackNeed) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_nested_dtor_d0_fnSpecAt block oldVt innerVt innerDestroyFn sboRep sboPost
      heapRep innerSt allocPre allocMid allocPost innerStack deleteStack stackNeed vtableSym
      hStack hMatch hCode hVen hEmptyAlloc hSboOpen hSboReclaim hHeapOpen hVtSbo hVtHeap
      hInnerSbo hInnerHeap hDelete)

/-! ## 4. `stdFuncNestedCall2x8` (`operator()`, `17` insns) -/

/-- `CallSpec` for LLVM 22 `libc++` nested `std::__1::__function::__func` 2x8B-by-ref `operator()`
    (`17` insns): reads `v1 = [p1]`, `v2 = [p2]`, and non-null `fInner = [p + 64]`, spills `(v1, v2)`
    to a 16-byte stack frame, and invokes `[vtInner + 48](fInner, &v1_spill, &v2_spill)`. -/
@[expose] public def stdFuncNestedCall2x8CallSpec
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (stackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun p p1 p2 =>
      ⌜fInner ≠ 0#64⌝ ∗
      ptsToU64 (p + 64#64) dqF fInner ∗
      ptsToU64 fInner dqVt innerVt ∗
      innerPre fInner ∗
      ptsToU64 p1 dq1 v1 ∗
      ptsToU64 p2 dq2 v2)
    (post := fun p p1 p2 r =>
      ptsToU64 (p + 64#64) dqF fInner ∗
      ptsToU64 fInner dqVt innerVt ∗
      innerPost fInner r ∗
      ptsToU64 p1 dq1 v1 ∗
      ptsToU64 p2 dq2 v2)

/-- `AbiSpec` for LLVM 22 `libc++` nested `std::__1::__function::__func` 2x8B-by-ref `operator()`. -/
@[expose] public def stdFuncNestedCall2x8Spec
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (stackNeed : Nat) : AbiSpec :=
  (stdFuncNestedCall2x8CallSpec dqF dqVt dq1 dq2 fInner innerVt v1 v2 innerPre innerPost stackNeed).toAbiSpec

/-- Placement-generic live-veneers `FnSpecAt` proof for `stdFuncNestedCall2x8CanonAtom` (`17` insns)
    on ProofLib V5 Tier 0 (`MidProg`). Because the only relocation (`0x40`,
    `__throw_bad_function_call`) lies inside a dead block, zero veneer hypotheses are required. -/
public theorem libcxx_stdFunc_nested_call_2x8_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt innerCallFn v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (innerStack stackNeed : Nat)
    (throwSym : String := stdFuncThrowBadCallSym)
    {atom : CodeAtom}
    (hStack : 32 + innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedCall2x8Atom atom throwSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVtCall : ctx ⊢ ptsToU64 (innerVt + 48#64) .discarded innerCallFn)
    (hInnerCall : ctx ⊢ FnSpecAt onExit innerCallFn
      (CallSpec.fn3 (stackNeed := innerStack)
        (pre := fun f a1 a2 =>
          ⌜f = fInner⌝ ∗
          innerPre f ∗
          ptsToU64 a1 .full v1 ∗
          ptsToU64 a2 .full v2)
        (post := fun f a1 a2 r =>
          innerPost f r ∗
          ptsToU64 a1 .full v1 ∗
          ptsToU64 a2 .full v2))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncNestedCall2x8CallSpec dqF dqVt dq1 dq2 fInner innerVt v1 v2
        innerPre innerPost stackNeed) := by
  let idMap := stdFuncIdMap1 canonStdFuncNestedCall2x8Id atom.id
  let symMap := stdFuncThrowBadCallSymMap throwSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncNestedCall2x8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncNestedCall2x8_match hMatch)
  have hLiveVen' : ctx ⊢ AtomLiveVeneersLoaded stdFuncNestedCall2x8CanonAtom stdFuncNestedCall2x8_hints pl' :=
    Entails.trans (affine_elim ctx) (nestedCall2x8_liveVeneers_emp pl')
  have hLookup0 : stdFuncNestedCall2x8_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : stdFuncNestedCall2x8_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr atom.id
  let innerV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 3 1
      (fun xs => match xs with
        | [f, a1, a2] =>
          ⌜f = fInner⌝ ∗ innerPre f ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [f, a1, a2], [r] =>
          innerPost f r ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2
        | _, _ => ⌜False⌝)
  have hInnerFn : ctx ⊢ FnSpecAt onExit innerCallFn
      (V4CallSpec.toCallSpec (CallSig.c 3 1 innerStack .sysv) innerV4) := by
    have hOk := abiCallOk_of_fnSpecAt_exact rfl hInnerCall
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 1 0 0 false)
      (stackNeed := innerStack) (flavor := .sysv)
      (abiSpec := (CallSpec.fn3 (stackNeed := innerStack)
        (pre := fun f a1 a2 =>
          ⌜f = fInner⌝ ∗ innerPre f ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2)
        (post := fun f a1 a2 r =>
          innerPost f r ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2)).toAbiSpec)
      (v4Spec := innerV4) rfl (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn3, CallSig.c]; omega)
      (fun rb => by
        change (⌜rb.x0 = fInner⌝ ∗ innerPre rb.x0 ∗ ptsToU64 rb.x1 .full v1 ∗ ptsToU64 rb.x2 .full v2) ⊢ _
        exact Entails.rfl)
      (fun rb rb' => by
        change (innerPost rb.x0 rb'.x0 ∗ ptsToU64 rb.x1 .full v1 ∗ ptsToU64 rb.x2 .full v2) ⊢ _
        exact Entails.rfl)
      hOk
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr stdFuncNestedCall2x8_ccTable).withCallInd innerCallFn 1 innerV4
  let stackOf : SymId → Nat := fun _ => 32 + innerStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncNestedCall2x8_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv stdFuncNestedCall2x8_l2 := by
    intro envCtx _ hInd _ _
    have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      stdFuncNestedCall2x8CanonAtom pl' ctx stdFuncNestedCall2x8_ccTable stdFuncNestedCall2x8_cc
      stdFuncNestedCall2x8_hints stdFuncNestedCall2x8_l1 envCtx innerStack (fun _ => 0)
      (by rfl) (fun _ hl => hl) (by decide) hCode' hLiveVen'
      stdFuncNestedCall2x8_atom_ok
      (fun _ h => by cases h)
      (fun _ _ _ _ h => by cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        dsimp only [ext] at hCallInd
        rcases hCallInd with ⟨rfl, _, rfl⟩ | hFalse
        · simp only [stdFuncNestedCall2x8_hints, List.mem_singleton] at hMem
          subst hMem
          have hCcEq : calleeCc = aapcs64CallConv 3 1 0 0 false := by
            rw [hLookup1] at hLk; injection hLk with hLk; exact hLk.symm
          subst hCcEq
          exact ⟨innerStack, CallSig.c 3 1 innerStack .sysv, Nat.le_refl _, rfl, hInnerFn⟩
        · exact False.elim hFalse)
    have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp
        (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
        stdFuncNestedCall2x8_l2 stdFuncNestedCall2x8_l1 :=
      ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
        (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
        stdFuncNestedCall2x8_l1 (ProofLib.V4.L2.L2Hints.canonical .erased [] [])
        (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.canonical])
        (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup,
          ProofLib.V4.L2.L2Hints.canonical])
    have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := stdFuncNestedCall2x8_l2)
      (fnLo := stdFuncNestedCall2x8_l1) rfl (affine_elim ctx) hRef hLo1
    have hEntryEq : pl'.atomAddr stdFuncNestedCall2x8CanonAtom.id = ext.symAddr 1 :=
      pullPlacement_nestedCall2x8_atomAddr pl atom.id throwSym
    have hCcEq : stdFuncNestedCall2x8_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stdFuncNestedCall2x8_hints.frameSize + innerStack = stackOf 1 := by
      simp [stdFuncNestedCall2x8_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo2.forget
  have hMain := fnSpecAt_of_singleMidFn_ctx
    (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := stackNeed)
    (fn := stdFuncNestedCall2x8_l2)
    (spec := stdFuncNestedCall2x8CallSpec dqF dqVt dq1 dq2 fInner innerVt v1 v2
      innerPre innerPost stackNeed)
    hExt hLookup0 rfl hStack hLower ?_
  · exact hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncNestedCall2x8CallSpec,
      CallSpec.fn3]
    refine matchGprList_ctx_elim3 (Q := fun a =>
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 1 { fn := stdFuncNestedCall2x8_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets fun rs =>
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0 + 64#64) dqF fInner ∗
          ptsToU64 fInner dqVt innerVt ∗
          innerPost fInner (CallSpec.a64 (rs.map AbiVal.gpr) 0) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dq1 v1 ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 2) dq2 v2))
      fun p p1 p2 => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
      fun _ _ => rfl
    refine Entails.trans (by sep_perm : _ ⊢ ⌜fInner ≠ 0#64⌝ ∗ (ctx ∗ _)) ?_
    refine pure_sepConj_elim_left fun hFNe0 => ?_
    refine Entails.trans (sepConj_mono_left _ hVtCall) ?_
    prog_inline; intro ab _
    change _ ∗ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAb0 => ?_
    have hSplit16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
      ptsToUninit_split (ab 0) 8 8 (by omega)
    rw [hSplit16]
    prog_steps_block
    have hBeqFalse : (fInner == 0#64) = false := beq_false_of_ne hFNe0
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [hEnc64]
    have hInd : (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stdFuncNestedCall2x8_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerCallFn 1 innerV4 :=
      Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
    refine Entails.trans (pure_sepConj_intro_left (rfl : fInner = fInner) Entails.rfl) ?_
    prog_ind_call! hInd => r
    prog_steps_block
    dsimp only [matchGprList]
    change _ ⊢ |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ _)
    have hu1 : ptsToU64 (ab 0) .full v2 ⊢ |==> ptsToUninit (ab 0) 8 :=
      stackFrame_ptsTo_to_uninit_len rfl
    have hu2 : ptsToU64 (ab 0 + 8#64) .full v1 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 :=
      stackFrame_ptsTo_to_uninit_len rfl
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0) .full v2 ∗ (ptsToU64 (ab 0 + 8#64) .full v1 ∗ _)) ?_
    refine bupd_step_chain hu1 (Entails.trans (by sep_perm) (bupd_step_chain hu2 ?_))
    refine Entails.trans ?_ (bupd_intro _)
    rw [hSplit16, sepConj_emp]
    sep_frame

/-- Placement-generic live-veneers `AbiCallOk` proof for `stdFuncNestedCall2x8CanonAtom`
    (`17` insns). -/
public theorem libcxx_stdFunc_nested_call_2x8_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt innerCallFn v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (innerStack stackNeed : Nat)
    (throwSym : String := stdFuncThrowBadCallSym)
    {atom : CodeAtom}
    (hStack : 32 + innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedCall2x8Atom atom throwSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVtCall : ctx ⊢ ptsToU64 (innerVt + 48#64) .discarded innerCallFn)
    (hInnerCall : ctx ⊢ FnSpecAt onExit innerCallFn
      (CallSpec.fn3 (stackNeed := innerStack)
        (pre := fun f a1 a2 =>
          ⌜f = fInner⌝ ∗ innerPre f ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2)
        (post := fun f a1 a2 r =>
          innerPost f r ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncNestedCall2x8Spec dqF dqVt dq1 dq2 fInner innerVt v1 v2
        innerPre innerPost stackNeed) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_nested_call_2x8_liveVeneers_fnSpecAt dqF dqVt dq1 dq2 fInner innerVt
      innerCallFn v1 v2 innerPre innerPost innerStack stackNeed throwSym
      hStack hMatch hCode hVtCall hInnerCall)

/-- Placement-generic `FnSpecAt` proof for `stdFuncNestedCall2x8CanonAtom` (`17` insns),
    accepting `AtomVeneersLoaded` for callers with uniform veneer bundles. -/
public theorem libcxx_stdFunc_nested_call_2x8_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt innerCallFn v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (innerStack stackNeed : Nat)
    (throwSym : String := stdFuncThrowBadCallSym)
    {atom : CodeAtom}
    (hStack : 32 + innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedCall2x8Atom atom throwSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (_hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hVtCall : ctx ⊢ ptsToU64 (innerVt + 48#64) .discarded innerCallFn)
    (hInnerCall : ctx ⊢ FnSpecAt onExit innerCallFn
      (CallSpec.fn3 (stackNeed := innerStack)
        (pre := fun f a1 a2 =>
          ⌜f = fInner⌝ ∗ innerPre f ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2)
        (post := fun f a1 a2 r =>
          innerPost f r ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncNestedCall2x8CallSpec dqF dqVt dq1 dq2 fInner innerVt v1 v2
        innerPre innerPost stackNeed) :=
  libcxx_stdFunc_nested_call_2x8_liveVeneers_fnSpecAt dqF dqVt dq1 dq2 fInner innerVt
    innerCallFn v1 v2 innerPre innerPost innerStack stackNeed throwSym
    hStack hMatch hCode hVtCall hInnerCall

/-- Placement-generic `AbiCallOk` proof for `stdFuncNestedCall2x8CanonAtom` (`17` insns). -/
public theorem libcxx_stdFunc_nested_call_2x8_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqF dqVt dq1 dq2 : Dfrac) (fInner innerVt innerCallFn v1 v2 : BitVec 64)
    (innerPre : BitVec 64 → SepProp) (innerPost : BitVec 64 → BitVec 64 → SepProp)
    (innerStack stackNeed : Nat)
    (throwSym : String := stdFuncThrowBadCallSym)
    {atom : CodeAtom}
    (hStack : 32 + innerStack ≤ stackNeed)
    (hMatch : isStdFuncNestedCall2x8Atom atom throwSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hVtCall : ctx ⊢ ptsToU64 (innerVt + 48#64) .discarded innerCallFn)
    (hInnerCall : ctx ⊢ FnSpecAt onExit innerCallFn
      (CallSpec.fn3 (stackNeed := innerStack)
        (pre := fun f a1 a2 =>
          ⌜f = fInner⌝ ∗ innerPre f ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2)
        (post := fun f a1 a2 r =>
          innerPost f r ∗ ptsToU64 a1 .full v1 ∗ ptsToU64 a2 .full v2))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncNestedCall2x8Spec dqF dqVt dq1 dq2 fInner innerVt v1 v2
        innerPre innerPost stackNeed) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_nested_call_2x8_fnSpecAt dqF dqVt dq1 dq2 fInner innerVt
      innerCallFn v1 v2 innerPre innerPost innerStack stackNeed throwSym
      hStack hMatch hCode hVen hVtCall hInnerCall)

end VerifiedLibraries.Libcxx.StdFunc
