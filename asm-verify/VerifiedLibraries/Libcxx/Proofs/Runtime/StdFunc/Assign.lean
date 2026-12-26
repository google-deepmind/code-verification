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
import VerifiedLibraries.Libcxx.Generated.StdFuncAssignHeap96NestedDecomp

/-!
# ProofLib V5 Proof for 96-Byte Heap Nested `std::__1::function::operator=`

Verifies `stdFuncAssignHeap96NestedCanonAtom` (`84` insns, `192`-byte stack frame) on
ProofLib V5 Tier 0 (`MidProg`) with placement-generic `pullPlacement0` transport:
- Takes destination 48-byte `std::function` at `x0` (either empty or heap-backed) and a source
  nested-bind struct at `x1` holding an SBO inner `std::function` at `[x1 + 16..63]`
  (`__f_ = x1 + 16`) plus a trailing byte `ph` at `[x1 + 64]`.
- Clones the inner SBO callable into a stack temporary via `[innerVt + 24]`, allocates 96 bytes
  via `_Znwm(96)`, initializes `StdFuncNestedHeap96` (vtable `pl.symAddr vtableSym + 16#64`,
  second in-place SBO clone into `[pNew + 32..63]`, trailing byte at `[pNew + 80]`), swaps the
  temporary outer `std::function` with `dstFunc` via `pl.symAddr swapSym`, destroys the previous
  heap target (if any) via `[oldVt + 40]` and the stack temporary SBO via `[innerVt + 32]`, and
  returns `x0 = dstFunc`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.StdFunc

open Arm64 Arm64.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.StdFuncAssignHeap96NestedDecomp

/-! ## 1. Representation & Callee Contract Specifications -/

/-- Destination 48-byte `std::function` precondition at `dstFunc`:
    `none` for `StdFuncEmptyAt dstFunc`, `some pOld` for `StdFuncHeapAt oldHeapRep dstFunc pOld`. -/
@[expose] public def stdFuncAssignDstPre (oldHeapRep : BitVec 64 → SepProp)
    (dstFunc : BitVec 64) : Option (BitVec 64) → SepProp
  | none => StdFuncEmptyAt dstFunc
  | some pOld => StdFuncHeapAt oldHeapRep dstFunc pOld

/-- Allocator-parametric `CallSpec` for `operator new(96)` (`_Znwm`) returning a 16-byte-aligned
    96-byte user-space block. -/
@[expose] public def stdFuncAssignNew96CallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid : SepProp)
    (newStack : Nat) : CallSpec :=
  .fn1 (stackNeed := newStack)
    (pre := fun sz => ⌜sz = 96#64⌝ ∗ allocPre)
    (post := fun _ p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit p 96 ∗
      block p 96 ∗
      allocMid)

/-- Non-SBO pointer-swap `CallSpec` for `std::__1::__function::__value_func::swap(a, b)`. -/
@[expose] public def stdFuncAssignSwapNonSboCallSpec (fA fB : BitVec 64)
    (swapStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := swapStack)
    (pre := fun a b =>
      ⌜a ≠ b ∧ fA ≠ a ∧ fB ≠ b⌝ ∗
      ptsToU64 (a + 32#64) .full fA ∗
      ptsToU64 (b + 32#64) .full fB)
    (post := fun a b =>
      ptsToU64 (a + 32#64) .full fB ∗
      ptsToU64 (b + 32#64) .full fA)

/-- `CallSpec` for LLVM 22 `libc++` 96-byte heap nested `std::function::operator=` (`84` insns). -/
@[expose] public def stdFuncAssignHeap96NestedCallSpec
    (block : BitVec 64 → Nat → SepProp) (vtableAddr : BitVec 64)
    (oldHeapRep sboSrcRep sboDstRep : BitVec 64 → SepProp)
    (oldPtr : Option (BitVec 64)) (ph : BitVec 8)
    (allocPre allocPost : SepProp) (stackNeed : Nat) : CallSpec :=
  .fn2 (stackNeed := stackNeed)
    (pre := fun dstFunc srcBind =>
      ⌜srcBind + 16#64 ≠ 0#64⌝ ∗
      stdFuncAssignDstPre oldHeapRep dstFunc oldPtr ∗
      sboSrcRep (srcBind + 16#64) ∗
      ptsToU64 (srcBind + 48#64) .full (srcBind + 16#64) ∗
      ptsTo (srcBind + 64#64) .full [ph] ∗
      allocPre)
    (post := fun dstFunc srcBind ret =>
      ⌜ret = dstFunc⌝ ∗
      (∃ₛ pNew : BitVec 64,
        StdFuncHeapAt (StdFuncNestedHeap96 block vtableAddr (StdFuncSboAt sboDstRep)) dstFunc pNew) ∗
      sboSrcRep (srcBind + 16#64) ∗
      ptsToU64 (srcBind + 48#64) .full (srcBind + 16#64) ∗
      ptsTo (srcBind + 64#64) .full [ph] ∗
      allocPost)

/-- `AbiSpec` for LLVM 22 `libc++` 96-byte heap nested `std::function::operator=`. -/
@[expose] public def stdFuncAssignHeap96NestedSpec
    (block : BitVec 64 → Nat → SepProp) (vtableAddr : BitVec 64)
    (oldHeapRep sboSrcRep sboDstRep : BitVec 64 → SepProp)
    (oldPtr : Option (BitVec 64)) (ph : BitVec 8)
    (allocPre allocPost : SepProp) (stackNeed : Nat) : AbiSpec :=
  (stdFuncAssignHeap96NestedCallSpec block vtableAddr oldHeapRep sboSrcRep sboDstRep
    oldPtr ph allocPre allocPost stackNeed).toAbiSpec

/-! ## 2. Private Helpers -/

private theorem bupd_step_chain {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : (B ∗ C) ⊢ |==> D) :
    (A ∗ C) ⊢ |==> D :=
  Entails.trans (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))
    (by rw [← bupd_trans D]; exact bupd_mono h2)

private theorem ptsToU64_disjoint_uninit_ne {a1 a2 : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    {n : Nat} (hn : 0 < n) :
    (ptsToU64 a1 dq v ∗ ptsToUninit a2 n) ⊢
      ⌜a1 ≠ a2⌝ ∗ (ptsToU64 a1 dq v ∗ ptsToUninit a2 n) := by
  refine assert_pure_left ?_
  unfold ptsToU64
  refine Entails.trans (by sep_perm :
      ptsTo a1 dq (leBytes64 v) ∗ ptsToUninit a2 n ⊢ ptsToUninit a2 n ∗ ptsTo a1 dq (leBytes64 v)) ?_
  refine Entails.trans (ptsToUninit_disjoint_ptsTo (a1 := a2) (a2 := a1) (n1 := n) (dq := dq) (bs := leBytes64 v)) ?_
  refine pure_elim fun h => pure_intro ?_
  intro hEq; subst hEq
  have hlen : (leBytes64 v).length = 8 := by simp
  omega

private theorem ptsToUninit_96_assign_split (p : BitVec 64) :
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

private theorem ptsToUninit_128_assign_split (a : BitVec 64) :
    ptsToUninit a 128 =
      (ptsToUninit a 16 ∗
       ptsToUninit (a + 16#64) 32 ∗
       ptsToUninit (a + 48#64) 8 ∗
       ptsToUninit (a + 56#64) 8 ∗
       ptsToUninit (a + 64#64) 1 ∗
       ptsToUninit (a + 65#64) 15 ∗
       ptsToUninit (a + 80#64) 32 ∗
       ptsToUninit (a + 112#64) 8 ∗
       ptsToUninit (a + 120#64) 8) := by
  rw [ptsToUninit_split a 16 112 (by omega)]
  rw [ptsToUninit_split_at a 16 32 80 (by omega)]
  rw [ptsToUninit_split_at a 48 8 72 (by omega)]
  rw [ptsToUninit_split_at a 56 8 64 (by omega)]
  rw [ptsToUninit_split_at a 64 1 63 (by omega)]
  rw [ptsToUninit_split_at a 65 15 48 (by omega)]
  rw [ptsToUninit_split_at a 80 32 16 (by omega)]
  rw [ptsToUninit_split_at a 112 8 8 (by omega)]

private theorem add_off_ne_zero {a : BitVec 64} {k cap : Nat}
    (hk : 0 < k) (hklt : k < cap) (hcap : a.toNat + cap ≤ 2 ^ 64) :
    a + BitVec.ofNat 64 k ≠ 0#64 := by
  intro hEq
  have hNat := congrArg BitVec.toNat hEq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
  rw [Nat.mod_eq_of_lt (by omega)] at hNat
  change a.toNat + k = 0 at hNat
  omega

private theorem pNew_plus32_bounds {p : BitVec 64} (hVa : p.toNat + 96 ≤ USER_VA_LIMIT) :
    p + 32#64 ≠ 0#64 ∧ (p + 32#64).toNat + 48 ≤ 2 ^ 64 := by
  have hLim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hToNat : (p + 32#64).toNat = p.toNat + 32 := by
    rw [BitVec.toNat_add]; change (p.toNat + 32) % 2 ^ 64 = p.toNat + 32
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, by omega⟩
  intro hEq
  have h0 := congrArg BitVec.toNat hEq
  rw [hToNat] at h0
  change p.toNat + 32 = 0 at h0
  omega

private theorem pullPlacement_assign_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym swapSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atomId)
      (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)).atomAddr
      stdFuncAssignHeap96NestedCanonAtom.id = pl.atomAddr atomId := by
  have hId : stdFuncAssignHeap96NestedCanonAtom.id = canonStdFuncAssignHeap96NestedId := rfl
  rw [hId]
  simp only [pullPlacement0, stdFuncIdMap1, beq_self_eq_true, ↓reduceIte]

private theorem pullPlacement_assign_new (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym swapSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atomId)
      (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)).resolveTarget (.sym "_Znwm" false) 0 =
    pl.symAddr "_Znwm" := by
  have h1 : ("_Znwm" == stdFuncNestedVtableSym) = false := by decide
  have h2 : ("_Znwm" == stdFuncSwapSym) = false := by decide
  have hMap : stdFuncAssignHeap96NestedSymMap vtableSym swapSym "_Znwm" = "_Znwm" := by
    dsimp only [stdFuncAssignHeap96NestedSymMap]
    rw [h1, h2]
    rfl
  change pl.symAddr (stdFuncAssignHeap96NestedSymMap vtableSym swapSym "_Znwm") + 0#64 =
    pl.symAddr "_Znwm"
  rw [hMap, BitVec.add_zero]

private theorem pullPlacement_assign_vtable (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym swapSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atomId)
      (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)).resolveTarget
      (.sym stdFuncNestedVtableSym true) 16 = pl.symAddr vtableSym + 16#64 := by
  simp [pullPlacement0, stdFuncAssignHeap96NestedSymMap, LinkPlacement.resolveTarget]

private theorem pullPlacement_assign_swap (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym swapSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atomId)
      (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)).resolveTarget
      (.sym stdFuncSwapSym true) 0 = pl.symAddr swapSym := by
  have hNe : stdFuncSwapSym ≠ stdFuncNestedVtableSym := by decide
  simp [pullPlacement0, stdFuncAssignHeap96NestedSymMap, hNe, LinkPlacement.resolveTarget]

private theorem pullPlacement_assign_swap_undefWeak (pl : LinkPlacement) (atomId : AtomId)
    (vtableSym swapSym : String) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atomId)
      (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)).isUndefWeakTarget
      (.sym stdFuncSwapSym true) = pl.isUndefWeakTarget (.sym swapSym true) := by
  have hNe : stdFuncSwapSym ≠ stdFuncNestedVtableSym := by decide
  simp [pullPlacement0, stdFuncAssignHeap96NestedSymMap, hNe, LinkPlacement.isUndefWeakTarget]

private theorem matchGprList_ctx_elim2 {ctx : SepProp} {P : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} {args : List Val}
    (h : ∀ x0 x1, (ctx ∗ P [x0, x1]) ⊢ Q [.int .w64 x0, .int .w64 x1]) :
    (ctx ∗ matchGprList 2 args P) ⊢ Q args :=
  Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans
      (sepConj_mono_left _ (matchGprList_elim2 (Q := fun a => ctx -∗ Q a) fun x0 x1 =>
        sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (h x0 x1))))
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

/-! ## 3. Main Placement-Generic Proof (`FnSpecAt` & `AbiCallOk`) -/

/-- Placement-generic `FnSpecAt` proof for `stdFuncAssignHeap96NestedCanonAtom` (`84` insns) on
    ProofLib V5 Tier 0 (`MidProg`). Handles both empty (`oldPtr = none`) and heap-backed
    (`oldPtr = some pOld`) destinations. -/
public theorem libcxx_stdFunc_assign_heap96_nested_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (oldVt innerVt cloneInplaceFn innerDestroyFn oldDestroyDeallocFn : BitVec 64)
    (oldHeapRep sboSrcRep sboDstRep sboPostRep : BitVec 64 → SepProp)
    (oldPtr : Option (BitVec 64)) (ph : BitVec 8)
    (allocPre allocMid allocAfterOld allocPost : SepProp)
    (newStack swapStack cloneStack oldDestroyStack innerDestroyStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    (swapSym : String := stdFuncSwapSym)
    {atom : CodeAtom}
    (hStack : 192 + Nat.max newStack (Nat.max swapStack
        (Nat.max cloneStack (Nat.max oldDestroyStack innerDestroyStack))) ≤ stackNeed)
    (hMatch : isStdFuncAssignHeap96NestedAtom atom vtableSym swapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeakSwap : pl.isUndefWeakTarget (.sym swapSym true) = false)
    (hSboSrcOpen : ∀ a, sboSrcRep a ⊢ ptsToU64 a .full innerVt ∗ (ptsToU64 a .full innerVt -∗ sboSrcRep a))
    (hSboDstToSrc : ∀ a, sboDstRep a ⊢ sboSrcRep a ∗ (sboSrcRep a -∗ sboDstRep a))
    (hSboReclaim : ∀ a, sboPostRep a ⊢ |==> ptsToUninit a 32)
    (hVtClone : ctx ⊢ ptsToU64 (innerVt + 24#64) .discarded cloneInplaceFn)
    (hVtInnerDestroy : ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hClone : ctx ⊢ FnSpecAt onExit cloneInplaceFn
      (CallSpec.fn2_void (stackNeed := cloneStack)
        (pre := fun src dst => sboSrcRep src ∗ ptsToUninit dst 32)
        (post := fun src dst => sboSrcRep src ∗ sboDstRep dst)))
    (hNew : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (stdFuncAssignNew96CallSpec block allocPre allocMid newStack))
    (hSwap : ∀ fA : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.symAddr swapSym)
        (stdFuncAssignSwapNonSboCallSpec fA (oldPtr.getD 0#64) swapStack))
    (hEmptyAlloc : oldPtr = none → allocMid ⊢ allocAfterOld)
    (hOldOpen : ∀ pOld, oldPtr = some pOld →
      oldHeapRep pOld ⊢ ptsToU64 pOld .full oldVt ∗ (ptsToU64 pOld .full oldVt -∗ oldHeapRep pOld))
    (hVtOldDestroy : oldPtr.isSome = true →
      ctx ⊢ ptsToU64 (oldVt + 40#64) .discarded oldDestroyDeallocFn)
    (hOldDestroy : oldPtr.isSome = true →
      ctx ⊢ FnSpecAt onExit oldDestroyDeallocFn
        (CallSpec.fn1_void (stackNeed := oldDestroyStack)
          (pre := fun f => oldHeapRep f ∗ allocMid)
          (post := fun _ => allocAfterOld)))
    (hInnerDestroy : ctx ⊢ FnSpecAt onExit innerDestroyFn
      (CallSpec.fn1_void (stackNeed := innerDestroyStack)
        (pre := fun f => sboDstRep f ∗ allocAfterOld)
        (post := fun f => sboPostRep f ∗ allocPost))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncAssignHeap96NestedCallSpec block (pl.symAddr vtableSym + 16#64)
        oldHeapRep sboSrcRep sboDstRep oldPtr ph allocPre allocPost stackNeed) := by
  let idMap := stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atom.id
  let symMap := stdFuncAssignHeap96NestedSymMap vtableSym swapSym
  let pl' := pullPlacement0 pl idMap symMap
  let vtAddr := pl.symAddr vtableSym + 16#64
  let maxCallee := Nat.max newStack (Nat.max swapStack
    (Nat.max cloneStack (Nat.max oldDestroyStack innerDestroyStack)))
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncAssignHeap96NestedCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncAssignHeap96Nested_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncAssignHeap96NestedCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncAssignHeap96Nested_match hMatch)
  have hLookup0 : stdFuncAssignHeap96Nested_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLookup1 : stdFuncAssignHeap96Nested_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hLookup2 : stdFuncAssignHeap96Nested_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hLookup3 : stdFuncAssignHeap96Nested_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hLookup4 : stdFuncAssignHeap96Nested_ccTable.lookup 4 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "_Znwm"
    else if s == 1 then vtAddr
    else if s == 2 then pl.symAddr swapSym
    else pl.atomAddr atom.id
  let newV4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 1
      (fun xs => match xs with | [sz] => ⌜sz = 96#64⌝ ∗ allocPre | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗
          ptsToUninit p 96 ∗ block p 96 ∗ allocMid
        | _ => ⌜False⌝)
  let swapV4 : BitVec 64 → V4CallSpec SepProp := fun fA =>
    mkV4GprSpec 3 2 0
      (fun xs => match xs with
        | [a, b] =>
          ⌜a ≠ b ∧ fA ≠ a ∧ oldPtr.getD 0#64 ≠ b⌝ ∗
          ptsToU64 (a + 32#64) .full fA ∗ ptsToU64 (b + 32#64) .full (oldPtr.getD 0#64)
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [a, b] =>
          ptsToU64 (a + 32#64) .full (oldPtr.getD 0#64) ∗ ptsToU64 (b + 32#64) .full fA
        | _ => ⌜False⌝)
  let cloneV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with | [src, dst] => sboSrcRep src ∗ ptsToUninit dst 32 | _ => ⌜False⌝)
      (fun xs _ => match xs with | [src, dst] => sboSrcRep src ∗ sboDstRep dst | _ => ⌜False⌝)
  let innerDestroyV4 : V4CallSpec SepProp :=
    mkV4GprSpec 4 1 0
      (fun xs => match xs with | [f] => sboDstRep f ∗ allocAfterOld | _ => ⌜False⌝)
      (fun xs _ => match xs with | [f] => sboPostRep f ∗ allocPost | _ => ⌜False⌝)
  let oldDestroyV4 : V4CallSpec SepProp :=
    mkV4GprSpec 4 1 0
      (fun xs => match xs with | [f] => oldHeapRep f ∗ allocMid | _ => ⌜False⌝)
      (fun xs _ => match xs with | [_] => allocAfterOld | _ => ⌜False⌝)
  let extDirect :=
    ((Arm64EnvCtx.empty symAddr stdFuncAssignHeap96Nested_ccTable).withCall 0 2 newV4).withCallFam 2 3 swapV4
  let extIndBase :=
    (extDirect.withCallInd cloneInplaceFn 1 cloneV4).withCallInd innerDestroyFn 4 innerDestroyV4
  let ext :=
    if oldPtr.isSome then extIndBase.withCallInd oldDestroyDeallocFn 4 oldDestroyV4
    else extIndBase
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then newStack
    else if s == 2 then swapStack
    else 192 + maxCallee
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv) newV4) := by
    have hOk := abiCallOk_of_fnSpecAt_exact rfl hNew
    exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 1 0 0 false)
      (stackNeed := newStack) (flavor := .sysv) rfl
      (by dsimp only [CallSpec.toAbiSpec, stdFuncAssignNew96CallSpec, CallSpec.fn1, CallSig.c]; omega)
      (fun rb => by change (⌜rb.x0 = 96#64⌝ ∗ allocPre) ⊢ _; exact Entails.rfl)
      (fun _ rb' => by
        change (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗
          ptsToUninit rb'.x0 96 ∗ block rb'.x0 96 ∗ allocMid) ⊢ _
        exact Entails.rfl)
      hOk
  have hSwapFn : ∀ fA : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.symAddr swapSym)
        (V4CallSpec.toCallSpec (CallSig.c 2 0 swapStack .sysv) (swapV4 fA)) := fun fA => by
    have hOk := abiCallOk_of_fnSpecAt_exact rfl (hSwap fA)
    exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := swapStack) (flavor := .sysv) rfl
      (by dsimp only [CallSpec.toAbiSpec, stdFuncAssignSwapNonSboCallSpec, CallSpec.fn2_void, CallSig.c]; omega)
      (fun rb => by
        change (⌜rb.x0 ≠ rb.x1 ∧ fA ≠ rb.x0 ∧ oldPtr.getD 0#64 ≠ rb.x1⌝ ∗
          ptsToU64 (rb.x0 + 32#64) .full fA ∗ ptsToU64 (rb.x1 + 32#64) .full (oldPtr.getD 0#64)) ⊢ _
        exact Entails.rfl)
      (fun rb _ => by
        change (ptsToU64 (rb.x0 + 32#64) .full (oldPtr.getD 0#64) ∗
          ptsToU64 (rb.x1 + 32#64) .full fA) ⊢ _
        exact Entails.rfl)
      hOk
  have hCloneFn : ctx ⊢ FnSpecAt onExit cloneInplaceFn
      (V4CallSpec.toCallSpec (CallSig.c 2 0 cloneStack .sysv) cloneV4) := by
    have hOk := abiCallOk_of_fnSpecAt_exact rfl hClone
    exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := cloneStack) (flavor := .sysv) rfl
      (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn2_void, CallSig.c]; omega)
      (fun rb => by change (sboSrcRep rb.x0 ∗ ptsToUninit rb.x1 32) ⊢ _; exact Entails.rfl)
      (fun rb _ => by change (sboSrcRep rb.x0 ∗ sboDstRep rb.x1) ⊢ _; exact Entails.rfl)
      hOk
  have hInnerDestroyFn : ctx ⊢ FnSpecAt onExit innerDestroyFn
      (V4CallSpec.toCallSpec (CallSig.c 1 0 innerDestroyStack .sysv) innerDestroyV4) := by
    have hOk := abiCallOk_of_fnSpecAt_exact rfl hInnerDestroy
    exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
      (stackNeed := innerDestroyStack) (flavor := .sysv) rfl
      (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]; omega)
      (fun rb => by change (sboDstRep rb.x0 ∗ allocAfterOld) ⊢ _; exact Entails.rfl)
      (fun rb _ => by change (sboPostRep rb.x0 ∗ allocPost) ⊢ _; exact Entails.rfl)
      hOk
  have hExtDirect : Arm64ExtSound onExit ctx extDirect stackOf .sysv :=
    arm64ExtSound_withCallFam
      (arm64ExtSound_withCall
        (arm64ExtSound_empty symAddr stdFuncAssignHeap96Nested_ccTable stackOf)
        hLookup2 (by simp [stackOf]) hNewFn)
      hLookup3 (by simp [stackOf]) hSwapFn
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    dsimp only [ext, extIndBase]
    split <;> exact hExtDirect
  have hSym0Eq : ext.symAddr 0 = pl.symAddr "_Znwm" := by dsimp only [ext, extIndBase, extDirect]; split <;> rfl
  have hSym1Eq : ext.symAddr 1 = vtAddr := by dsimp only [ext, extIndBase, extDirect]; split <;> rfl
  have hSym2Eq : ext.symAddr 2 = pl.symAddr swapSym := by dsimp only [ext, extIndBase, extDirect]; split <;> rfl
  have hSym3Eq : ext.symAddr 3 = pl.atomAddr atom.id := by dsimp only [ext, extIndBase, extDirect]; split <;> rfl
  have hCallConvsEq : ext.callConvs = stdFuncAssignHeap96Nested_ccTable := by
    dsimp only [ext, extIndBase, extDirect]; split <;> rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 1 0 0 false) (stackOf 3) .sysv stdFuncAssignHeap96Nested_l2 := by
    intro envCtx hSymAddr hInd _ hEnvCalls
    have hStackLe : ∀ d ∈ stdFuncAssignHeap96Nested_hints.callees, stackOf d.sym ≤ maxCallee := by
      intro d hd
      simp only [stdFuncAssignHeap96Nested_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp only [stackOf, maxCallee]; exact Nat.le_max_left _ _
      · simp only [stackOf, maxCallee]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hLo := stdFuncAssignHeap96Nested_lowerSoundWith onExit pl' ctx envCtx maxCallee
      (fun d => stackOf d.sym) hCode' hVen' hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdFuncAssignHeap96Nested_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 0 2 calleeCc sig spec (hCallConvsEq.symm ▸ hLk) hSig hCall
          have hTgt : pl'.resolveTarget (.sym "_Znwm" false) 0 = ext.symAddr 0 := by
            rw [hSym0Eq]
            exact pullPlacement_assign_new pl atom.id vtableSym swapSym
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym "_Znwm" false) 0)
            (V4CallSpec.toCallSpec sig spec)
          rw [hTgt]
          exact hSpec
        · refine ⟨(pullPlacement_assign_swap_undefWeak pl atom.id vtableSym swapSym).trans hWeakSwap, ?_⟩
          have hSpec := hEnvCalls 2 3 calleeCc sig spec (hCallConvsEq.symm ▸ hLk) hSig hCall
          have hTgt : pl'.resolveTarget (.sym stdFuncSwapSym true) 0 = ext.symAddr 2 := by
            rw [hSym2Eq]
            exact pullPlacement_assign_swap pl atom.id vtableSym swapSym
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdFuncSwapSym true) 0)
            (V4CallSpec.toCallSpec sig spec)
          rw [hTgt]
          exact hSpec)
      (by
        intro desc hMem
        simp only [stdFuncAssignHeap96Nested_hints, List.mem_singleton] at hMem
        subst hMem
        rw [hSymAddr, hSym1Eq]
        exact (pullPlacement_assign_vtable pl atom.id vtableSym swapSym).symm)
      (by
        intro desc calleeCc targetPc spec hMem hLk hCallInd
        rw [hInd] at hCallInd
        have hFlavor : desc.flavor = .sysv := by
          simp only [stdFuncAssignHeap96Nested_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;> rfl
        have hCases :
            (oldPtr.isSome = true ∧ targetPc = oldDestroyDeallocFn ∧ desc.ccId = 4 ∧ spec = oldDestroyV4) ∨
            (targetPc = innerDestroyFn ∧ desc.ccId = 4 ∧ spec = innerDestroyV4) ∨
            (targetPc = cloneInplaceFn ∧ desc.ccId = 1 ∧ spec = cloneV4) := by
          dsimp only [ext, extIndBase, extDirect] at hCallInd
          by_cases hSome : oldPtr.isSome = true
          · simp only [hSome, ↓reduceIte] at hCallInd
            rcases hCallInd with ⟨rfl, hcc, rfl⟩ | ⟨rfl, hcc, rfl⟩ | ⟨rfl, hcc, rfl⟩ | hFalse
            · exact Or.inl ⟨hSome, rfl, hcc, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, hcc, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, hcc, rfl⟩)
            · exact False.elim hFalse
          · simp only [hSome] at hCallInd
            rcases hCallInd with ⟨rfl, hcc, rfl⟩ | ⟨rfl, hcc, rfl⟩ | hFalse
            · exact Or.inr (Or.inl ⟨rfl, hcc, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, hcc, rfl⟩)
            · exact False.elim hFalse
        rcases hCases with ⟨hSome, hTgt, hcc, rfl⟩ | ⟨hTgt, hcc, rfl⟩ | ⟨hTgt, hcc, rfl⟩
        · rw [hcc, hLookup4] at hLk; injection hLk with hLk; subst hLk
          have hOldFn : ctx ⊢ FnSpecAt onExit oldDestroyDeallocFn
              (V4CallSpec.toCallSpec (CallSig.c 1 0 oldDestroyStack .sysv) oldDestroyV4) := by
            have hOk := abiCallOk_of_fnSpecAt_exact rfl (hOldDestroy hSome)
            exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
              (stackNeed := oldDestroyStack) (flavor := .sysv) rfl
              (by dsimp only [CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]; omega)
              (fun rb => by change (oldHeapRep rb.x0 ∗ allocMid) ⊢ _; exact Entails.rfl)
              (fun _ _ => by change allocAfterOld ⊢ allocAfterOld; exact Entails.rfl)
              hOk
          have hLe : oldDestroyStack ≤
              if desc.isTail = true then stdFuncAssignHeap96Nested_hints.frameSize + maxCallee
              else maxCallee := by
            have h1 : oldDestroyStack ≤ maxCallee :=
              Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            split <;> omega
          exact ⟨oldDestroyStack, CallSig.c 1 0 oldDestroyStack .sysv, hLe, by rw [hFlavor]; rfl, hTgt ▸ hOldFn⟩
        · rw [hcc, hLookup4] at hLk; injection hLk with hLk; subst hLk
          have hLe : innerDestroyStack ≤
              if desc.isTail = true then stdFuncAssignHeap96Nested_hints.frameSize + maxCallee
              else maxCallee := by
            have h1 : innerDestroyStack ≤ maxCallee :=
              Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            split <;> omega
          exact ⟨innerDestroyStack, CallSig.c 1 0 innerDestroyStack .sysv, hLe, by rw [hFlavor]; rfl, hTgt ▸ hInnerDestroyFn⟩
        · rw [hcc, hLookup1] at hLk; injection hLk with hLk; subst hLk
          have hLe : cloneStack ≤
              if desc.isTail = true then stdFuncAssignHeap96Nested_hints.frameSize + maxCallee
              else maxCallee := by
            have h1 : cloneStack ≤ maxCallee :=
              Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            split <;> omega
          exact ⟨cloneStack, CallSig.c 2 0 cloneStack .sysv, hLe, by rw [hFlavor]; rfl, hTgt ▸ hCloneFn⟩)
    have hEntryEq : pl'.atomAddr stdFuncAssignHeap96NestedCanonAtom.id = ext.symAddr 3 := by
      rw [hSym3Eq]
      exact pullPlacement_assign_atomAddr pl atom.id vtableSym swapSym
    have hCcEq : stdFuncAssignHeap96Nested_cc = aapcs64CallConv 2 1 0 0 false := by decide
    have hSnEq : stdFuncAssignHeap96Nested_hints.frameSize + maxCallee = stackOf 3 := by
      simp [stdFuncAssignHeap96Nested_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  have hMain := fnSpecAt_of_singleMidFn_ctx
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 1) (sn := stackNeed)
    (fn := stdFuncAssignHeap96Nested_l2)
    (spec := stdFuncAssignHeap96NestedCallSpec block vtAddr oldHeapRep sboSrcRep sboDstRep
      oldPtr ph allocPre allocPost stackNeed)
    hExt (by rw [hCallConvsEq]; exact hLookup0) rfl (by simp [stackOf, maxCallee, hStack]) hLower ?_
  · simpa [hSym3Eq] using hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdFuncAssignHeap96NestedCallSpec,
      CallSpec.fn2]
    refine matchGprList_ctx_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 3 { fn := stdFuncAssignHeap96Nested_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 a
        (fun rets => matchGprList 2 a fun xs => matchGprList 1 rets fun rs =>
          ⌜CallSpec.a64 (rs.map AbiVal.gpr) 0 = CallSpec.a64 (xs.map AbiVal.gpr) 0⌝ ∗
          (∃ₛ pNew : BitVec 64,
            StdFuncHeapAt (StdFuncNestedHeap96 block vtAddr (StdFuncSboAt sboDstRep))
              (CallSpec.a64 (xs.map AbiVal.gpr) 0) pNew) ∗
          sboSrcRep (CallSpec.a64 (xs.map AbiVal.gpr) 1 + 16#64) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1 + 48#64) .full
            (CallSpec.a64 (xs.map AbiVal.gpr) 1 + 16#64) ∗
          ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1 + 64#64) .full [ph] ∗
          allocPost))
      fun dstFunc srcBind => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
      fun _ _ => rfl
    have hEnc8 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w8 (Val.int W.w8 v)) = ptsTo a .full [v] :=
      fun _ _ => rfl
    have hPhTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 ph) = ph := by bv_omega
    have hPArchSym1 : (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 3 { fn := stdFuncAssignHeap96Nested_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 1 = vtAddr := hSym1Eq
    have hNewCall : ext.calls 0 2 newV4 := by
      dsimp only [ext, extIndBase, extDirect]
      split <;> exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)
    have hSwapCall : ∀ fA : BitVec 64, ext.calls 2 3 (swapV4 fA) := fun fA => by
      dsimp only [ext, extIndBase, extDirect]
      split <;> exact Arm64EnvCtx.withCallFam_self _ _ _ _ fA
    have hCloneInd : (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 3 { fn := stdFuncAssignHeap96Nested_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext cloneInplaceFn 1 cloneV4 := by
      dsimp only [progArch, ext, extIndBase]
      split
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have hInnerDestroyInd : (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 3 { fn := stdFuncAssignHeap96Nested_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext innerDestroyFn 4 innerDestroyV4 := by
      dsimp only [progArch, ext, extIndBase]
      split
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    -- Duplicate `ctx` so we can extract persistent vtable slots as needed.
    have hCtxSlots : ctx ⊢ ctx ∗ ptsToU64 (innerVt + 24#64) .discarded cloneInplaceFn ∗
        ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn := by
      refine Entails.trans (by (conv => lhs; rw [pers_dup ctx]); exact Entails.rfl) ?_
      refine Entails.trans (sepConj_mono_right _ (by (conv => lhs; rw [pers_dup ctx]); exact Entails.rfl)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono hVtClone hVtInnerDestroy)) ?_
      sep_perm
    refine Entails.trans (sepConj_mono_left _ hCtxSlots) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜srcBind + 16#64 ≠ 0#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hSrcNe0 => ?_
    -- Enter function and unpack 128-byte stack alloca `ab 0`.
    prog_inline; intro ab _
    change _ ∗ (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAb0 => ?_
    have hAb16Ne0 : ab 0 + 16#64 ≠ 0#64 := add_off_ne_zero (by omega) (by omega) hAb0
    have hAb80Ne0 : ab 0 + 80#64 ≠ 0#64 := add_off_ne_zero (by omega) (by omega) hAb0
    rw [ptsToUninit_128_assign_split (ab 0)]
    -- Step prologue + branch 1 (`cbz (srcBind + 16)` not taken, `cmp ==` taken).
    prog_steps_block
    have hSrcBeq0 : (srcBind + 16#64 == 0#64) = false := beq_false_of_ne hSrcNe0
    rw [hSrcBeq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    prog_steps_block
    rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    -- Open `[srcBind + 16] = innerVt` for vtable lookup, then close before CALL 1.
    refine Entails.trans (by sep_perm : _ ⊢ sboSrcRep (srcBind + 16#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (hSboSrcOpen (srcBind + 16#64))) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (srcBind + 16#64) .full innerVt ∗
          (ptsToU64 (srcBind + 16#64) .full innerVt -∗ sboSrcRep (srcBind + 16#64))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
    -- CALL 1: `clone_inplace(srcBind + 16, ab 0 + 16)`.
    prog_ind_call! hCloneInd
    intro rClone1
    dsimp only [cloneV4, mkV4GprSpec, matchGprList]
    cases rClone1 with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      dsimp only [matchGprList]
      -- Step `[srcBind + 64] -> [ab 0 + 64]` and set up `_Znwm(96)`.
      prog_steps_block
      prog_steps_block
      -- CALL 2: `_Znwm(96)` -> `pNew`.
      refine Entails.trans (pure_sepConj_intro_left (rfl : (96#64 : BitVec 64) = 96#64) Entails.rfl) ?_
      prog_ext_call! hNewCall => pNew
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜pNew ≠ 0#64 ∧ pNew.toNat % 16 = 0 ∧ pNew.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hPNew => ?_
      have hPNew32 := pNew_plus32_bounds hPNew.2.2
      rw [ptsToUninit_96_assign_split pNew]
      -- Step `[pNew] := vtAddr`, check `ab 0 + 16 ≠ 0`, `ab 0 + 16 == ab 0 + 16`.
      prog_steps_block
      have hAb16Beq0 : (ab 0 + 16#64 == 0#64) = false := beq_false_of_ne hAb16Ne0
      rw [hAb16Beq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      prog_steps_block
      rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      -- Open `sboDstRep (ab 0 + 16)` -> `sboSrcRep (ab 0 + 16)` -> `ptsToU64 (ab 0 + 16) .full innerVt`.
      refine Entails.trans (by sep_perm : _ ⊢ sboDstRep (ab 0 + 16#64) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hSboDstToSrc (ab 0 + 16#64))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (hSboSrcOpen (ab 0 + 16#64)))) ?_
      prog_steps_block
      -- Close `ptsToU64 (ab 0 + 16) .full innerVt` back into `sboSrcRep (ab 0 + 16)` for CALL 3.
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (ab 0 + 16#64) .full innerVt ∗
            (ptsToU64 (ab 0 + 16#64) .full innerVt -∗ sboSrcRep (ab 0 + 16#64))) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
      -- CALL 3: `clone_inplace(ab 0 + 16, pNew + 32)`.
      prog_ind_call! hCloneInd
      intro rClone2
      dsimp only [cloneV4, mkV4GprSpec, matchGprList]
      cases rClone2 with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
        dsimp only [matchGprList]
        -- Reconstruct `sboDstRep (ab 0 + 16)` via the wand!
        refine Entails.trans (by sep_perm : _ ⊢
            (sboSrcRep (ab 0 + 16#64) ∗ (sboSrcRep (ab 0 + 16#64) -∗ sboDstRep (ab 0 + 16#64))) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
        -- Step `[pNew + 80] := ph`, `[ab 0 + 112] := pNew`, prepare `swap(ab 0 + 80, dstFunc)`.
        prog_steps_block
        prog_steps_block
        rw [hPArchSym1, hEnc64, hEnc8]
        have hAb80Plus32 : ab 0 + 80#64 + 32#64 = ab 0 + 112#64 := by bv_omega
        -- Reclaim helper for the 128-byte stack alloca after `innerDestroyFn(ab 0 + 16)` finishes.
        have hFinish : ∀ (v112 : BitVec 64) (F : SepProp),
            (ptsToUninit (ab 0) 16 ∗
             sboPostRep (ab 0 + 16#64) ∗
             ptsToU64 (ab 0 + 48#64) .full (ab 0 + 16#64) ∗
             ptsToUninit (ab 0 + 56#64) 8 ∗
             ptsTo (ab 0 + 64#64) .full [ph] ∗
             ptsToUninit (ab 0 + 65#64) 15 ∗
             ptsToUninit (ab 0 + 80#64) 32 ∗
             ptsToU64 (ab 0 + 112#64) .full v112 ∗
             ptsToUninit (ab 0 + 120#64) 8 ∗ F) ⊢
            |==> ((⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) ∗ F) := by
          intro v112 F
          have hu48 : ptsToU64 (ab 0 + 48#64) .full (ab 0 + 16#64) ⊢ |==> ptsToUninit (ab 0 + 48#64) 8 :=
            stackFrame_ptsTo_to_uninit_len rfl
          have hu64 : ptsTo (ab 0 + 64#64) .full [ph] ⊢ |==> ptsToUninit (ab 0 + 64#64) 1 :=
            stackFrame_ptsTo_to_uninit_len rfl
          have hu112 : ptsToU64 (ab 0 + 112#64) .full v112 ⊢ |==> ptsToUninit (ab 0 + 112#64) 8 :=
            stackFrame_ptsTo_to_uninit_len rfl
          refine Entails.trans (by sep_perm : _ ⊢
              sboPostRep (ab 0 + 16#64) ∗
              (ptsToU64 (ab 0 + 48#64) .full (ab 0 + 16#64) ∗
               ptsTo (ab 0 + 64#64) .full [ph] ∗
               ptsToU64 (ab 0 + 112#64) .full v112 ∗
               ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
               ptsToUninit (ab 0 + 65#64) 15 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗
               ptsToUninit (ab 0 + 120#64) 8 ∗ F)) ?_
          refine bupd_step_chain (hSboReclaim (ab 0 + 16#64)) (Entails.trans (by sep_perm)
            (bupd_step_chain hu48 (Entails.trans (by sep_perm)
              (bupd_step_chain hu64 (Entails.trans (by sep_perm)
                (bupd_step_chain hu112 ?_))))))
          refine Entails.trans ?_ (bupd_intro _)
          rw [ptsToUninit_128_assign_split (ab 0), sepConj_emp]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAb0 Entails.rfl))
          sep_perm
        -- Pack the newly allocated `StdFuncHeapAt (StdFuncNestedHeap96 ...)` helper.
        have hPackNew : ∀ (hDst : dstFunc ≠ 0#64 ∧ dstFunc.toNat + 48 ≤ 2 ^ 64)
            (hPNewNeDst : pNew ≠ dstFunc),
            (ptsToUninit dstFunc 32 ∗
             ptsToU64 (dstFunc + 32#64) .full pNew ∗
             ptsToUninit (dstFunc + 40#64) 8 ∗
             ptsToU64 pNew .full vtAddr ∗
             ptsToUninit (pNew + 8#64) 24 ∗
             sboDstRep (pNew + 32#64) ∗
             ptsToU64 (pNew + 64#64) .full (pNew + 32#64) ∗
             ptsToUninit (pNew + 72#64) 8 ∗
             ptsTo (pNew + 80#64) .full [ph] ∗
             ptsToUninit (pNew + 81#64) 15 ∗
             block pNew 96) ⊢
            (∃ₛ q : BitVec 64,
              StdFuncHeapAt (StdFuncNestedHeap96 block vtAddr (StdFuncSboAt sboDstRep)) dstFunc q) := by
          intro hDst hPNewNeDst
          refine Entails.trans ?_ (sepExists_intro _ pNew)
          unfold StdFuncHeapAt StdFuncNestedHeap96 StdFuncSboAt
          have hP64 : pNew + 32#64 + 32#64 = pNew + 64#64 := by rw [BitVec.add_assoc]; rfl
          have hP72 : pNew + 32#64 + 40#64 = pNew + 72#64 := by rw [BitVec.add_assoc]; rfl
          rw [hP64, hP72]
          refine pure_sepConj_intro_left ⟨hDst.1, hDst.2, hPNew.1, hPNewNeDst⟩ ?_
          refine Entails.trans (by sep_perm : _ ⊢
              ptsToUninit dstFunc 32 ∗ ptsToU64 (dstFunc + 32#64) .full pNew ∗
              ptsToUninit (dstFunc + 40#64) 8 ∗
              (ptsToU64 pNew .full vtAddr ∗ ptsToUninit (pNew + 8#64) 24 ∗
               (sboDstRep (pNew + 32#64) ∗ ptsToU64 (pNew + 64#64) .full (pNew + 32#64) ∗
                ptsToUninit (pNew + 72#64) 8) ∗
               ptsTo (pNew + 80#64) .full [ph] ∗ ptsToUninit (pNew + 81#64) 15 ∗ block pNew 96)) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          refine pure_sepConj_intro_left hPNew ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine sepConj_mono (pure_sepConj_intro_left hPNew32 Entails.rfl) ?_
          refine sepConj_mono_left _ (sepExists_intro (fun ph' : BitVec 8 => ptsTo (pNew + 80#64) .full [ph']) ph)
        -- Case-split on whether destination `dstFunc` was empty or heap-backed!
        cases hOld : oldPtr with
        | none =>
          dsimp only [stdFuncAssignDstPre, StdFuncEmptyAt]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜dstFunc ≠ 0#64 ∧ dstFunc.toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hDst => ?_
          -- Extract disjointness facts for `swap(ab 0 + 80, dstFunc)` and `pNew ≠ dstFunc`.
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit dstFunc 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToUninit_disjoint_ne (by omega) (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜ab 0 + 80#64 ≠ dstFunc⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hAb80NeDst => ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pNew .full vtAddr ∗ ptsToUninit (ab 0 + 80#64) 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_disjoint_uninit_ne (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pNew ≠ ab 0 + 80#64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hPNewNeAb80 => ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pNew .full vtAddr ∗ ptsToUninit dstFunc 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_disjoint_uninit_ne (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pNew ≠ dstFunc⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hPNewNeDst => ?_
          rw [← hAb80Plus32]
          have hSwapPure : ab 0 + 80#64 ≠ dstFunc ∧ pNew ≠ ab 0 + 80#64 ∧ oldPtr.getD 0#64 ≠ dstFunc := by
            rw [hOld]; exact ⟨hAb80NeDst, hPNewNeAb80, Ne.symm hDst.1⟩
          refine Entails.trans (pure_sepConj_intro_left hSwapPure Entails.rfl) ?_
          -- CALL 4: `swap(ab 0 + 80, dstFunc)`.
          have hSwapEq : ptsToU64 (dstFunc + 32#64) .full 0#64 =
              ptsToU64 (dstFunc + 32#64) .full (oldPtr.getD 0#64) := by rw [hOld]; rfl
          rw [hSwapEq]
          prog_ext_call! (hSwapCall pNew)
          intro rSwap
          dsimp only [swapV4, mkV4GprSpec, matchGprList]
          cases rSwap with
          | cons _ _ => exact pure_sepConj_elim_left False.elim
          | nil =>
            dsimp only [matchGprList]
            have hGetD : oldPtr.getD 0#64 = 0#64 := by rw [hOld]; rfl
            rw [hGetD, hAb80Plus32]
            -- Step `+0xe4..+0xf0`: `oldTarget = 0 ≠ ab 0 + 80`, `cbz 0` taken -> skip to `+0x10c`.
            prog_steps_block
            have h0BeqAb80 : (0#64 == ab 0 + 80#64) = false := beq_false_of_ne (Ne.symm hAb80Ne0)
            rw [h0BeqAb80, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
            prog_steps_block
            -- Step `+0x10c..+0x12c`: `tempInner.__f_ = ab 0 + 16 == ab 0 + 16`, setup `blr innerDestroyFn`.
            prog_steps_block
            rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            -- Open `sboDstRep (ab 0 + 16)` to read `[ab 0 + 16] = innerVt`, then close back.
            refine Entails.trans (by sep_perm : _ ⊢ sboDstRep (ab 0 + 16#64) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (hSboDstToSrc (ab 0 + 16#64))) ?_
            refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (hSboSrcOpen (ab 0 + 16#64)))) ?_
            prog_steps_block
            prog_steps_block
            refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 (ab 0 + 16#64) .full innerVt ∗
                  (ptsToU64 (ab 0 + 16#64) .full innerVt -∗ sboSrcRep (ab 0 + 16#64))) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
            refine Entails.trans (by sep_perm : _ ⊢
                (sboSrcRep (ab 0 + 16#64) ∗ (sboSrcRep (ab 0 + 16#64) -∗ sboDstRep (ab 0 + 16#64))) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
            -- Advance `allocMid ⊢ allocAfterOld` via `hEmptyAlloc`.
            refine Entails.trans (by sep_perm : _ ⊢ allocMid ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (hEmptyAlloc hOld)) ?_
            -- CALL 6: `innerDestroyFn(ab 0 + 16)`.
            prog_ind_call! hInnerDestroyInd
            intro rInner
            dsimp only [innerDestroyV4, mkV4GprSpec, matchGprList]
            cases rInner with
            | cons _ _ => exact pure_sepConj_elim_left False.elim
            | nil =>
              dsimp only [matchGprList]
              prog_steps_block
              dsimp only [matchGprList]
              change _ ⊢ |==> ((⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) ∗ _)
              refine Entails.trans (by sep_frame : _ ⊢
                  ptsToUninit (ab 0) 16 ∗ sboPostRep (ab 0 + 16#64) ∗
                  ptsToU64 (ab 0 + 48#64) .full (ab 0 + 16#64) ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                  ptsTo (ab 0 + 64#64) .full [ph] ∗
                  ptsToUninit (ab 0 + 65#64) 15 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗
                  ptsToU64 (ab 0 + 112#64) .full 0#64 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
                  ((ptsToUninit dstFunc 32 ∗ ptsToU64 (dstFunc + 32#64) .full pNew ∗
                    ptsToUninit (dstFunc + 40#64) 8 ∗ ptsToU64 pNew .full vtAddr ∗
                    ptsToUninit (pNew + 8#64) 24 ∗ sboDstRep (pNew + 32#64) ∗
                    ptsToU64 (pNew + 64#64) .full (pNew + 32#64) ∗ ptsToUninit (pNew + 72#64) 8 ∗
                    ptsTo (pNew + 80#64) .full [ph] ∗
                    ptsToUninit (pNew + 81#64) 15 ∗ block pNew 96) ∗
                   sboSrcRep (srcBind + 16#64) ∗
                   ptsToU64 (srcBind + 48#64) .full (srcBind + 16#64) ∗
                   ptsTo (srcBind + 64#64) .full [ph] ∗ allocPost)) ?_
              refine Entails.trans (hFinish 0#64 _) (bupd_mono (sepConj_mono_right _ ?_))
              refine pure_sepConj_intro_left rfl ?_
              exact sepConj_mono_left _ (hPackNew hDst hPNewNeDst)
        | some pOld =>
          dsimp only [stdFuncAssignDstPre, StdFuncHeapAt]
          refine Entails.trans (by sep_perm : _ ⊢
              ⌜dstFunc ≠ 0#64 ∧ dstFunc.toNat + 48 ≤ 2 ^ 64 ∧ pOld ≠ 0#64 ∧ pOld ≠ dstFunc⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hDstNe0, hDst48, hPOldNe0, hPOldNeDst⟩ => ?_
          -- Extract persistent `[oldVt + 40] = oldDestroyDeallocFn` from `ctx`.
          have hSome : oldPtr.isSome = true := by rw [hOld]; rfl
          refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (hVtOldDestroy hSome)) ?_
          -- Open `oldHeapRep pOld` to extract `pOld ≠ ab 0 + 80#64` (and keep `oldHeapRep` intact!).
          refine Entails.trans (by sep_perm : _ ⊢ oldHeapRep pOld ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (hOldOpen pOld hOld)) ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pOld .full oldVt ∗ ptsToUninit (ab 0 + 80#64) 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_disjoint_uninit_ne (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pOld ≠ ab 0 + 80#64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hPOldNeAb80 => ?_
          -- Extract remaining disjointness facts for `swap`.
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit dstFunc 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToUninit_disjoint_ne (by omega) (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜ab 0 + 80#64 ≠ dstFunc⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hAb80NeDst => ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pNew .full vtAddr ∗ ptsToUninit (ab 0 + 80#64) 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_disjoint_uninit_ne (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pNew ≠ ab 0 + 80#64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hPNewNeAb80 => ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pNew .full vtAddr ∗ ptsToUninit dstFunc 32) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_disjoint_uninit_ne (by omega))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pNew ≠ dstFunc⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hPNewNeDst => ?_
          rw [← hAb80Plus32]
          have hSwapPure : ab 0 + 80#64 ≠ dstFunc ∧ pNew ≠ ab 0 + 80#64 ∧ oldPtr.getD 0#64 ≠ dstFunc := by
            rw [hOld]; exact ⟨hAb80NeDst, hPNewNeAb80, hPOldNeDst⟩
          refine Entails.trans (pure_sepConj_intro_left hSwapPure Entails.rfl) ?_
          have hSwapEq : ptsToU64 (dstFunc + 32#64) .full pOld =
              ptsToU64 (dstFunc + 32#64) .full (oldPtr.getD 0#64) := by rw [hOld]; rfl
          rw [hSwapEq]
          -- CALL 4: `swap(ab 0 + 80, dstFunc)`.
          prog_ext_call! (hSwapCall pNew)
          intro rSwap
          dsimp only [swapV4, mkV4GprSpec, matchGprList]
          cases rSwap with
          | cons _ _ => exact pure_sepConj_elim_left False.elim
          | nil =>
            dsimp only [matchGprList]
            have hGetD : oldPtr.getD 0#64 = pOld := by rw [hOld]; rfl
            rw [hGetD, hAb80Plus32]
            -- Step `+0xe4..+0x108`: `pOld ≠ ab 0 + 80`, `pOld ≠ 0`, `w8 = 40`, load `[pOld] = oldVt`, `[oldVt + 40]`.
            prog_steps_block
            have hPOldBeqAb80 : (pOld == ab 0 + 80#64) = false := beq_false_of_ne hPOldNeAb80
            have hPOldBeq0 : (pOld == 0#64) = false := beq_false_of_ne hPOldNe0
            rw [hPOldBeqAb80, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
            prog_steps_block
            rw [hPOldBeq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
            prog_steps_block
            prog_steps_block
            -- Close `ptsToU64 pOld .full oldVt` back into `oldHeapRep pOld` before CALL 5!
            refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 pOld .full oldVt ∗ (ptsToU64 pOld .full oldVt -∗ oldHeapRep pOld)) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
            have hOldDestroyInd : (progArch arm64V4Arch .erased
                (MidProg.add MidProg.empty 3 { fn := stdFuncAssignHeap96Nested_l2, cc := 0 })
                ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext oldDestroyDeallocFn 4 oldDestroyV4 := by
              dsimp only [progArch, ext]
              simp only [hSome, ↓reduceIte]
              exact Or.inl ⟨rfl, rfl, rfl⟩
            -- CALL 5: `oldDestroyDeallocFn(pOld)`.
            prog_ind_call! hOldDestroyInd
            intro rOld
            dsimp only [oldDestroyV4, mkV4GprSpec, matchGprList]
            cases rOld with
            | cons _ _ => exact pure_sepConj_elim_left False.elim
            | nil =>
              dsimp only [matchGprList]
              -- Step `+0x10c..+0x12c`: `tempInner.__f_ = ab 0 + 16 == ab 0 + 16`, setup `blr innerDestroyFn`.
              prog_steps_block
              rw [beq_self_eq_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              refine Entails.trans (by sep_perm : _ ⊢ sboDstRep (ab 0 + 16#64) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (hSboDstToSrc (ab 0 + 16#64))) ?_
              refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (hSboSrcOpen (ab 0 + 16#64)))) ?_
              prog_steps_block
              prog_steps_block
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 (ab 0 + 16#64) .full innerVt ∗
                    (ptsToU64 (ab 0 + 16#64) .full innerVt -∗ sboSrcRep (ab 0 + 16#64))) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
              refine Entails.trans (by sep_perm : _ ⊢
                  (sboSrcRep (ab 0 + 16#64) ∗ (sboSrcRep (ab 0 + 16#64) -∗ sboDstRep (ab 0 + 16#64))) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
              -- CALL 6: `innerDestroyFn(ab 0 + 16)`.
              prog_ind_call! hInnerDestroyInd
              intro rInner
              dsimp only [innerDestroyV4, mkV4GprSpec, matchGprList]
              cases rInner with
              | cons _ _ => exact pure_sepConj_elim_left False.elim
              | nil =>
                dsimp only [matchGprList]
                prog_steps_block
                dsimp only [matchGprList]
                change _ ⊢ |==> ((⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) ∗ _)
                refine Entails.trans (by sep_frame : _ ⊢
                    ptsToUninit (ab 0) 16 ∗ sboPostRep (ab 0 + 16#64) ∗
                    ptsToU64 (ab 0 + 48#64) .full (ab 0 + 16#64) ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                    ptsTo (ab 0 + 64#64) .full [ph] ∗
                    ptsToUninit (ab 0 + 65#64) 15 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗
                    ptsToU64 (ab 0 + 112#64) .full pOld ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
                    ((ptsToUninit dstFunc 32 ∗ ptsToU64 (dstFunc + 32#64) .full pNew ∗
                      ptsToUninit (dstFunc + 40#64) 8 ∗ ptsToU64 pNew .full vtAddr ∗
                      ptsToUninit (pNew + 8#64) 24 ∗ sboDstRep (pNew + 32#64) ∗
                      ptsToU64 (pNew + 64#64) .full (pNew + 32#64) ∗ ptsToUninit (pNew + 72#64) 8 ∗
                      ptsTo (pNew + 80#64) .full [ph] ∗
                      ptsToUninit (pNew + 81#64) 15 ∗ block pNew 96) ∗
                     sboSrcRep (srcBind + 16#64) ∗
                     ptsToU64 (srcBind + 48#64) .full (srcBind + 16#64) ∗
                     ptsTo (srcBind + 64#64) .full [ph] ∗ allocPost)) ?_
                refine Entails.trans (hFinish pOld _) (bupd_mono (sepConj_mono_right _ ?_))
                refine pure_sepConj_intro_left rfl ?_
                exact sepConj_mono_left _ (hPackNew ⟨hDstNe0, hDst48⟩ hPNewNeDst)

/-- Placement-generic `AbiCallOk` proof for `stdFuncAssignHeap96NestedCanonAtom` (`84` insns). -/
public theorem libcxx_stdFunc_assign_heap96_nested_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (oldVt innerVt cloneInplaceFn innerDestroyFn oldDestroyDeallocFn : BitVec 64)
    (oldHeapRep sboSrcRep sboDstRep sboPostRep : BitVec 64 → SepProp)
    (oldPtr : Option (BitVec 64)) (ph : BitVec 8)
    (allocPre allocMid allocAfterOld allocPost : SepProp)
    (newStack swapStack cloneStack oldDestroyStack innerDestroyStack stackNeed : Nat)
    (vtableSym : String := stdFuncNestedVtableSym)
    (swapSym : String := stdFuncSwapSym)
    {atom : CodeAtom}
    (hStack : 192 + Nat.max newStack (Nat.max swapStack
        (Nat.max cloneStack (Nat.max oldDestroyStack innerDestroyStack))) ≤ stackNeed)
    (hMatch : isStdFuncAssignHeap96NestedAtom atom vtableSym swapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeakSwap : pl.isUndefWeakTarget (.sym swapSym true) = false)
    (hSboSrcOpen : ∀ a, sboSrcRep a ⊢ ptsToU64 a .full innerVt ∗ (ptsToU64 a .full innerVt -∗ sboSrcRep a))
    (hSboDstToSrc : ∀ a, sboDstRep a ⊢ sboSrcRep a ∗ (sboSrcRep a -∗ sboDstRep a))
    (hSboReclaim : ∀ a, sboPostRep a ⊢ |==> ptsToUninit a 32)
    (hVtClone : ctx ⊢ ptsToU64 (innerVt + 24#64) .discarded cloneInplaceFn)
    (hVtInnerDestroy : ctx ⊢ ptsToU64 (innerVt + 32#64) .discarded innerDestroyFn)
    (hClone : ctx ⊢ FnSpecAt onExit cloneInplaceFn
      (CallSpec.fn2_void (stackNeed := cloneStack)
        (pre := fun src dst => sboSrcRep src ∗ ptsToUninit dst 32)
        (post := fun src dst => sboSrcRep src ∗ sboDstRep dst)))
    (hNew : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (stdFuncAssignNew96CallSpec block allocPre allocMid newStack))
    (hSwap : ∀ fA : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.symAddr swapSym)
        (stdFuncAssignSwapNonSboCallSpec fA (oldPtr.getD 0#64) swapStack))
    (hEmptyAlloc : oldPtr = none → allocMid ⊢ allocAfterOld)
    (hOldOpen : ∀ pOld, oldPtr = some pOld →
      oldHeapRep pOld ⊢ ptsToU64 pOld .full oldVt ∗ (ptsToU64 pOld .full oldVt -∗ oldHeapRep pOld))
    (hVtOldDestroy : oldPtr.isSome = true →
      ctx ⊢ ptsToU64 (oldVt + 40#64) .discarded oldDestroyDeallocFn)
    (hOldDestroy : oldPtr.isSome = true →
      ctx ⊢ FnSpecAt onExit oldDestroyDeallocFn
        (CallSpec.fn1_void (stackNeed := oldDestroyStack)
          (pre := fun f => oldHeapRep f ∗ allocMid)
          (post := fun _ => allocAfterOld)))
    (hInnerDestroy : ctx ⊢ FnSpecAt onExit innerDestroyFn
      (CallSpec.fn1_void (stackNeed := innerDestroyStack)
        (pre := fun f => sboDstRep f ∗ allocAfterOld)
        (post := fun f => sboPostRep f ∗ allocPost))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncAssignHeap96NestedSpec block (pl.symAddr vtableSym + 16#64)
        oldHeapRep sboSrcRep sboDstRep oldPtr ph allocPre allocPost stackNeed) .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_assign_heap96_nested_fnSpecAt block oldVt innerVt cloneInplaceFn
      innerDestroyFn oldDestroyDeallocFn oldHeapRep sboSrcRep sboDstRep sboPostRep
      oldPtr ph allocPre allocMid allocAfterOld allocPost
      newStack swapStack cloneStack oldDestroyStack innerDestroyStack stackNeed
      vtableSym swapSym hStack hMatch hCode hVen hWeakSwap
      hSboSrcOpen hSboDstToSrc hSboReclaim hVtClone hVtInnerDestroy
      hClone hNew hSwap hEmptyAlloc hOldOpen hVtOldDestroy hOldDestroy hInnerDestroy)

end VerifiedLibraries.Libcxx.StdFunc
