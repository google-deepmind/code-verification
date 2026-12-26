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
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs

import ProofLib.Arm64.V5
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.IPM
import VerifiedLibraries.Libcxx.Generated.StdStableSortMov64Sp3Decomp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortCore

/-!
# ProofLib V5 Proofs for `std::__1::__stable_sort<Movable64Sp3*>`

Placement-generic one-step `FnSpecAt` / `AbiCallOk` theorems for the byte-matched `libc++`
`std::__1::__stable_sort` template over 64-byte movable entries with three `shared_ptr` pairs,
together with the strong-induction mutual-recursion closure combinator tying `__stable_sort`
and `__stable_sort_move` together for arbitrary recursion depth.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMov64Sp3Decomp

private theorem stableSort_liveReloc_in_liveOffsets :
    stdStableSortMov64Sp3CanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stdStableSortMov64Sp3_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          stableSortMov64Sp3LiveOffsets.contains r.offset
        else true
      else true) = true := by decide

private theorem atomLiveVeneersLoaded_of_stdStableSortMov64Sp3 {pl : LinkPlacement} :
    StdStableSortMov64Sp3LiveVeneersLoaded stdStableSortMov64Sp3CanonAtom pl ⊢
      AtomLiveVeneersLoaded stdStableSortMov64Sp3CanonAtom stdStableSortMov64Sp3_hints pl := by
  unfold StdStableSortMov64Sp3LiveVeneersLoaded Mov64Sp3LiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hInLive : r.offset ∈ stableSortMov64Sp3LiveOffsets := by
    have hAll := List.all_eq_true.mp stableSort_liveReloc_in_liveOffsets r hMem
    have hKindBool : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hKind with h | h <;> simp [h]
    rcases hLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
    have hAnyBool : stdStableSortMov64Sp3_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
    simp only [hKindBool, hAnyBool, ↓reduceIte, List.contains_iff_mem] at hAll
    exact hAll
  have hPure : r ∈ stdStableSortMov64Sp3CanonAtom.relocs ∧
      (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ stableSortMov64Sp3LiveOffsets ∧
      pl.veneerAt stdStableSortMov64Sp3CanonAtom.id r.offset = some v :=
    ⟨hMem, hKind, hInLive, hVen⟩
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Entails.trans (sepConj_mono_right _ (pure_intro hPure)) (sepImp_mp _ _)

private theorem stableSort_frame_plus_maxCallee (cmpStack depth : Nat) :
    stdStableSortMov64Sp3_hints.frameSize +
      (if depth = 0 then Nat.max cmpStack 112 else mov64Sp3StableSortStack cmpStack (depth - 1)) =
    mov64Sp3StableSortStack cmpStack depth := by
  have hFs : stdStableSortMov64Sp3_hints.frameSize = 192 := by decide
  rw [hFs]
  cases depth with
  | zero => simp [mov64Sp3StableSortStack]
  | succ d =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mov64Sp3StableSortStack]
    omega

private theorem stableSort_stack_le_maxCallee (cmpStack depth d' : Nat) (hd' : d' < depth) :
    mov64Sp3StableSortStack cmpStack d' ≤
      (if depth = 0 then Nat.max cmpStack 112 else mov64Sp3StableSortStack cmpStack (depth - 1)) := by
  cases depth with
  | zero => omega
  | succ d =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mov64Sp3StableSortStack]
    have : d' ≤ d := by omega
    have : 192 * (d' + 1) ≤ 192 * (d + 1) := Nat.mul_le_mul_left 192 (by omega)
    omega

private theorem stableSort_base_le_maxCallee (cmpStack depth : Nat) :
    Nat.max cmpStack 112 ≤
      (if depth = 0 then Nat.max cmpStack 112 else mov64Sp3StableSortStack cmpStack (depth - 1)) := by
  cases depth with
  | zero => simp
  | succ d =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mov64Sp3StableSortStack]
    omega

private theorem resolveTarget_zero (pl : LinkPlacement) (t : TargetRef) :
    pl.resolveTarget t 0 = pl.targetBase t := by
  simp [LinkPlacement.resolveTarget]

public section

/-- One-step placement-generic `FnSpecAt` for `std::__1::__stable_sort<Movable64Sp3*>`.

    Self-recursive calls (`sym 2`) and mutual calls to `__stable_sort_move` (`sym 4`) consume
    strictly smaller recursion depth (`d < depth`), while the tail call to `__inplace_merge`
    (`sym 3`) runs at the same `depth`. -/
theorem libcxx_std_stable_sort_mov64_sp3_step_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat) (xs : List Movable64Sp3Val)
    {sortAtom : CodeAtom}
    {cmpTgt swapTgt moveTgt mergeTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdStableSortMov64Sp3Atom
      cmpTgt swapTgt moveTgt mergeTgt dtorTgt releaseWeakTgt sortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVen : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.targetBase cmpTgt)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwap : ∀ p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl.targetBase swapTgt)
        (stdIterSwapMov64Sp3Spec .full .full p1 p2 e1 e2))
    (hDtor : ∀ bufPtr countPtr n,
      ctx ⊢ FnSpecAt onExit (pl.targetBase dtorTgt)
        (stdDestructNMov64Sp3Spec bufPtr countPtr .full n))
    (hMerge : ∀ ys1 ys2,
      ctx ⊢ FnSpecAt onExit (pl.targetBase mergeTgt)
        (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2))
    (hSortRec : ∀ d < depth, ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id)
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize ys))
    (hMove : ∀ d < depth, ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.targetBase moveTgt)
        (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id)
      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs) := by
  let pl' := stableSortMov64Sp3Placement pl sortAtom.id
    cmpTgt swapTgt moveTgt mergeTgt dtorTgt releaseWeakTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdStableSortMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdStableSortMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdStableSortMov64Sp3CanonAtom
      stdStableSortMov64Sp3_hints pl' :=
    Entails.trans (Entails.trans hVen (stdStableSortMov64Sp3_liveVeneers_transport hMatch))
      atomLiveVeneersLoaded_of_stdStableSortMov64Sp3
  let maxCalleeStack : Nat :=
    if depth = 0 then Nat.max cmpStack 112 else mov64Sp3StableSortStack cmpStack (depth - 1)
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym = 0 then cmpStack
    else if d.sym = 1 then 112
    else if d.sym = 5 then 48
    else maxCalleeStack
  let tailAllocStack : Arm64AtomCalleeDesc → Nat := fun _ =>
    mov64Sp3InplaceMergeStack cmpStack depth
  have hLower := stdStableSortMov64Sp3_lowerSoundWith_tailAlloc_liveVeneers
    onExit pl' ctx
    (fun ab => stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab)
    maxCalleeStack calleeStack tailAllocStack
    hCode' hVen'
    (by
      intro d _
      have hBase := stableSort_base_le_maxCallee cmpStack depth
      dsimp only [calleeStack, maxCalleeStack]
      split
      · exact Nat.le_trans (Nat.le_max_left cmpStack 112) hBase
      · split
        · exact Nat.le_trans (Nat.le_max_right cmpStack 112) hBase
        · split
          · exact Nat.le_trans (Nat.le_trans (by decide : 48 ≤ 112) (Nat.le_max_right cmpStack 112)) hBase
          · exact Nat.le_refl _)
    (by
      intro d _
      dsimp only [tailAllocStack]
      rw [stableSort_frame_plus_maxCallee]
      exact mov64Sp3InplaceMergeStack_le_stableSortStack cmpStack depth)
    (by
      intro ab desc calleeCc sig spec _ hDesc hCc hSig hCall
      have hDescCases :
          desc = { sym := 0, ccId := 1, target := .sym stdCmpMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv } ∨
          desc = { sym := 1, ccId := 2, target := .sym stdIterSwapMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv } ∨
          desc = { sym := 2, ccId := 0, target := .atom canonStdStableSortMov64Sp3Id 0, addend := 0, stackNeed := 0, flavor := .sysv } ∨
          desc = { sym := 4, ccId := 4, target := .sym stdStableSortMoveMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv } ∨
          desc = { sym := 5, ccId := 5, target := .sym stdDestructNMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv } := by
        have hList : stdStableSortMov64Sp3_hints.callees =
            [{ sym := 0, ccId := 1, target := .sym stdCmpMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv },
             { sym := 1, ccId := 2, target := .sym stdIterSwapMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv },
             { sym := 2, ccId := 0, target := .atom canonStdStableSortMov64Sp3Id 0, addend := 0, stackNeed := 0, flavor := .sysv },
             { sym := 4, ccId := 4, target := .sym stdStableSortMoveMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv },
             { sym := 5, ccId := 5, target := .sym stdDestructNMov64Sp3Sym true, addend := 0, stackNeed := 0, flavor := .sysv }] := by
          decide
        rw [hList] at hDesc
        simpa using hDesc
      rcases hDescCases with rfl | rfl | rfl | rfl | rfl
      · -- `sym 0`: comparator
        have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := by
          have : stdStableSortMov64Sp3_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 2 1 cmpStack .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) cmpStack .sysv =
              some (CallSig.c 2 1 cmpStack .sysv) := rfl
          simp only [calleeStack, ↓reduceIte] at hSig; rw [this] at hSig; exact Option.some.inj hSig.symm
        subst hSigEq
        rcases hCall with ⟨_, _, eA, eB, rfl⟩ | hRest
        · refine ⟨by dsimp only [pl', stableSortMov64Sp3Placement]; simpa using hWeakCmp, ?_⟩
          rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.sym stdCmpMov64Sp3Sym true) = pl.targetBase cmpTgt := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_toCallSpec_movable64Sp3Cmp (Nat.le_refl _) (hCmp eA eB)
        · exfalso; rcases hRest with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · -- `sym 1`: `iter_swap`
        have hCcEq : calleeCc = aapcs64CallConv 2 0 0 0 false := by
          have : stdStableSortMov64Sp3_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 2 0 112 .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) 112 .sysv =
              some (CallSig.c 2 0 112 .sysv) := rfl
          simp only [calleeStack, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hSig
          rw [this] at hSig; exact Option.some.inj hSig.symm
        subst hSigEq
        rcases hCall with ⟨h, _⟩ | ⟨_, _, p1, p2, e1, e2, rfl⟩ | hRest
        · cases h
        · refine ⟨by dsimp only [pl', stableSortMov64Sp3Placement]; simpa using hWeakSwap, ?_⟩
          rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.sym stdIterSwapMov64Sp3Sym true) = pl.targetBase swapTgt := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hSwap p1 p2 e1 e2)
        · exfalso; rcases hRest with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · -- `sym 2`: self-recursive `__stable_sort`
        have hCcEq : calleeCc = aapcs64CallConv 5 0 0 0 false := by
          have : stdStableSortMov64Sp3_ccTable.lookup 0 = some (aapcs64CallConv 5 0 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 5 0 maxCalleeStack .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 5 0 0 0 false) maxCalleeStack .sysv =
              some (CallSig.c 5 0 maxCalleeStack .sysv) := rfl
          simp only [calleeStack, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            show (2 : Nat) ≠ 5 by decide, ↓reduceIte] at hSig
          rw [this] at hSig; exact Option.some.inj hSig.symm
        subst hSigEq
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, d', ys, hd', rfl⟩ | hRest
        · cases h
        · cases h
        · refine ⟨rfl, ?_⟩
          rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.atom canonStdStableSortMov64Sp3Id 0) = pl.atomAddr sortAtom.id := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_ofCallSpecExact rfl
            (stableSort_stack_le_maxCallee cmpStack depth d' hd')
            (hSortRec d' hd' ys)
        · exfalso; rcases hRest with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · -- `sym 4`: `__stable_sort_move`
        have hCcEq : calleeCc = aapcs64CallConv 4 0 0 0 false := by
          have : stdStableSortMov64Sp3_ccTable.lookup 4 = some (aapcs64CallConv 4 0 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 4 0 maxCalleeStack .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 4 0 0 0 false) maxCalleeStack .sysv =
              some (CallSig.c 4 0 maxCalleeStack .sysv) := rfl
          simp only [calleeStack, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
            show (4 : Nat) ≠ 5 by decide, ↓reduceIte] at hSig
          rw [this] at hSig; exact Option.some.inj hSig.symm
        subst hSigEq
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, d', ys, hd', rfl⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · refine ⟨by dsimp only [pl', stableSortMov64Sp3Placement]; simpa using hWeakMove, ?_⟩
          rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.sym stdStableSortMoveMov64Sp3Sym true) = pl.targetBase moveTgt := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_ofCallSpecExact rfl
            (stableSort_stack_le_maxCallee cmpStack depth d' hd')
            (hMove d' hd' ys)
        · cases h
      · -- `sym 5`: `~unique_ptr<T, __destruct_n&>`
        have hCcEq : calleeCc = aapcs64CallConv 1 0 0 0 false := by
          have : stdStableSortMov64Sp3_ccTable.lookup 5 = some (aapcs64CallConv 1 0 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hSigEq : sig = CallSig.c 1 0 48 .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) 48 .sysv =
              some (CallSig.c 1 0 48 .sysv) := rfl
          simp only [calleeStack, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide,
            ↓reduceIte] at hSig
          rw [this] at hSig; exact Option.some.inj hSig.symm
        subst hSigEq
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, bufPtr, countPtr, n, rfl⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · refine ⟨by dsimp only [pl', stableSortMov64Sp3Placement]; simpa using hWeakDtor, ?_⟩
          rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.sym stdDestructNMov64Sp3Sym true) = pl.targetBase dtorTgt := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hDtor bufPtr countPtr n))
    (by
      intro ab desc calleeCc sig spec _ hDesc hCc hSig hCall
      have hDescEq :
          desc = { sym := 3, ccId := 3, target := .sym stdInplaceMergeMov64Sp3Sym true,
                   addend := 0, stackNeed := 0, flavor := .sysv } := by
        have hList : stdStableSortMov64Sp3_hints.tailAllocCallees =
            [{ sym := 3, ccId := 3, target := .sym stdInplaceMergeMov64Sp3Sym true,
               addend := 0, stackNeed := 0, flavor := .sysv }] := by decide
        rw [hList] at hDesc
        simpa using hDesc
      subst hDescEq
      have hCcEq : calleeCc = aapcs64CallConv 7 0 0 0 false := by
        have : stdStableSortMov64Sp3_ccTable.lookup 3 = some (aapcs64CallConv 7 0 0 0 false) := by decide
        rw [this] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      have hSigEq : sig = CallSig.c 7 0 (mov64Sp3InplaceMergeStack cmpStack depth) .sysv := by
        have : callConvToCallSig? (aapcs64CallConv 7 0 0 0 false)
            (mov64Sp3InplaceMergeStack cmpStack depth) .sysv =
            some (CallSig.c 7 0 (mov64Sp3InplaceMergeStack cmpStack depth) .sysv) := rfl
        dsimp only [tailAllocStack] at hSig; rw [this] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, f, l, ys1, ys2, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · cases h
      · refine ⟨by dsimp only [pl', stableSortMov64Sp3Placement]; simpa using hWeakMerge, ?_⟩
        refine ⟨V4CallSpec.ofCallSpecExact 3 7 0
            (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2),
          ?_, ?_, ?_⟩
        · intro args
          dsimp only [tailInplaceMergeV4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
          refine Bridges.matchGprList_elim 7 args _
            (fun a => |==> (allocaRes stdStableSortMov64Sp3_l2.allocas ab ∗
              Bridges.matchGprList 7 a fun xs =>
                (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2).pre
                  (List.map AbiVal.gpr xs)))
            fun argBvs hLen => ?_
          rw [Bridges.matchGprList_map_w64 hLen]
          exact Entails.trans
            (sepConj_mono_left _ (stableSortTailFrame_to_allocaRes ab f l))
            (bupd_frame_r _ _)
        · intro args rets
          exact Entails.refl _
        · rw [resolveTarget_zero]
          have hAddr : pl'.targetBase (.sym stdInplaceMergeMov64Sp3Sym true) = pl.targetBase mergeTgt := by
            dsimp only [pl', stableSortMov64Sp3Placement]; simp
          rw [hAddr]
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMerge ys1 ys2)
      · cases h
      · cases h)
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower
    (spec := V4CallSpec.ofCallSpecExact 0 5 0
      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs))
    (fun args ab _ => wp_stdStableSortMov64Sp3 hord args ab)
  have hEntry : pl'.atomAddr stdStableSortMov64Sp3CanonAtom.id = pl.atomAddr sortAtom.id := by
    change pl'.atomAddr canonStdStableSortMov64Sp3Id = pl.atomAddr sortAtom.id
    dsimp only [pl', stableSortMov64Sp3Placement]; simp
  have hCc : stdStableSortMov64Sp3_cc = aapcs64CallConv 5 0 0 0 false := by decide
  rw [hEntry, hCc] at hOk
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl
    (by rw [stableSort_frame_plus_maxCallee]; exact Nat.le_refl _) hOk

/-- One-step placement-generic `AbiCallOk` for `std::__1::__stable_sort<Movable64Sp3*>`. -/
theorem libcxx_std_stable_sort_mov64_sp3_step_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat) (xs : List Movable64Sp3Val)
    {sortAtom : CodeAtom}
    {cmpTgt swapTgt moveTgt mergeTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdStableSortMov64Sp3Atom
      cmpTgt swapTgt moveTgt mergeTgt dtorTgt releaseWeakTgt sortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVen : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.targetBase cmpTgt)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwap : ∀ p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl.targetBase swapTgt)
        (stdIterSwapMov64Sp3Spec .full .full p1 p2 e1 e2))
    (hDtor : ∀ bufPtr countPtr n,
      ctx ⊢ FnSpecAt onExit (pl.targetBase dtorTgt)
        (stdDestructNMov64Sp3Spec bufPtr countPtr .full n))
    (hMerge : ∀ ys1 ys2,
      ctx ⊢ FnSpecAt onExit (pl.targetBase mergeTgt)
        (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2))
    (hSortRec : ∀ d < depth, ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id)
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize ys))
    (hMove : ∀ d < depth, ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.targetBase moveTgt)
        (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d ys)) :
    AbiCallOk onExit (pl.atomAddr sortAtom.id) ctx
      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_stable_sort_mov64_sp3_step_fnSpecAt hord valid cmpMem cmpStack depth buffSize xs
      hMatch hCode hVen hWeakCmp hWeakSwap hWeakMove hWeakMerge hWeakDtor
      hCmp hSwap hDtor hMerge hSortRec hMove)

/-- Mutual strong-induction closure tying the one-step theorems for `std::__1::__stable_sort`
    and `std::__1::__stable_sort_move` together for every recursion depth `depth : Nat`. -/
theorem libcxx_std_stable_sort_mov64_sp3_mutual_fnSpecAt
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack buffSize : Nat) (sortAddr moveAddr : BitVec 64)
    (hSortStep : ∀ depth,
      (∀ d < depth, ∀ ys,
        ctx ⊢ FnSpecAt onExit sortAddr
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize ys)) →
      (∀ d < depth, ∀ ys,
        ctx ⊢ FnSpecAt onExit moveAddr
          (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d ys)) →
      ∀ xs,
        ctx ⊢ FnSpecAt onExit sortAddr
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs))
    (hMoveStep : ∀ depth,
      (∀ d < depth, ∀ ys,
        ctx ⊢ FnSpecAt onExit sortAddr
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize ys)) →
      ∀ xs,
        ctx ⊢ FnSpecAt onExit moveAddr
          (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs)) :
    ∀ depth,
      (∀ xs,
        ctx ⊢ FnSpecAt onExit sortAddr
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs)) ∧
      (∀ xs,
        ctx ⊢ FnSpecAt onExit moveAddr
          (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs)) := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    exact ⟨hSortStep depth (fun d hd => (ih d hd).1) (fun d hd => (ih d hd).2),
           hMoveStep depth (fun d hd => (ih d hd).1)⟩

end

end VerifiedLibraries.Libcxx.Sort
