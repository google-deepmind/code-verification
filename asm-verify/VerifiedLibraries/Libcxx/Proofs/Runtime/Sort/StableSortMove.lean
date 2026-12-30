/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMoveCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMoveSmall
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMoveMerge

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp

/-! ## 1. Decomp Metadata & Live-Veneer Bridge -/

private theorem stableSortMove_cc_eq :
    stdStableSortMoveMov64Sp3_cc = aapcs64CallConv 4 0 0 0 false := by decide

private theorem stableSortMove_frameSize :
    stdStableSortMoveMov64Sp3_hints.frameSize = 112 := by decide

private theorem stableSortMove_allocas_eq :
    stdStableSortMoveMov64Sp3_l2.allocas = [{ size := 32, align := 16 }] := by decide

private theorem stableSortMove_ccTable_0 :
    stdStableSortMoveMov64Sp3_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by decide

private theorem stableSortMove_ccTable_1 :
    stdStableSortMoveMov64Sp3_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide

private theorem stableSortMove_ccTable_2 :
    stdStableSortMoveMov64Sp3_ccTable.lookup 2 = some (aapcs64CallConv 5 0 0 0 false) := by decide

private theorem stableSortMove_ccTable_3 :
    stdStableSortMoveMov64Sp3_ccTable.lookup 3 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem stableSortMove_hints_callees_ok :
    stdStableSortMoveMov64Sp3_hints.callees.all (fun d =>
      (d.sym == 0 && d.ccId == 1 && d.target == .sym stdCmpMov64Sp3Sym true &&
        d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 1 && d.ccId == 2 && d.target == .sym stdStableSortMov64Sp3Sym true &&
        d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 2 && d.ccId == 3 && d.target == .sym stdDestructNMov64Sp3Sym true &&
        d.addend == 0 && d.flavor == .sysv)) = true := by
  decide

private theorem stableSortMove_liveOffsets_cover :
    stdStableSortMoveMov64Sp3CanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stdStableSortMoveMov64Sp3_hints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then stableSortMoveMov64Sp3LiveOffsets.contains r.offset
        else true
      else true) = true := by
  decide

private theorem atomLiveVeneersLoaded_of_stableSortMove {pl' : LinkPlacement} :
    StdStableSortMoveMov64Sp3LiveVeneersLoaded stdStableSortMoveMov64Sp3CanonAtom pl' ⊢
      AtomLiveVeneersLoaded stdStableSortMoveMov64Sp3CanonAtom
        stdStableSortMoveMov64Sp3_hints pl' := by
  unfold StdStableSortMoveMov64Sp3LiveVeneersLoaded Mov64Sp3LiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hChk := List.all_eq_true.mp stableSortMove_liveOffsets_cover r hMem
  have hKindB : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with hk | hk <;> simp [hk]
  have hAnyB : stdStableSortMoveMov64Sp3_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
  simp only [hKindB, hAnyB, ↓reduceIte, List.contains_iff_mem] at hChk
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro (φ := r ∈ stdStableSortMoveMov64Sp3CanonAtom.relocs ∧
        (r.kind = .call26 ∨ r.kind = .jump26) ∧
        r.offset ∈ stableSortMoveMov64Sp3LiveOffsets ∧
        pl'.veneerAt stdStableSortMoveMov64Sp3CanonAtom.id r.offset = some v)
        ⟨hMem, hKind, hChk, hVen⟩)) ?_
  exact sepImp_elim (Entails.refl _)

private theorem bv64_slt_8_ofNat {n : Nat} (hn : n < 2 ^ 56) :
    BitVec.slt 8#64 (BitVec.ofNat 64 n) = decide (8 < n) := by
  have h8 : (8#64 : BitVec 64).toInt = 8 := by decide
  have hn' : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htoNat : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [htoNat]
    simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]
  simp only [BitVec.slt, h8, hn']
  by_cases h : 8 < n
  · simp only [h, decide_true, decide_eq_true_eq]; omega
  · simp only [h, decide_false, decide_eq_false_iff_not]; omega

/-! ## 2. Entry Dispatcher (`blk 0 -> 1 -> 2 -> 6 -> 7`) -/

private theorem stableSortMove_body_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {xs : List Movable64Sp3Val}
    (first last lenArg buff : BitVec 64)
    (hLast : last = first + BitVec.ofNat 64 (64 * xs.length))
    (hLenArg : lenArg = BitVec.ofNat 64 xs.length)
    (hBound : xs.length < 2 ^ 56)
    (hDepth : xs.length ≤ 2 ^ depth)
    (hBuff : 0 < xs.length → 0 < buff.toNat ∧ buff.toNat + 64 * xs.length ≤ 2 ^ 64)
    (hVal : ∀ x ∈ xs, valid x) :
    Movable64Sp3Array first xs ∗ ptsToUninit buff (64 * xs.length) ∗ cmpMem ⊢
      wpProgCall arm64V4Arch .erased stableSortMoveProg
        (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [.int .w64 first, .int .w64 last, .int .w64 lenArg, .int .w64 buff]
        (fun rets => matchGprList 0 rets fun _ =>
          Movable64Sp3MovedArray first xs.length ∗
          Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem) := by
  subst hLast hLenArg
  prog_inline
  intro ab _
  have hAlloc : midAllocaRes arm64V4Arch.logic stdStableSortMoveMov64Sp3_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := by
    rw [midAllocaRes_arm64_eq, stableSortMove_allocas_eq, allocaRes_singleton]
  change (Movable64Sp3Array first xs ∗ ptsToUninit buff (64 * xs.length) ∗ cmpMem) ∗
      midAllocaRes arm64V4Arch.logic stdStableSortMoveMov64Sp3_l2.allocas ab ⊢
    wpFnTerm (progArch arm64V4Arch .erased stableSortMoveProg
      (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
      stdStableSortMoveMov64Sp3_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdStableSortMoveMov64Sp3_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          Movable64Sp3MovedArray first xs.length ∗
          Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdStableSortMoveMov64Sp3_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          Movable64Sp3MovedArray first xs.length ∗
          Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem))
      (fun o _ => onExit o)
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (64 * xs.length)),
       .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 buff]
  rw [hAlloc]
  refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first xs ∗
      ptsToUninit buff (64 * xs.length) ∗ cmpMem)) ?_
  refine pure_sepConj_elim_left fun hAb => ?_
  let Q : SepProp :=
    (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ∗
    (Movable64Sp3MovedArray first xs.length ∗
      Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem)
  have hPost :
      (fun rets => |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ∗
        matchGprList 0 rets fun _ =>
          Movable64Sp3MovedArray first xs.length ∗
          Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem)) [] = (|==> Q) := rfl
  have hClose :
      ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first xs.length ∗
      Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem ⊢ |==> Q := by
    refine Entails.trans ?_ (bupd_intro Q)
    dsimp only [Q]
    refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
      (ptsToUninit (ab 0) 32 ∗ emp) ∗
      (Movable64Sp3MovedArray first xs.length ∗
        Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem)) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hAb (Entails.refl _))
  prog_steps_block
  cases xs with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    refine Entails.trans ?_ hClose
    simp only [List.length_nil, mov64Sp3Array_nil, ptsToUninit_zero, stableSort_nil,
      mov64Sp3MovedArray_zero]
    exact Entails.of_eq (by sep_perm)
  | cons e0 tl0 =>
    cases tl0 with
    | nil =>
      -- `xs = [e0]`: `len = 1` -> `blk 0 -> 1 -> 2 -> 3`
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at *
      have hNe0 : (BitVec.ofNat 64 1 == 0#64) = false := by decide
      rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      refine Entails.trans (Entails.of_eq (Q :=
          Movable64Sp3At first e0 ∗ ptsToUninit buff 64 ∗
          (ptsToUninit (ab 0) 32 ∗ cmpMem)) ?_) ?_
      · rw [mov64Sp3Array_singleton]; sep_perm
      refine Entails.trans ?_ (blk3_ok first buff e0)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      rw [hPost]
      refine Entails.trans ?_ hClose
      have hM1 := mov64Sp3MovedArray_of_single first e0.movedFrom
        (mov64Sp3Val_movedFrom_isMovedFrom e0)
      rw [stableSort_singleton, mov64Sp3Array_singleton]
      refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
        Movable64Sp3At first e0.movedFrom ∗
        (ptsToUninit (ab 0) 32 ∗ Movable64Sp3At buff e0 ∗ cmpMem)) ?_
      refine Entails.trans (sepConj_mono_left _ hM1) ?_
      exact Entails.of_eq (by sep_perm)
    | cons e1 tl1 =>
      cases tl1 with
      | nil =>
        -- `xs = [e0, e1]`: `len = 2` -> `blk 0 -> 1 -> 4`
        simp only [List.length_cons, List.length_nil] at *
        have hNe0 : (BitVec.ofNat 64 2 == 0#64) = false := by decide
        rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hPre2 :
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first [e0, e1] ∗
            ptsToUninit buff (64 * (0 + 1 + 1)) ∗ cmpMem =
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3At first e0 ∗ Movable64Sp3At (first + 64#64) e1 ∗
            ptsToUninit buff 64 ∗ ptsToUninit (buff + 64#64) 64 ∗ cmpMem ∗ emp := by
          rw [mov64Sp3Array_cons, mov64Sp3Array_singleton,
              show 64 * (0 + 1 + 1) = 64 * (1 + 1) by omega,
              ptsToUninit_mov64Sp3_succ buff 1 (by omega)]
          simp only [Nat.mul_one]; sep_perm
        refine Entails.trans (Entails.of_eq hPre2) ?_
        refine Entails.trans ?_ (blk4_ok hPost first buff e0 e1
          (hVal e0 (by simp)) (hVal e1 (by simp)))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
        refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
          ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (0 + 1 + 1) ∗
          Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem) hClose
      | cons e2 rest =>
        -- `3 ≤ (e0 :: e1 :: e2 :: rest).length`
        have hLenGe3 : 3 ≤ (e0 :: e1 :: e2 :: rest).length := by simp
        have hNe0 : (BitVec.ofNat 64 (e0 :: e1 :: e2 :: rest).length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; bv_omega
        have hNe2 : (BitVec.ofNat 64 (e0 :: e1 :: e2 :: rest).length == 2#64) = false := by
          rw [beq_eq_false_iff_ne]; bv_omega
        have hNe1 : (BitVec.ofNat 64 (e0 :: e1 :: e2 :: rest).length != 1#64) = true := by
          simp only [bne_iff_ne]; bv_omega
        rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        rw [hNe2]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        rw [hNe1]; simp only [↓reduceIte]; prog_steps_block
        rw [bv64_slt_8_ofNat hBound]
        by_cases hGt8 : 8 < (e0 :: e1 :: e2 :: rest).length
        · -- `len > 8` -> `blk 33` (`__stable_sort` halves + `__merge_move_construct`)
          simp only [hGt8, decide_true, ↓reduceIte]
          refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first (e0 :: e1 :: e2 :: rest) ∗
            ptsToUninit buff (64 * (e0 :: e1 :: e2 :: rest).length) ∗ cmpMem ∗ emp) ?_
          refine Entails.trans ?_ (blk33_ok hPost hord first buff (e0 :: e1 :: e2 :: rest)
            hGt8 hBound hDepth (hBuff (by omega)) hVal)
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepImp_intro ?_))))
          refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (e0 :: e1 :: e2 :: rest).length ∗
            Movable64Sp3Array buff (stableSort lt (e0 :: e1 :: e2 :: rest)) ∗ cmpMem) hClose
        · -- `3 ≤ len ≤ 8` -> `blk 7 -> 8` (insertion-sort-move)
          simp only [hGt8, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hFirstNeLast :
              (first == first + BitVec.ofNat 64 (64 * (e0 :: e1 :: e2 :: rest).length)) = false := by
            have h0 : first = first + BitVec.ofNat 64 (64 * 0) := by bv_omega
            conv => lhs; arg 1; rw [h0]
            rw [bv64_add_64_mul_eq_iff (by omega) hBound]; simp
          rw [hFirstNeLast]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first (e0 :: e1 :: e2 :: rest) ∗
            ptsToUninit buff (64 * (e0 :: e1 :: e2 :: rest).length) ∗ cmpMem ∗ emp) ?_
          refine Entails.trans ?_ (blk8_ok hPost hord first buff e0 e1 (e2 :: rest) hBound hVal)
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepImp_intro ?_))))
          refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (e0 :: e1 :: e2 :: rest).length ∗
            Movable64Sp3Array buff (stableSort lt (e0 :: e1 :: e2 :: rest)) ∗ cmpMem) hClose

/-! ## 3. Placement-Generic `FnSpecAt` & `AbiCallOk` Exports -/

public section

/-- Placement-generic `FnSpecAt` step theorem for `std::__1::__stable_sort_move` on `Movable64Sp3`:
    given comparator, null-guard destructor, and recursive `std::__1::__stable_sort` specs at all
    strictly smaller depths `d < depth`, proves `stdStableSortMoveMov64Sp3Spec` at `depth`. -/
theorem libcxx_std_stable_sort_move_mov64_sp3_step_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (depth : Nat)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool) (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat)
    (xs : List Movable64Sp3Val)
    {moveAtom : CodeAtom} {cmpTgt sortTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakTgt moveAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVen : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB : Movable64Sp3Val,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hDtor : ctx ⊢ FnSpecAt onExit (pl.resolveTarget dtorTgt 0)
      (stdDestructNMov64Sp3Spec 0#64 0#64 .full 0))
    (hSort : ∀ (d : Nat), d < depth → ∀ (buffSize' : Nat) (ys : List Movable64Sp3Val),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget sortTgt 0)
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize' ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr moveAtom.id)
      (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs) := by
  let pl' := stableSortMoveMov64Sp3Placement pl moveAtom.id cmpTgt sortTgt dtorTgt releaseWeakTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdStableSortMoveMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdStableSortMoveMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdStableSortMoveMov64Sp3CanonAtom
      stdStableSortMoveMov64Sp3_hints pl' :=
    Entails.trans hVen
      (Entails.trans (stdStableSortMoveMov64Sp3_liveVeneers_transport hMatch)
        atomLiveVeneersLoaded_of_stableSortMove)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.resolveTarget cmpTgt 0
    else if s == 1 then pl.resolveTarget sortTgt 0
    else if s == 2 then pl.resolveTarget dtorTgt 0
    else pl.atomAddr moveAtom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then cmpStack
    else if s == 1 then stableSortMoveMaxCalleeStack cmpStack depth
    else if s == 2 then 48
    else 112 + stableSortMoveMaxCalleeStack cmpStack depth
  let ext : Arm64EnvCtx := stableSortMoveExt symAddr lt valid cmpMem cmpStack depth
  have hExt0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty symAddr stdStableSortMoveMov64Sp3_ccTable) stackOf .sysv :=
    arm64ExtSound_empty symAddr stdStableSortMoveMov64Sp3_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty symAddr stdStableSortMoveMov64Sp3_ccTable).withCallFam 0 1
        (fun (p : Movable64Sp3Val × Movable64Sp3Val) =>
          movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack p.1 p.2)) stackOf .sysv := by
    refine arm64ExtSound_withCallFam_callSpec
      (specFam := fun (p : Movable64Sp3Val × Movable64Sp3Val) =>
        movable64Sp3CmpSpec lt valid cmpMem cmpStack p.1 p.2)
      (sn := fun _ => cmpStack) hExt0 stableSortMove_ccTable_1
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun p => hCmp p.1 p.2)
  have hExt2 : Arm64ExtSound onExit ctx
      (((Arm64EnvCtx.empty symAddr stdStableSortMoveMov64Sp3_ccTable).withCallFam 0 1
        (fun (p : Movable64Sp3Val × Movable64Sp3Val) =>
          movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack p.1 p.2)).withCallFam 1 2
        (fun (p : { d : Nat // d < depth } × Nat × List Movable64Sp3Val) =>
          V4CallSpec.ofCallSpecExact 2 5 0
            (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack p.1.val p.2.1 p.2.2)))
      stackOf .sysv := by
    refine arm64ExtSound_withCallFam_callSpec
      (specFam := fun (p : { d : Nat // d < depth } × Nat × List Movable64Sp3Val) =>
        stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack p.1.val p.2.1 p.2.2)
      (sn := fun p => mov64Sp3StableSortStack cmpStack p.1.val)
      hExt1 stableSortMove_ccTable_2 (fun _ => rfl)
      (fun p => sortStack_le_stableSortMoveMaxCalleeStack cmpStack depth p.1.val p.1.property)
      (fun p => hSort p.1.val p.1.property p.2.1 p.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCall_callSpec
      (spec := stdDestructNMov64Sp3Spec 0#64 0#64 .full 0)
      (sn := 48) hExt2 stableSortMove_ccTable_3 rfl (Nat.le_refl _) hDtor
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
        (aapcs64CallConv 4 0 0 0 false) (stackOf 3) .sysv stdStableSortMoveMov64Sp3_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := stdStableSortMoveMov64Sp3_lowerSoundWith_liveVeneers
      onExit pl' ctx envCtx (stableSortMoveMaxCalleeStack cmpStack depth)
      (fun d => stackOf d.sym) hCode' hVen'
      (by
        intro d hdMem
        have hOk := List.all_eq_true.mp stableSortMove_hints_callees_ok d hdMem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hOk
        rcases hOk with (⟨⟨⟨⟨hSym, _⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨hSym, _⟩, _⟩, _⟩, _⟩) |
            ⟨⟨⟨⟨hSym, _⟩, _⟩, _⟩, _⟩
        · rw [hSym]; exact cmpStack_le_stableSortMoveMaxCalleeStack cmpStack depth
        · rw [hSym]; exact Nat.le_refl _
        · rw [hSym]; exact dtorStack_le_stableSortMoveMaxCalleeStack cmpStack depth)
      (by
        intro desc calleeCc sig spec hdMem hLk hSig hCall
        have hOk := List.all_eq_true.mp stableSortMove_hints_callees_ok desc hdMem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hOk
        rcases hOk with (⟨⟨⟨⟨hSym, hCc⟩, hTgt⟩, hAdd⟩, hFlav⟩ |
            ⟨⟨⟨⟨hSym, hCc⟩, hTgt⟩, hAdd⟩, hFlav⟩) |
            ⟨⟨⟨⟨hSym, hCc⟩, hTgt⟩, hAdd⟩, hFlav⟩
        · have hFlavEq : desc.flavor = .sysv := by
            cases hF : desc.flavor <;> first | rfl | (rw [hF] at hFlav; exact absurd hFlav (by decide))
          rw [hTgt, hAdd]
          refine ⟨?_, ?_⟩
          · dsimp only [pl', stableSortMoveMov64Sp3Placement]
            rw [mov64Sp3Placement_isUndefWeak_cmp]; exact hWeakCmp
          · have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk
              (by simpa [hFlavEq] using hSig) hCall
            have hAddr : pl'.resolveTarget (.sym stdCmpMov64Sp3Sym true) 0 = ext.symAddr desc.sym := by
              rw [hSym, LinkPlacement.resolveTarget_sym_zero]
              dsimp only [pl', stableSortMoveMov64Sp3Placement, ext, stableSortMoveExt, symAddr]
              simp only [mov64Sp3Placement_symAddr_cmp, Arm64EnvCtx.withCall_symAddr,
                Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, LinkPlacement.resolveTarget_zero]
              rfl
            rw [hAddr]; exact hSpec
        · have hFlavEq : desc.flavor = .sysv := by
            cases hF : desc.flavor <;> first | rfl | (rw [hF] at hFlav; exact absurd hFlav (by decide))
          rw [hTgt, hAdd]
          refine ⟨?_, ?_⟩
          · dsimp only [pl', stableSortMoveMov64Sp3Placement]
            rw [mov64Sp3Placement_isUndefWeak_stableSort]; exact hWeakSort
          · have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk
              (by simpa [hFlavEq] using hSig) hCall
            have hAddr : pl'.resolveTarget (.sym stdStableSortMov64Sp3Sym true) 0 =
                ext.symAddr desc.sym := by
              rw [hSym, LinkPlacement.resolveTarget_sym_zero]
              dsimp only [pl', stableSortMoveMov64Sp3Placement, ext, stableSortMoveExt, symAddr]
              simp only [mov64Sp3Placement_symAddr_stableSort, Arm64EnvCtx.withCall_symAddr,
                Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, LinkPlacement.resolveTarget_zero]
              rfl
            rw [hAddr]; exact hSpec
        · have hFlavEq : desc.flavor = .sysv := by
            cases hF : desc.flavor <;> first | rfl | (rw [hF] at hFlav; exact absurd hFlav (by decide))
          rw [hTgt, hAdd]
          refine ⟨?_, ?_⟩
          · dsimp only [pl', stableSortMoveMov64Sp3Placement]
            rw [mov64Sp3Placement_isUndefWeak_destructN]; exact hWeakDtor
          · have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk
              (by simpa [hFlavEq] using hSig) hCall
            have hAddr : pl'.resolveTarget (.sym stdDestructNMov64Sp3Sym true) 0 =
                ext.symAddr desc.sym := by
              rw [hSym, LinkPlacement.resolveTarget_sym_zero]
              dsimp only [pl', stableSortMoveMov64Sp3Placement, ext, stableSortMoveExt, symAddr]
              simp only [mov64Sp3Placement_symAddr_destructN, Arm64EnvCtx.withCall_symAddr,
                Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, LinkPlacement.resolveTarget_zero]
              rfl
            rw [hAddr]; exact hSpec)
    have hEntry : pl'.atomAddr stdStableSortMoveMov64Sp3CanonAtom.id = ext.symAddr 3 := by
      have hId : stdStableSortMoveMov64Sp3CanonAtom.id = canonStdStableSortMoveMov64Sp3Id := rfl
      rw [hId]
      dsimp only [pl', stableSortMoveMov64Sp3Placement, ext, stableSortMoveExt, symAddr]
      rw [mov64Sp3Placement_atomAddr_self]
      rfl
    have hSn : stdStableSortMoveMov64Sp3_hints.frameSize +
        stableSortMoveMaxCalleeStack cmpStack depth = stackOf 3 := by
      rw [stableSortMove_frameSize]; rfl
    simpa [hEntry, stableSortMove_cc_eq, hSn] using hLo.forget
  have hMain := fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 0)
    (sn := mov64Sp3StableSortStack cmpStack depth)
    (fn := stdStableSortMoveMov64Sp3_l2)
    (spec := stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs)
    hExt stableSortMove_ccTable_0 rfl
    (stableSortMoveMaxCalleeStack_fits cmpStack depth) hLower ?_
  · have hSym3 : ext.symAddr 3 = pl.atomAddr moveAtom.id := rfl
    rwa [hSym3] at hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdStableSortMoveMov64Sp3Spec,
      CallSpec.fn4_void]
    refine matchGprList_elim 4 args _
      (fun a =>
        wpProgCall arm64V4Arch .erased stableSortMoveProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) 3 0 a
          (fun rets => matchGprList 4 a fun xs_1 => matchGprList 0 rets fun _ =>
            Movable64Sp3MovedArray (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) xs.length ∗
            Movable64Sp3Array (CallSpec.a64 (xs_1.map AbiVal.gpr) 3) (stableSort lt xs) ∗
            cmpMem))
      fun args4 hLen => ?_
    rcases args4 with _ | ⟨first, _ | ⟨last, _ | ⟨lenArg, _ | ⟨buff, _ | _⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hLen <;> try omega
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    refine pure_sepConj_elim_left fun ⟨hLast, hLenArg, hBound, hDepth, hBuff, hVal⟩ => ?_
    exact stableSortMove_body_wp hord first last lenArg buff hLast hLenArg hBound hDepth hBuff hVal

/-- Placement-generic `AbiCallOk` step theorem for `std::__1::__stable_sort_move` on
    `Movable64Sp3`. -/
theorem libcxx_std_stable_sort_move_mov64_sp3_step_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (depth : Nat)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool) (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat)
    (xs : List Movable64Sp3Val)
    {moveAtom : CodeAtom} {cmpTgt sortTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakTgt moveAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVen : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB : Movable64Sp3Val,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hDtor : ctx ⊢ FnSpecAt onExit (pl.resolveTarget dtorTgt 0)
      (stdDestructNMov64Sp3Spec 0#64 0#64 .full 0))
    (hSort : ∀ (d : Nat), d < depth → ∀ (buffSize' : Nat) (ys : List Movable64Sp3Val),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget sortTgt 0)
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize' ys)) :
    AbiCallOk onExit (pl.atomAddr moveAtom.id) ctx
      (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_stable_sort_move_mov64_sp3_step_fnSpecAt depth lt hord valid cmpMem cmpStack xs
      hMatch hCode hVen hWeakCmp hWeakSort hWeakDtor hCmp hDtor hSort)

end

end VerifiedLibraries.Libcxx.Sort
