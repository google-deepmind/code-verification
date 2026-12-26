/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU64Small
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU64Part
import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp
import VerifiedLibraries.RustStd.Proofs.CcTable

/-!
# ProofLib V5 Outer Wrapper for Rust 1.98.1 `stable::quicksort::quicksort<u64 / usize>`

Composes `DriftQuicksortU64Small` (small slices `len ≤ 32`) and `DriftQuicksortU64Part`
(partition step + recursive right-subslice call + tail loop) into:

- **Part A (`small`, `len ≤ 32`)**: breaks the `drift::sort ↔ quicksort` mutual recursion cycle,
  requiring only `sort8_stable<u64>` and `driftQuicksortSmallU64StackNeed = 128` bytes of stack.
- **Part B (full self-recursive)**: depth-indexed `Arm64ProgLinkedDepth` + `wpProgCallN` proof
  over `driftQuicksortU64_l2` with `median3_rec<u64>`, `sort8_stable<u64>`, `memcpy`, and eager
  `drift::sort<u64>` fallback.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AsmCore AsmCore.Process Arm64 AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.Pure
  AtomSep.ObjLink Pure.Driftsort
  ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
  VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp

/-! ## 1. Shared Arithmetic, Stack-Alloca, and Lowering Helpers -/

private theorem driftsortMedian3Depth_mono : ∀ {n m : Nat}, n ≤ m →
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hle
    unfold driftsortMedian3Depth
    dsimp only
    split
    · split <;> omega
    · split
      · omega
      · have hdiv : n / 8 ≤ m / 8 := Nat.div_le_div_right hle
        have hlt : m / 8 < m := by omega
        have := ih (m / 8) hlt hdiv
        omega

private theorem median3StackNeed_le_of_le {n m : Nat} (hle : n ≤ m) :
    median3StackNeed n ≤ median3StackNeed m := by
  simp only [median3StackNeed]
  have := driftsortMedian3Depth_mono hle
  omega

private theorem bv64_add24_ne_zero {a : BitVec 64} (h : a.toNat + 32 ≤ 2 ^ 64) :
    a + 24#64 ≠ 0#64 := by
  intro hEq
  have hNat : (a + 24#64).toNat = (0#64).toNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  omega

private theorem split_ab0_32 (a : BitVec 64) :
    ptsToUninit a 32 ⊢
      ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗
      ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8 := by
  have h1 : ptsToUninit a 32 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 24 :=
    ptsToUninit_split_ent a 8 32 (by omega) (by omega)
  have h2 : ptsToUninit (a + 8#64) 24 ⊢
      ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 16 := by
    have h := ptsToUninit_split_ent (a + 8#64) 8 24 (by omega) (by omega)
    have hAdd : (a + 8#64) + BitVec.ofNat 64 8 = a + 16#64 := by bv_omega
    rw [hAdd] at h; exact h
  have h3 : ptsToUninit (a + 16#64) 16 ⊢
      ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8 := by
    have h := ptsToUninit_split_ent (a + 16#64) 8 16 (by omega) (by omega)
    have hAdd : (a + 16#64) + BitVec.ofNat 64 8 = a + 24#64 := by bv_omega
    rw [hAdd] at h; exact h
  refine Entails.trans h1 (Entails.trans (sepConj_mono_right _ h2) ?_)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ h3)) (by sep_perm)

private theorem reclaim_ab0_32 (a cmpPtr scLenBv : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full cmpPtr ∗
      ptsToU64 (a + 16#64) .full scLenBv ∗ ptsToUninit (a + 24#64) 8) ⊢
      |==> ptsToUninit a 32 := by
  have hU1 : ptsToU64 (a + 8#64) .full cmpPtr ⊢ |==> ptsToUninit (a + 8#64) 8 :=
    AtomSep.ptsToU64_to_uninit (a + 8#64) cmpPtr
  have hU2 : ptsToU64 (a + 16#64) .full scLenBv ⊢ |==> ptsToUninit (a + 16#64) 8 :=
    AtomSep.ptsToU64_to_uninit (a + 16#64) scLenBv
  have hPair : (ptsToU64 (a + 8#64) .full cmpPtr ∗ ptsToU64 (a + 16#64) .full scLenBv) ⊢
      |==> (ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) :=
    ProofLib.Arm64.V5.bupd_pair hU1 hU2
  have hMid :
      (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full cmpPtr ∗
        ptsToU64 (a + 16#64) .full scLenBv ∗ ptsToUninit (a + 24#64) 8) ⊢
      |==> (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗
        ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8) := by
    refine Entails.trans
      (by sep_perm : (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full cmpPtr ∗
          ptsToU64 (a + 16#64) .full scLenBv ∗ ptsToUninit (a + 24#64) 8) ⊢
        (ptsToU64 (a + 8#64) .full cmpPtr ∗ ptsToU64 (a + 16#64) .full scLenBv) ∗
          (ptsToUninit a 8 ∗ ptsToUninit (a + 24#64) 8)) ?_
    refine Entails.trans (sepConj_mono_left _ hPair) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact bupd_mono (by sep_perm)
  refine Entails.trans hMid (bupd_mono ?_)
  have m3 : (ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8) ⊢
      ptsToUninit (a + 16#64) 16 := by
    have h := ptsToUninit_merge_ent (a + 16#64) 8 16 (by omega) (by omega)
    have hAdd : (a + 16#64) + BitVec.ofNat 64 8 = a + 24#64 := by bv_omega
    rw [hAdd] at h; exact h
  have m2 : (ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 16) ⊢
      ptsToUninit (a + 8#64) 24 := by
    have h := ptsToUninit_merge_ent (a + 8#64) 8 24 (by omega) (by omega)
    have hAdd : (a + 8#64) + BitVec.ofNat 64 8 = a + 16#64 := by bv_omega
    rw [hAdd] at h; exact h
  have m1 : (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 24) ⊢ ptsToUninit a 32 :=
    ptsToUninit_merge_ent a 8 32 (by omega) (by omega)
  refine Entails.trans (by sep_perm : (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗
      ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8) ⊢
    ptsToUninit a 8 ∗ (ptsToUninit (a + 8#64) 8 ∗
      (ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8))) ?_
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ m3))
    (Entails.trans (sepConj_mono_right _ m2) m1)

private theorem reclaim_midAlloca_32 (ab : AllocaId → BitVec 64) (cmpPtr scLenBv : BitVec 64)
    (hBound : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
      ptsToU64 (ab 0 + 16#64) .full scLenBv ∗ ptsToUninit (ab 0 + 24#64) 8) ⊢
      |==> midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab := by
  refine Entails.trans (reclaim_ab0_32 (ab 0) cmpPtr scLenBv) (bupd_mono ?_)
  change ptsToUninit (ab 0) 32 ⊢
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp
  refine pure_sepConj_intro_left hBound ?_
  exact Entails.of_eq (sepConj_emp _).symm

private theorem driftQuicksortU64_l2_refines :
    FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      driftQuicksortU64_l2 driftQuicksortU64_l1 :=
  L2.checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
    driftQuicksortU64_l1 driftQuicksortU64_l2 (L2.L2Hints.canonical .erased)
    (L2.rodataCtxOk_nil _ _) (L2.rawTableConsistent_empty _) driftQuicksortU64_cert2

private theorem driftQuicksortU64_lowerSound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU64CanonAtom pl)
    (hStackLe : ∀ d ∈ driftQuicksortU64_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ driftQuicksortU64_hints.callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU64CanonAtom.id)
      ctx envCtx cc7_0 (128 + maxCalleeStack) .sysv driftQuicksortU64_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls
    onExit driftQuicksortU64CanonAtom pl ctx rustStdCallConvTable cc7_0
    driftQuicksortU64_hints driftQuicksortU64_l1 envCtx maxCalleeStack calleeStack
    (by decide)
    (fun l hl => by simp only [cc7_0, aapcs64CallConv, mkArm64CallConv]; exact hl)
    (by decide +kernel) hCode hVen driftQuicksortU64_cert1 hStackLe hCalls
  have hL2 := hL1.of_refines (by rfl) (affine_elim ctx) driftQuicksortU64_l2_refines
  exact hL2.forget

private theorem driftQuicksortU64_callees_meta :
    ∀ d ∈ driftQuicksortU64_hints.callees,
      d.flavor = .sysv ∧ d.addend = 0 ∧
      ((d.sym = 0 ∧ d.target = .sym driftSymQuicksort false) ∨
       (d.sym = 1 ∧ d.target = .sym driftSymMedian3 false) ∨
       (d.sym = 2 ∧ d.target = .sym driftSymSort8 false) ∨
       (d.sym = 3 ∧ d.target = .sym driftSymMemcpy false) ∨
       (d.sym = 4 ∧ d.target = .sym driftSymSort false)) := by
  decide

private def driftQsortProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := driftQuicksortU64_l2, cc := 35 }

private theorem driftQsortProg_lookup_0 :
    driftQsortProg.fns 0 = some { fn := driftQuicksortU64_l2, cc := 35 } :=
  MidProg.lookup_add_eq MidProg.empty 0 _

private theorem driftQsortProg_lookup_ne {s : SymId} (h : s ≠ 0) :
    driftQsortProg.fns s = none := by
  rw [driftQsortProg, MidProg.lookup_add_ne _ _ h, MidProg.lookup_empty]

/-! ## 2. Part A — Small-Slice Exports (`len ≤ 32`, Breaks `drift::sort ↔ quicksort` Cycle) -/

private def driftQsortSmallSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.resolveTarget (.sym driftSymQuicksort false) 0
  | 1 => pl.resolveTarget (.sym driftSymMedian3 false) 0
  | 2 => pl.resolveTarget (.sym driftSymSort8 false) 0
  | 3 => pl.resolveTarget (.sym driftSymMemcpy false) 0
  | 4 => pl.resolveTarget (.sym driftSymSort false) 0
  | _ => 0#64

private def driftQsortSmallExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := driftQsortSmallSymAddr pl
  calls s cId sp :=
    s = 2 ∧ cId = 15 ∧
      ∃ ys : List (BitVec 64),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)
  callsInd _ _ _ := False
  callConvs := rustStdCallConvTable

private theorem driftQsortSmallLinkedEmpty
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU64Spec .full ys)) :
    Arm64ProgLinkedDepth onExit ctx MidProg.empty (driftQsortSmallExt pl)
      (fun _ _ => 0) .sysv where
  extSound _ s cId c sig sp _ hCall hLk hSig := by
    rcases hCall with ⟨rfl, rfl, ys, rfl⟩
    have hC : c = cc3_0 := by
      have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
      rw [driftQsortSmallExt] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
    subst hC
    have hSigEq : sig = CallSig.c 3 0 0 .sysv := by
      simp only [callConvToCallSig?_cc3_0, Option.some.injEq] at hSig; exact hSig.symm
    subst hSigEq
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hSort8 ys)
  fnLower _ _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

private theorem driftQuicksortU64_small_entry_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (xs : List (BitVec 64)) (scLen : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 35 7 0
        (driftQuicksortSmallU64Spec xs scLen driftQuicksortSmallU64StackNeed)).pre args ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab) ⊢
    wpFnTerm
      (progArchN arm64V4Arch .erased MidProg.empty (driftQsortSmallExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 0)
      .erased (driftQsortSmallExt pl) { tlsBase := 0#64 } driftQuicksortU64_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗
        (V4CallSpec.ofCallSpecExact 35 7 0
          (driftQuicksortSmallU64Spec xs scLen driftQuicksortSmallU64StackNeed)).post args rets))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗
        (V4CallSpec.ofCallSpecExact 35 7 0
          (driftQuicksortSmallU64Spec xs scLen driftQuicksortSmallU64StackNeed)).post args rets))
      (fun o _ => onExit o) args := by
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0
    (driftQuicksortSmallU64Spec xs scLen driftQuicksortSmallU64StackNeed)
  change (matchGprList 7 args (fun vs =>
      (driftQuicksortSmallU64Spec xs scLen driftQuicksortSmallU64StackNeed).pre (vs.map AbiVal.gpr)) ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab) ⊢
    wpFnTerm
      (progArchN arm64V4Arch .erased MidProg.empty (driftQsortSmallExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 0)
      .erased (driftQsortSmallExt pl) { tlsBase := 0#64 } driftQuicksortU64_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗ v4Spec.post args rets))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗ v4Spec.post args rets))
      (fun o _ => onExit o) args
  refine Bridges.matchGprList_sep_elim 7 args _ _
    (fun vals => wpFnTerm
      (progArchN arm64V4Arch .erased MidProg.empty (driftQsortSmallExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 0)
      .erased (driftQsortSmallExt pl) { tlsBase := 0#64 } driftQuicksortU64_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗ v4Spec.post vals rets))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗ v4Spec.post vals rets))
      (fun o _ => onExit o) vals)
    fun vs hLen => ?_
  rcases vs with _ | ⟨ptr, _ | ⟨len, _ | ⟨scratchPtr, _ | ⟨scratchCap, _ | ⟨x4, _ | ⟨x5, _ | ⟨cmpPtr, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen)
  dsimp only [List.map, driftQuicksortSmallU64Spec, CallSpec.fn7_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hLenEq, hLenLe, hScEq, hScCap, hScBound⟩ => ?_
  subst hLenEq; subst hScEq
  have hAllocaEq : midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
  refine Entails.trans (by rw [hAllocaEq]; sep_perm : _ ⊢
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗
      ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen)) ?_
  refine pure_sepConj_elim_left fun hAbBound => ?_
  refine Entails.trans (sepConj_mono_left _ (split_ab0_32 (ab 0))) ?_
  prog_steps_block
  prog_branch_false
  simp only [val_encodeLE_w64]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u64ListBytes xs) ∗
      ptsToUninit scratchPtr (8 * scLen) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToUninit (ab 0 + 24#64) 8))) ?_
  refine driftQuicksortU64_small_sort_wp ptr scratchPtr xs scLen
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
      ptsToUninit (ab 0 + 24#64) 8)
    hLenLe hScCap hScBound rfl (fun ys => ⟨rfl, rfl, ys, rfl⟩) ?_
  intro ys hSorted
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8) ∗
      (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen))) ?_
  refine Entails.trans (sepConj_mono_left _ (reclaim_midAlloca_32 ab cmpPtr (BitVec.ofNat 64 scLen) hAbBound)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
  dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
    List.map, driftQuicksortSmallU64Spec, CallSpec.fn7_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl) ?_
  exact sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
    ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen)) ys

/-- Canonical `FnSpecAt` for `stable::quicksort<u64 / usize>` on small slices (`len ≤ 32`).
    Requires only `sort8_stable<u64>`, breaking the `drift::sort ↔ quicksort` cycle. -/
public theorem ruststd_drift_quicksort_u64_small_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU64StackNeed)
    (hStack : driftQuicksortSmallU64StackNeed ≤ stackNeed := by omega)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU64CanonAtom pl)
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU64Spec .full ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftQuicksortU64CanonAtom.id)
      (driftQuicksortSmallU64Spec xs scLen stackNeed) := by
  let ext := driftQsortSmallExt pl
  let envCtx := machEnvCtx onExit ctx ext (fun _ => 0) .sysv
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU64CanonAtom.id)
      ctx envCtx cc7_0 128 .sysv driftQuicksortU64_l2 := by
    refine driftQuicksortU64_lowerSound onExit pl ctx envCtx 0 (fun _ => 0)
      hCode hVen (fun _ _ => Nat.le_refl _) ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    obtain ⟨hFlav, hAdd, hCases⟩ := driftQuicksortU64_callees_meta desc hMem
    rw [hFlav] at hSig
    have hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr desc.sym) (V4CallSpec.toCallSpec sig spec) :=
      machEnvCtx_fnSpecAt (ext := ext) (stackOf := fun _ => 0) (flavor := .sysv) hLk hSig hCall
    rcases hCases with ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ <;>
      · rw [hT, hAdd]; exact ⟨rfl, by simpa [ext, driftQsortSmallExt, driftQsortSmallSymAddr, hS] using hFn⟩
  have hLinkEmpty := driftQsortSmallLinkedEmpty (onExit := onExit) (pl := pl) (ctx := ctx) hSort8
  have hDepth0 := prog_link_depth_sound (tp := 0#64) hLinkEmpty 0
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0
    (driftQuicksortSmallU64Spec xs scLen stackNeed)
  have hAbi128 : AbiCallOk onExit (pl.atomAddr driftQuicksortU64CanonAtom.id) ctx
      (V4CallSpec.toAbiSpec cc7_0 128 v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    rw [← midAllocaRes_arm64_eq]
    refine Entails.trans (driftQuicksortU64_small_entry_wp (onExit := onExit) (pl := pl) xs scLen args ab) ?_
    refine Entails.trans
      (wpFnTerm_midArch_to_env arm64V4Arch .erased
        (wpProgCallN arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) 0)
        ext envCtx { tlsBase := 0#64 } driftQuicksortU64_l2 ab _ _ (fun o _ => onExit o)
        rfl
        (fun sym cc spec hSp vs => Entails.trans (hSp vs) (hDepth0 sym cc vs (spec.post vs)))
        (fun _ _ _ h => h) args) ?_
    simp only [midAllocaRes_arm64_eq]; exact Entails.rfl
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 35) rfl hStack hAbi128 (by omega) (by omega)

/-- Placement-generic `FnSpecAt` for `stable::quicksort<u64 / usize>` on small slices (`len ≤ 32`). -/
public theorem ruststd_drift_quicksort_u64_small_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 64)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU64StackNeed)
    (hStack : driftQuicksortSmallU64StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU64Spec .full ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftQuicksortSmallU64Spec xs scLen stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU64AtomId atom.id t.symMap
  have hCanon := ruststd_drift_quicksort_u64_small_canon_fnSpecAt (pl := pl')
    xs scLen stackNeed hStack
    (Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU64Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU64Atom hMatch))
    (fun ys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort8, LinkPlacement.resolveTarget_zero] using hSort8 ys)
  have hAddr : pl'.atomAddr driftQuicksortU64CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftQuicksortU64AtomId atom.id t.symMap
  rw [hAddr] at hCanon
  exact hCanon

/-- Placement-generic `AbiCallOk` for `stable::quicksort<u64 / usize>` on small slices (`len ≤ 32`). -/
public theorem ruststd_drift_quicksort_u64_small_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 64)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU64StackNeed)
    (hStack : driftQuicksortSmallU64StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU64Spec .full ys)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortSmallU64Spec xs scLen stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_drift_quicksort_u64_small_fnSpecAt atom t xs scLen stackNeed hStack hMatch hCode hVen hSort8)

/-! ## 3. Part B — Full Self-Recursive `Arm64ProgLinkedDepth` & Exports -/

private def driftQsortFullSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr driftQuicksortU64CanonAtom.id
  | 1 => pl.resolveTarget (.sym driftSymMedian3 false) 0
  | 2 => pl.resolveTarget (.sym driftSymSort8 false) 0
  | 3 => pl.resolveTarget (.sym driftSymMemcpy false) 0
  | 4 => pl.resolveTarget (.sym driftSymSort false) 0
  | _ => 0#64

private def driftQsortFullStackOf (maxLen mcs : Nat) : Nat → SymId → Nat
  | d, 0 => 128 * d + max (driftSortEagerU64StackNeed mcs) (median3StackNeed (maxLen / 8))
  | _, 1 => median3StackNeed (maxLen / 8)
  | _, 2 => sort8StableStackNeed
  | _, 3 => mcs
  | _, 4 => driftSortEagerU64StackNeed mcs
  | _, _ => 0

private def driftQsortFullExt (pl : LinkPlacement) (maxLen scLen mcs : Nat) : Arm64EnvCtx where
  symAddr := driftQsortFullSymAddr pl
  calls s cId sp :=
    (s = 1 ∧ cId = 21 ∧
      ∃ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
        n ≤ maxLen / 8 ∧
        sp = V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (maxLen / 8)))) ∨
    (s = 2 ∧ cId = 15 ∧
      ∃ ys : List (BitVec 64),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)) ∨
    (s = 3 ∧ cId = 15 ∧
      ∃ dstBs srcBs : List (BitVec 8),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)) ∨
    (s = 4 ∧ cId = 30 ∧
      ∃ ys : List (BitVec 64),
        ys.length ≤ maxLen ∧
        sp = V4CallSpec.ofCallSpecExact 30 6 0
          (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs)))
  callsInd _ _ _ := False
  callConvs := rustStdCallConvTable

private theorem driftQsortFullLinked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (maxLen scLen mcs : Nat)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 =
      pl.atomAddr driftQuicksortU64CanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU64CanonAtom pl)
    (hMedian3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ maxLen / 8 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU64Spec .full ys))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec .full dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 64)),
      ys.length ≤ maxLen →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs))) :
    Arm64ProgLinkedDepth onExit ctx driftQsortProg
      (driftQsortFullExt pl maxLen scLen mcs) (driftQsortFullStackOf maxLen mcs) .sysv := by
  refine arm64ProgLinkedDepth_single
    (sym := 0) (ccId := 35) (cc := cc7_0) (fn := driftQuicksortU64_l2) ?_
    (show rustStdCallConvTable.lookup 35 = some cc7_0 by decide) ?_
  · intro d s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, base, ys, iA, iB, iC, n, hn, rfl⟩ |
                      ⟨rfl, rfl, ys, rfl⟩ |
                      ⟨rfl, rfl, dstBs, srcBs, rfl⟩ |
                      ⟨rfl, rfl, ys, hys, rfl⟩
    · have hC : c = cc4_1 := by
        have : rustStdCallConvTable.lookup 21 = some cc4_1 := by decide
        rw [driftQsortFullExt] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
      subst hC
      have hSigEq : sig = CallSig.c 4 1 (median3StackNeed (maxLen / 8)) .sysv := by
        simp only [driftQsortFullStackOf, callConvToCallSig?_cc4_1, Option.some.injEq] at hSig
        exact hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact
        (spec := median3RecU64Spec .full base ys iA iB iC n (median3StackNeed n))
        rfl (median3StackNeed_le_of_le hn) (hMedian3 base ys iA iB iC n hn)
    · have hC : c = cc3_0 := by
        have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
        rw [driftQsortFullExt] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
      subst hC
      have hSigEq : sig = CallSig.c 3 0 sort8StableStackNeed .sysv := by
        simp only [driftQsortFullStackOf, callConvToCallSig?_cc3_0, Option.some.injEq] at hSig
        exact hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hSort8 ys)
    · have hC : c = cc3_0 := by
        have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
        rw [driftQsortFullExt] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
      subst hC
      have hSigEq : sig = CallSig.c 3 0 mcs .sysv := by
        simp only [driftQsortFullStackOf, callConvToCallSig?_cc3_0, Option.some.injEq] at hSig
        exact hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dstBs srcBs)
    · have hC : c = cc6_0 := by
        have : rustStdCallConvTable.lookup 30 = some cc6_0 := by decide
        rw [driftQsortFullExt] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
      subst hC
      have hSigEq : sig = CallSig.c 6 0 (driftSortEagerU64StackNeed mcs) .sysv := by
        simp only [driftQsortFullStackOf, callConvToCallSig?_cc6_0, Option.some.injEq] at hSig
        exact hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hDriftSort ys hys)
  · intro d envCtx hSym hInd hConv hEnvCalls
    have hStackEq :
        128 + driftQsortFullStackOf maxLen mcs d 0 =
        driftQsortFullStackOf maxLen mcs (d + 1) 0 := by
      simp only [driftQsortFullStackOf]; omega
    rw [← hStackEq]
    refine driftQuicksortU64_lowerSound onExit pl ctx envCtx
      (driftQsortFullStackOf maxLen mcs d 0)
      (fun desc => driftQsortFullStackOf maxLen mcs d desc.sym)
      hCode hVen ?_ ?_
    · intro desc hMem
      obtain ⟨_, _, hCases⟩ := driftQuicksortU64_callees_meta desc hMem
      rcases hCases with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ <;>
        · rw [hS]
          simp only [driftQsortFullStackOf, sort8StableStackNeed, driftSortEagerU64StackNeed,
            driftQuicksortSmallU64StackNeed]
          omega
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      obtain ⟨hFlav, hAdd, hCases⟩ := driftQuicksortU64_callees_meta desc hMem
      rw [hFlav] at hSig
      have hFn := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
      rcases hCases with ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩
      · rw [hT, hAdd]
        refine ⟨rfl, ?_⟩
        rw [hSelf]
        simpa [driftQsortFullExt, driftQsortFullSymAddr, hS] using hFn
      · rw [hT, hAdd]; exact ⟨rfl, by simpa [driftQsortFullExt, driftQsortFullSymAddr, hS] using hFn⟩
      · rw [hT, hAdd]; exact ⟨rfl, by simpa [driftQsortFullExt, driftQsortFullSymAddr, hS] using hFn⟩
      · rw [hT, hAdd]; exact ⟨rfl, by simpa [driftQsortFullExt, driftQsortFullSymAddr, hS] using hFn⟩
      · rw [hT, hAdd]; exact ⟨rfl, by simpa [driftQsortFullExt, driftQsortFullSymAddr, hS] using hFn⟩

private theorem driftQuicksortU64_wpProgCallN
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (maxLen scLen mcs : Nat)
    (hMaxLen : maxLen < 2 ^ 30)
    (hScCap : max maxLen 48 ≤ scLen)
    (hScBound : 8 * scLen ≤ 2 ^ 63) :
    ∀ (d : Nat) (ws : List (BitVec 64)) (anc : AncPivot 64)
      (ptr scratchPtr x4 ancPtr cmpPtr : BitVec 64),
      ws.length ≤ maxLen → d < 2 ^ 32 →
      x4.truncate 32 = BitVec.ofNat 32 d →
      (ptsTo ptr .full (u64ListBytes ws) ∗
        ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc ws ancPtr) ⊢
      wpProgCallN arm64V4Arch .erased driftQsortProg
        (driftQsortFullExt pl maxLen scLen mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o) (d + 1) 0 35
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ws.length),
         .int .w64 scratchPtr, .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 x4, .int .w64 ancPtr, .int .w64 cmpPtr]
        (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 64),
          ⌜StableSortedByKey BitVec.toNat ws ys⌝ ∗
          ptsTo ptr .full (u64ListBytes ys) ∗
          ptsToUninit scratchPtr (8 * scLen) ∗
          ancPivotU64Res anc ws ancPtr) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ws anc ptr scratchPtr x4 ancPtr cmpPtr hWsLe hDLt hX4
    let ext := driftQsortFullExt pl maxLen scLen mcs
    let k : List Val → SepProp := fun rets =>
      ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat ws ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc ws ancPtr
    refine wpProgCallN_enter (A := arm64V4Arch) driftQsortProg_lookup_0 rfl fun ab _ => ?_
    let post : List Val → SepProp := fun rets =>
      |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab ∗ k rets)
    have hPostBupd : ∀ vs, (|==> post vs) ⊢ post vs := fun _ => Entails.of_eq (bupd_trans _)
    change ((ptsTo ptr .full (u64ListBytes ws) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc ws ancPtr) ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab) ⊢
      wpFnTerm (progArchN arm64V4Arch .erased driftQsortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) d)
        .erased ext { tlsBase := 0#64 } driftQuicksortU64_l2 ab post post (fun o _ => onExit o) _
    have hAllocaEq : midAllocaRes arm64V4Arch.logic driftQuicksortU64_l2.allocas ab =
        (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
    refine Entails.trans (by rw [hAllocaEq]; sep_perm : _ ⊢
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗
        ptsTo ptr .full (u64ListBytes ws) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc ws ancPtr) ?_
    refine pure_sepConj_elim_left fun hAbBound => ?_
    refine Entails.trans (sepConj_mono_left _ (split_ab0_32 (ab 0))) ?_
    prog_steps_block
    by_cases hSmall : ws.length ≤ 32
    · prog_branch_false
      simp only [val_encodeLE_w64]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u64ListBytes ws) ∗
          ptsToUninit scratchPtr (8 * scLen) ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc ws ancPtr))) ?_
      refine driftQuicksortU64_small_sort_wp ptr scratchPtr ws scLen
        (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc ws ancPtr)
        hSmall (fun _ => by omega) hScBound
        (driftQsortProg_lookup_ne (by decide))
        (fun ys => Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩)) ?_
      intro ys hSorted
      refine Entails.trans (bupd_mono ?_) (hPostBupd [])
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          ptsToUninit (ab 0 + 24#64) 8) ∗
        (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
          ancPivotU64Res anc ws ancPtr)) ?_
      refine Entails.trans (sepConj_mono_left _ (reclaim_midAlloca_32 ab cmpPtr (BitVec.ofNat 64 scLen) hAbBound)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl) ?_
      exact sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat ws ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc ws ancPtr) ys
    · prog_branch_true
      prog_steps_block
      prog_steps_block
      simp only [val_encodeLE_w64]
      have hLimZext : (x4.truncate 32).setWidth 64 = BitVec.ofNat 64 d := by
        rw [hX4]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      have hB7 : ∀ (n : Nat) (ptr' : BitVec 64) (ys : List (BitVec 64))
          (anc' : AncPivot 64) (ancPtr' : BitVec 64) (curLimit : Nat) (F' : SepProp),
          ys.length = n → 33 ≤ ys.length → ys.length ≤ maxLen → curLimit ≤ d →
          (∀ zs : List (BitVec 64), StableSortedByKey BitVec.toNat ys zs →
            (|==> (ptsTo ptr' .full (u64ListBytes zs) ∗
              ptsToUninit scratchPtr (8 * scLen) ∗
              ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
              ptsToUninit (ab 0 + 24#64) 8 ∗
              ancPivotU64Res anc' ys ancPtr' ∗ F')) ⊢ post []) →
          (ptsTo ptr' .full (u64ListBytes ys) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗
            ancPivotU64Res anc' ys ancPtr' ∗ F') ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased driftQsortProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o) d)
            .erased ext { tlsBase := 0#64 } driftQuicksortU64_l2 ab post post
            (fun o _ => onExit o) 7
            [.int .w64 scratchPtr, .int .w64 ptr', .int .w64 (BitVec.ofNat 64 curLimit),
             .int .w64 (BitVec.ofNat 64 ys.length), .int .w64 ancPtr', .int .w64 (ab 0 + 32#64)] := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ihB7 =>
          intro ptr' ys anc' ancPtr' curLimit F' hN hLo hLe hCurLim hRet
          prog_steps_block
          by_cases hZero : curLimit = 0
          · subst hZero
            prog_branch_true
            prog_steps_block
            have hExt4 : ext.calls 4 30
                (V4CallSpec.ofCallSpecExact 30 6 0
                  (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs))) :=
              Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ys, hLe, rfl⟩))
            prog_ext_call! hExt4 => _
            · exact ⟨rfl, rfl, rfl, by omega, by omega, hScBound⟩
            prog_steps_block
            dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun zs => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hSorted => ?_
            exact Entails.trans (bupd_intro _)
              (Entails.trans (bupd_mono (by sep_perm)) (hRet zs hSorted))
          · prog_branch_false
            refine driftQuicksortU64_partition_step_wp
              (median3Stack := median3StackNeed (maxLen / 8))
              (memcpyStack := mcs)
              ptr' scratchPtr cmpPtr ys anc' ancPtr' scLen curLimit F'
              hLo (by omega) (by omega) (by omega) (by omega) hScBound
              (driftQsortProg_lookup_ne (by decide))
              (driftQsortProg_lookup_ne (by decide))
              (driftQsortProg_lookup_ne (by decide))
              (fun base zs iA iB iC m hm =>
                Or.inl ⟨rfl, rfl, base, zs, iA, iB, iC, m, by omega, rfl⟩)
              (fun zs => Or.inr (Or.inl ⟨rfl, rfl, zs, rfl⟩))
              (fun dstBs srcBs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dstBs, srcBs, rfl⟩)))
              ?_ hPostBupd ?_ hRet
            · intro ptrR rightWs piv hRightLt hPivLe
              have hRec := ih (curLimit - 1) (by omega) rightWs
                (some (ab 0 + 24#64, .full, piv)) ptrR scratchPtr
                (BitVec.ofNat 64 (curLimit - 1)) (ab 0 + 24#64) cmpPtr
                (by omega) (by omega)
                (by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.truncate, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : curLimit - 1 < 2 ^ 32)])
              refine Entails.trans ?_
                (Entails.trans hRec
                  (Entails.trans
                    (wpProgCallN_mono_depth arm64V4Arch .erased driftQsortProg ext
                      { tlsBase := 0#64 } (fun o _ => onExit o) (by omega : curLimit - 1 + 1 ≤ d)
                      0 35 _ _) ?_))
              · refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                exact pure_sepConj_intro_left ⟨rfl, bv64_add24_ne_zero hAbBound, hPivLe⟩ Entails.rfl
              · refine wpProgCallN_mono_k arm64V4Arch .erased driftQsortProg ext
                  { tlsBase := 0#64 } (fun o _ => onExit o) d (fun rets => ?_) 0 35 _
                refine sepConj_mono_right _ (sepExists_mono fun rightSorted => ?_)
                refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                exact pure_sepConj_elim_left fun _ => Entails.rfl
            · intro ptr'' ys' anc'' ancPtr'' F'' hLo' hLt' hRet'
              exact ihB7 ys'.length (by omega) ptr'' ys' anc'' ancPtr'' (curLimit - 1) F''
                rfl hLo' (by omega) (by omega) hRet'
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u64ListBytes ws) ∗
          ptsToUninit scratchPtr (8 * scLen) ∗
          ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ancPivotU64Res anc ws ancPtr ∗ ptsToUninit (ab 0) 8)) ?_
      have hCall := hB7 ws.length ptr ws anc ancPtr d (ptsToUninit (ab 0) 8)
        rfl (by omega) hWsLe (Nat.le_refl _) (by
          intro zs hSorted
          refine Entails.trans (bupd_mono ?_) (hPostBupd [])
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
              ptsToUninit (ab 0 + 24#64) 8) ∗
            (ptsTo ptr .full (u64ListBytes zs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
              ancPivotU64Res anc ws ancPtr)) ?_
          refine Entails.trans (sepConj_mono_left _ (reclaim_midAlloca_32 ab cmpPtr (BitVec.ofNat 64 scLen) hAbBound)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl) ?_
          exact sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat ws ys⌝ ∗
            ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
            ancPivotU64Res anc ws ancPtr) zs)
      simpa [hLimZext] using hCall

/-- Canonical `FnSpecAt` for full self-recursive `stable::quicksort<u64 / usize>`. -/
public theorem ruststd_drift_quicksort_u64_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 =
      pl.atomAddr driftQuicksortU64CanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU64CanonAtom pl)
    (hMedian3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU64Spec .full ys))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec .full dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 64)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftQuicksortU64CanonAtom.id)
      (driftQuicksortU64Spec xs scLen anc limit stackNeed) := by
  have hLinked := driftQsortFullLinked (onExit := onExit) (pl := pl) (ctx := ctx)
    xs.length scLen mcs hSelf hCode hVen hMedian3 hSort8 hMemcpy hDriftSort
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0
    (driftQuicksortU64Spec xs scLen anc limit stackNeed)
  have hSnEq : driftQsortFullStackOf xs.length mcs (limit + 1) 0 =
      driftQuicksortU64StackNeed limit xs.length mcs := rfl
  have hAbi : AbiCallOk onExit (pl.atomAddr driftQuicksortU64CanonAtom.id) ctx
      (V4CallSpec.toAbiSpec cc7_0 (driftQuicksortU64StackNeed limit xs.length mcs) v4Spec) .sysv := by
    rw [← hSnEq]
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (limit + 1) (sym := 0) (ccId := 35) (cc := cc7_0)
      (sig := CallSig.c 7 0 (driftQuicksortU64StackNeed limit xs.length mcs) .sysv)
      (show rustStdCallConvTable.lookup 35 = some cc7_0 by decide)
      (by rw [hSnEq]; exact callConvToCallSig?_cc7_0 _) ?_
    intro args
    change matchGprList 7 args (fun vs =>
        (driftQuicksortU64Spec xs scLen anc limit stackNeed).pre (vs.map AbiVal.gpr)) ⊢
      wpProgCallN arm64V4Arch .erased driftQsortProg (driftQsortFullExt pl xs.length scLen mcs)
        { tlsBase := 0#64 } (fun o _ => onExit o) (limit + 1) 0 35 args (v4Spec.post args)
    refine Bridges.matchGprList_elim 7 args _
      (fun vals => wpProgCallN arm64V4Arch .erased driftQsortProg
        (driftQsortFullExt pl xs.length scLen mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o) (limit + 1) 0 35 vals (v4Spec.post vals))
      fun vs hLen => ?_
    rcases vs with _ | ⟨ptr, _ | ⟨len, _ | ⟨scratchPtr, _ | ⟨scratchCap, _ | ⟨x4, _ | ⟨ancPtr, _ | ⟨cmpPtr, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    dsimp only [List.map, driftQuicksortU64Spec, CallSpec.fn7_void, CallSpec.a64,
      CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLenEq, hScEq, hX4, hLimLt, hLenLt, hScCap, hScBound⟩ => ?_
    subst hLenEq; subst hScEq
    refine Entails.trans
      (driftQuicksortU64_wpProgCallN (onExit := onExit) (pl := pl)
        xs.length scLen mcs hLenLt hScCap hScBound
        limit xs anc ptr scratchPtr x4 ancPtr cmpPtr (Nat.le_refl _) hLimLt hX4)
      (wpProgCallN_mono_k arm64V4Arch .erased driftQsortProg _ _ _ (limit + 1) (fun rets => ?_) 0 35 _)
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      List.map, driftQuicksortU64Spec, CallSpec.fn7_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    exact Entails.rfl
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 35) rfl hStack hAbi (by omega) (by omega)

/-- Placement-generic `FnSpecAt` for full self-recursive `stable::quicksort<u64 / usize>`. -/
public theorem ruststd_drift_quicksort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU64Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMedian3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU64Spec .full ys))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec .full dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 64)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftQuicksortU64Spec xs scLen anc limit stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU64AtomId atom.id t.symMap
  have hCanon := ruststd_drift_quicksort_u64_canon_fnSpecAt (pl := pl')
    xs scLen anc limit mcs stackNeed hStack
    (by
      change pl'.resolveTarget (.sym driftSymQuicksort false) 0 = pl'.atomAddr canonDriftQuicksortU64AtomId
      rw [driftPullPlacementTarget_resolveTarget_sym, driftPullPlacementTarget_atomAddr_self]
      simpa [DriftQuicksortTargets.symMap, driftSymQuicksort, driftSymSort8, driftSymMedian3,
        driftSymMemcpy, LinkPlacement.resolveTarget_zero] using hSelf)
    (Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU64Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU64Atom hMatch))
    (fun base ys iA iB iC n hn => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymMedian3, driftSymSort8, LinkPlacement.resolveTarget_zero]
        using hMedian3 base ys iA iB iC n hn)
    (fun ys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort8, LinkPlacement.resolveTarget_zero] using hSort8 ys)
    (fun dstBs srcBs => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymMemcpy, driftSymSort8, driftSymMedian3, LinkPlacement.resolveTarget_zero]
        using hMemcpy dstBs srcBs)
    (fun ys hys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort, driftSymSort8, driftSymMedian3, driftSymMemcpy, driftSymQuicksort,
        LinkPlacement.resolveTarget_zero] using hDriftSort ys hys)
  have hAddr : pl'.atomAddr driftQuicksortU64CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftQuicksortU64AtomId atom.id t.symMap
  rw [hAddr] at hCanon
  exact hCanon

/-- Placement-generic `AbiCallOk` for full self-recursive `stable::quicksort<u64 / usize>`. -/
public theorem ruststd_drift_quicksort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU64Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMedian3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU64Spec .full ys))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec .full dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 64)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU64Spec ys scLen true (driftSortEagerU64StackNeed mcs))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortU64Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_drift_quicksort_u64_fnSpecAt atom t xs scLen anc limit mcs stackNeed hStack
      hMatch hSelf hCode hVen hMedian3 hSort8 hMemcpy hDriftSort)

end VerifiedLibraries.RustStd.Sort
