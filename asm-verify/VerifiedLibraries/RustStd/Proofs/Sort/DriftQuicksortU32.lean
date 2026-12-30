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
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU32Small
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU32Part
import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp

/-!
# ProofLib V5 Outer Wrapper for Rust 1.98.1 `stable::quicksort::quicksort<u32 / char>`

Composes `DriftQuicksortU32Small` (`len ≤ 32`) and `DriftQuicksortU32Part`
(normal `< pivot` and equal-to-ancestor `≤ pivot` partitions) with the outer
choose-pivot (`BLK 8..10`), ancestor check (`BLK 11..12`), self-recursive right
subslice call (`BLK 28`), tail loop (`BLK 7`, `BLK 44`), and eager `drift::sort`
fallback (`BLK 46`):

- **Part A (`small`, `len ≤ 32`)**: requires only `sort8_stable<u32>` and
  `driftQuicksortSmallU32StackNeed = 128` bytes of stack, breaking the
  `drift::sort ↔ quicksort` mutual recursion cycle.
- **Part B (full self-recursive)**: depth-indexed `Arm64ProgLinkedDepth` +
  `wpProgCallN` proof over `driftQuicksortU32_l2` with `median3_rec<u32>`,
  `sort8_stable<u32>`, `memcpy`, and eager `drift::sort<u32>`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp

/-! ## 1. Shared Lowering, Alloca Splitting, & Pure Helpers -/

private theorem driftQuicksortU32_callees_meta :
    ∀ d ∈ driftQuicksortU32_hints.callees,
      d.flavor = .sysv ∧ d.addend = 0 ∧
      ((d.sym = 0 ∧ d.target = .sym driftSymQuicksort false) ∨
       (d.sym = 1 ∧ d.target = .sym driftSymMedian3 false) ∨
       (d.sym = 2 ∧ d.target = .sym driftSymSort8 false) ∨
       (d.sym = 3 ∧ d.target = .sym driftSymMemcpy false) ∨
       (d.sym = 4 ∧ d.target = .sym driftSymSort false)) := by
  decide

private theorem driftQuicksortU32_l1_noTls :
    fnUsesTlsBase driftQuicksortU32_l1 = false := by
  decide +kernel

private theorem driftQuicksortU32_allocas_eq :
    driftQuicksortU32_l2.allocas = driftQuicksortU32_l1.allocas := by
  decide

private theorem driftQuicksortU32_lowerSound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU32CanonAtom pl)
    (hStackLe : ∀ d ∈ driftQuicksortU32_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ driftQuicksortU32_hints.callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU32CanonAtom.id)
      ctx envCtx cc7_0 (128 + maxCalleeStack) .sysv driftQuicksortU32_l2 := by
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU32CanonAtom.id)
      ctx envCtx cc7_0 (128 + maxCalleeStack) .sysv driftQuicksortU32_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds
      onExit driftQuicksortU32CanonAtom pl ctx rustStdCallConvTable cc7_0
      driftQuicksortU32_hints driftQuicksortU32_l1 envCtx maxCalleeStack calleeStack
      (by decide) (fun _ hl => by simpa [cc7_0, aapcs64CallConv, mkArm64CallConv] using hl)
      driftQuicksortU32_l1_noTls hCode
      (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
      driftQuicksortU32_cert1
      (fun d hd _ => hStackLe d hd)
      (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
      hCalls
      (fun _ hd => by simp [driftQuicksortU32_hints] at hd)).forget
  have hPersTrue : arm64V4Arch.logic.Persistent (⌜True⌝ : SepProp) := by
    change SepPersistent (⌜True⌝ : SepProp); infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased (⌜True⌝ : SepProp)
      hPersTrue driftQuicksortU32_l2 driftQuicksortU32_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased (⌜True⌝ : SepProp)
      hPersTrue driftQuicksortU32_l1 driftQuicksortU32_l2
      (L2.L2Hints.canonical .erased)
      (fun _ _ h => by simp [L2.L2Hints.canonical] at h)
      (L2.rawTableConsistent_empty arm64V4Arch)
      driftQuicksortU32_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines
    driftQuicksortU32_allocas_eq (pure_intro trivial) hRef hL1

private theorem dq32_allocaRes_eq (ab : AllocaId → BitVec 64) :
    allocaRes driftQuicksortU32_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) := by
  simp [allocaRes, allocaResAux, driftQuicksortU32_l2]

private theorem dq32_alloca32_split (base : BitVec 64) :
    ptsToUninit base 32 ⊢
      ptsToUninit base 8 ∗
      ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 8 ∗
      ptsToUninit (base + 24#64) 4 ∗
      ptsToUninit (base + 28#64) 4 := by
  refine Entails.trans (ptsToUninit_split_ent base 8 32 (by omega) (by omega)) ?_
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans (ptsToUninit_split_ent (base + 8#64) 8 24 (by omega) (by omega)) ?_
  refine sepConj_mono Entails.rfl ?_
  have h16 : (base + 8#64) + 8#64 = base + 16#64 := by bv_omega
  rw [h16]
  refine Entails.trans (ptsToUninit_split_ent (base + 16#64) 8 16 (by omega) (by omega)) ?_
  refine sepConj_mono Entails.rfl ?_
  have h24 : (base + 16#64) + 8#64 = base + 24#64 := by bv_omega
  rw [h24]
  refine Entails.trans (ptsToUninit_split_ent (base + 24#64) 4 8 (by omega) (by omega)) ?_
  have h28 : (base + 24#64) + 4#64 = base + 28#64 := by bv_omega
  rw [h28]
  exact Entails.rfl

private theorem dq32_alloca32_merge_uninit (base : BitVec 64) :
    (ptsToUninit base 8 ∗
      ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 8 ∗
      ptsToUninit (base + 24#64) 4 ∗
      ptsToUninit (base + 28#64) 4) ⊢ ptsToUninit base 32 := by
  have h28 : (base + 24#64) + 4#64 = base + 28#64 := by bv_omega
  have h24 : (base + 16#64) + 8#64 = base + 24#64 := by bv_omega
  have h16 : (base + 8#64) + 8#64 = base + 16#64 := by bv_omega
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (by rw [← h28]; exact ptsToUninit_merge_ent (base + 24#64) 4 8 (by omega) (by omega))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (by rw [← h24]; exact ptsToUninit_merge_ent (base + 16#64) 8 16 (by omega) (by omega)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (by rw [← h16]; exact ptsToUninit_merge_ent (base + 8#64) 8 24 (by omega) (by omega))) ?_
  exact ptsToUninit_merge_ent base 8 32 (by omega) (by omega)

private theorem dq32_ptsTo_leBytes64_to_uninit (a v : BitVec 64) :
    ptsTo a .full (Arm64.leBytes64 v) ⊢ |==> ptsToUninit a 8 := by
  simpa [u64ListBytes] using ptsTo_u64List_to_uninit a [v]

private theorem dq32_ptsTo_leBytes32_to_uninit (a : BitVec 64) (v : BitVec 32) :
    ptsTo a .full (Arm64.leBytes32 v) ⊢ |==> ptsToUninit a 4 := by
  simpa [u32ListBytes] using ptsTo_u32List_to_uninit a [v]

private theorem dq32_alloca32_merge_bupd (base cmp scCap : BitVec 64) :
    (ptsToUninit base 8 ∗
      ptsTo (base + 8#64) .full (Arm64.leBytes64 cmp) ∗
      ptsTo (base + 16#64) .full (Arm64.leBytes64 scCap) ∗
      ptsToUninit (base + 24#64) 4 ∗
      ptsToUninit (base + 28#64) 4) ⊢ |==> ptsToUninit base 32 := by
  have h1 : (ptsTo (base + 8#64) .full (Arm64.leBytes64 cmp) ∗
      ptsTo (base + 16#64) .full (Arm64.leBytes64 scCap)) ⊢
      |==> (ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) :=
    Entails.trans (sepConj_mono (dq32_ptsTo_leBytes64_to_uninit _ cmp)
      (dq32_ptsTo_leBytes64_to_uninit _ scCap)) (bupd_sepConj _ _)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (base + 8#64) .full (Arm64.leBytes64 cmp) ∗
          ptsTo (base + 16#64) .full (Arm64.leBytes64 scCap)) ∗
        (ptsToUninit base 8 ∗ ptsToUninit (base + 24#64) 4 ∗ ptsToUninit (base + 28#64) 4)) ?_
  refine Entails.trans (sepConj_mono h1 Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
        ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 4 ∗
        ptsToUninit (base + 28#64) 4) ?_
  exact dq32_alloca32_merge_uninit base

private def dq32Slot28Res (ab : AllocaId → BitVec 64) : Option (BitVec 32) → SepProp
  | none => ptsToUninit (ab 0 + 28#64) 4
  | some v => ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 v)

private theorem dq32Slot28Res_to_uninit (ab : AllocaId → BitVec 64) (s : Option (BitVec 32)) :
    dq32Slot28Res ab s ⊢ |==> ptsToUninit (ab 0 + 28#64) 4 := by
  cases s with
  | none => exact bupd_intro _
  | some v => exact dq32_ptsTo_leBytes32_to_uninit (ab 0 + 28#64) v

private theorem dq32_bupd_elim_post {P : SepProp} : (|==> (|==> P)) ⊢ |==> P := by
  rw [bupd_trans]; exact Entails.rfl

private theorem dq32_alloca32_slot28_ne_zero {base : BitVec 64}
    (hBound : base.toNat + 32 ≤ 2 ^ 64) : base + 28#64 ≠ 0#64 := by
  intro hEq
  have h1 : (base + 28#64).toNat = 0 := by rw [hEq]; rfl
  have h2 : (base + 28#64).toNat = base.toNat + 28 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega

private theorem dq32_u32List_append_split (base : BitVec 64) (dq : Dfrac)
    (xs ys : List (BitVec 32)) (hBound : 4 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes (xs ++ ys)) =
      (ptsTo base dq (u32ListBytes xs) ∗
        ptsTo (base + BitVec.ofNat 64 (4 * xs.length)) dq (u32ListBytes ys)) := by
  have hSp := u32Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simpa [List.take_left, List.drop_left] using hSp

/-! ## 2. Part A — Small-Slice (`len ≤ 32`) Entry & Exports -/

private def driftQsortU32SmallSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.resolveTarget (.sym driftSymQuicksort false) 0
  | 1 => pl.resolveTarget (.sym driftSymMedian3 false) 0
  | 2 => pl.resolveTarget (.sym driftSymSort8 false) 0
  | 3 => pl.resolveTarget (.sym driftSymMemcpy false) 0
  | 4 => pl.resolveTarget (.sym driftSymSort false) 0
  | _ => 0#64

private def driftQsortU32SmallExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := driftQsortU32SmallSymAddr pl
  callConvs := rustStdCallConvTable
  calls := fun sym cc spec =>
    sym = 2 ∧ cc = 15 ∧
      ∃ (dq : Dfrac) (sub : List (BitVec 32)),
        spec = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU32Spec dq sub)
  callsInd := fun _ _ _ => False

private theorem driftQsortU32SmallLinkedEmpty
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU32Spec dq ys)) :
    Arm64ProgLinkedDepth onExit ctx MidProg.empty (driftQsortU32SmallExt pl)
      (fun _ _ => 0) .sysv := by
  refine ⟨fun _ s cId c sig sp _ hCall hLk hSig => ?_,
    fun _ _ _ _ _ h => by simp [MidProg.empty] at h⟩
  rcases hCall with ⟨rfl, rfl, dq, sub, rfl⟩
  have hCc : c = cc3_0 := by
    have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
    change rustStdCallConvTable.lookup 15 = some c at hLk
    exact Option.some.inj (hLk.symm.trans this)
  subst hCc
  have hSigEq : sig = CallSig.c 3 0 0 .sysv := by
    simpa [callConvToCallSig?_cc3_0] using hSig.symm
  subst hSigEq
  exact fnSpecAt_ofCallSpecExact (ccId := 15) (nArgs := 3) (nRets := 0) rfl
    (by simp [sort8StableStackNeed]) (hSort8 dq sub) (by omega) (by omega)

private theorem driftQuicksortU32_small_entry_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (xs : List (BitVec 32)) (scLen stackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    let ext := driftQsortU32SmallExt pl
    let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0 (driftQuicksortSmallU32Spec xs scLen stackNeed)
    (v4Spec.pre args ∗ midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab) ⊢
      wpFnTerm (progArchN arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 0) .erased ext { tlsBase := 0#64 } driftQuicksortU32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗
          v4Spec.post args rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗
          v4Spec.post args rets))
        (fun o _ => onExit o) args := by
  intro ext v4Spec
  change (Bridges.matchGprList 7 args (fun vs =>
      (driftQuicksortSmallU32Spec xs scLen stackNeed).pre (vs.map AbiVal.gpr)) ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab) ⊢ _
  refine sepImp_elim (Bridges.matchGprList_elim 7 args _
    (fun vals => midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab -∗
      wpFnTerm (progArchN arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 0) .erased ext { tlsBase := 0#64 } driftQuicksortU32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗
          v4Spec.post vals rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗
          v4Spec.post vals rets))
        (fun o _ => onExit o) vals)
    fun vs hVsLen => sepImp_intro ?_)
  rcases vs with _ | ⟨ptr, _ | ⟨len, _ | ⟨scPtr, _ | ⟨scCap, _ | ⟨x4, _ | ⟨x5, _ | ⟨cmp, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hVsLen)
  dsimp only [List.map, driftQuicksortSmallU32Spec, CallSpec.fn7_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length ≤ 32 ∧
          scCap = BitVec.ofNat 64 scLen ∧
          (2 ≤ xs.length → xs.length + 16 ≤ scLen) ∧
          4 * scLen ≤ 2 ^ 63⌝ ∗
        (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗
          ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen))) ?_
  refine pure_sepConj_elim_left fun ⟨hLenEq, hLenLe, hScEq, hScCap, hScBound⟩ => ?_
  subst hLenEq; subst hScEq
  rw [midAllocaRes_arm64_eq, dq32_allocaRes_eq]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (ab 0) 32 ∗ ptsTo ptr .full (u32ListBytes xs) ∗
          ptsToUninit scPtr (4 * scLen))) ?_
  refine pure_sepConj_elim_left fun hAbBound => ?_
  refine Entails.trans (sepConj_mono (dq32_alloca32_split (ab 0)) Entails.rfl) ?_
  have hGe : (33#64).ule (BitVec.ofNat 64 xs.length) = false := by
    simp [BitVec.ule]; omega
  have hAddr16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
  prog_steps
  simp only [val_encodeLE_w64, hGe, Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
        (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
         ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4)) ?_
  refine driftQuicksortU32_small_wp rfl
    (fun dq sub => ⟨rfl, rfl, dq, sub, rfl⟩)
    hLenLe hScCap hScBound fun ys hSorted => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
          ptsToUninit (ab 0 + 24#64) 4 ∗
          ptsToUninit (ab 0 + 28#64) 4) ∗
        (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen))) ?_
  refine Entails.trans (sepConj_mono (dq32_alloca32_merge_bupd (ab 0) cmp (BitVec.ofNat 64 scLen))
    Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
    List.map, driftQuicksortSmallU32Spec, CallSpec.fn7_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBound Entails.rfl)
    (Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
      (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs ys'⌝ ∗
        ptsTo ptr .full (u32ListBytes ys') ∗ ptsToUninit scPtr (4 * scLen)) ys))) ?_
  sep_perm

/-- Canonical `FnSpecAt` for `stable::quicksort<u32 / char>` on small slices (`len ≤ 32`).
    Requires only `sort8_stable<u32>`, breaking the `drift::sort ↔ quicksort` cycle. -/
public theorem ruststd_drift_quicksort_u32_small_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU32StackNeed)
    (hStack : driftQuicksortSmallU32StackNeed ≤ stackNeed := by omega)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU32CanonAtom pl)
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU32Spec dq ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftQuicksortU32CanonAtom.id)
      (driftQuicksortSmallU32Spec xs scLen stackNeed) := by
  let ext := driftQsortU32SmallExt pl
  let envCtx := machEnvCtx onExit ctx ext (fun _ => 0) .sysv
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU32CanonAtom.id)
      ctx envCtx cc7_0 128 .sysv driftQuicksortU32_l2 := by
    refine driftQuicksortU32_lowerSound onExit pl ctx envCtx 0 (fun _ => 0)
      hCode hVen (fun _ _ => Nat.le_refl _) ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    obtain ⟨hFlav, hAdd, hCases⟩ := driftQuicksortU32_callees_meta desc hMem
    rw [hFlav] at hSig
    have hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr desc.sym) (V4CallSpec.toCallSpec sig spec) :=
      machEnvCtx_fnSpecAt (ext := ext) (stackOf := fun _ => 0) (flavor := .sysv) hLk hSig hCall
    rcases hCases with ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ <;>
      · rw [hT, hAdd]
        exact ⟨rfl, by simpa [ext, driftQsortU32SmallExt, driftQsortU32SmallSymAddr, hS] using hFn⟩
  have hLinkEmpty := driftQsortU32SmallLinkedEmpty (onExit := onExit) (pl := pl) (ctx := ctx) hSort8
  have hDepth0 := prog_link_depth_sound (tp := 0#64) hLinkEmpty 0
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0
    (driftQuicksortSmallU32Spec xs scLen stackNeed)
  have hAbi128 : AbiCallOk onExit (pl.atomAddr driftQuicksortU32CanonAtom.id) ctx
      (V4CallSpec.toAbiSpec cc7_0 128 v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    rw [← midAllocaRes_arm64_eq]
    refine Entails.trans
      (driftQuicksortU32_small_entry_wp (onExit := onExit) (pl := pl) xs scLen stackNeed args ab) ?_
    refine Entails.trans
      (wpFnTerm_midArch_to_env arm64V4Arch .erased
        (wpProgCallN arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) 0)
        ext envCtx { tlsBase := 0#64 } driftQuicksortU32_l2 ab _ _ (fun o _ => onExit o)
        rfl
        (fun sym cc spec hSp vs => Entails.trans (hSp vs) (hDepth0 sym cc vs (spec.post vs)))
        (fun _ _ _ h => h) args) ?_
    simp only [midAllocaRes_arm64_eq]; exact Entails.rfl
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 35) rfl hStack hAbi128 (by omega) (by omega)

/-- Placement-generic `FnSpecAt` for `stable::quicksort<u32 / char>` on small slices (`len ≤ 32`). -/
public theorem ruststd_drift_quicksort_u32_small_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 32)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU32StackNeed)
    (hStack : driftQuicksortSmallU32StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU32Spec dq ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftQuicksortSmallU32Spec xs scLen stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU32AtomId atom.id t.symMap
  have hCanon := ruststd_drift_quicksort_u32_small_canon_fnSpecAt (pl := pl')
    xs scLen stackNeed hStack
    (Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU32Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU32Atom hMatch))
    (fun dq ys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort8, LinkPlacement.resolveTarget_zero] using hSort8 dq ys)
  have hAddr : pl'.atomAddr driftQuicksortU32CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftQuicksortU32AtomId atom.id t.symMap
  rw [hAddr] at hCanon
  exact hCanon

/-- Placement-generic `AbiCallOk` for `stable::quicksort<u32 / char>` on small slices (`len ≤ 32`). -/
public theorem ruststd_drift_quicksort_u32_small_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 32)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU32StackNeed)
    (hStack : driftQuicksortSmallU32StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU32Spec dq ys)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortSmallU32Spec xs scLen stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_drift_quicksort_u32_small_fnSpecAt atom t xs scLen stackNeed hStack hMatch hCode hVen hSort8)

/-! ## 3. Part B — Bounded Choose-Pivot, Full Self-Recursive Loop, & Exports -/

private theorem dq32_driftsortMedian3Depth_mono : ∀ {n m : Nat}, n ≤ m →
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ {m}, n ≤ m →
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m) n fun n ih m hle => ?_
  unfold driftsortMedian3Depth
  by_cases h1 : n < 8
  · by_cases h2 : m < 8
    · simp only [h1, h2, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h1, h2, ↓reduceIte]; omega
  · have h2 : ¬ m < 8 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact Nat.add_le_add_left (ih (n / 8) (by omega) (Nat.div_le_div_right hle)) 1

private theorem dq32_median3StackNeed_mono {n m : Nat} (hle : n ≤ m) :
    median3StackNeed n ≤ median3StackNeed m := by
  simp only [median3StackNeed]
  have h := dq32_driftsortMedian3Depth_mono hle
  omega

/-- Bounded `choose_pivot` (`BLK 8..10 → BLK 11`), requiring `median3_rec` only at
    the actual call width `n = xs.length / 8`. -/
private theorem driftQuicksortU32_choose_pivot_bounded_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d med3Stack : Nat} {scPtr ptr limit anc abEnd : BitVec 64}
    {xs : List (BitVec 32)} {F : SepProp}
    [∀ vs, ElimBupd (post vs)] [∀ vs, ElimBupd (tailPost vs)]
    (hMed3None : P.fns 1 = none)
    (hMed3 : 64 ≤ xs.length →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full ptr xs 0 (4 * (xs.length / 8)) (7 * (xs.length / 8))
          (xs.length / 8) med3Stack)))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 11
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx)),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
          .int .w64 limit, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 anc, .int .w64 abEnd ]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 8
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 limit,
        .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 abEnd ] := by
  let n := xs.length / 8
  have hShr3 : BitVec.ofNat 64 xs.length >>> 3 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp [n, BitVec.toNat_ushiftRight]; omega
  have hMul28 : BitVec.ofNat 64 n * 28#64 = BitVec.ofNat 64 (4 * (7 * n)) := by
    apply BitVec.eq_of_toNat_eq; simp [n]; omega
  have hShl4 : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (4 * (4 * n)) := by
    apply BitVec.eq_of_toNat_eq; simp [n, BitVec.toNat_shiftLeft]; omega
  prog_steps
  rw [hShr3, hMul28, hShl4]
  by_cases h64 : 64 ≤ xs.length
  · have hGe64 : (64#64).ule (BitVec.ofNat 64 xs.length) = true := by
      simp [BitVec.ule]; omega
    simp only [hGe64, ↓reduceIte]
    prog_steps
    refine wpProgOps_call_depth_lemma (A := arm64V4Arch)
      (P_callee := ptsTo ptr .full (u32ListBytes xs)) (F := F)
      (Q_callee := (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full ptr xs 0 (4 * n) (7 * n) n med3Stack)).post
        [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 (4 * (4 * n))),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (7 * n))), .int .w64 (BitVec.ofNat 64 n)])
      ?_ Entails.rfl fun rets => ?_
    · refine wpProgCallN_ext (A := arm64V4Arch) hMed3None (hMed3 h64) ?_
        (fun _ => by
          dsimp only [envGetList, envGet, List.map, List.getD, Option.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          exact (show (_ ∗ emp) ⊢ _ by sep_perm))
      change ptsTo ptr .full (u32ListBytes xs) ⊢
        (V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU32Spec .full ptr xs 0 (4 * n) (7 * n) n med3Stack)).pre _ ∗ emp
      dsimp only [envGetList, envGet, List.map, List.getD, Option.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
        median3RecU32Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
      rw [sepConj_emp]
      exact pure_sepConj_intro_left
        ⟨by bv_omega, rfl, rfl, rfl, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩ Entails.rfl
    · change ((V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full ptr xs 0 (4 * n) (7 * n) n med3Stack)).post _ rets ∗ F) ⊢ _
      dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList]
      refine sepImp_elim (Bridges.matchGprList_elim 1 rets _
        (fun vals => F -∗ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab
          onExit [] (vals.reverse ++ _) _) fun rs hRsLen => sepImp_intro ?_)
      rcases rs with _ | ⟨retPtr, _ | _⟩ <;> try (simp at hRsLen)
      dsimp only [List.map, median3RecU32Spec, CallSpec.fn4, CallSpec.a64,
        CallSpec.listGetD, AbiVal.as64]
      refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ idx : Nat, ⌜idx < xs.length ∧ retPtr = ptr + BitVec.ofNat 64 (4 * idx)⌝ ∗
              ptsTo ptr .full (u32ListBytes xs)) ∗ F) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pivIdx => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜pivIdx < xs.length ∧ retPtr = ptr + BitVec.ofNat 64 (4 * pivIdx)⌝ ∗
            (ptsTo ptr .full (u32ListBytes xs) ∗ F)) ?_
      refine pure_sepConj_elim_left fun ⟨hPivLt, hRetEq⟩ => ?_
      subst hRetEq
      dsimp only [wpOps, wpTerm, List.reverse, List.append, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact hCont pivIdx hPivLt
  · have hGe64 : (64#64).ule (BitVec.ofNat 64 xs.length) = false := by
      simp [BitVec.ule]; omega
    simp only [hGe64, Bool.false_eq_true, ↓reduceIte]
    have hSpC := u32Array_split3 ptr .full xs (7 * n) (by omega) (by omega)
    have hSpB := u32Array_split3 ptr .full (xs.take (7 * n)) (4 * n)
      (by simp; omega) (by simp; omega)
    have hSpA := u32Array_split3 ptr .full ((xs.take (7 * n)).take (4 * n)) 0
      (by simp; omega) (by simp; omega)
    have hAddr0 : ptr + BitVec.ofNat 64 (4 * 0) = ptr := by bv_omega
    have hSpA' : ptsTo ptr .full (u32ListBytes ((xs.take (7 * n)).take (4 * n))) =
        ptsTo ptr .full (Arm64.leBytes32 (((xs.take (7 * n)).take (4 * n))[0]'(by simp; omega))) ∗
        ptsTo (ptr + BitVec.ofNat 64 (4 * (0 + 1))) .full
          (u32ListBytes (((xs.take (7 * n)).take (4 * n)).drop (0 + 1))) := by
      simpa [hAddr0, u32ListBytes] using hSpA
    rw [hSpC, hSpB, hSpA']
    prog_steps_block
    refine Entails.trans (by sep_perm :
      _ ⊢ (((ptsTo ptr .full (Arm64.leBytes32 (((xs.take (7 * n)).take (4 * n))[0]'(by simp; omega))) ∗
             ptsTo (ptr + BitVec.ofNat 64 (4 * (0 + 1))) .full
               (u32ListBytes (((xs.take (7 * n)).take (4 * n)).drop (0 + 1)))) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (4 * n))) .full
              (Arm64.leBytes32 ((xs.take (7 * n))[4 * n]'(by simp; omega))) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (4 * n + 1))) .full
              (u32ListBytes ((xs.take (7 * n)).drop (4 * n + 1)))) ∗
           ptsTo (ptr + BitVec.ofNat 64 (4 * (7 * n))) .full (Arm64.leBytes32 (xs[7 * n]'(by omega))) ∗
           ptsTo (ptr + BitVec.ofNat 64 (4 * (7 * n + 1))) .full (u32ListBytes (xs.drop (7 * n + 1)))) ∗
          F) ?_
    rw [← hSpA', ← hSpB, ← hSpC]
    have hChoice : ∀ (c1 c2 : Bool) (pA pB pC : BitVec 64),
        (if c1 = true then pA else if c2 = true then pC else pB) = pA ∨
        (if c1 = true then pA else if c2 = true then pC else pB) = pC ∨
        (if c1 = true then pA else if c2 = true then pC else pB) = pB := by
      intro c1 c2 pA pB pC; cases c1 <;> cases c2 <;> simp
    rcases hChoice _ _ ptr (ptr + BitVec.ofNat 64 (4 * (4 * n)))
        (ptr + BitVec.ofNat 64 (4 * (7 * n))) with hEq | hEq | hEq <;> rw [hEq]
    · simpa [hAddr0] using hCont 0 (by omega)
    · exact hCont (7 * n) (by omega)
    · exact hCont (4 * n) (by omega)

/-- `BLK 46 → BLK 76`: `limit == 0` fallback to eager `drift::sort<u32>`. -/
private theorem driftQuicksortU32_blk46_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d scLen mcs : Nat} {scPtr ptr cmp : BitVec 64}
    {xs : List (BitVec 32)} {F : SepProp}
    (hSortNone : P.fns 4 = none)
    (hSort : ext.calls 4 30 (V4CallSpec.ofCallSpecExact 30 6 0
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs))))
    (hLenLt : xs.length < 2 ^ 30)
    (hScCap : max (xs.length - xs.length / 2) 48 ≤ scLen)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (hPost : ∀ ys : List (BitVec 32), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
      ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 46
      [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  have hAddr16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
  prog_steps
  refine wpProgOps_call_depth_lemma (A := arm64V4Arch)
    (P_callee := ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen))
    (F := ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
    (Q_callee := (V4CallSpec.ofCallSpecExact 30 6 0
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs))).post
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 scPtr, .int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 1#64, .int .w64 cmp])
    ?_ (show _ ⊢ (_ ∗ _) by sep_perm) fun rets => ?_
  · refine wpProgCallN_ext (A := arm64V4Arch) hSortNone hSort ?_
      (fun _ => by
        dsimp only [envGetList, envGet, List.map, List.getD, Option.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact (show (_ ∗ emp) ⊢ _ by sep_perm))
    change (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen)) ⊢
      (V4CallSpec.ofCallSpecExact 30 6 0
        (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs))).pre _ ∗ emp
    dsimp only [envGetList, envGet, List.map, List.getD, Option.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      driftSortU32Spec, CallSpec.fn6_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [sepConj_emp]
    exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hLenLt, hScCap, hScBound⟩ Entails.rfl
  · change ((V4CallSpec.ofCallSpecExact 30 6 0
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs))).post _ rets ∗
      (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList]
    refine sepImp_elim (Bridges.matchGprList_elim 0 rets _
      (fun vals => _ -∗ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab
        onExit [] (vals.reverse ++ _) _) fun rs hRsLen => sepImp_intro ?_)
    rcases rs with _ | _ <;> try (simp at hRsLen)
    dsimp only [List.map, driftSortU32Spec, CallSpec.fn6_void, CallSpec.a64,
      CallSpec.listGetD, AbiVal.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ ys : List (BitVec 32), ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen)) ∗
          (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
           ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun ys => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
          (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
           ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
           ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)) ?_
    refine pure_sepConj_elim_left fun hSorted => ?_
    prog_steps
    exact hPost ys hSorted

/-- `BLK 11 → BLK 12 → BLK 13 / BLK 30`: loads `pivVal = xs[pivIdx]`, stores it to `ab 0 + 28`,
    and dispatches to equal-to-ancestor partition (`BLK 30`) or normal partition (`BLK 13`). -/
private theorem driftQuicksortU32_blk11_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d pivIdx curLim : Nat} {scPtr ptr ancPtr : BitVec 64}
    {xs : List (BitVec 32)} {anc : AncPivot 32} {slot28 : Option (BitVec 32)} {F : SepProp}
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hPivLt : pivIdx < xs.length)
    (hLimPos : 1 ≤ curLim) (hLimLt : curLim < 2 ^ 32)
    (hCont13 :
      (ptsTo ptr .full (u32ListBytes xs) ∗
        ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
        ancPivotU32Res anc xs ancPtr ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 13
        [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
          .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (BitVec.ofNat 64 (curLim - 1)),
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 (ab 0 + 32#64) ])
    (hCont30 :
      (∀ x ∈ xs, (xs[pivIdx]'hPivLt).toNat ≤ x.toNat) →
      (ptsTo ptr .full (u32ListBytes xs) ∗
        ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
        ancPivotU32Res anc xs ancPtr ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 30
        [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 (BitVec.ofNat 64 (curLim - 1)), .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 (ab 0 + 32#64) ]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗
      dq32Slot28Res ab slot28 ∗
      ancPivotU32Res anc xs ancPtr ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 11
      [ .int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx)),
        .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
        .int .w64 (BitVec.ofNat 64 curLim), .int .w64 (BitVec.ofNat 64 xs.length),
        .int .w64 ancPtr, .int .w64 (ab 0 + 32#64) ] := by
  have hSub : (ptr + BitVec.ofNat 64 (4 * pivIdx)) - ptr = BitVec.ofNat 64 (4 * pivIdx) := by
    bv_omega
  have hShl2 : BitVec.ofNat 64 xs.length <<< 2 = BitVec.ofNat 64 (4 * xs.length) :=
    bv64_ofNat_shl2 (by omega)
  have hLshr2 : BitVec.ofNat 64 (4 * pivIdx) >>> 2 = BitVec.ofNat 64 pivIdx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]; omega
  have hLimSub : BitVec.zeroExtend 64 ((BitVec.ofNat 64 curLim).truncate 32 - 1#32) =
      BitVec.ofNat 64 (curLim - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hSlot28 : (ab 0 + 32#64) + 18446744073709551612#64 = ab 0 + 28#64 := by bv_omega
  have hSplit := u32Array_split3 ptr .full xs pivIdx hPivLt (by omega)
  rw [hSplit]
  have hAfterStore :
      (ptsTo ptr .full (u32ListBytes xs) ∗
        ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
        ancPivotU32Res anc xs ancPtr ∗ F) ⊢
      if (ancPtr == 0#64) = true then
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU32_l2 ab post tailPost onExit 13
          [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
            .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (BitVec.ofNat 64 (curLim - 1)),
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
            .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
            .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 (ab 0 + 32#64) ]
      else
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU32_l2 ab post tailPost onExit 12
          [ .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hPivLt)),
            .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
            .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (BitVec.ofNat 64 (curLim - 1)),
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
            .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
            .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 (ab 0 + 32#64) ] := by
    cases anc with
    | none =>
      dsimp only [ancPivotU32Res]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜ancPtr = 0#64⌝ ∗ (ptsTo ptr .full (u32ListBytes xs) ∗
            ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗ F)) ?_
      refine pure_sepConj_elim_left fun hAnc0 => ?_
      subst hAnc0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine Entails.trans ?_ hCont13
      dsimp only [ancPivotU32Res]
      refine Entails.trans (pure_sepConj_intro_left (rfl : (0#64 : BitVec 64) = 0#64) Entails.rfl) ?_
      sep_perm
    | some p =>
      rcases p with ⟨a, dq, v⟩
      dsimp only [ancPivotU32Res]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜ancPtr = a ∧ a ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗
            (ptsTo a dq (Arm64.leBytes32 v) ∗ ptsTo ptr .full (u32ListBytes xs) ∗
             ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗ F)) ?_
      refine pure_sepConj_elim_left fun ⟨hAncEq, hAncNe, hAllV⟩ => ?_
      subst ancPtr
      have hBeqFalse : (a == 0#64) = false := beq_false_of_ne hAncNe
      simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      by_cases hUle : (xs[pivIdx]'hPivLt).ule v = true
      · simp only [hUle, ↓reduceIte]
        have hPivLeV : (xs[pivIdx]'hPivLt).toNat ≤ v.toNat := by simpa [BitVec.ule] using hUle
        have hAllPiv : ∀ x ∈ xs, (xs[pivIdx]'hPivLt).toNat ≤ x.toNat :=
          fun x hx => Nat.le_trans hPivLeV (hAllV x hx)
        refine Entails.trans ?_ (hCont30 hAllPiv)
        dsimp only [ancPivotU32Res]
        refine Entails.trans (pure_sepConj_intro_left
          (φ := a = a ∧ a ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat) ⟨rfl, hAncNe, hAllV⟩ Entails.rfl) ?_
        sep_perm
      · simp only [Bool.not_eq_true] at hUle
        simp only [hUle, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ hCont13
        dsimp only [ancPivotU32Res]
        refine Entails.trans (pure_sepConj_intro_left
          (φ := a = a ∧ a ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat) ⟨rfl, hAncNe, hAllV⟩ Entails.rfl) ?_
        sep_perm
  cases slot28 with
  | none =>
    dsimp only [dq32Slot28Res]
    prog_steps
    simp only [val_encodeLE_w32, hSub, hShl2, hLshr2, hLimSub]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ptr .full (u32ListBytes (xs.take pivIdx)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * pivIdx)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (pivIdx + 1))) .full (u32ListBytes (xs.drop (pivIdx + 1)))) ∗
          ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
          ancPivotU32Res anc xs ancPtr ∗ F) ?_
    rw [← hSplit]
    exact hAfterStore
  | some oldV =>
    dsimp only [dq32Slot28Res]
    prog_steps
    simp only [val_encodeLE_w32, hSub, hShl2, hLshr2, hLimSub]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ptr .full (u32ListBytes (xs.take pivIdx)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * pivIdx)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (pivIdx + 1))) .full (u32ListBytes (xs.drop (pivIdx + 1)))) ∗
          ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (xs[pivIdx]'hPivLt)) ∗
          ancPivotU32Res anc xs ancPtr ∗ F) ?_
    rw [← hSplit]
    exact hAfterStore

private def driftQsortU32FullSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr driftQuicksortU32CanonAtom.id
  | 1 => pl.resolveTarget (.sym driftSymMedian3 false) 0
  | 2 => pl.resolveTarget (.sym driftSymSort8 false) 0
  | 3 => pl.resolveTarget (.sym driftSymMemcpy false) 0
  | 4 => pl.resolveTarget (.sym driftSymSort false) 0
  | _ => 0#64

private def driftQsortU32FullExt (pl : LinkPlacement) (maxLen scLen mcs : Nat) : Arm64EnvCtx where
  symAddr := driftQsortU32FullSymAddr pl
  callConvs := rustStdCallConvTable
  calls := fun sym cc spec =>
    (sym = 1 ∧ cc = 21 ∧
      ∃ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 32)) (iA iB iC n : Nat),
        n ≤ maxLen / 8 ∧
        spec = V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU32Spec dq base sub iA iB iC n (median3StackNeed n))) ∨
    (sym = 2 ∧ cc = 15 ∧
      ∃ (dq : Dfrac) (sub : List (BitVec 32)),
        spec = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU32Spec dq sub)) ∨
    (sym = 3 ∧ cc = 15 ∧
      ∃ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
        spec = V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs)) ∨
    (sym = 4 ∧ cc = 30 ∧
      ∃ (sub : List (BitVec 32)),
        sub.length ≤ maxLen ∧
        spec = V4CallSpec.ofCallSpecExact 30 6 0
          (driftSortU32Spec sub scLen true (driftSortEagerU32StackNeed mcs)))
  callsInd := fun _ _ _ => False

private def driftQsortU32FullStackOf (maxLen mcs d : Nat) : SymId → Nat
  | 0 => 128 * d + max (driftSortEagerU32StackNeed mcs) (median3StackNeed (maxLen / 8))
  | 1 => median3StackNeed (maxLen / 8)
  | 2 => 0
  | 3 => mcs
  | 4 => driftSortEagerU32StackNeed mcs
  | _ => 0

private def driftQsortU32Prog : MidProg :=
  MidProg.add MidProg.empty 0 { fn := driftQuicksortU32_l2, cc := 35 }

private theorem driftQsortU32FullLinked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (maxLen scLen mcs : Nat)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 =
      pl.atomAddr driftQuicksortU32CanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU32CanonAtom pl)
    (hMedian3 : ∀ (dq : Dfrac) (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ maxLen / 8 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU32Spec dq base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU32Spec dq ys))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 32)),
      ys.length ≤ maxLen →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU32Spec ys scLen true (driftSortEagerU32StackNeed mcs))) :
    Arm64ProgLinkedDepth onExit ctx driftQsortU32Prog
      (driftQsortU32FullExt pl maxLen scLen mcs)
      (driftQsortU32FullStackOf maxLen mcs) .sysv := by
  refine arm64ProgLinkedDepth_single (sym := 0) (ccId := 35) (cc := cc7_0)
    (fn := driftQuicksortU32_l2) ?_ (show rustStdCallConvTable.lookup 35 = some cc7_0 by decide) ?_
  · intro d s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, dq, base, sub, iA, iB, iC, n, hn, rfl⟩ |
      ⟨rfl, rfl, dq, sub, rfl⟩ |
      ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩ |
      ⟨rfl, rfl, sub, hSubLen, rfl⟩
    · have hCc : c = cc4_1 := by
        have : rustStdCallConvTable.lookup 21 = some cc4_1 := by decide
        exact Option.some.inj (hLk.symm.trans this)
      subst hCc
      have hSigEq : sig = CallSig.c 4 1 (median3StackNeed (maxLen / 8)) .sysv := by
        simpa [callConvToCallSig?_cc4_1, driftQsortU32FullStackOf] using hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 21) (nArgs := 4) (nRets := 1) rfl
        (dq32_median3StackNeed_mono hn) (hMedian3 dq base sub iA iB iC n hn) (by omega) (by omega)
    · have hCc : c = cc3_0 := by
        have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
        exact Option.some.inj (hLk.symm.trans this)
      subst hCc
      have hSigEq : sig = CallSig.c 3 0 0 .sysv := by
        simpa [callConvToCallSig?_cc3_0, driftQsortU32FullStackOf] using hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 15) (nArgs := 3) (nRets := 0) rfl
        (by simp [sort8StableStackNeed]) (hSort8 dq sub) (by omega) (by omega)
    · have hCc : c = cc3_0 := by
        have : rustStdCallConvTable.lookup 15 = some cc3_0 := by decide
        exact Option.some.inj (hLk.symm.trans this)
      subst hCc
      have hSigEq : sig = CallSig.c 3 0 mcs .sysv := by
        simpa [callConvToCallSig?_cc3_0, driftQsortU32FullStackOf] using hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 15) (nArgs := 3) (nRets := 0) rfl
        (Nat.le_refl _) (hMemcpy dq dstBs srcBs) (by omega) (by omega)
    · have hCc : c = cc6_0 := by
        have : rustStdCallConvTable.lookup 30 = some cc6_0 := by decide
        exact Option.some.inj (hLk.symm.trans this)
      subst hCc
      have hSigEq : sig = CallSig.c 6 0 (driftSortEagerU32StackNeed mcs) .sysv := by
        simpa [callConvToCallSig?_cc6_0, driftQsortU32FullStackOf] using hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 30) (nArgs := 6) (nRets := 0) rfl
        (Nat.le_refl _) (hDriftSort sub hSubLen) (by omega) (by omega)
  · intro d envCtx hSym hInd hCc hCalls
    have hStackEq : driftQsortU32FullStackOf maxLen mcs (d + 1) 0 =
        128 + driftQsortU32FullStackOf maxLen mcs d 0 := by
      simp only [driftQsortU32FullStackOf]; omega
    rw [hStackEq]
    refine driftQuicksortU32_lowerSound onExit pl ctx envCtx
      (driftQsortU32FullStackOf maxLen mcs d 0)
      (fun desc => driftQsortU32FullStackOf maxLen mcs d desc.sym)
      hCode hVen ?_ ?_
    · intro desc hMem
      obtain ⟨_, _, hCases⟩ := driftQuicksortU32_callees_meta desc hMem
      rcases hCases with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ <;>
        · rw [hS]; simp only [driftQsortU32FullStackOf, driftSortEagerU32StackNeed,
            driftQuicksortSmallU32StackNeed]; omega
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      obtain ⟨hFlav, hAdd, hCases⟩ := driftQuicksortU32_callees_meta desc hMem
      rw [hFlav] at hSig
      have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
      rw [hAdd]
      rcases hCases with ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩ | ⟨hS, hT⟩
      · rw [hT]; exact ⟨rfl, by simpa [hS, driftQsortU32FullExt, driftQsortU32FullSymAddr, hSelf] using hFn⟩
      · rw [hT]; exact ⟨rfl, by simpa [hS, driftQsortU32FullExt, driftQsortU32FullSymAddr] using hFn⟩
      · rw [hT]; exact ⟨rfl, by simpa [hS, driftQsortU32FullExt, driftQsortU32FullSymAddr] using hFn⟩
      · rw [hT]; exact ⟨rfl, by simpa [hS, driftQsortU32FullExt, driftQsortU32FullSymAddr] using hFn⟩
      · rw [hT]; exact ⟨rfl, by simpa [hS, driftQsortU32FullExt, driftQsortU32FullSymAddr] using hFn⟩

set_option maxHeartbeats 800000 in
/-- Core depth-indexed self-recursive `wpProgCallN` proof for `stable::quicksort<u32 / char>`. -/
private theorem driftQuicksortU32_wpProgCallN
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (maxLen scLen mcs : Nat)
    (hMaxLt : maxLen < 2 ^ 30) (hScCap : max maxLen 48 ≤ scLen) (hScBound : 4 * scLen ≤ 2 ^ 63) :
    ∀ (d : Nat) (curLim : Nat) (xs : List (BitVec 32)) (anc : AncPivot 32)
      (ptr scPtr x4 ancPtr cmp : BitVec 64),
      curLim ≤ d → xs.length ≤ maxLen → curLim < 2 ^ 32 →
      x4.truncate 32 = BitVec.ofNat 32 curLim →
      (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ancPivotU32Res anc xs ancPtr) ⊢
      wpProgCallN arm64V4Arch .erased driftQsortU32Prog
        (driftQsortU32FullExt pl maxLen scLen mcs) { tlsBase := 0#64 } (fun o _ => onExit o)
        (d + 1) 0 35
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 scPtr, .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 x4, .int .w64 ancPtr, .int .w64 cmp]
        (fun rets =>
          ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
            ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ancPivotU32Res anc xs ancPtr) := by
  have hScMax : maxLen ≤ scLen := Nat.le_trans (Nat.le_max_left _ _) hScCap
  have hSc48 : 48 ≤ scLen := Nat.le_trans (Nat.le_max_right _ _) hScCap
  intro d
  induction d with
  | zero =>
    intro curLim xs anc ptr scPtr x4 ancPtr cmp hLimLe hXsLe hLimLt hX4
    have hLim0 : curLim = 0 := by omega
    subst hLim0
    refine wpProgCallN_enter (A := arm64V4Arch) (P := driftQsortU32Prog) (sym := 0) (cc := 35)
      (mf := { fn := driftQuicksortU32_l2, cc := 35 }) (by rfl) rfl fun ab _ => ?_
    change ((ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ancPivotU32Res anc xs ancPtr) ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab) ⊢
      wpFnTerm _ _ _ _ _ _
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗ _))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗ _))
        _ _
    rw [midAllocaRes_arm64_eq, dq32_allocaRes_eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit (ab 0) 32 ∗ ptsTo ptr .full (u32ListBytes xs) ∗
            ptsToUninit scPtr (4 * scLen) ∗ ancPivotU32Res anc xs ancPtr)) ?_
    refine pure_sepConj_elim_left fun hAbBound => ?_
    refine Entails.trans (sepConj_mono (dq32_alloca32_split (ab 0)) Entails.rfl) ?_
    have hAddr16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
    prog_steps
    simp only [val_encodeLE_w64]
    by_cases hBig : 33 ≤ xs.length
    · have hGe : (33#64).ule (BitVec.ofNat 64 xs.length) = true := by simp [BitVec.ule]; omega
      simp only [hGe, ↓reduceIte]
      prog_steps
      simp only [hX4, beq_self_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
             ptsToUninit (ab 0 + 28#64) 4 ∗ ancPivotU32Res anc xs ancPtr)) ?_
      refine driftQuicksortU32_blk46_wp (mcs := mcs) rfl
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, xs, hXsLe, rfl⟩)))
        (by omega) (by omega) hScBound fun ys hSorted => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 8 ∗
              ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4) ∗
            (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine Entails.trans (sepConj_mono (dq32_alloca32_merge_bupd (ab 0) cmp (BitVec.ofNat 64 scLen))
        Entails.rfl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBound Entails.rfl)
        (pure_sepConj_intro_left (rfl : ([] : List Val) = [])
          (Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
            (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs ys'⌝ ∗
              ptsTo ptr .full (u32ListBytes ys') ∗ ptsToUninit scPtr (4 * scLen) ∗
              ancPivotU32Res anc xs ancPtr) ys)))) ?_
      sep_perm
    · have hGe : (33#64).ule (BitVec.ofNat 64 xs.length) = false := by simp [BitVec.ule]; omega
      simp only [hGe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
            (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
             ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine driftQuicksortU32_small_wp rfl
        (fun dq sub => Or.inr (Or.inl ⟨rfl, rfl, dq, sub, rfl⟩))
        (by omega) (fun _ => by omega) hScBound fun ys hSorted => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 8 ∗
              ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4) ∗
            (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine Entails.trans (sepConj_mono (dq32_alloca32_merge_bupd (ab 0) cmp (BitVec.ofNat 64 scLen))
        Entails.rfl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBound Entails.rfl)
        (pure_sepConj_intro_left (rfl : ([] : List Val) = [])
          (Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
            (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs ys'⌝ ∗
              ptsTo ptr .full (u32ListBytes ys') ∗ ptsToUninit scPtr (4 * scLen) ∗
              ancPivotU32Res anc xs ancPtr) ys)))) ?_
      sep_perm
  | succ d ih =>
    intro curLim xs anc ptr scPtr x4 ancPtr cmp hLimLe hXsLe hLimLt hX4
    refine wpProgCallN_enter (A := arm64V4Arch) (P := driftQsortU32Prog) (sym := 0) (cc := 35)
      (mf := { fn := driftQuicksortU32_l2, cc := 35 }) (by rfl) rfl fun ab _ => ?_
    change ((ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ancPivotU32Res anc xs ancPtr) ∗
      midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab) ⊢
      wpFnTerm _ _ _ _ _ _
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗ _))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftQuicksortU32_l2.allocas ab ∗ _))
        _ _
    rw [midAllocaRes_arm64_eq, dq32_allocaRes_eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit (ab 0) 32 ∗ ptsTo ptr .full (u32ListBytes xs) ∗
            ptsToUninit scPtr (4 * scLen) ∗ ancPivotU32Res anc xs ancPtr)) ?_
    refine pure_sepConj_elim_left fun hAbBound => ?_
    have hSlot28Ne : ab 0 + 28#64 ≠ 0#64 := dq32_alloca32_slot28_ne_zero hAbBound
    refine Entails.trans (sepConj_mono (dq32_alloca32_split (ab 0)) Entails.rfl) ?_
    have hAddr16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
    let ext := driftQsortU32FullExt pl maxLen scLen mcs
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) ∗
            (⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
              ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
              ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
              ancPivotU32Res anc xs ancPtr))
    -- Inner strong induction on slice length at BLK 7
    have hLoop7 : ∀ (n : Nat) (curXs : List (BitVec 32)) (curAnc : AncPivot 32)
        (slot28 : Option (BitVec 32))
        (curLim' : Nat) (curPtr curAncPtr : BitVec 64) (R : SepProp),
        curXs.length = n →
        33 ≤ curXs.length → curXs.length ≤ maxLen →
        curLim' ≤ d + 1 → curLim' < 2 ^ 32 →
        (∀ ys : List (BitVec 32), StableSortedByKey BitVec.toNat curXs ys →
          (ptsTo curPtr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ptsToUninit (ab 0) 8 ∗
            ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
            ptsToUninit (ab 0 + 24#64) 4 ∗
            ptsToUninit (ab 0 + 28#64) 4 ∗
            ancPivotU32Res curAnc curXs curAncPtr ∗ R) ⊢ post []) →
        (ptsTo curPtr .full (u32ListBytes curXs) ∗ ptsToUninit scPtr (4 * scLen) ∗
          ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
          ptsToUninit (ab 0 + 24#64) 4 ∗
          dq32Slot28Res ab slot28 ∗
          ancPivotU32Res curAnc curXs curAncPtr ∗ R) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased driftQsortU32Prog ext { tlsBase := 0#64 }
          (fun o _ => onExit o) (d + 1)) .erased ext { tlsBase := 0#64 }
          driftQuicksortU32_l2 ab post post (fun o _ => onExit o) 7
          [.int .w64 scPtr, .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 curLim'),
           .int .w64 (BitVec.ofNat 64 curXs.length), .int .w64 curAncPtr,
           .int .w64 (ab 0 + 32#64)] := by
      intro n
      refine Nat.strongRecOn n fun n ihLen curXs curAnc slot28 curLim' curPtr curAncPtr R
        hN hLenLo hLenLe hLim'Le hLim'Lt hDone => ?_
      subst hN
      prog_steps
      cases curLim' with
      | zero =>
        have hEq0 : ((BitVec.ofNat 64 0).truncate 32 == 0#32) = true := by decide
        simp only [hEq0, ↓reduceIte]
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo curPtr .full (u32ListBytes curXs) ∗ ptsToUninit scPtr (4 * scLen) ∗
              ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
               dq32Slot28Res ab slot28 ∗ ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
        refine driftQuicksortU32_blk46_wp (mcs := mcs) rfl
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, curXs, hLenLe, rfl⟩)))
          (by omega) (by omega) hScBound fun ys hSorted => ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ dq32Slot28Res ab slot28 ∗
              (ptsTo curPtr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
               ptsToUninit (ab 0) 8 ∗
               ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
               ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
               ptsToUninit (ab 0 + 24#64) 4 ∗
               ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
        refine Entails.trans (sepConj_mono (dq32Slot28Res_to_uninit ab slot28) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        exact Entails.trans (bupd_mono (Entails.trans (by sep_perm : _) (hDone ys hSorted)))
          dq32_bupd_elim_post
      | succ lim' =>
        have hEq0 : ((BitVec.ofNat 64 (lim' + 1)).truncate 32 == 0#32) = false := by
          apply beq_false_of_ne
          intro h
          have h1 : ((BitVec.ofNat 64 (lim' + 1)).truncate 32).toNat = 0 := by rw [h]; rfl
          simp at h1; omega
        simp only [hEq0, Bool.false_eq_true, ↓reduceIte]
        -- BLK 8..10 choose pivot
        refine driftQuicksortU32_choose_pivot_bounded_wp (med3Stack := median3StackNeed (curXs.length / 8))
          rfl
          (fun _ => Or.inl ⟨rfl, rfl, .full, curPtr, curXs, 0,
            4 * (curXs.length / 8), 7 * (curXs.length / 8), curXs.length / 8,
            Nat.div_le_div_right hLenLe, rfl⟩)
          hLenLo (by omega) fun pivIdx hPivLt => ?_
        -- BLK 11..12 load pivot, store to ab 0 + 28, check ancestor
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo curPtr .full (u32ListBytes curXs) ∗
              dq32Slot28Res ab slot28 ∗
              ancPivotU32Res curAnc curXs curAncPtr ∗
              (ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
               ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
               ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
               ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ?_
        -- Shared BLK 30 handler (used from both BLK 12 eq-anc and BLK 13 leftLen=0)
        have hBlk30 :
            (∀ x ∈ curXs, (curXs[pivIdx]'hPivLt).toNat ≤ x.toNat) →
            (ptsTo curPtr .full (u32ListBytes curXs) ∗
              ptsToUninit scPtr (4 * scLen) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              (ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
               ancPivotU32Res curAnc curXs curAncPtr ∗
               ptsToUninit (ab 0) 8 ∗
               ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
               ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ⊢
            wpBlockTerm (progArchN arm64V4Arch .erased driftQsortU32Prog ext { tlsBase := 0#64 }
              (fun o _ => onExit o) (d + 1)) .erased ext { tlsBase := 0#64 }
              driftQuicksortU32_l2 ab post post (fun o _ => onExit o) 30
              [ .int .w64 scPtr, .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 pivIdx),
                .int .w64 (BitVec.ofNat 64 lim'), .int .w64 (BitVec.ofNat 64 curXs.length),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * curXs.length)),
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 (ab 0 + 32#64) ] := by
          intro hAllGe
          refine driftQuicksortU32_eq_anc_part_wp (mcs := mcs) rfl
            (fun dq dstBs srcBs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩)))
            hLenLo (by omega) (by omega) hScBound hPivLt hAllGe
            (fun ys hSorted => ?_) ?_
          · refine Entails.trans (by sep_perm :
              _ ⊢ ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                  (ptsTo curPtr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
                   ptsToUninit (ab 0) 8 ∗
                   ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                   ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                   ptsToUninit (ab 0 + 24#64) 4 ∗
                   ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
            refine Entails.trans (sepConj_mono (dq32_ptsTo_leBytes32_to_uninit _ _) Entails.rfl) ?_
            refine Entails.trans (bupd_frame_r _ _) ?_
            exact Entails.trans (bupd_mono (Entails.trans (by sep_perm : _) (hDone ys hSorted)))
              dq32_bupd_elim_post
          · intro leWs gtWs hLePos hGtPos
            have hSumLen : leWs.length + gtWs.length = curXs.length :=
              sortFilterLe_gt_len (curXs[pivIdx]'hPivLt).toNat curXs
            have hGtLt : gtWs.length < curXs.length := by omega
            have hArrEq := dq32_u32List_append_split curPtr .full leWs gtWs (by omega)
            rw [hArrEq]
            prog_steps_block
            by_cases hGtBig : 33 ≤ gtWs.length
            · have hGe33 : (33#64).ule (BitVec.ofNat 64 gtWs.length) = true := by
                simp [BitVec.ule]; omega
              simp only [hGe33, ↓reduceIte]
              prog_steps_block
              refine Entails.trans (pure_sepConj_intro_left (rfl : (0#64 : BitVec 64) = 0#64) Entails.rfl) ?_
              refine Entails.trans (by
                dsimp only [dq32Slot28Res, ancPivotU32Res]; sep_perm :
                _ ⊢ ptsTo (curPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes gtWs) ∗
                    ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
                    ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                    ptsToUninit (ab 0 + 24#64) 4 ∗
                    dq32Slot28Res ab (some (curXs[pivIdx]'hPivLt)) ∗
                    ancPivotU32Res none gtWs 0#64 ∗
                    (ptsTo curPtr .full (u32ListBytes leWs) ∗
                     ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
              refine ihLen gtWs.length hGtLt gtWs none (some (curXs[pivIdx]'hPivLt)) lim'
                (curPtr + BitVec.ofNat 64 (4 * leWs.length)) 0#64
                (ptsTo curPtr .full (u32ListBytes leWs) ∗
                 ancPivotU32Res curAnc curXs curAncPtr ∗ R)
                rfl hGtBig (by omega) (by omega) (by omega) fun gtSorted hGtSorted => ?_
              have hCombSorted : StableSortedByKey BitVec.toNat curXs (leWs ++ gtSorted) :=
                StableSortedByKey.of_partition_le (curXs[pivIdx]'hPivLt).toNat hAllGe hGtSorted
              have hGtLenEq : gtSorted.length = gtWs.length := hGtSorted.length_eq
              have hMerge := dq32_u32List_append_split curPtr .full leWs gtSorted (by omega)
              refine Entails.trans (by sep_perm :
                _ ⊢ (ptsTo curPtr .full (u32ListBytes leWs) ∗
                     ptsTo (curPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes gtSorted)) ∗
                    ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
                    ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                    ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
                    ancPivotU32Res curAnc curXs curAncPtr ∗ R) ?_
              rw [← hMerge]
              exact hDone (leWs ++ gtSorted) hCombSorted
            · have hGe33 : (33#64).ule (BitVec.ofNat 64 gtWs.length) = false := by
                simp [BitVec.ule]; omega
              simp only [hGe33, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo (curPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes gtWs) ∗
                    ptsToUninit scPtr (4 * scLen) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                    (ptsTo curPtr .full (u32ListBytes leWs) ∗
                     ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                     ancPivotU32Res curAnc curXs curAncPtr ∗
                     ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                     ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ?_
              refine driftQuicksortU32_small_wp rfl
                (fun dq sub => Or.inr (Or.inl ⟨rfl, rfl, dq, sub, rfl⟩))
                (by omega) (fun _ => by omega) hScBound fun gtSorted hGtSorted => ?_
              have hCombSorted : StableSortedByKey BitVec.toNat curXs (leWs ++ gtSorted) :=
                StableSortedByKey.of_partition_le (curXs[pivIdx]'hPivLt).toNat hAllGe hGtSorted
              have hGtLenEq : gtSorted.length = gtWs.length := hGtSorted.length_eq
              have hMerge := dq32_u32List_append_split curPtr .full leWs gtSorted (by omega)
              refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                    ((ptsTo curPtr .full (u32ListBytes leWs) ∗
                      ptsTo (curPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes gtSorted)) ∗
                     ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
                     ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                     ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                     ptsToUninit (ab 0 + 24#64) 4 ∗
                     ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
              rw [← hMerge]
              refine Entails.trans (sepConj_mono (dq32_ptsTo_leBytes32_to_uninit _ _) Entails.rfl) ?_
              refine Entails.trans (bupd_frame_r _ _) ?_
              exact Entails.trans (bupd_mono (Entails.trans (by sep_perm : _)
                (hDone (leWs ++ gtSorted) hCombSorted))) dq32_bupd_elim_post
        refine driftQuicksortU32_blk11_wp hLenLo (by omega) hPivLt (by omega) hLim'Lt ?_ ?_
        · -- BLK 13: normal `< pivot` partition
          refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo curPtr .full (u32ListBytes curXs) ∗
                ptsToUninit scPtr (4 * scLen) ∗
                ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                (ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                 ancPivotU32Res curAnc curXs curAncPtr ∗
                 ptsToUninit (ab 0) 8 ∗
                 ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                 ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ?_
          refine driftQuicksortU32_normal_part_wp (mcs := mcs) rfl
            (fun dq dstBs srcBs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩)))
            hLenLo (by omega) (by omega) hScBound hPivLt
            (fun hAllGe => by
              have hLimEq : lim' + 1 - 1 = lim' := Nat.add_sub_cancel lim' 1
              rw [hLimEq]
              exact hBlk30 hAllGe) ?_
          · -- BLK 28: recursive self-call on rightWs, then leftWs via BLK 7 or BLK 29→1
            intro leftWs rightWs hLeftPos hRightPos
            have hLimEq : lim' + 1 - 1 = lim' := Nat.add_sub_cancel lim' 1
            rw [hLimEq]
            have hSumLen : leftWs.length + rightWs.length = curXs.length :=
              sortFilterLt_ge_len (curXs[pivIdx]'hPivLt).toNat curXs
            have hLeftLt : leftWs.length < curXs.length := by omega
            have hRightLt : rightWs.length < curXs.length := by omega
            have hArrEq := dq32_u32List_append_split curPtr .full leftWs rightWs (by omega)
            rw [hArrEq]
            have hSub28 : (ab 0 + 32#64) - 4#64 = ab 0 + 28#64 := by bv_omega
            have hLim'Zext : BitVec.zeroExtend 64 ((BitVec.ofNat 64 lim').truncate 32) =
                BitVec.ofNat 64 lim' := by
              apply BitVec.eq_of_toNat_eq; simp; omega
            have hRightAllGe : ∀ x ∈ rightWs, (curXs[pivIdx]'hPivLt).toNat ≤ x.toNat := by
              intro x hx
              simp only [rightWs, sortFilterGe, List.mem_filter, decide_eq_true_eq] at hx
              exact hx.2
            have hLeftSub : ∀ x ∈ leftWs, x ∈ curXs := by
              intro x hx
              simp only [leftWs, sortFilterLt, List.mem_filter] at hx
              exact hx.1
            prog_steps
            simp only [hLim'Zext]
            refine wpProgOps_call_depth_lemma (A := arm64V4Arch)
              (P_callee := ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightWs) ∗
                ptsToUninit scPtr (4 * scLen) ∗
                ancPivotU32Res (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt)) rightWs (ab 0 + 28#64))
              (F := ptsTo curPtr .full (u32ListBytes leftWs) ∗
                ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                ancPivotU32Res curAnc curXs curAncPtr ∗
                ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ R)
              (Q_callee := fun rets =>
                ⌜rets = []⌝ ∗ ∃ₛ rightSorted : List (BitVec 32),
                  ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
                  ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗
                  ptsToUninit scPtr (4 * scLen) ∗
                  ancPivotU32Res (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt)) rightWs (ab 0 + 28#64))
              ?_ ?_ fun rets => ?_
            · exact ih lim' rightWs (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt))
                (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) scPtr
                (BitVec.ofNat 64 lim') (ab 0 + 28#64) cmp
                (by omega) (by omega) (by omega)
                (by apply BitVec.eq_of_toNat_eq; simp)
            · change _ ⊢ ((ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightWs) ∗
                  ptsToUninit scPtr (4 * scLen) ∗
                  ancPivotU32Res (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt)) rightWs (ab 0 + 28#64)) ∗ _)
              dsimp only [ancPivotU32Res]
              refine Entails.trans (pure_sepConj_intro_left
                (φ := ab 0 + 28#64 = ab 0 + 28#64 ∧ ab 0 + 28#64 ≠ 0#64 ∧
                  ∀ x ∈ rightWs, (curXs[pivIdx]'hPivLt).toNat ≤ x.toNat)
                ⟨rfl, hSlot28Ne, hRightAllGe⟩ Entails.rfl) ?_
              sep_perm
            · change ((⌜rets = []⌝ ∗ ∃ₛ rightSorted : List (BitVec 32),
                  ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
                  ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗
                  ptsToUninit scPtr (4 * scLen) ∗
                  ancPivotU32Res (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt)) rightWs (ab 0 + 28#64)) ∗
                (ptsTo curPtr .full (u32ListBytes leftWs) ∗
                 ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                 ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                 ancPivotU32Res curAnc curXs curAncPtr ∗
                 ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ⊢ _
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜rets = []⌝ ∗
                    ((∃ₛ rightSorted : List (BitVec 32),
                       ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
                       ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗
                       ptsToUninit scPtr (4 * scLen) ∗
                       ancPivotU32Res (some (ab 0 + 28#64, .full, curXs[pivIdx]'hPivLt)) rightWs (ab 0 + 28#64)) ∗
                     (ptsTo curPtr .full (u32ListBytes leftWs) ∗
                      ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                      ancPivotU32Res curAnc curXs curAncPtr ∗
                      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ R))) ?_
              refine pure_sepConj_elim_left fun hRets => ?_
              subst hRets
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun rightSorted => ?_
              dsimp only [ancPivotU32Res]
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
                    (ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                     ptsTo curPtr .full (u32ListBytes leftWs) ∗
                     ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗
                     ptsToUninit scPtr (4 * scLen) ∗
                     ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                     ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                     ancPivotU32Res curAnc curXs curAncPtr ∗
                     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ?_
              refine pure_sepConj_elim_left fun hRightSorted => ?_
              have hRightLenEq : rightSorted.length = rightWs.length := hRightSorted.length_eq
              prog_steps_block
              by_cases hLeftBig : 33 ≤ leftWs.length
              · have hGe33 : (33#64).ule (BitVec.ofNat 64 leftWs.length) = true := by
                  simp [BitVec.ule]; omega
                simp only [hGe33, ↓reduceIte]
                have hAncWeak : ancPivotU32Res curAnc curXs curAncPtr ⊢
                    (⌜∀ p dq v, curAnc = some (p, dq, v) → ∀ x ∈ curXs, v.toNat ≤ x.toNat⌝ ∗
                     ancPivotU32Res curAnc leftWs curAncPtr) := by
                  cases curAnc with
                  | none =>
                    dsimp only [ancPivotU32Res]
                    exact pure_sepConj_intro_left (fun _ _ _ h => by cases h) Entails.rfl
                  | some p =>
                    rcases p with ⟨a, dq, v⟩
                    dsimp only [ancPivotU32Res]
                    refine pure_sepConj_elim_left fun ⟨h1, h2, hAll⟩ => ?_
                    refine pure_sepConj_intro_left (fun p' dq' v' hEq => by cases hEq; exact hAll) ?_
                    exact pure_sepConj_intro_left ⟨h1, h2, fun y hy => hAll y (hLeftSub y hy)⟩ Entails.rfl
                refine Entails.trans (by sep_perm :
                  _ ⊢ ancPivotU32Res curAnc curXs curAncPtr ∗
                      (ptsTo curPtr .full (u32ListBytes leftWs) ∗ ptsToUninit scPtr (4 * scLen) ∗
                       ptsToUninit (ab 0) 8 ∗
                       ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                       ptsToUninit (ab 0 + 24#64) 4 ∗
                       ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                       ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗ R)) ?_
                refine Entails.trans (sepConj_mono hAncWeak Entails.rfl) ?_
                refine Entails.trans (by
                  dsimp only [dq32Slot28Res]; sep_perm :
                  _ ⊢ ⌜∀ p dq v, curAnc = some (p, dq, v) → ∀ x ∈ curXs, v.toNat ≤ x.toNat⌝ ∗
                      (ptsTo curPtr .full (u32ListBytes leftWs) ∗ ptsToUninit scPtr (4 * scLen) ∗
                       ptsToUninit (ab 0) 8 ∗
                       ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                       ptsToUninit (ab 0 + 24#64) 4 ∗
                       dq32Slot28Res ab (some (curXs[pivIdx]'hPivLt)) ∗
                       ancPivotU32Res curAnc leftWs curAncPtr ∗
                       (ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗ R))) ?_
                refine pure_sepConj_elim_left fun hAncRestore => ?_
                refine ihLen leftWs.length hLeftLt leftWs curAnc (some (curXs[pivIdx]'hPivLt)) lim' curPtr curAncPtr
                  (ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗ R)
                  rfl hLeftBig (by omega) (by omega) (by omega) fun leftSorted hLeftSorted => ?_
                have hCombSorted : StableSortedByKey BitVec.toNat curXs (leftSorted ++ rightSorted) :=
                  StableSortedByKey.of_partition_lt (curXs[pivIdx]'hPivLt).toNat hLeftSorted hRightSorted
                have hLeftLenEq : leftSorted.length = leftWs.length := hLeftSorted.length_eq
                have hMerge := dq32_u32List_append_split curPtr .full leftSorted rightSorted (by omega)
                rw [hLeftLenEq] at hMerge
                have hAncBack : ancPivotU32Res curAnc leftWs curAncPtr ⊢
                    ancPivotU32Res curAnc curXs curAncPtr := by
                  cases curAnc with
                  | none => exact Entails.rfl
                  | some p =>
                    rcases p with ⟨a, dq, v⟩
                    dsimp only [ancPivotU32Res]
                    refine pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => ?_
                    exact pure_sepConj_intro_left ⟨h1, h2, hAncRestore a dq v rfl⟩ Entails.rfl
                refine Entails.trans (by sep_perm :
                  _ ⊢ ancPivotU32Res curAnc leftWs curAncPtr ∗
                      (ptsTo curPtr .full (u32ListBytes leftSorted) ∗
                       ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted)) ∗
                      ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
                      ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                      ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ R) ?_
                rw [← hMerge]
                refine Entails.trans (sepConj_mono hAncBack Entails.rfl) ?_
                refine Entails.trans (by sep_perm : _) (hDone (leftSorted ++ rightSorted) hCombSorted)
              · have hGe33 : (33#64).ule (BitVec.ofNat 64 leftWs.length) = false := by
                  simp [BitVec.ule]; omega
                simp only [hGe33, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                refine Entails.trans (by sep_perm :
                  _ ⊢ ptsTo curPtr .full (u32ListBytes leftWs) ∗ ptsToUninit scPtr (4 * scLen) ∗
                      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                      (ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                       ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted) ∗
                       ancPivotU32Res curAnc curXs curAncPtr ∗
                       ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                       ptsToUninit (ab 0 + 24#64) 4 ∗ R)) ?_
                refine driftQuicksortU32_small_wp rfl
                  (fun dq sub => Or.inr (Or.inl ⟨rfl, rfl, dq, sub, rfl⟩))
                  (by omega) (fun _ => by omega) hScBound fun leftSorted hLeftSorted => ?_
                have hCombSorted : StableSortedByKey BitVec.toNat curXs (leftSorted ++ rightSorted) :=
                  StableSortedByKey.of_partition_lt (curXs[pivIdx]'hPivLt).toNat hLeftSorted hRightSorted
                have hLeftLenEq : leftSorted.length = leftWs.length := hLeftSorted.length_eq
                have hMerge := dq32_u32List_append_split curPtr .full leftSorted rightSorted (by omega)
                rw [hLeftLenEq] at hMerge
                refine Entails.trans (by sep_perm :
                  _ ⊢ ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (curXs[pivIdx]'hPivLt)) ∗
                      ((ptsTo curPtr .full (u32ListBytes leftSorted) ∗
                        ptsTo (curPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes rightSorted)) ∗
                       ptsToUninit scPtr (4 * scLen) ∗ ptsToUninit (ab 0) 8 ∗
                       ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
                       ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
                       ptsToUninit (ab 0 + 24#64) 4 ∗
                       ancPivotU32Res curAnc curXs curAncPtr ∗ R)) ?_
                rw [← hMerge]
                refine Entails.trans (sepConj_mono (dq32_ptsTo_leBytes32_to_uninit _ _) Entails.rfl) ?_
                refine Entails.trans (bupd_frame_r _ _) ?_
                exact Entails.trans (bupd_mono (Entails.trans (by sep_perm : _)
                  (hDone (leftSorted ++ rightSorted) hCombSorted))) dq32_bupd_elim_post
        · -- BLK 30 directly from BLK 12 (pivot == ancestor)
          intro hAllGe
          have hLimEq : lim' + 1 - 1 = lim' := Nat.add_sub_cancel lim' 1
          rw [hLimEq]
          refine Entails.trans (by sep_perm : _) (hBlk30 hAllGe)
    -- Entry BLK 0 → BLK 5 → BLK 6 → BLK 7 (or BLK 1 for small slices)
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
    prog_steps_block
    simp only [val_encodeLE_w64]
    by_cases hBig : 33 ≤ xs.length
    · have hGe : (33#64).ule (BitVec.ofNat 64 xs.length) = true := by simp [BitVec.ule]; omega
      simp only [hGe, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      have hLimZext : BitVec.zeroExtend 64 (x4.truncate 32) = BitVec.ofNat 64 curLim := by
        rw [hX4]; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [hLimZext]
      refine Entails.trans (by
        dsimp only [dq32Slot28Res]; sep_perm :
        _ ⊢ ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ptsToUninit (ab 0) 8 ∗
            ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
            ptsToUninit (ab 0 + 24#64) 4 ∗ dq32Slot28Res ab none ∗
            ancPivotU32Res anc xs ancPtr ∗ emp) ?_
      refine hLoop7 xs.length xs anc none curLim ptr ancPtr emp rfl hBig hXsLe hLimLe hLimLt
        fun ys hSorted => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 8 ∗
              ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4) ∗
            (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine Entails.trans (sepConj_mono (dq32_alloca32_merge_bupd (ab 0) cmp (BitVec.ofNat 64 scLen))
        Entails.rfl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBound Entails.rfl)
        (pure_sepConj_intro_left (rfl : ([] : List Val) = [])
          (Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
            (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs ys'⌝ ∗
              ptsTo ptr .full (u32ListBytes ys') ∗ ptsToUninit scPtr (4 * scLen) ∗
              ancPivotU32Res anc xs ancPtr) ys)))) ?_
      sep_perm
    · have hGe : (33#64).ule (BitVec.ofNat 64 xs.length) = false := by simp [BitVec.ule]; omega
      simp only [hGe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
            (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
             ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine driftQuicksortU32_small_wp rfl
        (fun dq sub => Or.inr (Or.inl ⟨rfl, rfl, dq, sub, rfl⟩))
        (by omega) (fun _ => by omega) hScBound fun ys hSorted => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 8 ∗
              ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cmp) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗
              ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4) ∗
            (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
             ancPivotU32Res anc xs ancPtr)) ?_
      refine Entails.trans (sepConj_mono (dq32_alloca32_merge_bupd (ab 0) cmp (BitVec.ofNat 64 scLen))
        Entails.rfl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBound Entails.rfl)
        (pure_sepConj_intro_left (rfl : ([] : List Val) = [])
          (Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
            (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs ys'⌝ ∗
              ptsTo ptr .full (u32ListBytes ys') ∗ ptsToUninit scPtr (4 * scLen) ∗
              ancPivotU32Res anc xs ancPtr) ys)))) ?_
      sep_perm

/-- Canonical `FnSpecAt` for full self-recursive `stable::quicksort<u32 / char>`. -/
public theorem ruststd_drift_quicksort_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 =
      pl.atomAddr driftQuicksortU32CanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU32CanonAtom pl)
    (hMedian3 : ∀ (dq : Dfrac) (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU32Spec dq base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU32Spec dq ys))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 32)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU32Spec ys scLen true (driftSortEagerU32StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftQuicksortU32CanonAtom.id)
      (driftQuicksortU32Spec xs scLen anc limit stackNeed) := by
  have hLinked := driftQsortU32FullLinked (onExit := onExit) (pl := pl) (ctx := ctx)
    xs.length scLen mcs hSelf hCode hVen hMedian3 hSort8 hMemcpy hDriftSort
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0
    (driftQuicksortU32Spec xs scLen anc limit stackNeed)
  have hSnEq : driftQsortU32FullStackOf xs.length mcs (limit + 1) 0 =
      driftQuicksortU32StackNeed limit xs.length mcs := rfl
  have hAbi : AbiCallOk onExit (pl.atomAddr driftQuicksortU32CanonAtom.id) ctx
      (V4CallSpec.toAbiSpec cc7_0 (driftQuicksortU32StackNeed limit xs.length mcs) v4Spec) .sysv := by
    rw [← hSnEq]
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (limit + 1) (sym := 0) (ccId := 35)
      (cc := cc7_0)
      (sig := CallSig.c 7 0 (driftQuicksortU32StackNeed limit xs.length mcs) .sysv)
      (show rustStdCallConvTable.lookup 35 = some cc7_0 by decide)
      (by rw [hSnEq]; exact callConvToCallSig?_cc7_0 _) ?_
    intro args
    change Bridges.matchGprList 7 args (fun vs =>
        (driftQuicksortU32Spec xs scLen anc limit stackNeed).pre (vs.map AbiVal.gpr)) ⊢
      wpProgCallN arm64V4Arch .erased driftQsortU32Prog
        (driftQsortU32FullExt pl xs.length scLen mcs)
        { tlsBase := 0#64 } (fun o _ => onExit o) (limit + 1) 0 35 args (v4Spec.post args)
    refine Bridges.matchGprList_elim 7 args _
      (fun vals => wpProgCallN arm64V4Arch .erased driftQsortU32Prog
        (driftQsortU32FullExt pl xs.length scLen mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o) (limit + 1) 0 35 vals (v4Spec.post vals))
      fun vs hLen => ?_
    rcases vs with _ | ⟨ptr, _ | ⟨len, _ | ⟨scPtr, _ | ⟨scCap, _ | ⟨x4, _ | ⟨ancPtr, _ | ⟨cmp, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    dsimp only [List.map, driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
      CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLenEq, hScEq, hX4, hLimLt, hLenLt, hScCap, hScBound⟩ => ?_
    subst hLenEq; subst hScEq
    refine Entails.trans
      (driftQuicksortU32_wpProgCallN (onExit := onExit) (pl := pl)
        xs.length scLen mcs hLenLt hScCap hScBound
        limit limit xs anc ptr scPtr x4 ancPtr cmp (Nat.le_refl _) (Nat.le_refl _) hLimLt hX4)
      (wpProgCallN_mono_k arm64V4Arch .erased driftQsortU32Prog _ _ _ (limit + 1)
        (fun rets => ?_) 0 35 _)
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      List.map, driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
      CallSpec.listGetD, AbiVal.as64]
    exact Entails.rfl
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 35) rfl hStack hAbi (by omega) (by omega)

/-- Placement-generic `FnSpecAt` for full self-recursive `stable::quicksort<u32 / char>`. -/
public theorem ruststd_drift_quicksort_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU32Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMedian3 : ∀ (dq : Dfrac) (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU32Spec dq base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU32Spec dq ys))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 32)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU32Spec ys scLen true (driftSortEagerU32StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftQuicksortU32Spec xs scLen anc limit stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU32AtomId atom.id t.symMap
  have hCanon := ruststd_drift_quicksort_u32_canon_fnSpecAt (pl := pl')
    xs scLen anc limit mcs stackNeed hStack
    (by
      change pl'.resolveTarget (.sym driftSymQuicksort false) 0 =
        pl'.atomAddr canonDriftQuicksortU32AtomId
      rw [driftPullPlacementTarget_resolveTarget_sym, driftPullPlacementTarget_atomAddr_self]
      simpa [DriftQuicksortTargets.symMap, driftSymQuicksort, driftSymSort8, driftSymMedian3,
        driftSymMemcpy, LinkPlacement.resolveTarget_zero] using hSelf)
    (Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU32Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU32Atom hMatch))
    (fun dq base ys iA iB iC n hn => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymMedian3, driftSymSort8, LinkPlacement.resolveTarget_zero]
        using hMedian3 dq base ys iA iB iC n hn)
    (fun dq ys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort8, LinkPlacement.resolveTarget_zero] using hSort8 dq ys)
    (fun dq dstBs srcBs => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymMemcpy, driftSymSort8, driftSymMedian3, LinkPlacement.resolveTarget_zero]
        using hMemcpy dq dstBs srcBs)
    (fun ys hys => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, DriftQuicksortTargets.symMap,
        driftSymSort, driftSymSort8, driftSymMedian3, driftSymMemcpy, driftSymQuicksort,
        LinkPlacement.resolveTarget_zero] using hDriftSort ys hys)
  have hAddr : pl'.atomAddr driftQuicksortU32CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftQuicksortU32AtomId atom.id t.symMap
  rw [hAddr] at hCanon
  exact hCanon

/-- Placement-generic `AbiCallOk` for full self-recursive `stable::quicksort<u32 / char>`. -/
public theorem ruststd_drift_quicksort_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32)
    (limit : Nat) (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU32Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMedian3 : ∀ (dq : Dfrac) (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU32Spec dq base ys iA iB iC n (median3StackNeed n)))
    (hSort8 : ∀ (dq : Dfrac) (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target)
        (sort8StableU32Spec dq ys))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs))
    (hDriftSort : ∀ (ys : List (BitVec 32)),
      ys.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU32Spec ys scLen true (driftSortEagerU32StackNeed mcs))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortU32Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_drift_quicksort_u32_fnSpecAt atom t xs scLen anc limit mcs stackNeed hStack
      hMatch hSelf hCode hVen hMedian3 hSort8 hMemcpy hDriftSort)

end VerifiedLibraries.RustStd.Sort
