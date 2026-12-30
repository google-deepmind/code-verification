/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU64Small
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU64Part

/-!
# ProofLib V5 Verification of `core::slice::sort::unstable::quicksort::quicksort<u64/usize>`

Top-level Tier-0 `MidProg` self-recursive verification of Rust 1.98.1's `quicksort<u64/usize>`
(`quicksortU64CanonAtom`, 531 instructions, `frameSize = 352`), assembling:
- `QuicksortU64Small.quicksortU64_small_sort_wp` (block 1 → return),
- `QuicksortU64Part.quicksortU64_partition_step_wp` (block 25 → block 23),
- the `heapsort` tail-call (block 51, `sym = 2, cc = 10`),
- the entry and main tail-loop dispatch (blocks 0, 22, 23, 24),
- the L1/L2 atom-bridge lowering cert (`quicksortU64_cert1`, `quicksortU64_cert2`), and
- placement-generic retagging (`ruststd_quicksort_u64_fnSpecAt`, `ruststd_quicksort_u64_abi_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp

/-! ## 1. Depth-Indexed Stack Bound, External Environment, & `MidProg` -/

private def qsortStackOf (med3Stack memcpyStack : Nat) (d : Nat) (s : SymId) : Nat :=
  match s with
  | 0 => 352 * d + Nat.max med3Stack memcpyStack
  | 1 => med3Stack
  | 2 => 0
  | 3 => memcpyStack
  | _ => 0

private def qsortSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr quicksortU64CanonAtom.id
  | 1 => pl.atomAddr canonMedian3RecU64AtomId
  | 2 => pl.symAddr ipnsortHeapsortU64Sym
  | 3 => pl.symAddr ipnsortMemcpySym
  | _ => 0#64

private def qsortExtCalls (maxLen memcpyStack : Nat) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 21, spec =>
      ∃ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
        n ≤ maxLen / 8 ∧
        spec = V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (maxLen / 8)))
  | 2, 10, spec =>
      ∃ (ys : List (BitVec 64)),
        spec = V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU64Spec ys 0)
  | 3, 15, spec =>
      ∃ (dstBs srcBs : List (BitVec 8)),
        spec = V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)
  | _, _, _ => False

private def qsortExt (pl : LinkPlacement) (maxLen memcpyStack : Nat) : Arm64EnvCtx where
  symAddr := qsortSymAddr pl
  calls := qsortExtCalls maxLen memcpyStack
  callsInd := fun _ _ _ => False
  callConvs := rustStdCallConvTable

private def qsortProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := quicksortU64_l2, cc := 25 }

/-! ## 2. L1 + L2 Lowering & `Arm64ProgLinkedDepth` -/

private theorem quicksortU64_l1_noTls : fnUsesTlsBase quicksortU64_l1 = false := by
  decide +kernel

private theorem quicksortU64_canon_id : quicksortU64CanonAtom.id = canonQuicksortU64AtomId := rfl

private theorem quicksortU64_callees_eq :
    quicksortU64_hints.callees =
      [{ sym := 0, target := .atom canonQuicksortU64AtomId 0, addend := 0,
         ccId := 25, stackNeed := 128, flavor := .sysv, preserveDRegs := [] },
       { sym := 1, target := .atom canonMedian3RecU64AtomId 0, addend := 0,
         ccId := 21, stackNeed := 128, flavor := .sysv, preserveDRegs := [] },
       { sym := 2, target := .sym ipnsortHeapsortU64Sym false, addend := 0,
         ccId := 10, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 3, target := .sym ipnsortMemcpySym false, addend := 0,
         ccId := 15, stackNeed := 128, flavor := .sysv, preserveDRegs := [] }] := rfl

private theorem quicksortU64_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (med3Stack memcpyStack d : Nat) (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU64CanonAtom pl)
    (_hSym : envCtx.symAddr = qsortSymAddr pl)
    (_hInd : envCtx.callsInd = fun _ _ _ => False)
    (_hConv : envCtx.callConvs = rustStdCallConvTable)
    (hEnv : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rustStdCallConvTable.lookup cId = some c →
      callConvToCallSig? c (qsortStackOf med3Stack memcpyStack d s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (qsortSymAddr pl s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (qsortSymAddr pl 0) ctx envCtx cc5_0
      (qsortStackOf med3Stack memcpyStack (d + 1) 0) .sysv quicksortU64_l2 := by
  have hStackEq :
      quicksortU64_hints.frameSize + (352 * d + Nat.max med3Stack memcpyStack) =
        qsortStackOf med3Stack memcpyStack (d + 1) 0 := by
    change 352 + (352 * d + Nat.max med3Stack memcpyStack) =
      352 * (d + 1) + Nat.max med3Stack memcpyStack
    omega
  rw [← hStackEq]
  have hL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls
      onExit quicksortU64CanonAtom pl ctx rustStdCallConvTable cc5_0
      quicksortU64_hints quicksortU64_l1 envCtx
      (352 * d + Nat.max med3Stack memcpyStack)
      (fun desc => qsortStackOf med3Stack memcpyStack d desc.sym)
      rfl
      (fun _ h => h)
      quicksortU64_l1_noTls
      hCode hVen quicksortU64_cert1
      (by
        intro desc hmem
        rw [quicksortU64_callees_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact Nat.le_refl _
        · dsimp only [qsortStackOf]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
        · dsimp only [qsortStackOf]; exact Nat.zero_le _
        · dsimp only [qsortStackOf]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
      (by
        intro desc calleeCc sig spec hmem hLk hSig hCall
        rw [quicksortU64_callees_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortSymAddr,
            quicksortU64_canon_id] using hEnv 0 25 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortSymAddr] using
            hEnv 1 21 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortSymAddr] using
            hEnv 2 10 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortSymAddr] using
            hEnv 3 15 calleeCc sig spec hLk hSig hCall)
      (hTailTop := Or.inr (Or.inr fun desc hmem _ hle => by
        rw [quicksortU64_callees_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have h96 : frameChunksTopNonAllocaBytes quicksortU64_hints.chunks = 96 := rfl
        rw [h96] at hle ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · dsimp only [qsortStackOf]; omega
        · exact absurd hle (by decide)))
  have hRef :
      FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
        quicksortU64_l2 quicksortU64_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      quicksortU64_l1 quicksortU64_l2 (L2.L2Hints.canonical .erased)
      (by simp [L2.RodataCtxOk, L2.L2Hints.canonical])
      (by intro _ _ h; simp [L2.rawTableLookup, L2.L2Hints.canonical] at h)
      quicksortU64_cert2
  have hCtxEmp : ctx ⊢ emp := by
    simpa [sepConj_emp] using sepConj_elim_left emp ctx
  have hL2 :=
    Arm64AbiLowerSoundTermNoTpidrWith.of_refines (ctxRef := emp)
      (hPers := pers_emp_persistent arm64V4Arch.logic)
      (fnHi := quicksortU64_l2) (fnLo := quicksortU64_l1) rfl hCtxEmp hRef hL1
  simpa [qsortSymAddr] using hL2.forget

private theorem quicksortU64_linked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (maxLen memcpyStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU64CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ maxLen / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU64AtomId)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (maxLen / 8))))
    (hHeap : ∀ (ys : List (BitVec 64)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU64Sym) (heapsortU64Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    Arm64ProgLinkedDepth onExit ctx qsortProg (qsortExt pl maxLen memcpyStack)
      (qsortStackOf (median3StackNeed (maxLen / 8)) memcpyStack) .sysv := by
  refine arm64ProgLinkedDepth_single (sym := 0) (ccId := 25) (cc := cc5_0) (fn := quicksortU64_l2)
    ?_ rfl ?_
  · intro d s cId c sig sp hCall hLk hSig
    match s, cId with
    | 1, 21 =>
        rcases hCall with ⟨base, ys, iA, iB, iC, n, hn, rfl⟩
        have hLk0 : rustStdCallConvTable.lookup 21 = some cc4_1 := rfl
        rw [show (qsortExt pl maxLen memcpyStack).callConvs = rustStdCallConvTable from rfl,
          hLk0] at hLk
        cases hLk
        have hSigEq : sig = CallSig.c 4 1 (median3StackNeed (maxLen / 8)) .sysv := by
          simp [qsortStackOf, callConvToCallSig?_cc4_1] at hSig; exact hSig.symm
        subst hSigEq
        exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMed3 base ys iA iB iC n hn)
    | 2, 10 =>
        rcases hCall with ⟨ys, rfl⟩
        have hLk0 : rustStdCallConvTable.lookup 10 = some cc2_0 := rfl
        rw [show (qsortExt pl maxLen memcpyStack).callConvs = rustStdCallConvTable from rfl,
          hLk0] at hLk
        cases hLk
        have hSigEq : sig = CallSig.c 2 0 0 .sysv := by
          simp [qsortStackOf, callConvToCallSig?_cc2_0] at hSig; exact hSig.symm
        subst hSigEq
        exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hHeap ys)
    | 3, 15 =>
        rcases hCall with ⟨dstBs, srcBs, rfl⟩
        have hLk0 : rustStdCallConvTable.lookup 15 = some cc3_0 := rfl
        rw [show (qsortExt pl maxLen memcpyStack).callConvs = rustStdCallConvTable from rfl,
          hLk0] at hLk
        cases hLk
        have hSigEq : sig = CallSig.c 3 0 memcpyStack .sysv := by
          simp [qsortStackOf, callConvToCallSig?_cc3_0] at hSig; exact hSig.symm
        subst hSigEq
        exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dstBs srcBs)
    | 0, _ | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10
    | 1, 11 | 1, 12 | 1, 13 | 1, 14 | 1, 15 | 1, 16 | 1, 17 | 1, 18 | 1, 19 | 1, 20 | 1, _ + 22
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, _ + 11
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10
    | 3, 11 | 3, 12 | 3, 13 | 3, 14 | 3, _ + 16
    | _ + 4, _ => cases hCall
  · intro d envCtx hSym hInd hConv hEnv
    exact quicksortU64_lower_l2 (median3StackNeed (maxLen / 8)) memcpyStack d envCtx
      hCode hVen hSym hInd hConv hEnv

/-! ## 3. Helper Lemmas for External Callees & Bitvector Arithmetic -/

private theorem bv64_ule_33_iff {n : Nat} (hn : n < 2 ^ 60) :
    ((33#64).ule (BitVec.ofNat 64 n) = true) ↔ 33 ≤ n := by
  simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
  omega

private theorem bv64_ult_33_iff {n : Nat} (hn : n < 2 ^ 60) :
    ((BitVec.ofNat 64 n).ult 33#64 = true) ↔ n < 33 := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
  omega

private theorem matchGprList_elim5 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2 x3 x4,
      pre [x0, x1, x2, x3, x4] ⊢
        Q [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4]) :
    ProofLib.Arm64.V4.Bridges.matchGprList 5 vals pre ⊢ Q vals := by
  cases vals with
  | nil => exact pure_elim False.elim
  | cons v0 rest0 =>
    cases v0 with
    | v128 _ | bool _ => exact pure_elim False.elim
    | int w0 x0 =>
      cases w0 <;> try exact pure_elim False.elim
      exact ProofLib.Arm64.V4.Bridges.matchGprList_elim4 (Q := fun rs => Q (.int .w64 x0 :: rs))
        fun x1 x2 x3 x4 => h x0 x1 x2 x3 x4

private theorem bv32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem bv64_truncate32_ofNat {n : Nat} :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem quicksortU64_med3_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {maxLen memcpyStack d : Nat}
    {ptr : BitVec 64} {xs : List (BitVec 64)}
    (hMax : xs.length ≤ maxLen) (hBound : xs.length < 2 ^ 60) (hGe64 : 64 ≤ xs.length) :
    ptsTo ptr .full (u64ListBytes xs) ⊢
      wpProgCallN arm64V4Arch .erased qsortProg (qsortExt pl maxLen memcpyStack) cfg
        (fun o _ => onExit o) d 1 21
        [.int .w64 ptr,
         .int .w64 (ptr + BitVec.ofNat 64 (8 * (4 * (xs.length / 8)))),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * (7 * (xs.length / 8)))),
         .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
        (fun rets =>
          ∃ₛ pivIdx : Nat,
            ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx))]⌝ ∗
            ptsTo ptr .full (u64ListBytes xs)) := by
  let n := xs.length / 8
  have hnMax : n ≤ maxLen / 8 := Nat.div_le_div_right hMax
  have hSpec : (qsortExt pl maxLen memcpyStack).calls 1 21
      (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU64Spec .full ptr xs 0 (4 * n) (7 * n) n (median3StackNeed (maxLen / 8)))) :=
    ⟨ptr, xs, 0, 4 * n, 7 * n, n, hnMax, rfl⟩
  have hNone1 : qsortProg.fns 1 = none := by
    simp [qsortProg, MidProg.lookup_add_ne, MidProg.lookup_empty]
  refine wpProgCallN_ext (A := arm64V4Arch) (F := emp) hNone1 hSpec ?_ ?_
  · dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, median3RecU64Spec, CallSpec.fn4,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (by sep_perm : ptsTo ptr .full (u64ListBytes xs) ⊢ ptsTo ptr .full (u64ListBytes xs) ∗ emp)
      (sepConj_mono_left emp ?_)
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    exact ⟨by simp, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, hBound⟩
  · intro rets
    dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, median3RecU64Spec, CallSpec.fn4,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (by sep_perm : _ ∗ emp ⊢ _) ?_
    refine Entails.trans matchGprList_1_elim ?_
    refine sepExists_elim fun r0 => ?_
    refine pure_sepConj_elim_left fun hrEq => ?_
    subst hrEq
    refine sepExists_elim fun pivIdx => ?_
    refine pure_sepConj_elim_left fun ⟨hLt, hEq⟩ => ?_
    change r0 = ptr + BitVec.ofNat 64 (8 * pivIdx) at hEq
    refine Entails.trans ?_ (sepExists_intro _ pivIdx)
    exact pure_sepConj_intro_left ⟨hLt, by rw [hEq]⟩ (Entails.refl _)

private theorem quicksortU64_heapsort_blk51_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {maxLen memcpyStack d : Nat}
    {ptr : BitVec 64} {xs : List (BitVec 64)} {R : SepProp}
    (hBound : xs.length < 2 ^ 60)
    (hPost : ∀ ys : List (BitVec 64), UnstableSortedByKey BitVec.toNat xs ys →
      ptsTo ptr .full (u64ListBytes ys) ∗ R ⊢ tailPost []) :
    ptsTo ptr .full (u64ListBytes xs) ∗ R ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased qsortProg (qsortExt pl maxLen memcpyStack) cfg
        (fun o _ => onExit o) d) .erased (qsortExt pl maxLen memcpyStack) cfg quicksortU64_l2
        ab post tailPost (fun o _ => onExit o) 51
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  prog_steps
  have hSpec : (qsortExt pl maxLen memcpyStack).calls 2 10
      (V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU64Spec xs 0)) := ⟨xs, rfl⟩
  have hNone2 : qsortProg.fns 2 = none := by
    simp [qsortProg, MidProg.lookup_add_ne, MidProg.lookup_empty]
  refine wpProgTerm_tailCall_depth_ext (A := arm64V4Arch) (P := qsortProg) (F := R) hNone2 hSpec ?_ ?_
  · dsimp only [envGetList, envGet, List.map, List.getD, V4CallSpec.ofCallSpecExact,
      ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      heapsortU64Spec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine sepConj_mono_left R ?_
    exact pure_sepConj_intro_left ⟨rfl, hBound⟩ (Entails.refl _)
  · intro rets
    change (ProofLib.Arm64.V4.Bridges.matchGprList 0 rets (fun _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys)) ∗ R) ⊢ tailPost rets
    refine Entails.trans (sepConj_mono_left R matchGprList_0_elim) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hrEq => ?_
    subst hrEq
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun ys => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hSort => ?_
    exact hPost ys hSort

/-! ## 4. Main Self-Recursive + Tail-Loop WP Proof -/

private theorem quicksortU64_wp_rec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {maxLen memcpyStack : Nat} :
    ∀ (d : Nat) (ptr isLess x2 x3 : BitVec 64) (xs : List (BitVec 64))
      (anc : AncPivot 64) (limit : Nat),
      x3.truncate 32 = BitVec.ofNat 32 limit →
      limit ≤ d →
      limit < 2 ^ 32 →
      xs.length ≤ maxLen →
      xs.length < 2 ^ 60 →
      ptsTo ptr .full (u64ListBytes xs) ∗ ancPivotU64Res anc xs x2 ⊢
        wpProgCallN arm64V4Arch .erased qsortProg (qsortExt pl maxLen memcpyStack) cfg
          (fun o _ => onExit o) (d + 1) 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x2,
           .int .w64 x3, .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ ys : List (BitVec 64),
              ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
              ptsTo ptr .full (u64ListBytes ys) ∗
              ancPivotU64Res anc xs x2) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ptr isLess x2 x3 xs anc limit hLimEq hLimD hLimBound hMax hLenBound
    let ext := qsortExt pl maxLen memcpyStack
    let onEx : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop := fun o _ => onExit o
    let postFinal : List Val → SepProp := fun rets =>
      ⌜rets = []⌝ ∗
      ∃ₛ ys : List (BitVec 64),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ancPivotU64Res anc xs x2
    have hSome0 : qsortProg.fns 0 = some { fn := quicksortU64_l2, cc := 25 } := by
      simp [qsortProg, MidProg.lookup_add_eq]
    refine wpProgCallN_enter (A := arm64V4Arch) (P := qsortProg) (mf := { fn := quicksortU64_l2, cc := 25 })
      hSome0 rfl fun ab _ => ?_
    let Q : List Val → SepProp := fun rets =>
      |==> (midAllocaRes arm64V4Arch.logic quicksortU64_l2.allocas ab ∗ postFinal rets)
    have hAllocList : quicksortU64_l2.allocas = [{ size := 256, align := 8 }] := rfl
    have hAllocEq :
        midAllocaRes arm64V4Arch.logic quicksortU64_l2.allocas ab =
          (⌜(ab 0).toNat ≤ 18446744073709551360⌝ ∗ ptsToUninit (ab 0) 256) ∗ emp := by
      rw [hAllocList]
      simp [midAllocaRes, midAllocaResAux, arm64V4Arch_logic_ptsToUninit]
    refine Entails.trans (by
        rw [hAllocEq]
        sep_perm :
          (ptsTo ptr .full (u64ListBytes xs) ∗ ancPivotU64Res anc xs x2) ∗
            midAllocaRes arm64V4Arch.logic quicksortU64_l2.allocas ab ⊢
          ⌜(ab 0).toNat ≤ 18446744073709551360⌝ ∗
            (ptsTo ptr .full (u64ListBytes xs) ∗ ancPivotU64Res anc xs x2 ∗
              ptsToUninit (ab 0) 256 ∗ emp)) ?_
    refine pure_sepConj_elim_left fun hAbBound => ?_
    have hQIntro : ∀ (ptr' x2' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (F' : SepProp),
        ((∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
            ptsTo ptr' .full (u64ListBytes rs') ∗ ancPivotU64Res anc' xs' x2') ∗
          ptsToUninit (ab 0) 256 ∗ F' ⊢ Q []) →
        ∀ ys : List (BitVec 64), UnstableSortedByKey BitVec.toNat xs' ys →
          ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗
            ancPivotU64Res anc' xs' x2' ∗ F' ⊢ Q [] := by
      intro ptr' x2' xs' anc' F' hF' ys hSort
      refine Entails.trans ?_ hF'
      refine Entails.trans (by sep_perm :
          ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗
            ancPivotU64Res anc' xs' x2' ∗ F' ⊢
          (ptsTo ptr' .full (u64ListBytes ys) ∗ ancPivotU64Res anc' xs' x2') ∗
            (ptsToUninit (ab 0) 256 ∗ F')) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro _ ys)
      exact pure_sepConj_intro_left hSort (Entails.refl _)
    have hSmallPost : ∀ (ptr' x2' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (F' : SepProp),
        ((∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
            ptsTo ptr' .full (u64ListBytes rs') ∗ ancPivotU64Res anc' xs' x2') ∗
          ptsToUninit (ab 0) 256 ∗ F' ⊢ Q []) →
        ∀ ys : List (BitVec 64), UnstableSortedByKey BitVec.toNat xs' ys →
          |==> (ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗
            (ancPivotU64Res anc' xs' x2' ∗ F')) ⊢ Q [] := by
      intro ptr' x2' xs' anc' F' hF' ys hSort
      refine Entails.trans (bupd_mono (hQIntro ptr' x2' xs' anc' F' hF' ys hSort)) ?_
      dsimp only [Q]
      rw [AtomSep.bupd_trans]
      exact Entails.refl _
    -- Inner tail-loop induction at Block 24 by strong induction on `xs'.length`.
    have hLoop24 : ∀ (n : Nat) (ptr' x2' : BitVec 64) (xs' : List (BitVec 64))
        (anc' : AncPivot 64) (limit' : Nat) (F' : SepProp),
        xs'.length = n →
        33 ≤ xs'.length →
        xs'.length ≤ maxLen →
        xs'.length < 2 ^ 60 →
        limit' ≤ d →
        limit' < 2 ^ 32 →
        ((∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
            ptsTo ptr' .full (u64ListBytes rs') ∗ ancPivotU64Res anc' xs' x2') ∗
          ptsToUninit (ab 0) 256 ∗ F' ⊢ Q []) →
        ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x2' ∗
          ptsToUninit (ab 0) 256 ∗ F' ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased qsortProg ext cfg onEx d) .erased
            ext cfg quicksortU64_l2 ab Q Q onEx 24
            [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length), .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 limit'), .int .w64 x2', .int .w64 56#64] := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihN =>
        intro ptr' x2' xs' anc' limit' F' hN hGe33 hMax' hBound' hLimD' hLimB' hF'
        prog_steps
        rw [bv64_truncate32_ofNat]
        by_cases hLimZero : limit' = 0
        · subst hLimZero
          -- Block 24 -> Block 51 (heapsort tail-call)
          have hEq0 : (BitVec.ofNat 32 0 == 0#32) = true := rfl
          simp only [hEq0]
          refine Entails.trans (by sep_perm :
              ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x2' ∗
                ptsToUninit (ab 0) 256 ∗ F' ⊢
              ptsTo ptr' .full (u64ListBytes xs') ∗
                (ancPivotU64Res anc' xs' x2' ∗ ptsToUninit (ab 0) 256 ∗ F')) ?_
          refine quicksortU64_heapsort_blk51_wp hBound' fun ys hSort => ?_
          refine Entails.trans (by sep_perm :
              ptsTo ptr' .full (u64ListBytes ys) ∗
                (ancPivotU64Res anc' xs' x2' ∗ ptsToUninit (ab 0) 256 ∗ F') ⊢
              ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗
                ancPivotU64Res anc' xs' x2' ∗ F') ?_
          exact hQIntro ptr' x2' xs' anc' F' hF' ys hSort
        · -- Block 24 -> Block 25 (partition step)
          have hLimPos : 0 < limit' := Nat.pos_of_ne_zero hLimZero
          have hNe0 : (BitVec.ofNat 32 limit' == 0#32) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h
            have h0 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at h0
            omega
          simp only [hNe0]
          refine quicksortU64_partition_step_wp
            (F := ptsToUninit (ab 0) 256 ∗ F')
            hGe33 hBound' hLimPos hLimB' bv64_truncate32_ofNat
            (fun hGe64 => quicksortU64_med3_wp hMax' hBound' hGe64)
            (fun ls hLsLt _hLsSub => by
              have hRec := ih (limit' - 1) (by omega) ptr' isLess x2'
                (BitVec.ofNat 64 (limit' - 1)) ls anc' (limit' - 1)
                bv64_truncate32_ofNat (Nat.le_refl _) (by omega)
                (by omega) (by omega)
              exact Entails.trans hRec
                (wpProgCallN_mono_depth arm64V4Arch .erased qsortProg ext cfg onEx
                  (by omega : (limit' - 1) + 1 ≤ d) 0 25 _ _))
            ?_
          intro ptr'' xs'' anc'' x2'' R hLt'' hR
          have hBound'' : xs''.length < 2 ^ 60 := by omega
          have hRF' :
              (∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs'' rs'⌝ ∗
                  ptsTo ptr'' .full (u64ListBytes rs') ∗ ancPivotU64Res anc'' xs'' x2'') ∗
                ptsToUninit (ab 0) 256 ∗ (R ∗ F') ⊢ Q [] := by
            refine Entails.trans (by sep_perm :
                (∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs'' rs'⌝ ∗
                    ptsTo ptr'' .full (u64ListBytes rs') ∗ ancPivotU64Res anc'' xs'' x2'') ∗
                  ptsToUninit (ab 0) 256 ∗ (R ∗ F') ⊢
                ((∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs'' rs'⌝ ∗
                    ptsTo ptr'' .full (u64ListBytes rs') ∗ ancPivotU64Res anc'' xs'' x2'') ∗ R) ∗
                  (ptsToUninit (ab 0) 256 ∗ F')) ?_
            exact Entails.trans (sepConj_mono_left _ hR) hF'
          prog_steps_block
          by_cases hSmall'' : xs''.length < 33
          · have hCond'' : (BitVec.ofNat 64 xs''.length).ult 33#64 = true :=
              (bv64_ult_33_iff hBound'').2 hSmall''
            simp only [hCond'', ↓reduceIte]
            refine Entails.trans (by sep_perm :
                (ptsTo ptr'' .full (u64ListBytes xs'') ∗ ancPivotU64Res anc'' xs'' x2'') ∗
                  R ∗ (ptsToUninit (ab 0) 256 ∗ F') ⊢
                ptsTo ptr'' .full (u64ListBytes xs'') ∗ ptsToUninit (ab 0) 256 ∗
                  (ancPivotU64Res anc'' xs'' x2'' ∗ (R ∗ F'))) ?_
            have hNone3 : qsortProg.fns 3 = none := by
              simp [qsortProg, MidProg.lookup_add_ne, MidProg.lookup_empty]
            refine quicksortU64_small_sort_wp (P := qsortProg) (ext := ext)
              (memcpyStack := memcpyStack) hNone3 (fun dstBs srcBs => ⟨dstBs, srcBs, rfl⟩)
              hSmall'' ?_
            exact hSmallPost ptr'' x2'' xs'' anc'' (R ∗ F') hRF'
          · have hCond'' : (BitVec.ofNat 64 xs''.length).ult 33#64 = false := by
              cases h : (BitVec.ofNat 64 xs''.length).ult 33#64 with
              | false => rfl
              | true => exact absurd ((bv64_ult_33_iff hBound'').1 h) hSmall''
            simp only [hCond'', Bool.false_eq_true, ↓reduceIte]
            refine Entails.trans (by sep_perm :
                (ptsTo ptr'' .full (u64ListBytes xs'') ∗ ancPivotU64Res anc'' xs'' x2'') ∗
                  R ∗ (ptsToUninit (ab 0) 256 ∗ F') ⊢
                ptsTo ptr'' .full (u64ListBytes xs'') ∗ ancPivotU64Res anc'' xs'' x2'' ∗
                  ptsToUninit (ab 0) 256 ∗ (R ∗ F')) ?_
            exact ihN xs''.length (by omega) ptr'' x2'' xs'' anc'' (limit' - 1) (R ∗ F')
              rfl (by omega) (by omega) hBound'' (by omega) (by omega) hRF'
    -- Entry: Block 0
    have hBaseQ :
        (∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs rs'⌝ ∗
            ptsTo ptr .full (u64ListBytes rs') ∗ ancPivotU64Res anc xs x2) ∗
          ptsToUninit (ab 0) 256 ∗ emp ⊢ Q [] := by
      refine Entails.trans ?_ (bupd_intro _)
      rw [hAllocEq]
      refine Entails.trans (by sep_perm :
          (∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs rs'⌝ ∗
              ptsTo ptr .full (u64ListBytes rs') ∗ ancPivotU64Res anc xs x2) ∗
            ptsToUninit (ab 0) 256 ∗ emp ⊢
          (ptsToUninit (ab 0) 256 ∗ emp) ∗
            (∃ₛ rs', ⌜UnstableSortedByKey BitVec.toNat xs rs'⌝ ∗
              ptsTo ptr .full (u64ListBytes rs') ∗ ancPivotU64Res anc xs x2)) ?_
      refine sepConj_mono ?_ (pure_sepConj_intro_left rfl (Entails.refl _))
      exact sepConj_mono_left emp (pure_sepConj_intro_left hAbBound (Entails.refl _))
    prog_steps
    by_cases hGe33 : 33 ≤ xs.length
    · -- Block 0 -> Block 22 -> Block 24
      have hCond : (33#64).ule (BitVec.ofNat 64 xs.length) = true :=
        (bv64_ule_33_iff hLenBound).2 hGe33
      simp only [hCond, ↓reduceIte]
      prog_steps_block
      rw [hLimEq, bv32_zext64_ofNat hLimBound]
      exact hLoop24 xs.length ptr x2 xs anc limit emp rfl hGe33 hMax hLenBound
        hLimD hLimBound hBaseQ
    · -- Block 0 -> Block 1 (small sort)
      have hSmall : xs.length < 33 := by omega
      have hCond : (33#64).ule (BitVec.ofNat 64 xs.length) = false := by
        cases h : (33#64).ule (BitVec.ofNat 64 xs.length) with
        | false => rfl
        | true => exact absurd ((bv64_ule_33_iff hLenBound).1 h) (by omega)
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          ptsTo ptr .full (u64ListBytes xs) ∗ ancPivotU64Res anc xs x2 ∗
            ptsToUninit (ab 0) 256 ∗ emp ⊢
          ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit (ab 0) 256 ∗
            (ancPivotU64Res anc xs x2 ∗ emp)) ?_
      have hNone3 : qsortProg.fns 3 = none := by
        simp [qsortProg, MidProg.lookup_add_ne, MidProg.lookup_empty]
      refine quicksortU64_small_sort_wp (P := qsortProg) (ext := ext) (memcpyStack := memcpyStack)
        hNone3 (fun dstBs srcBs => ⟨dstBs, srcBs, rfl⟩) hSmall ?_
      exact hSmallPost ptr x2 xs anc emp hBaseQ

/-! ## 5. Exported Public Theorems -/

/-- Canonical `FnSpecAt` for Rust 1.98.1 `core::slice::sort::unstable::quicksort::quicksort<u64/usize>`. -/
public theorem ruststd_quicksort_u64_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU64CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU64AtomId)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 64)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU64Sym) (heapsortU64Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU64CanonAtom.id)
      (quicksortU64Spec xs anc limit stackNeed) := by
  have hLinked := quicksortU64_linked xs.length memcpyStack hCode hVen hMed3 hHeap hMemcpy
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (limit + 1)
    (sym := 0) (ccId := 25) (cc := cc5_0)
    (sig := CallSig.c 5 0 (qsortStackOf (median3StackNeed (xs.length / 8)) memcpyStack (limit + 1) 0) .sysv)
    (spec := V4CallSpec.ofCallSpecExact 25 5 0 (quicksortU64Spec xs anc limit stackNeed))
    rfl (by simp [callConvToCallSig?_cc5_0])
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      refine matchGprList_elim5
        (Q := fun a =>
          wpProgCallN arm64V4Arch .erased qsortProg (qsortExt pl xs.length memcpyStack)
            { tlsBase := 0#64 } (fun o _ => onExit o) (limit + 1) 0 25 a
            ((V4CallSpec.ofCallSpecExact 25 5 0 (quicksortU64Spec xs anc limit stackNeed)).post a))
        (fun a0 a1 a2 a3 a4 => ?_)
      change (⌜a1 = BitVec.ofNat 64 xs.length ∧ a3.truncate 32 = BitVec.ofNat 32 limit ∧
          limit < 2 ^ 32 ∧ xs.length < 2 ^ 60⌝ ∗
        ptsTo a0 .full (u64ListBytes xs) ∗ ancPivotU64Res anc xs a2) ⊢ _
      refine pure_sepConj_elim_left fun ⟨hLen1, hLimEq, hLimB, hLenB⟩ => ?_
      subst hLen1
      refine Entails.trans (quicksortU64_wp_rec (onExit := onExit) (pl := pl)
        (cfg := { tlsBase := 0#64 }) (maxLen := xs.length) (memcpyStack := memcpyStack)
        limit a0 a4 a2 a3 xs anc limit hLimEq (Nat.le_refl _) hLimB (Nat.le_refl _) hLenB) ?_
      refine wpProgCallN_mono_k arm64V4Arch .erased qsortProg _ _ _ (limit + 1) (fun rets => ?_) _ _ _
      refine pure_sepConj_elim_left fun hrEq => ?_
      subst hrEq
      exact Entails.refl _)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl hStack hAbi

/-- Placement-generic `FnSpecAt` for any code atom matching `quicksort<u64/usize>`. -/
public theorem ruststd_quicksort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU64Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 64)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU64Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (quicksortU64Spec xs anc limit stackNeed) := by
  let idMap := ipnsortIdMap2 canonQuicksortU64AtomId atom.id canonMedian3RecU64AtomId median3Id
  let symMap := quicksortSymMap ipnsortHeapsortU64Sym heapsortSym panicSym
  simp only [isQuicksortU64Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  have hid : atom.id = idMap quicksortU64CanonAtom.id := by
    rw [quicksortU64_canon_id]
    simp [idMap, ipnsortIdMap2]
  have hMedId : idMap canonMedian3RecU64AtomId = median3Id := by
    simp [idMap, ipnsortIdMap2, canonQuicksortU64AtomId, canonMedian3RecU64AtomId]
  have hHeapS : symMap ipnsortHeapsortU64Sym = heapsortSym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU64Sym]
  have hMemcpyS : symMap ipnsortMemcpySym = ipnsortMemcpySym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU64Sym, ipnsortPanicOnOrdViolationSym,
      ipnsortMemcpySym]
  have hCode' : ctx ⊢ CodeAtomLoaded quicksortU64CanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hid (by decide) hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded quicksortU64CanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hid hRels)
  have hRes := ruststd_quicksort_u64_canon_fnSpecAt
    (pl := pullPlacement0 pl idMap symMap) xs anc limit stackNeed memcpyStack
    hStack hCode' hVen'
    (fun base ys iA iB iC n hn => by
      simpa [pullPlacement0, hMedId] using hMed3 base ys iA iB iC n hn)
    (fun ys => by
      simpa [pullPlacement0, hHeapS] using hHeap ys)
    (fun dstBs srcBs => by
      simpa [pullPlacement0, hMemcpyS] using hMemcpy dstBs srcBs)
  simpa [pullPlacement0, ← hid] using hRes

/-- Placement-generic `AbiCallOk` export for any code atom matching `quicksort<u64/usize>`. -/
public theorem ruststd_quicksort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU64Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU64Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 64)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU64Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (quicksortU64Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_quicksort_u64_fnSpecAt atom median3Id heapsortSym panicSym xs anc limit stackNeed
      memcpyStack hMatch hStack hCode hVen hMed3 hHeap hMemcpy)

end VerifiedLibraries.RustStd.Sort
