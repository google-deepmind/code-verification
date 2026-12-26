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
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU16Small
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU16Part

/-!
# Top-Level ProofLib V5 Verification of `core::slice::sort::unstable::quicksort::quicksort<u16>`

Assembles the self-recursive `MidProg` verification of Rust 1.98.1 `quicksort<u16>` (`544` insns,
`frameSize = 160`, `64`-byte stack alloca) from:
- `quicksortU16_small_sort_wp` (block `1`, `len < 33`)
- `quicksortU16_partition_step_wp` (block `25 → 23`, pivot selection + partition + left recursion)
- `heapsort` tail-call (block `45`, `sym = 2, cc = 10`, `limit = 0`)
- L1→L2 lowering certificate (`quicksortU16_cert1`, `quicksortU16_cert2`) via
  `arm64ProgLinkedDepth_single`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp

/-! ## 1. Depth-Indexed Stack Bounds & Lowering Certificate -/

/-- Depth-indexed stack need for `quicksort<u16>` (`sym = 0`, `frameSize = 160`) and its callees. -/
private def qsortU16StackOf (med3Stack memcpyStack : Nat) (d : Nat) (s : SymId) : Nat :=
  match s with
  | 0 => 160 * d + Nat.max med3Stack memcpyStack
  | 1 => med3Stack
  | 2 => 0
  | 3 => memcpyStack
  | _ => 0

private def qsortU16SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr canonQuicksortU16AtomId
  | 1 => pl.atomAddr canonMedian3RecU16AtomId
  | 2 => pl.symAddr ipnsortHeapsortU16Sym
  | 3 => pl.symAddr ipnsortMemcpySym
  | _ => 0#64

private def qsortU16Ext (pl : LinkPlacement) (maxLen memcpyStack : Nat) : Arm64EnvCtx where
  symAddr := qsortU16SymAddr pl
  calls sym ccId spec :=
    (sym = 1 ∧ ccId = 21 ∧
      ∃ base ys iA iB iC n, n ≤ maxLen / 8 ∧
        spec = V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU16Spec .full base ys iA iB iC n (median3StackNeed (maxLen / 8)))) ∨
    (sym = 2 ∧ ccId = 10 ∧
      ∃ ys, spec = V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU16Spec ys 0)) ∨
    (sym = 3 ∧ ccId = 15 ∧
      ∃ dstBs srcBs, spec = V4CallSpec.ofCallSpecExact 15 3 0
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack))
  callsInd _ _ _ := False
  callConvs := rustStdCallConvTable

private def qsortU16Prog : MidProg :=
  MidProg.add MidProg.empty 0 { fn := quicksortU16_l2, cc := 25 }

private theorem quicksortU16_noTls : fnUsesTlsBase quicksortU16_l1 = false := by
  decide +kernel

private theorem quicksortU16_cc_preserved :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc5_0.preservedLocs := by
  intro l hl; exact hl

private theorem quicksortU16_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {med3Stack memcpyStack : Nat} (d : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU16CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU16CanonAtom pl)
    (envCtx : Arm64EnvCtx)
    (hEnv : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc)
        (sig : CallSig) (sp : V4CallSpec SepProp),
      rustStdCallConvTable.lookup cId = some c →
      callConvToCallSig? c (qsortU16StackOf med3Stack memcpyStack d s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (qsortU16SymAddr pl s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (qsortU16SymAddr pl 0) ctx envCtx cc5_0
      (qsortU16StackOf med3Stack memcpyStack (d + 1) 0) .sysv quicksortU16_l2 := by
  have hStackEq : quicksortU16_hints.frameSize + (160 * d + Nat.max med3Stack memcpyStack) =
      qsortU16StackOf med3Stack memcpyStack (d + 1) 0 := by
    change 160 + (160 * d + Nat.max med3Stack memcpyStack) =
      160 * (d + 1) + Nat.max med3Stack memcpyStack
    omega
  have hL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit quicksortU16CanonAtom pl ctx
      rustStdCallConvTable cc5_0 quicksortU16_hints quicksortU16_l1 envCtx
      (160 * d + Nat.max med3Stack memcpyStack)
      (fun desc => qsortU16StackOf med3Stack memcpyStack d desc.sym)
      rfl quicksortU16_cc_preserved quicksortU16_noTls hCode hVen quicksortU16_cert1
      (hStackLe := by
        intro desc hmem
        simp only [quicksortU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · change 160 * d + Nat.max med3Stack memcpyStack ≤ 160 * d + Nat.max med3Stack memcpyStack
          exact Nat.le_refl _
        · change med3Stack ≤ 160 * d + Nat.max med3Stack memcpyStack
          exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
        · change 0 ≤ 160 * d + Nat.max med3Stack memcpyStack
          exact Nat.zero_le _
        · change memcpyStack ≤ 160 * d + Nat.max med3Stack memcpyStack
          exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
      (hCalls := by
        intro desc calleeCc sig sp hmem hLk hSig hCall
        simp only [quicksortU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortU16SymAddr,
            canonQuicksortU16AtomId] using hEnv 0 25 calleeCc sig sp hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortU16SymAddr,
            canonMedian3RecU16AtomId] using hEnv 1 21 calleeCc sig sp hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortU16SymAddr,
            ipnsortHeapsortU16Sym] using hEnv 2 10 calleeCc sig sp hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, qsortU16SymAddr,
            ipnsortMemcpySym] using hEnv 3 15 calleeCc sig sp hLk hSig hCall)
      (hTailTop := Or.inr (Or.inr fun desc hmem _ hle => by
        have hTop : frameChunksTopNonAllocaBytes quicksortU16_hints.chunks = 96 := by decide
        rw [hTop] at hle ⊢
        simp only [quicksortU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · change 128 ≤ 96 at hle; omega
        · change 128 ≤ 96 at hle; omega
        · change 0 ≤ 96; omega
        · change 128 ≤ 96 at hle; omega))
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx)
      quicksortU16_l2 quicksortU16_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased ctx _
      quicksortU16_l1 quicksortU16_l2 (L2.L2Hints.canonical .erased)
      (L2.rodataCtxOk_nil _ _) (L2.rawTableConsistent_empty _) quicksortU16_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := quicksortU16_l2) (fnLo := quicksortU16_l1) rfl (Entails.refl ctx) hRef hL1
  rw [hStackEq] at hL2
  exact hL2.forget

/-! ## 2. Block-Level Helpers (Blocks 0, 22, 23, 24, 45) -/

private theorem quicksortU16_heapsort_blk45_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} (hP2 : P.fns 2 = none)
    (hHeap : ∀ ys, ext.calls 2 10 (V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU16Spec ys 0)))
    (ptr : BitVec 64) (xs : List (BitVec 16)) (R : SepProp)
    (hLenBound : xs.length < 2 ^ 60)
    (hPost : ∀ ys, UnstableSortedByKey BitVec.toNat xs ys →
      ptsTo ptr .full (u16ListBytes ys) ∗ R ⊢ tailPost []) :
    ptsTo ptr .full (u16ListBytes xs) ∗ R ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 45
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  prog_steps
  refine wpProgTerm_tailCall_depth_ext (A := arm64V4Arch) (F := R) hP2 (hHeap xs) ?_ ?_
  · change ptsTo ptr .full (u16ListBytes xs) ∗ R ⊢
      (⌜BitVec.ofNat 64 xs.length = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
        ptsTo ptr .full (u16ListBytes xs)) ∗ R
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hLenBound⟩ (Entails.refl _))
  · intro rets
    change matchGprList 0 rets (fun _ => ∃ₛ ys : List (BitVec 16),
      ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u16ListBytes ys)) ∗ R ⊢
      tailPost rets
    refine Entails.trans (sepConj_mono_left R matchGprList_0_elim) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun hNil => ?_
    subst hNil
    refine sepImp_elim (sepExists_elim fun ys => sepImp_intro ?_)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun hSort => ?_
    exact hPost ys hSort

private theorem quicksortU16_blk24_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} (ptr len isLess x22 x23 : BitVec 64) (Pre : SepProp)
    (hZero : x22.truncate 32 = 0#32 →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 45 [.int .w64 ptr, .int .w64 len])
    (hNonZero : x22.truncate 32 ≠ 0#32 →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 len, .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)]) :
    Pre ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 24
        [.int .w64 ptr, .int .w64 len, .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)] := by
  prog_steps
  by_cases h : (BitVec.truncate 32 x22 == 0#32) = true
  · simp only [h, ite_true]; exact hZero (by simpa using h)
  · simp only [h]; exact hNonZero (by simpa using h)

private theorem quicksortU16_blk23_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} (ptr len isLess x22 x23 : BitVec 64) (Pre : SepProp)
    (hSmall : len.toNat < 33 →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 1 [.int .w64 ptr, .int .w64 len])
    (hLarge : 33 ≤ len.toNat →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 24
        [.int .w64 ptr, .int .w64 len, .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)]) :
    Pre ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 23
        [.int .w64 ptr, .int .w64 len, .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)] := by
  prog_steps
  by_cases h : len.ult 33#64 = true
  · simp only [h, ite_true]; exact hSmall (by simp [BitVec.ult] at h; exact h)
  · simp only [h]; exact hLarge (by simp [BitVec.ult] at h; omega)

private theorem quicksortU16_blk0_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} (ptr len x2 x3 isLess : BitVec 64) (Pre : SepProp)
    (hSmall : len.toNat < 33 →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 1 [.int .w64 ptr, .int .w64 len])
    (hLarge : 33 ≤ len.toNat →
      Pre ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 24
        [.int .w64 ptr, .int .w64 len, .int .w64 isLess,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x3)), .int .w64 x2,
         .int .w64 14#64, .int .w64 (ab 0)]) :
    Pre ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 0
        [.int .w64 ptr, .int .w64 len, .int .w64 x2, .int .w64 x3, .int .w64 isLess] := by
  prog_steps
  by_cases h : (33#64).ule len = true
  · simp only [h, ite_true]
    prog_steps 2
    exact hLarge (by simp [BitVec.ule] at h; exact h)
  · simp only [h]
    exact hSmall (by simp [BitVec.ule] at h; omega)

/-! ## 3. Tail Loop (Blocks 23–25, 45) & Self-Recursive Entry Proof -/

private theorem u16Array_merge_pivot (ptr : BitVec 64) (ls' rs' : List (BitVec 16))
    (pivVal : BitVec 16) (hBound : 2 * (ls'.length + 1 + rs'.length) ≤ 2 ^ 64) :
    (ptsTo ptr .full (u16ListBytes ls') ∗
      ptsTo (ptr + BitVec.ofNat 64 (2 * ls'.length)) .full (leBytes16 pivVal) ∗
      ptsTo (ptr + BitVec.ofNat 64 (2 * (ls'.length + 1))) .full (u16ListBytes rs')) =
    ptsTo ptr .full (u16ListBytes (ls' ++ pivVal :: rs')) := by
  have h1 := u16Array_split3 ptr .full (ls' ++ pivVal :: rs') ls'.length
    (by simp) (by simp only [List.length_append, List.length_cons]; omega)
  have hTake : (ls' ++ pivVal :: rs').take ls'.length = ls' := List.take_left
  have hGet : (ls' ++ pivVal :: rs')[ls'.length]'(by simp) = pivVal := by simp
  have hDrop : (ls' ++ pivVal :: rs').drop (ls'.length + 1) = rs' := by
    rw [List.drop_append]
    have h1 : ls'.drop (ls'.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : ls'.length + 1 - ls'.length = 1 := by omega
    rw [h1, h2]; rfl
  rw [hTake, hGet, hDrop] at h1
  exact h1.symm

private theorem u16Array_merge_split (ptr : BitVec 64) (xs1 xs2 : List (BitVec 16))
    (hBound : 2 * (xs1.length + xs2.length) ≤ 2 ^ 64) :
    (ptsTo ptr .full (u16ListBytes xs1) ∗
      ptsTo (ptr + BitVec.ofNat 64 (2 * xs1.length)) .full (u16ListBytes xs2)) =
    ptsTo ptr .full (u16ListBytes (xs1 ++ xs2)) := by
  have h1 := u16Array_split_at ptr .full (xs1 ++ xs2) xs1.length
    (by simp) (by simp only [List.length_append]; omega)
  have hTake : (xs1 ++ xs2).take xs1.length = xs1 := List.take_left
  have hDrop : (xs1 ++ xs2).drop xs1.length = xs2 := List.drop_left
  rw [hTake, hDrop] at h1
  exact h1.symm

private theorem quicksortU16_med3_call_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxLen memcpyStack d : Nat} {cfg : Arm64CallCfg}
    {ptr : BitVec 64} {xs : List (BitVec 16)}
    (hLen64 : 64 ≤ xs.length) (hLenMax : xs.length ≤ maxLen) (hLen60 : xs.length < 2 ^ 60) :
    ptsTo ptr .full (u16ListBytes xs) ⊢
      wpProgCallN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
        (fun o _ => onExit o) d 1 21
        [.int .w64 ptr,
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8)))),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8)))),
         .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
        (fun rets => ∃ₛ idx : Nat,
          ⌜idx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (2 * idx))]⌝ ∗
          ptsTo ptr .full (u16ListBytes xs)) := by
  have hDivLe : xs.length / 8 ≤ maxLen / 8 := Nat.div_le_div_right hLenMax
  refine wpProgCallN_ext (A := arm64V4Arch) (F := emp) (by rfl)
    (Or.inl ⟨rfl, rfl, ptr, xs, 0, 4 * (xs.length / 8), 7 * (xs.length / 8),
      xs.length / 8, hDivLe, rfl⟩) ?_ ?_
  · change ptsTo ptr .full (u16ListBytes xs) ⊢
      (⌜ptr = ptr + BitVec.ofNat 64 (2 * 0) ∧
        ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8))) =
          ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8))) ∧
        ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8))) =
          ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8))) ∧
        BitVec.ofNat 64 (xs.length / 8) = BitVec.ofNat 64 (xs.length / 8) ∧
        0 < xs.length ∧ 4 * (xs.length / 8) < xs.length ∧ 7 * (xs.length / 8) < xs.length ∧
        0 + xs.length / 8 ≤ xs.length ∧ 4 * (xs.length / 8) + xs.length / 8 ≤ xs.length ∧
        7 * (xs.length / 8) + xs.length / 8 ≤ xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u16ListBytes xs)) ∗ emp
    rw [sepConj_emp]
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    refine ⟨by simp, rfl, rfl, rfl, by omega, by omega, by omega,
      by omega, by omega, by omega, hLen60⟩
  · intro rets
    change matchGprList 1 rets (fun rs => ∃ₛ idx : Nat,
      ⌜idx < xs.length ∧ CallSpec.a64 (rs.map AbiVal.gpr) 0 = ptr + BitVec.ofNat 64 (2 * idx)⌝ ∗
      ptsTo ptr .full (u16ListBytes xs)) ∗ emp ⊢ _
    rw [sepConj_emp]
    refine Entails.trans matchGprList_1_elim ?_
    refine sepExists_elim fun r0 => ?_
    refine pure_sepConj_elim_left fun hRets => ?_
    refine sepExists_elim fun idx => ?_
    refine pure_sepConj_elim_left fun ⟨hIdx, hRetEq⟩ => ?_
    change r0 = ptr + BitVec.ofNat 64 (2 * idx) at hRetEq
    refine Entails.trans ?_ (sepExists_intro _ idx)
    exact pure_sepConj_intro_left ⟨hIdx, by rw [hRets, hRetEq]⟩ (Entails.refl _)

private theorem quicksortU16_loop24_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxLen memcpyStack d : Nat} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    [hBupd : ElimBupd (post [])]
    (hRecIH : ∀ (d' : Nat), d' < d →
      ∀ (ptr len x2 x3 isLess : BitVec 64) (xs : List (BitVec 16)) (anc : AncPivot 16) (limit : Nat),
        len = BitVec.ofNat 64 xs.length →
        x3.truncate 32 = BitVec.ofNat 32 limit →
        limit ≤ d' → limit < 2 ^ 32 → xs.length ≤ maxLen → xs.length < 2 ^ 60 →
        ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x2 ⊢
          wpProgCallN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
            (fun o _ => onExit o) d 0 25
            [.int .w64 ptr, .int .w64 len, .int .w64 x2, .int .w64 x3, .int .w64 isLess]
            (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 16),
              ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
              ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x2)) :
    ∀ (curLimit : Nat) (ptr isLess x22 x23 : BitVec 64) (xs : List (BitVec 16))
      (anc : AncPivot 16) (R : SepProp),
      curLimit ≤ d → curLimit < 2 ^ 32 →
      x22.truncate 32 = BitVec.ofNat 32 curLimit →
      33 ≤ xs.length → xs.length ≤ maxLen → xs.length < 2 ^ 60 →
      (∀ ys : List (BitVec 16), UnstableSortedByKey BitVec.toNat xs ys →
        ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 64 ∗ R ⊢
          post []) →
      ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 64 ∗ R ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
          (fun o _ => onExit o) d) .erased (qsortU16Ext pl maxLen memcpyStack) cfg
          quicksortU16_l2 ab post post (fun o _ => onExit o) 24
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
           .int .w64 x22, .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
  intro curLimit
  induction curLimit with
  | zero =>
    intro ptr isLess x22 x23 xs anc R hLimLe hLim32 hX22 hLen33 hLenMax hLen60 hPost
    refine quicksortU16_blk24_wp ptr (BitVec.ofNat 64 xs.length) isLess x22 x23 _
      (fun _ => ?_) (fun hNe => absurd hX22 hNe)
    refine Entails.trans (by sep_perm)
      (quicksortU16_heapsort_blk45_wp (P := qsortU16Prog) (ext := qsortU16Ext pl maxLen memcpyStack)
        (by rfl) (fun ys => Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩)) ptr xs
        (ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 64 ∗ R) hLen60
        (fun ys hSort => Entails.trans (by sep_perm) (hPost ys hSort)))
  | succ k ih =>
    intro ptr isLess x22 x23 xs anc R hLimLe hLim32 hX22 hLen33 hLenMax hLen60 hPost
    have hX22Ne : x22.truncate 32 ≠ 0#32 := by
      rw [hX22]; intro hEq
      have hNat := congrArg BitVec.toNat hEq
      simp [BitVec.toNat_ofNat] at hNat
      omega
    have hX22Dec : (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)).truncate 32 =
        BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend, hX22, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hSplit64 : ptsToUninit (ab 0) 64 =
        ptsToUninit (ab 0) 2 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 2) 62 :=
      ptsToUninit_split (ab 0) 2 62 (by decide)
    -- Dispatch block 23 at limit `k` for any subslice `sub`.
    have hBlk23 : ∀ (pSub x23Sub : BitVec 64) (sub : List (BitVec 16))
        (ancSub : AncPivot 16) (RSub : SepProp),
        sub.length ≤ maxLen → sub.length < 2 ^ 60 →
        (∀ sub', UnstableSortedByKey BitVec.toNat sub sub' →
          ptsTo pSub .full (u16ListBytes sub') ∗ ancPivotU16Res ancSub sub x23Sub ∗
            ptsToUninit (ab 0) 64 ∗ RSub ⊢ post []) →
        ptsTo pSub .full (u16ListBytes sub) ∗ ancPivotU16Res ancSub sub x23Sub ∗
          ptsToUninit (ab 0) 64 ∗ RSub ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
            (fun o _ => onExit o) d) .erased (qsortU16Ext pl maxLen memcpyStack) cfg
            quicksortU16_l2 ab post post (fun o _ => onExit o) 23
            [.int .w64 pSub, .int .w64 (BitVec.ofNat 64 sub.length), .int .w64 isLess,
             .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)),
             .int .w64 x23Sub, .int .w64 14#64, .int .w64 (ab 0)] := by
      intro pSub x23Sub sub ancSub RSub hSubMax hSub60 hSubPost
      have hSubToNat : (BitVec.ofNat 64 sub.length).toNat = sub.length := by
        simp [BitVec.toNat_ofNat]; omega
      refine quicksortU16_blk23_wp pSub (BitVec.ofNat 64 sub.length) isLess
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)) x23Sub _
        (fun hLt => ?_) (fun hGe => ?_)
      · rw [hSubToNat] at hLt
        refine Entails.trans (by sep_perm)
          (quicksortU16_small_sort_wp qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
            (fun o _ => onExit o) d (by rfl) memcpyStack
            (fun dstBs srcBs => Or.inr (Or.inr ⟨rfl, rfl, dstBs, srcBs, rfl⟩))
            ab post post pSub sub (ancPivotU16Res ancSub sub x23Sub ∗ RSub) hLt
            (fun sub' hSort => Entails.trans (by sep_perm) (hSubPost sub' hSort)))
      · rw [hSubToNat] at hGe
        exact ih pSub isLess (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)) x23Sub
          sub ancSub RSub (by omega) (by omega) hX22Dec hGe hSubMax hSub60 hSubPost
    refine quicksortU16_blk24_wp ptr (BitVec.ofNat 64 xs.length) isLess x22 x23 _
      (fun hZ => absurd hZ hX22Ne) (fun _ => ?_)
    rw [hSplit64]
    refine Entails.trans (by sep_perm)
      (quicksortU16_partition_step_wp
        (P := qsortU16Prog) (ext := qsortU16Ext pl maxLen memcpyStack) (cfg := cfg)
        (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
        (d := d) (ptr := ptr) (isLess := isLess) (x22 := x22) (x23 := x23)
        (xs := xs) (anc := anc)
        (F := ptsToUninit (ab 0 + BitVec.ofNat 64 2) 62 ∗ R)
        hLen33 hLen60
        (fun h64 => quicksortU16_med3_call_wp h64 hLenMax hLen60)
        (fun ls hLsLt _ => hRecIH k (by omega) ptr (BitVec.ofNat 64 ls.length) x23
          (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)) isLess ls anc k
          rfl hX22Dec (Nat.le_refl k) (by omega) (by omega) (by omega))
        ?_ ?_)
    · -- Equal-ancestor partition continuation (`hContEq`)
      intro p dq ancVal ys splitIdx hAnc hYsLen hYsPerm hSplitPos hSplitLe hTakeEq hDropGt
      have hDropLen : (ys.drop splitIdx).length = xs.length - splitIdx := by
        rw [List.length_drop, hYsLen]
      have hTakeLen : (ys.take splitIdx).length = splitIdx := by
        rw [List.length_take]; omega
      have hSplitArr : ptsTo ptr .full (u16ListBytes ys) =
          ptsTo ptr .full (u16ListBytes (ys.take splitIdx)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (2 * splitIdx)) .full (u16ListBytes (ys.drop splitIdx)) :=
        u16Array_split_at ptr .full ys splitIdx hSplitLe (by omega)
      rw [hSplitArr, ← hDropLen]
      have hPre :
          ((ptsTo ptr .full (u16ListBytes (ys.take splitIdx)) ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * splitIdx)) .full (u16ListBytes (ys.drop splitIdx))) ∗
            ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗
            (ptsToUninit (ab 0 + BitVec.ofNat 64 2) 62 ∗ R)) ⊢
          (ptsTo (ptr + BitVec.ofNat 64 (2 * splitIdx)) .full (u16ListBytes (ys.drop splitIdx)) ∗
            ancPivotU16Res none (ys.drop splitIdx) 0#64 ∗ ptsToUninit (ab 0) 64 ∗
            (ptsTo ptr .full (u16ListBytes (ys.take splitIdx)) ∗ ancPivotU16Res anc xs x23 ∗ R)) := by
        rw [hSplit64]; dsimp only [ancPivotU16Res]
        refine Entails.trans (pure_sepConj_intro_left (rfl : (0#64 : BitVec 64) = 0#64)
          (Entails.refl _)) (by sep_perm)
      refine Entails.trans hPre (hBlk23 (ptr + BitVec.ofNat 64 (2 * splitIdx)) 0#64
        (ys.drop splitIdx) none (ptsTo ptr .full (u16ListBytes (ys.take splitIdx)) ∗
          ancPivotU16Res anc xs x23 ∗ R)
        (by omega) (by omega) fun rs' hRsSort => ?_)
      have hRsLen : rs'.length = (ys.drop splitIdx).length := hRsSort.length_eq
      have hSortAll : UnstableSortedByKey BitVec.toNat xs (ys.take splitIdx ++ rs') :=
        UnstableSortedByKey.of_partition_equal
          (by rw [List.take_append_drop]; exact hYsPerm)
          hTakeEq (fun x hx => Nat.le_of_lt (hDropGt x hx)) hRsSort
      have hMerge : (ptsTo ptr .full (u16ListBytes (ys.take splitIdx)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (2 * splitIdx)) .full (u16ListBytes rs')) =
          ptsTo ptr .full (u16ListBytes (ys.take splitIdx ++ rs')) := by
        simpa [hTakeLen] using u16Array_merge_split ptr (ys.take splitIdx) rs' (by omega)
      refine Entails.trans ?_ (hPost (ys.take splitIdx ++ rs') hSortAll)
      rw [← hMerge]; dsimp only [ancPivotU16Res]
      exact Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.refl _))
        (by sep_perm)
    · -- Normal partition + left recursion continuation (`hContNorm`)
      intro ls ls' rs pivVal hPerm hLsSort hLtPiv hGePiv
      have hPermLen : ls.length + 1 + rs.length = xs.length := by
        have h := hPerm.length_eq
        simp only [List.length_append, List.length_cons] at h
        omega
      have hLs'Len : ls'.length = ls.length := hLsSort.length_eq
      let pivPtr := ptr + BitVec.ofNat 64 (2 * ls.length)
      by_cases hPivZero : pivPtr = 0#64
      · -- Edge case `pivPtr = 0#64`: pass `ancSub = none`, keep pivot cell in frame.
        have hPre :
            (ptsTo ptr .full (u16ListBytes ls') ∗ ptsTo pivPtr .full (leBytes16 pivVal) ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) .full (u16ListBytes rs) ∗
              ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗
              (ptsToUninit (ab 0 + BitVec.ofNat 64 2) 62 ∗ R)) ⊢
            (ptsTo (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) .full (u16ListBytes rs) ∗
              ancPivotU16Res none rs pivPtr ∗ ptsToUninit (ab 0) 64 ∗
              (ptsTo ptr .full (u16ListBytes ls') ∗ ptsTo pivPtr .full (leBytes16 pivVal) ∗
                ancPivotU16Res anc xs x23 ∗ R)) := by
          rw [hSplit64]; dsimp only [ancPivotU16Res]
          exact Entails.trans (pure_sepConj_intro_left hPivZero (Entails.refl _)) (by sep_perm)
        refine Entails.trans hPre (hBlk23 (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) pivPtr
          rs none (ptsTo ptr .full (u16ListBytes ls') ∗ ptsTo pivPtr .full (leBytes16 pivVal) ∗
            ancPivotU16Res anc xs x23 ∗ R)
          (by omega) (by omega) fun rs' hRsSort => ?_)
        have hRs'Len : rs'.length = rs.length := hRsSort.length_eq
        have hSortAll : UnstableSortedByKey BitVec.toNat xs (ls' ++ pivVal :: rs') :=
          UnstableSortedByKey.of_partition_pivot hPerm
            (fun x hx => Nat.le_of_lt (hLtPiv x hx)) hGePiv hLsSort hRsSort
        have hMerge := u16Array_merge_pivot ptr ls' rs' pivVal (by omega)
        rw [hLs'Len] at hMerge
        refine Entails.trans ?_ (hPost (ls' ++ pivVal :: rs') hSortAll)
        rw [← hMerge]; dsimp only [ancPivotU16Res, pivPtr]
        exact Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.refl _))
          (by sep_perm)
      · -- Standard case `pivPtr ≠ 0#64`: pass `ancSub = some (pivPtr, .full, pivVal)`.
        have hPre :
            (ptsTo ptr .full (u16ListBytes ls') ∗ ptsTo pivPtr .full (leBytes16 pivVal) ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) .full (u16ListBytes rs) ∗
              ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗
              (ptsToUninit (ab 0 + BitVec.ofNat 64 2) 62 ∗ R)) ⊢
            (ptsTo (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) .full (u16ListBytes rs) ∗
              ancPivotU16Res (some (pivPtr, .full, pivVal)) rs pivPtr ∗ ptsToUninit (ab 0) 64 ∗
              (ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc xs x23 ∗ R)) := by
          rw [hSplit64]; dsimp only [ancPivotU16Res]
          have hAncPure : pivPtr = pivPtr ∧ pivPtr ≠ 0#64 ∧
              ∀ x ∈ rs, pivVal.toNat ≤ x.toNat := ⟨rfl, hPivZero, hGePiv⟩
          exact Entails.trans (pure_sepConj_intro_left hAncPure (Entails.refl _)) (by sep_perm)
        refine Entails.trans hPre (hBlk23 (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) pivPtr
          rs (some (pivPtr, .full, pivVal))
          (ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc xs x23 ∗ R)
          (by omega) (by omega) fun rs' hRsSort => ?_)
        have hRs'Len : rs'.length = rs.length := hRsSort.length_eq
        have hSortAll : UnstableSortedByKey BitVec.toNat xs (ls' ++ pivVal :: rs') :=
          UnstableSortedByKey.of_partition_pivot hPerm
            (fun x hx => Nat.le_of_lt (hLtPiv x hx)) hGePiv hLsSort hRsSort
        have hMerge := u16Array_merge_pivot ptr ls' rs' pivVal (by omega)
        rw [hLs'Len] at hMerge
        refine Entails.trans ?_ (hPost (ls' ++ pivVal :: rs') hSortAll)
        rw [← hMerge]; dsimp only [ancPivotU16Res, pivPtr]
        exact Entails.trans (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.refl _)))
          (by sep_perm)

private theorem quicksortU16_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxLen memcpyStack : Nat} {cfg : Arm64CallCfg} :
    ∀ (d : Nat) (ptr len x2 x3 isLess : BitVec 64) (xs : List (BitVec 16))
      (anc : AncPivot 16) (limit : Nat),
      len = BitVec.ofNat 64 xs.length →
      x3.truncate 32 = BitVec.ofNat 32 limit →
      limit ≤ d → limit < 2 ^ 32 → xs.length ≤ maxLen → xs.length < 2 ^ 60 →
      ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x2 ⊢
        wpProgCallN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
          (fun o _ => onExit o) (d + 1) 0 25
          [.int .w64 ptr, .int .w64 len, .int .w64 x2, .int .w64 x3, .int .w64 isLess]
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 16),
            ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x2) := by
  intro d
  refine Nat.strongRecOn d fun d ih => ?_
  intro ptr len x2 x3 isLess xs anc limit hLen hX3 hLimLe hLim32 hLenMax hLen60
  subst hLen
  refine wpProgCallN_enter (A := arm64V4Arch) (mf := { fn := quicksortU16_l2, cc := 25 })
    (by rfl) rfl fun ab _ => ?_
  have hAlloca : midAllocaRes arm64V4Arch.logic quicksortU16_l2.allocas ab =
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) := by
    have hAllocas : quicksortU16_l2.allocas = [{ size := 64, align := 8 }] := rfl
    rw [hAllocas, midAllocaRes_singleton]
    change ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 64 ∗ emp) = _
    rw [sepConj_emp]
  rw [hAlloca]
  let postFn : List Val → SepProp := fun rets =>
    |==> ((⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) ∗
      (⌜rets = []⌝ ∗ ∃ₛ ys' : List (BitVec 16),
        ⌜UnstableSortedByKey BitVec.toNat xs ys'⌝ ∗
        ptsTo ptr .full (u16ListBytes ys') ∗ ancPivotU16Res anc xs x2))
  change (ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x2) ∗
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
      (fun o _ => onExit o) d) .erased (qsortU16Ext pl maxLen memcpyStack) cfg
      quicksortU16_l2 ab postFn postFn (fun o _ => onExit o) 0
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x2,
       .int .w64 x3, .int .w64 isLess]
  have hPreSwap :
      ((ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x2) ∗
        (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64)) ⊢
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
        (ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x2 ∗
          ptsToUninit (ab 0) 64 ∗ emp)) := by
    sep_perm
  refine Entails.trans hPreSwap (pure_sepConj_elim_left fun hab => ?_)
  have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    simp [BitVec.toNat_ofNat]; omega
  have hX3ZeroExt : (BitVec.zeroExtend 64 (BitVec.truncate 32 x3)).truncate 32 =
      BitVec.ofNat 32 limit := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, hX3, BitVec.toNat_ofNat]
  have hFinish : ∀ ys : List (BitVec 16), UnstableSortedByKey BitVec.toNat xs ys →
      ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x2 ∗
        ptsToUninit (ab 0) 64 ∗ emp ⊢ postFn [] := by
    intro ys hSort
    dsimp only [postFn]
    refine Entails.trans ?_ (bupd_intro _)
    have h1 :
        (ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x2 ∗
          ptsToUninit (ab 0) 64 ∗ emp) ⊢
        (ptsToUninit (ab 0) 64 ∗
          (ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x2)) := by
      sep_perm
    refine Entails.trans h1 ?_
    refine Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
    refine sepConj_mono_right _ ?_
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ ys)
    exact pure_sepConj_intro_left hSort (Entails.refl _)
  refine quicksortU16_blk0_wp ptr (BitVec.ofNat 64 xs.length) x2 x3 isLess _
    (fun hLt => ?_) (fun hGe => ?_)
  · rw [hLenToNat] at hLt
    refine Entails.trans (by sep_perm)
      (quicksortU16_small_sort_wp qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
        (fun o _ => onExit o) d (by rfl) memcpyStack
        (fun dstBs srcBs => Or.inr (Or.inr ⟨rfl, rfl, dstBs, srcBs, rfl⟩))
        ab _ _ ptr xs (ancPivotU16Res anc xs x2 ∗ emp) hLt
        (fun ys hSort => Entails.trans (by sep_perm) (hFinish ys hSort)))
  · rw [hLenToNat] at hGe
    have hRecIH : ∀ (d' : Nat), d' < d →
        ∀ (ptr' len' x2' x3' isLess' : BitVec 64) (xs' : List (BitVec 16))
          (anc' : AncPivot 16) (limit' : Nat),
          len' = BitVec.ofNat 64 xs'.length →
          x3'.truncate 32 = BitVec.ofNat 32 limit' →
          limit' ≤ d' → limit' < 2 ^ 32 → xs'.length ≤ maxLen → xs'.length < 2 ^ 60 →
          ptsTo ptr' .full (u16ListBytes xs') ∗ ancPivotU16Res anc' xs' x2' ⊢
            wpProgCallN arm64V4Arch .erased qsortU16Prog (qsortU16Ext pl maxLen memcpyStack) cfg
              (fun o _ => onExit o) d 0 25
              [.int .w64 ptr', .int .w64 len', .int .w64 x2', .int .w64 x3', .int .w64 isLess']
              (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 16),
                ⌜UnstableSortedByKey BitVec.toNat xs' ys⌝ ∗
                ptsTo ptr' .full (u16ListBytes ys) ∗ ancPivotU16Res anc' xs' x2') :=
      fun d' hLt' ptr' len' x2' x3' isLess' xs' anc' limit' hL hX hLe h32 hM h60 =>
        Entails.trans (ih d' hLt' ptr' len' x2' x3' isLess' xs' anc' limit' hL hX hLe h32 hM h60)
          (wpProgCallN_mono_depth arm64V4Arch .erased qsortU16Prog
            (qsortU16Ext pl maxLen memcpyStack) cfg (fun o _ => onExit o)
            (Nat.succ_le_of_lt hLt') 0 25 _ _)
    refine Entails.trans (by sep_perm)
      (quicksortU16_loop24_wp hRecIH limit ptr isLess
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x3)) x2 xs anc emp
        hLimLe hLim32 hX3ZeroExt hGe hLenMax hLen60 hFinish)

/-! ## 4. Public `FnSpecAt` & `AbiCallOk` Exports -/

/-- Canonical `FnSpecAt` contract for `core::slice::sort::unstable::quicksort::quicksort<u16>`. -/
public theorem ruststd_quicksort_u16_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (anc : AncPivot 16) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hStack : quicksortU16StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU16CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU16CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 16)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU16AtomId)
        (median3RecU16Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 16)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU16Sym) (heapsortU16Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU16CanonAtom.id)
      (quicksortU16Spec xs anc limit stackNeed) := by
  let med3Stack := median3StackNeed (xs.length / 8)
  have hLinked : Arm64ProgLinkedDepth onExit ctx qsortU16Prog
      (qsortU16Ext pl xs.length memcpyStack)
      (qsortU16StackOf med3Stack memcpyStack) .sysv :=
    arm64ProgLinkedDepth_single
      (hExt := by
        intro d s cId c sig sp hCall hLk hSig
        rcases hCall with
          ⟨rfl, rfl, base, ys, iA, iB, iC, n, hn, rfl⟩ |
          ⟨rfl, rfl, ys, rfl⟩ |
          ⟨rfl, rfl, dstBs, srcBs, rfl⟩
        · change rustStdCallConvTable.lookup 21 = some c at hLk
          have hc : c = cc4_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hLk.symm)
          subst hc
          simp only [qsortU16StackOf, callConvToCallSig?_cc4_1, Option.some.injEq] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMed3 base ys iA iB iC n hn)
        · change rustStdCallConvTable.lookup 10 = some c at hLk
          have hc : c = cc2_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hLk.symm)
          subst hc
          simp only [qsortU16StackOf, callConvToCallSig?_cc2_0, Option.some.injEq] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hHeap ys)
        · change rustStdCallConvTable.lookup 15 = some c at hLk
          have hc : c = cc3_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hLk.symm)
          subst hc
          simp only [qsortU16StackOf, callConvToCallSig?_cc3_0, Option.some.injEq] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dstBs srcBs))
      (hCc := rfl)
      (hLower := fun d envCtx _ _ _ hEnv =>
        quicksortU16_lower_l2 d hCode hVen envCtx hEnv)
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (limit + 1)
    (sym := 0) (ccId := 25) (cc := cc5_0)
    (sig := CallSig.c 5 0 (quicksortU16StackNeed limit xs.length memcpyStack) .sysv)
    (spec := V4CallSpec.ofCallSpecExact 25 5 0 (quicksortU16Spec xs anc limit stackNeed))
    rfl (by simp [qsortU16StackOf, quicksortU16StackNeed, med3Stack])
    (by
      intro args
      refine matchGprList_elim 5 args _
        (fun a => wpProgCallN arm64V4Arch .erased qsortU16Prog
          (qsortU16Ext pl xs.length memcpyStack) { tlsBase := 0#64 } (fun o _ => onExit o)
          (limit + 1) 0 25 a
          ((V4CallSpec.ofCallSpecExact 25 5 0 (quicksortU16Spec xs anc limit stackNeed)).post a))
        fun vs hVs => ?_
      match vs, hVs with
      | [a0, a1, a2, a3, a4], _ =>
        dsimp only [List.map, quicksortU16Spec, CallSpec.fn5_void, CallSpec.a64, List.getD]
        refine pure_sepConj_elim_left fun ⟨hLen, hX3, hLim32, hLen60⟩ => ?_
        refine Entails.trans
          (quicksortU16_wp (onExit := onExit) (pl := pl) (maxLen := xs.length)
            (memcpyStack := memcpyStack) (cfg := { tlsBase := 0#64 })
            limit a0 a1 a2 a3 a4 xs anc limit hLen hX3 (Nat.le_refl _) hLim32 (Nat.le_refl _) hLen60) ?_
        refine wpProgCallN_mono_k arm64V4Arch .erased qsortU16Prog
          (qsortU16Ext pl xs.length memcpyStack) { tlsBase := 0#64 } (fun o _ => onExit o)
          (limit + 1) ?_ 0 25 _
        intro rets
        refine pure_sepConj_elim_left fun hNil => ?_
        subst hNil
        exact Entails.refl _)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl hStack hAbi

/-- Placement-generic `FnSpecAt` contract for any relinked `quicksort<u16>` atom matching
    `isQuicksortU16Atom`. -/
public theorem ruststd_quicksort_u16_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (anc : AncPivot 16) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU16Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU16StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 16)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU16Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 16)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU16Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (quicksortU16Spec xs anc limit stackNeed) := by
  let idMap := ipnsortIdMap2 canonQuicksortU16AtomId atom.id canonMedian3RecU16AtomId median3Id
  let symMap := quicksortSymMap ipnsortHeapsortU16Sym heapsortSym panicSym
  let pl' := pullPlacement0 pl idMap symMap
  have hParts :
      atom.bytes = quicksortU16CanonAtom.bytes ∧
      atom.relocs = quicksortU16CanonAtom.relocs.map (remapReloc0 idMap symMap) ∧
      Nat.max atom.align 4 % 4 = 0 := by
    simp only [isQuicksortU16Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  have hIdSelf : atom.id = idMap quicksortU16CanonAtom.id := by
    have hEq : quicksortU16CanonAtom.id = canonQuicksortU16AtomId := rfl
    rw [hEq]
    simp [idMap, ipnsortIdMap2]
  have hIdMed3 : idMap canonMedian3RecU16AtomId = median3Id := by
    simp [idMap, ipnsortIdMap2, canonQuicksortU16AtomId, canonMedian3RecU16AtomId]
  have hSymHeap : symMap ipnsortHeapsortU16Sym = heapsortSym := by
    simp [symMap, quicksortSymMap]
  have hSymMemcpy : symMap ipnsortMemcpySym = ipnsortMemcpySym := by
    simp [symMap, quicksortSymMap, ipnsortMemcpySym, ipnsortHeapsortU16Sym,
      ipnsortPanicOnOrdViolationSym]
  have hNonGot : nonGotRelocs quicksortU16CanonAtom.relocs = true := by decide
  have hCode' : ctx ⊢ CodeAtomLoaded quicksortU16CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hIdSelf rfl hParts.2.2 hParts.1 hParts.2.1 hNonGot)
  have hVen' : ctx ⊢ AtomVeneersLoaded quicksortU16CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hIdSelf hParts.2.1)
  have hRes := ruststd_quicksort_u16_canon_fnSpecAt (onExit := onExit) (pl := pl') (ctx := ctx)
    xs anc limit stackNeed memcpyStack hStack hCode' hVen'
    (fun base ys iA iB iC n hn => by
      simpa [pl', pullPlacement0, hIdMed3] using hMed3 base ys iA iB iC n hn)
    (fun ys => by
      simpa [pl', pullPlacement0, hSymHeap] using hHeap ys)
    (fun dstBs srcBs => by
      simpa [pl', pullPlacement0, hSymMemcpy] using hMemcpy dstBs srcBs)
  have hAddr : pl'.atomAddr quicksortU16CanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap quicksortU16CanonAtom.id) = pl.atomAddr atom.id
    rw [← hIdSelf]
  rw [hAddr] at hRes
  exact hRes

/-- Placement-generic `AbiCallOk` contract for any relinked `quicksort<u16>` atom. -/
public theorem ruststd_quicksort_u16_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (anc : AncPivot 16) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU16Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU16StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 16)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU16Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 16)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU16Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (quicksortU16Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_quicksort_u16_fnSpecAt atom median3Id heapsortSym panicSym xs anc limit stackNeed
      memcpyStack hMatch hStack hCode hVen hMed3 hHeap hMemcpy)

end VerifiedLibraries.RustStd.Sort
