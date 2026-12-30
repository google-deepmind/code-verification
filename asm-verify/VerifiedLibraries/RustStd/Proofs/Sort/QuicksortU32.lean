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
import ProofLib.Arm64.V5.Arm64Bridge
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32Small
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32Part

set_option autoImplicit false

/-!
# ProofLib V5 Verification of Rust 1.98.1 `quicksort<u32>`

Assembles the self-recursive ProofLib V5 Tier 0 `MidProg` verification of
`core::slice::sort::unstable::quicksort::quicksort<u32>` (`528` insns) from:
- `quicksortU32_small_sort_wp` (inlined `small_sort_network`, `len < 33`, block 1 → ret),
- `quicksortU32_partition_step_wp` (pivot selection + equal-ancestor / normal Lomuto partition +
  recursive left-half call, block 25 → block 23),
- `heapsort` tail-call fallback (`limit = 0`, block 51),
- depth-indexed `Arm64ProgLinkedDepth` lowering (`quicksortU32_lower_l2`) with frame size `208` B.
-/

namespace VerifiedLibraries.RustStd.Sort

open Arm64 AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp

/-! ## 1. Depth-Indexed Stack Bound & L2 Lowering -/

private def qsortU32StackOf (med3Stack memcpyStack : Nat) (d : Nat) (s : SymId) : Nat :=
  match s with
  | 0 => 208 * d + Nat.max med3Stack memcpyStack
  | 1 => med3Stack
  | 2 => 0
  | 3 => memcpyStack
  | _ => 0

private def qsortU32SymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match s with
  | 0 => pl.atomAddr quicksortU32CanonAtom.id
  | 1 => pl.atomAddr canonMedian3RecU32AtomId
  | 2 => pl.symAddr ipnsortHeapsortU32Sym
  | 3 => pl.symAddr ipnsortMemcpySym
  | _ => 0#64

private theorem quicksortU32CanonAtom_id :
    quicksortU32CanonAtom.id = canonQuicksortU32AtomId := rfl

private theorem quicksortU32_lower_l2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (med3Stack memcpyStack d : Nat) (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU32CanonAtom pl)
    (hEnv : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rustStdCallConvTable.lookup cId = some c →
      callConvToCallSig? c (qsortU32StackOf med3Stack memcpyStack d s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (qsortU32SymAddr pl s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr quicksortU32CanonAtom.id) ctx envCtx
      cc5_0 (qsortU32StackOf med3Stack memcpyStack (d + 1) 0) .sysv quicksortU32_l2 := by
  let maxCS : Nat := 208 * d + Nat.max med3Stack memcpyStack
  let cStack : Arm64AtomCalleeDesc → Nat := fun desc =>
    qsortU32StackOf med3Stack memcpyStack d desc.sym
  have hStackEq : quicksortU32_hints.frameSize + maxCS =
      qsortU32StackOf med3Stack memcpyStack (d + 1) 0 := by
    change 208 + (208 * d + Nat.max med3Stack memcpyStack) =
      208 * (d + 1) + Nat.max med3Stack memcpyStack
    omega
  have hTop80 : frameChunksTopNonAllocaBytes quicksortU32_hints.chunks = 80 := by decide
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr quicksortU32CanonAtom.id)
      ctx envCtx cc5_0 (quicksortU32_hints.frameSize + maxCS) .sysv
      (FrameChunksAbLayout quicksortU32_hints.frameSize quicksortU32_hints.chunks)
      quicksortU32_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls
      onExit quicksortU32CanonAtom pl ctx rustStdCallConvTable cc5_0
      quicksortU32_hints quicksortU32_l1 envCtx maxCS cStack
      (by rfl) (fun _ hl => hl) (by decide +kernel) hCode hVen quicksortU32_cert1
      (by
        intro desc hmem
        simp only [quicksortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_max_left med3Stack memcpyStack) (Nat.le_add_left _ _)
        · exact Nat.zero_le _
        · exact Nat.le_trans (Nat.le_max_right med3Stack memcpyStack) (Nat.le_add_left _ _))
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [quicksortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [qsortU32SymAddr, quicksortU32CanonAtom_id, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, canonQuicksortU32AtomId] using
            hEnv _ _ calleeCc sig spec hcc hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [qsortU32SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            canonMedian3RecU32AtomId] using hEnv _ _ calleeCc sig spec hcc hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [qsortU32SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            ipnsortHeapsortU32Sym] using hEnv _ _ calleeCc sig spec hcc hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [qsortU32SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            ipnsortMemcpySym] using hEnv _ _ calleeCc sig spec hcc hsig hcall)
      (hTailTop := Or.inr (Or.inr fun desc hmem _ hle => by
        rw [hTop80] at hle ⊢
        simp only [quicksortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · change 128 ≤ 80 at hle; omega
        · change 128 ≤ 80 at hle; omega
        · change 0 ≤ 80; omega
        · change 128 ≤ 80 at hle; omega))
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      quicksortU32_l2 quicksortU32_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      quicksortU32_l1 quicksortU32_l2 (L2.L2Hints.canonical .erased)
      (L2.rodataCtxOk_nil arm64V4Arch ctx)
      (L2.rawTableConsistent_empty arm64V4Arch) quicksortU32_cert2
  rw [← hStackEq]
  exact (hL1.of_refines (by rfl) (Entails.refl ctx) hRef).forget

/-! ## 2. Small SepProp, Array, Ancestor-Pivot & BitVec Helpers -/

private theorem pure_sep_intro {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm) (sepConj_mono (pure_intro hφ) h)

private theorem exists_sep_elim_l {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem sep_elim_pure_mid {φ : Prop} {A B C : SepProp} (h : φ → (A ∗ B) ⊢ C) :
    (A ∗ ⌜φ⌝ ∗ B) ⊢ C :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ B) ⊢ (⌜φ⌝ ∗ A ∗ B)) (pure_sepConj_elim_left h)

private theorem sep_pure_left_assoc {φ : Prop} {A B C : SepProp} (h : φ → (A ∗ B) ⊢ C) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ C :=
  Entails.trans (by sep_perm : ((⌜φ⌝ ∗ A) ∗ B) ⊢ (⌜φ⌝ ∗ A ∗ B)) (pure_sepConj_elim_left h)

private theorem matchGprList_elim1 {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (rets : List Val) (h : ∀ r0 : BitVec 64, rets = [.int .w64 r0] → k [r0] ⊢ Q) :
    Bridges.matchGprList 1 rets k ⊢ Q := by
  rcases rets with _ | ⟨v0, rest⟩; · exact pure_elim False.elim
  rcases v0 with ⟨w0, r0⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w0 <;> try exact pure_elim False.elim
  rcases rest with _ | ⟨_, _⟩
  · exact h r0 rfl
  · exact pure_elim False.elim

private theorem matchGprList_elim5 {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (args : List Val)
    (h : ∀ a0 a1 a2 a3 a4 : BitVec 64,
      args = [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4] →
      k [a0, a1, a2, a3, a4] ⊢ Q) :
    Bridges.matchGprList 5 args k ⊢ Q := by
  rcases args with _ | ⟨v0, r0⟩; · exact pure_elim False.elim
  rcases v0 with ⟨w0, a0⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w0 <;> try exact pure_elim False.elim
  rcases r0 with _ | ⟨v1, r1⟩; · exact pure_elim False.elim
  rcases v1 with ⟨w1, a1⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w1 <;> try exact pure_elim False.elim
  rcases r1 with _ | ⟨v2, r2⟩; · exact pure_elim False.elim
  rcases v2 with ⟨w2, a2⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w2 <;> try exact pure_elim False.elim
  rcases r2 with _ | ⟨v3, r3⟩; · exact pure_elim False.elim
  rcases v3 with ⟨w3, a3⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w3 <;> try exact pure_elim False.elim
  rcases r3 with _ | ⟨v4, r4⟩; · exact pure_elim False.elim
  rcases v4 with ⟨w4, a4⟩ | _ | _ <;> try exact pure_elim False.elim
  cases w4 <;> try exact pure_elim False.elim
  rcases r4 with _ | ⟨_, _⟩
  · exact h a0 a1 a2 a3 a4 rfl
  · exact pure_elim False.elim

private theorem u32Array_join_at (base : BitVec 64) (dq : Dfrac)
    (ls rs : List (BitVec 32)) (hBound : 4 * (ls.length + rs.length) ≤ 2 ^ 64) :
    (ptsTo base dq (u32ListBytes ls) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * ls.length)) dq (u32ListBytes rs)) =
      ptsTo base dq (u32ListBytes (ls ++ rs)) := by
  have h := u32Array_split_at base dq (ls ++ rs) ls.length
    (by simp) (by rw [List.length_append]; exact hBound)
  rw [List.take_left, List.drop_left] at h; exact h.symm

private theorem u32Array_join3 (base : BitVec 64) (dq : Dfrac)
    (ls rs : List (BitVec 32)) (piv : BitVec 32)
    (hBound : 4 * (ls.length + 1 + rs.length) ≤ 2 ^ 64) :
    (ptsTo base dq (u32ListBytes ls) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * ls.length)) dq (Arm64.leBytes32 piv) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * (ls.length + 1))) dq (u32ListBytes rs)) =
      ptsTo base dq (u32ListBytes (ls ++ piv :: rs)) := by
  have h := u32Array_split3 base dq (ls ++ piv :: rs) ls.length (by simp) (by simp; omega)
  have hTake : (ls ++ piv :: rs).take ls.length = ls := List.take_left
  have hGet : (ls ++ piv :: rs)[ls.length]'(by simp) = piv := by simp
  have hDrop : (ls ++ piv :: rs).drop (ls.length + 1) = rs := by simp [List.drop_append]
  rw [hTake, hGet, hDrop] at h; exact h.symm

private theorem ancPivotU32Res_of_sub {anc : AncPivot 32} {xs ys : List (BitVec 32)} {x2 : BitVec 64}
    (hSub : ∀ y ∈ ys, y ∈ xs) : ancPivotU32Res anc xs x2 ⊢ ancPivotU32Res anc ys x2 := by
  cases anc with
  | none => exact Entails.refl _
  | some t =>
    rcases t with ⟨p, dq, v⟩
    refine pure_sepConj_elim_left fun ⟨hx2, hne, hAll⟩ =>
      pure_sep_intro ⟨hx2, hne, fun y hy => hAll y (hSub y hy)⟩ (Entails.refl _)

private theorem ancPivotU32Res_restore {anc : AncPivot 32} {xs ys : List (BitVec 32)} {x2 : BitVec 64}
    (hAll : ∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ xs, v.toNat ≤ x.toNat) :
    ancPivotU32Res anc ys x2 ⊢ ancPivotU32Res anc xs x2 := by
  cases anc with
  | none => exact Entails.refl _
  | some t =>
    rcases t with ⟨p, dq, v⟩
    refine pure_sepConj_elim_left fun ⟨hx2, hne, _⟩ =>
      pure_sep_intro ⟨hx2, hne, hAll p dq v rfl⟩ (Entails.refl _)

private theorem ancPivotU32Res_pure_all {anc : AncPivot 32} {xs : List (BitVec 32)} {x2 : BitVec 64} :
    ancPivotU32Res anc xs x2 ⊢
      ⌜∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗
      ancPivotU32Res anc xs x2 := by
  cases anc with
  | none => exact pure_sep_intro (fun _ _ _ h => by cases h) (Entails.refl _)
  | some t =>
    rcases t with ⟨p, dq, v⟩
    refine pure_sepConj_elim_left fun ⟨hx2, hne, hAll⟩ =>
      pure_sep_intro (fun _ _ _ h => by cases h; exact hAll)
        (pure_sep_intro ⟨hx2, hne, hAll⟩ (Entails.refl _))

private theorem bv32_eq_zero_iff_ofNat {limit : Nat} (hLim : limit < 2 ^ 32) :
    (BitVec.ofNat 32 limit == 0#32) = true ↔ limit = 0 := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hNat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLim] at hNat; exact hNat
  · intro h; subst h; rfl

private theorem bv64_zeroExtend_sub_one_trunc32 {x : BitVec 64} {limit : Nat}
    (hx : x.truncate 32 = BitVec.ofNat 32 limit) (hPos : 0 < limit) (hLim : limit < 2 ^ 32) :
    (BitVec.zeroExtend 64 (x.truncate 32 - 1#32)).truncate 32 = BitVec.ofNat 32 (limit - 1) := by
  rw [hx]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

private theorem bv64_zeroExtend_trunc32 {x : BitVec 64} :
    (BitVec.zeroExtend 64 (x.truncate 32)).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 3. Heapsort Tail-Call (Block 51), `median3_rec` Call & Main Tail-Loop (Block 23) -/

private theorem quicksortU32_tail_heapsort_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {d : Nat} {ptr : BitVec 64} {xs : List (BitVec 32)} {R : SepProp}
    (hHeapNone : P.fns 2 = none)
    (hHeap : ∀ ys : List (BitVec 32),
      ext.calls 2 10 (V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU32Spec ys 0)))
    (hLenBound : xs.length < 2 ^ 60)
    (hPost : ∀ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ R) ⊢ post []) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post post onExit 51
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  prog_enter; prog_steps_block
  change arm64V4Arch.logic.Entails _ _
  refine wpTerm_midTailCall (A := arm64V4Arch) ?_
  refine wpProgCallN_ext (A := arm64V4Arch)
    (spec := V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU32Spec xs 0))
    (F := R) hHeapNone (hHeap xs) ?_ ?_
  · change _ ⊢ _ ∗ R
    refine sepConj_mono ?_ (Entails.refl R)
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      heapsortU32Spec, CallSpec.fn2_void, CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64,
      envGetList, envGet]
    exact pure_sep_intro ⟨rfl, hLenBound⟩ (Entails.refl _)
  · intro rets; change _ ∗ R ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      heapsortU32Spec, CallSpec.fn2_void, CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64,
      envGetList, envGet]
    cases rets with
    | nil =>
      dsimp only [Bridges.matchGprList]
      refine exists_sep_elim_l fun ys => sep_pure_left_assoc fun hSort => hPost ys hSort
    | cons _ _ =>
      dsimp only [Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim

private theorem quicksortU32_med3_call_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d maxLen med3Stack : Nat} {ptr : BitVec 64} {xs : List (BitVec 32)}
    (hMed3None : P.fns 1 = none)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat), n ≤ maxLen / 8 →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full base ys iA iB iC n med3Stack)))
    (hMaxLen : xs.length ≤ maxLen) (hLenBound : xs.length < 2 ^ 60) (hGe64 : 64 ≤ xs.length) :
    ptsTo ptr .full (u32ListBytes xs) ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
        [.int .w64 ptr,
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (4 * (xs.length / 8)))),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (7 * (xs.length / 8)))),
         .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
        (fun rets =>
          ∃ₛ pivIdx : Nat,
            ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx))]⌝ ∗
            ptsTo ptr .full (u32ListBytes xs)) := by
  change arm64V4Arch.logic.Entails _ _
  refine wpProgCallN_ext (A := arm64V4Arch)
    (spec := V4CallSpec.ofCallSpecExact 21 4 1
      (median3RecU32Spec .full ptr xs 0 (4 * (xs.length / 8)) (7 * (xs.length / 8))
        (xs.length / 8) med3Stack))
    (F := emp) hMed3None
    (hMed3 ptr xs 0 (4 * (xs.length / 8)) (7 * (xs.length / 8)) (xs.length / 8)
      (Nat.div_le_div_right hMaxLen)) ?_ ?_
  · change _ ⊢ _ ∗ emp
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono ?_ (Entails.refl emp))
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      median3RecU32Spec, CallSpec.fn4, CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
    refine pure_sep_intro ?_ (Entails.refl _)
    exact ⟨by simp, rfl, rfl, rfl, by omega, by omega, by omega,
      by omega, by omega, by omega, hLenBound⟩
  · intro rets; change _ ∗ emp ⊢ _
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      median3RecU32Spec, CallSpec.fn4, CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
    refine matchGprList_elim1 rets fun r0 hRets => ?_
    subst hRets
    dsimp only [List.map, CallSpec.listGetD, AbiVal.as64]
    refine sepExists_elim fun pivIdx => pure_sepConj_elim_left fun ⟨hIdxLt, hRetEq⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pivIdx)
    exact pure_sep_intro ⟨hIdxLt, by rw [hRetEq]⟩ (Entails.refl _)

/-- Shared block-25 partition + continuation into `hLoop` (used by both block 24 and block 22). -/
private theorem quicksortU32_part_to_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {d maxLen med3Stack : Nat} {ptr isLess limit64 anc64 : BitVec 64}
    {xs : List (BitVec 32)} {anc : AncPivot 32} {limit : Nat} {R : SepProp}
    (hMed3None : P.fns 1 = none)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat), n ≤ maxLen / 8 →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full base ys iA iB iC n med3Stack)))
    (hRec : ∀ (ptr' isLess' x2' x3' : BitVec 64) (xs' : List (BitVec 32))
        (anc' : AncPivot 32) (limit' : Nat),
      limit' < d → limit' < 2 ^ 32 → xs'.length ≤ maxLen → xs'.length < 2 ^ 60 →
      x3'.truncate 32 = BitVec.ofNat 32 limit' →
      (ptsTo ptr' .full (u32ListBytes xs') ∗ ancPivotU32Res anc' xs' x2') ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 x2', .int .w64 x3', .int .w64 isLess']
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys' : List (BitVec 32),
            ⌜UnstableSortedByKey BitVec.toNat xs' ys'⌝ ∗
            ptsTo ptr' .full (u32ListBytes ys') ∗ ancPivotU32Res anc' xs' x2'))
    (hLoop : ∀ (ptr' isLess' limit64' anc64' : BitVec 64) (xs' : List (BitVec 32))
        (anc' : AncPivot 32) (limit' : Nat) (R' : SepProp),
      xs'.length < xs.length → xs'.length ≤ maxLen → xs'.length < 2 ^ 60 →
      limit' ≤ d → limit' < 2 ^ 32 → limit64'.truncate 32 = BitVec.ofNat 32 limit' →
      (∀ ys' : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs' ys' →
        (ptsTo ptr' .full (u32ListBytes ys') ∗ ancPivotU32Res anc' xs' anc64' ∗
          ptsToUninit (ab 0) 128 ∗ R') ⊢ post []) →
      (ptsTo ptr' .full (u32ListBytes xs') ∗ ancPivotU32Res anc' xs' anc64' ∗
        ptsToUninit (ab 0) 128 ∗ R') ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post post onExit 23
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 isLess', .int .w64 limit64', .int .w64 anc64', .int .w64 28#64])
    (hGe33 : 33 ≤ xs.length) (hMaxLen : xs.length ≤ maxLen) (hLenBound : xs.length < 2 ^ 60)
    (hLimPos : 0 < limit) (hLimD : limit ≤ d) (hLim32 : limit < 2 ^ 32)
    (hLimEq : limit64.truncate 32 = BitVec.ofNat 32 limit)
    (hPost : ∀ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs anc64 ∗
        ptsToUninit (ab 0) 128 ∗ R) ⊢ post []) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res anc xs anc64 ∗
      ptsToUninit (ab 0) 128 ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post post onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 limit64, .int .w64 anc64, .int .w64 28#64] := by
  have hLim'Eq : (BitVec.zeroExtend 64 (limit64.truncate 32 - 1#32)).truncate 32 =
      BitVec.ofNat 32 (limit - 1) :=
    bv64_zeroExtend_sub_one_trunc32 hLimEq hLimPos hLim32
  refine quicksortU32_partition_step_wp (F := ptsToUninit (ab 0) 128 ∗ R)
    hGe33 hLenBound (quicksortU32_med3_call_wp hMed3None hMed3 hMaxLen hLenBound) ?_ ?_
  · -- Equal-ancestor partition
    intro ys splitIdx pivVal hSplitPos hSplitLe hYsLen hYsPerm hEqPiv hGtPiv
    have hDropLen : (ys.drop splitIdx).length = xs.length - splitIdx := by
      rw [List.length_drop, hYsLen]
    have hTakeLen : (ys.take splitIdx).length = splitIdx := by rw [List.length_take]; omega
    rw [← hDropLen]
    have hCont := hLoop (ptr + BitVec.ofNat 64 (4 * splitIdx)) isLess
      (BitVec.zeroExtend 64 (limit64.truncate 32 - 1#32)) 0#64
      (ys.drop splitIdx) none (limit - 1)
      (ptsTo ptr .full (u32ListBytes (ys.take splitIdx)) ∗ ancPivotU32Res anc xs anc64 ∗ R)
      (by omega) (by omega) (by omega) (by omega) (by omega) hLim'Eq
      (fun rs' hSortR => by
        have hSortFull : UnstableSortedByKey BitVec.toNat xs (ys.take splitIdx ++ rs') := by
          refine UnstableSortedByKey.of_partition_equal (p := pivVal.toNat)
            (by rw [List.take_append_drop]; exact hYsPerm) ?_ ?_ hSortR
          · intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
            rw [List.getElem_take, hEqPiv i (by omega) (by rw [hTakeLen] at hi; exact hi)]
          · intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
            rw [List.getElem_drop]
            have hGt := hGtPiv (splitIdx + i) (by rw [List.length_drop] at hi; omega) (by omega)
            omega
        have hJoin := u32Array_join_at ptr .full (ys.take splitIdx) rs' (by
          have hRsLen := hSortR.length_eq; rw [hTakeLen, hRsLen, hDropLen]; omega)
        rw [hTakeLen] at hJoin
        refine Entails.trans ?_ (hPost (ys.take splitIdx ++ rs') hSortFull)
        rw [← hJoin]; dsimp only [ancPivotU32Res]
        exact sep_elim_pure_mid fun _ => by sep_perm)
    refine Entails.trans ?_ hCont
    dsimp only [ancPivotU32Res]
    exact Entails.trans (pure_sep_intro (rfl : (0#64 : BitVec 64) = 0#64) (Entails.refl _))
      (by sep_perm)
  · -- Normal partition: recursive left-half call + tail-loop on right half
    intro xs2 mid pivVal hMidLt hXs2Len hXs2Perm hMidVal hLtPiv hGePiv
    have hTakeLen : (xs2.take mid).length = mid := by rw [List.length_take]; omega
    have hDropLen : (xs2.drop (mid + 1)).length = xs.length - 1 - mid := by
      rw [List.length_drop, hXs2Len]; omega
    have hSubTake : ∀ y ∈ xs2.take mid, y ∈ xs := fun y hy =>
      hXs2Perm.mem_iff.mp (List.mem_of_mem_take hy)
    have hPreSwap :
        (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
         ancPivotU32Res anc xs anc64 ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢
        (⌜∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗
         (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗ ancPivotU32Res anc (xs2.take mid) anc64) ∗
         (ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
          ptsToUninit (ab 0) 128 ∗ R)) := by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono ancPivotU32Res_pure_all (Entails.refl _))))) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ (⌜∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗
               ancPivotU32Res anc xs anc64 ∗
               ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
               ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
               ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
               ptsToUninit (ab 0) 128 ∗ R)) ?_
      refine pure_sepConj_elim_left fun hAncAll => pure_sep_intro hAncAll
        (Entails.trans (sepConj_mono (ancPivotU32Res_of_sub hSubTake) (Entails.refl _)) (by sep_perm))
    refine Entails.trans hPreSwap (pure_sepConj_elim_left fun hAncAll => ?_)
    have hCall := hRec ptr isLess anc64
      (BitVec.zeroExtend 64 (limit64.truncate 32 - 1#32)) (xs2.take mid) anc (limit - 1)
      (by omega) (by omega) (by omega) (by omega) hLim'Eq
    rw [hTakeLen] at hCall
    change arm64V4Arch.logic.Entails _ _
    refine wpProgCallN_apply_lemma (A := arm64V4Arch) hCall (Entails.refl _) ?_
    intro rets; change ((⌜rets = []⌝ ∗ _) ∗ _) ⊢ _
    refine sep_pure_left_assoc fun hRets => pure_sep_intro hRets
      (exists_sep_elim_l fun ls' => sep_pure_left_assoc fun hSortL => ?_)
    have hLs'Len : ls'.length = mid := by rw [hSortL.length_eq, hTakeLen]
    have hRightGe : ∀ x ∈ xs2.drop (mid + 1), pivVal.toNat ≤ x.toNat := by
      intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_drop]
      exact hGePiv (mid + 1 + i) (by rw [List.length_drop] at hi; omega) (by omega)
    have hCombSort : ∀ rs' : List (BitVec 32),
        UnstableSortedByKey BitVec.toNat (xs2.drop (mid + 1)) rs' →
        UnstableSortedByKey BitVec.toNat xs (ls' ++ pivVal :: rs') := by
      intro rs' hSortR
      refine UnstableSortedByKey.of_partition_pivot ?_ ?_ hRightGe hSortL hSortR
      · have hEq : xs2.take mid ++ pivVal :: xs2.drop (mid + 1) = xs2 := by
          have hDecomp := list_decompose xs2 mid (by omega)
          rw [hMidVal] at hDecomp; simpa [List.append_assoc] using hDecomp.symm
        rw [hEq]; exact hXs2Perm
      · intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        have hLt := hLtPiv i (by omega) (by rw [hTakeLen] at hi; exact hi); omega
    have hCombPts : ∀ rs' : List (BitVec 32),
        UnstableSortedByKey BitVec.toNat (xs2.drop (mid + 1)) rs' →
        (ptsTo ptr .full (u32ListBytes ls') ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes rs')) =
          ptsTo ptr .full (u32ListBytes (ls' ++ pivVal :: rs')) := by
      intro rs' hSortR
      have hRs'Len : rs'.length = xs.length - 1 - mid := by rw [hSortR.length_eq, hDropLen]
      have hJ := u32Array_join3 ptr .full ls' rs' pivVal (by omega)
      rw [hLs'Len] at hJ; exact hJ
    rw [← hDropLen]
    by_cases hPivNull : ptr + BitVec.ofNat 64 (4 * mid) = 0#64
    · have hCont := hLoop (ptr + BitVec.ofNat 64 (4 * (mid + 1))) isLess
        (BitVec.zeroExtend 64 (limit64.truncate 32 - 1#32)) (ptr + BitVec.ofNat 64 (4 * mid))
        (xs2.drop (mid + 1)) none (limit - 1)
        (ptsTo ptr .full (u32ListBytes ls') ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
         ancPivotU32Res anc xs anc64 ∗ R)
        (by omega) (by omega) (by omega) (by omega) (by omega) hLim'Eq
        (fun rs' hSortR => by
          refine Entails.trans ?_ (hPost (ls' ++ pivVal :: rs') (hCombSort rs' hSortR))
          rw [← hCombPts rs' hSortR]; dsimp only [ancPivotU32Res]
          exact sep_elim_pure_mid fun _ => by sep_perm)
      refine Entails.trans ?_ hCont
      refine Entails.trans (sepConj_mono (sepConj_mono_right _ (ancPivotU32Res_restore hAncAll))
        (Entails.refl _)) ?_
      dsimp only [ancPivotU32Res]
      exact Entails.trans (pure_sep_intro hPivNull (Entails.refl _)) (by sep_perm)
    · have hPivPure : ptr + BitVec.ofNat 64 (4 * mid) = ptr + BitVec.ofNat 64 (4 * mid) ∧
          ptr + BitVec.ofNat 64 (4 * mid) ≠ 0#64 ∧
          ∀ x ∈ xs2.drop (mid + 1), pivVal.toNat ≤ x.toNat := ⟨rfl, hPivNull, hRightGe⟩
      have hCont := hLoop (ptr + BitVec.ofNat 64 (4 * (mid + 1))) isLess
        (BitVec.zeroExtend 64 (limit64.truncate 32 - 1#32)) (ptr + BitVec.ofNat 64 (4 * mid))
        (xs2.drop (mid + 1)) (some (ptr + BitVec.ofNat 64 (4 * mid), .full, pivVal)) (limit - 1)
        (ptsTo ptr .full (u32ListBytes ls') ∗ ancPivotU32Res anc xs anc64 ∗ R)
        (by omega) (by omega) (by omega) (by omega) (by omega) hLim'Eq
        (fun rs' hSortR => by
          refine Entails.trans ?_ (hPost (ls' ++ pivVal :: rs') (hCombSort rs' hSortR))
          rw [← hCombPts rs' hSortR]; dsimp only [ancPivotU32Res]
          exact Entails.trans
            (by sep_perm :
              _ ⊢ (⌜ptr + BitVec.ofNat 64 (4 * mid) = ptr + BitVec.ofNat 64 (4 * mid) ∧
                    ptr + BitVec.ofNat 64 (4 * mid) ≠ 0#64 ∧
                    ∀ x ∈ xs2.drop (mid + 1), pivVal.toNat ≤ x.toNat⌝ ∗
                   (ptsTo ptr .full (u32ListBytes ls') ∗
                    ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
                    ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes rs')) ∗
                   ancPivotU32Res anc xs anc64 ∗ ptsToUninit (ab 0) 128 ∗ R))
            (pure_sepConj_elim_left fun _ => Entails.refl _))
      refine Entails.trans ?_ hCont
      refine Entails.trans (sepConj_mono (sepConj_mono_right _ (ancPivotU32Res_restore hAncAll))
        (Entails.refl _)) ?_
      dsimp only [ancPivotU32Res]
      exact Entails.trans (pure_sep_intro hPivPure (Entails.refl _)) (by sep_perm)

/-- Main tail-loop verification starting at block 23 by strong induction on `xs.length`. -/
private theorem quicksortU32_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {d maxLen med3Stack memcpyStack : Nat} [AtomSep.IPM.ElimBupd (post [])]
    (hMed3None : P.fns 1 = none) (hHeapNone : P.fns 2 = none) (hMemcpyNone : P.fns 3 = none)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat), n ≤ maxLen / 8 →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full base ys iA iB iC n med3Stack)))
    (hHeap : ∀ ys : List (BitVec 32),
      ext.calls 2 10 (V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU32Spec ys 0)))
    (hMemcpy : ∀ dstBs srcBs,
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hRec : ∀ (ptr' isLess' x2' x3' : BitVec 64) (xs' : List (BitVec 32))
        (anc' : AncPivot 32) (limit' : Nat),
      limit' < d → limit' < 2 ^ 32 → xs'.length ≤ maxLen → xs'.length < 2 ^ 60 →
      x3'.truncate 32 = BitVec.ofNat 32 limit' →
      (ptsTo ptr' .full (u32ListBytes xs') ∗ ancPivotU32Res anc' xs' x2') ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 x2', .int .w64 x3', .int .w64 isLess']
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys' : List (BitVec 32),
            ⌜UnstableSortedByKey BitVec.toNat xs' ys'⌝ ∗
            ptsTo ptr' .full (u32ListBytes ys') ∗ ancPivotU32Res anc' xs' x2')) :
    ∀ (n : Nat) (ptr isLess limit64 anc64 : BitVec 64) (xs : List (BitVec 32))
      (anc : AncPivot 32) (limit : Nat) (R : SepProp),
      xs.length = n → xs.length ≤ maxLen → xs.length < 2 ^ 60 →
      limit ≤ d → limit < 2 ^ 32 → limit64.truncate 32 = BitVec.ofNat 32 limit →
      (∀ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys →
        (ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs anc64 ∗
          ptsToUninit (ab 0) 128 ∗ R) ⊢ post []) →
      (ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res anc xs anc64 ∗
        ptsToUninit (ab 0) 128 ∗ R) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post post onExit 23
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 limit64, .int .w64 anc64, .int .w64 28#64] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ptr isLess limit64 anc64 xs anc limit R hEqN hMaxLen hLenBound hLimD hLim32 hLimEq hPost
    prog_enter; prog_steps_block
    by_cases hSmall : xs.length < 33
    · prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      exact Entails.trans (by sep_perm)
        (quicksortU32_small_sort_wp (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
          (ab := ab) (post := post) (tailPost := post) (d := d) (memcpyStack := memcpyStack)
          (ptr := ptr) (xs := xs) (R := ancPivotU32Res anc xs anc64 ∗ R)
          hMemcpyNone hMemcpy hSmall (fun ys hSort => Entails.trans (by sep_perm) (hPost ys hSort)))
    · prog_branch_false by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      prog_enter; prog_steps_block
      by_cases hLim0 : limit = 0
      · prog_branch_true by rw [hLimEq, bv32_eq_zero_iff_ofNat hLim32]; exact hLim0
        exact quicksortU32_tail_heapsort_wp hHeapNone hHeap hLenBound (fun ys hSort => hPost ys hSort)
      · prog_branch_false by
          rw [hLimEq]
          cases h : (BitVec.ofNat 32 limit == 0#32)
          · rfl
          · exact absurd ((bv32_eq_zero_iff_ofNat hLim32).mp h) hLim0
        exact quicksortU32_part_to_loop_wp hMed3None hMed3 hRec
          (fun ptr' isLess' l64' a64' xs' anc' l' R' hLt =>
            ih xs'.length (by omega) ptr' isLess' l64' a64' xs' anc' l' R' rfl)
          (by omega) hMaxLen hLenBound (by omega) hLimD hLim32 hLimEq hPost

/-! ## 4. Entry Block (Block 0 → 1 / 22 → 51 / 25) & Self-Recursive `wpProgCallN` -/

private theorem quicksortU32_alloca_res (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic quicksortU32_l2.allocas ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) := rfl

private theorem quicksortU32_wpProgCallN
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {maxLen med3Stack memcpyStack : Nat}
    (hLookup : P.fns 0 = some { fn := quicksortU32_l2, cc := 25 })
    (hMed3None : P.fns 1 = none) (hHeapNone : P.fns 2 = none) (hMemcpyNone : P.fns 3 = none)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat), n ≤ maxLen / 8 →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU32Spec .full base ys iA iB iC n med3Stack)))
    (hHeap : ∀ ys : List (BitVec 32),
      ext.calls 2 10 (V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU32Spec ys 0)))
    (hMemcpy : ∀ dstBs srcBs,
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack))) :
    ∀ (d : Nat) (ptr isLess x2 x3 : BitVec 64) (xs : List (BitVec 32))
      (anc : AncPivot 32) (limit : Nat),
      limit ≤ d → limit < 2 ^ 32 → xs.length ≤ maxLen → xs.length < 2 ^ 60 →
      x3.truncate 32 = BitVec.ofNat 32 limit →
      (ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res anc xs x2) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit (d + 1) 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 x2, .int .w64 x3, .int .w64 isLess]
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
            ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ptr isLess x2 x3 xs anc limit hLimD hLim32 hMaxLen hLenBound hLimEq
    change arm64V4Arch.logic.Entails _ _
    refine wpProgCallN_enter (A := arm64V4Arch) hLookup rfl fun ab _ => ?_
    let postFn : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) ∗
        (⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
          ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2))
    change ((ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res anc xs x2) ∗
      midAllocaRes arm64V4Arch.logic quicksortU32_l2.allocas ab) ⊢
      wpFnTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
            ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2)))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 32),
            ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2)))
        onExit
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 x2, .int .w64 x3, .int .w64 isLess]
    rw [quicksortU32_alloca_res]
    refine sep_elim_pure_mid fun hAb => ?_
    have hClose : ∀ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys →
        (ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2 ∗
          ptsToUninit (ab 0) 128 ∗ emp) ⊢ postFn [] := by
      intro ys hSort
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans
        (by sep_perm :
          _ ⊢ ((ptsToUninit (ab 0) 128 ∗ emp) ∗
               (ptsTo ptr .full (u32ListBytes ys) ∗ ancPivotU32Res anc xs x2)))
        (sepConj_mono (pure_sep_intro hAb (Entails.refl _))
          (pure_sep_intro rfl
            (Entails.trans (pure_sep_intro hSort (Entails.refl _))
              (sepExists_intro (fun ys' =>
                ⌜UnstableSortedByKey BitVec.toNat xs ys'⌝ ∗
                ptsTo ptr .full (u32ListBytes ys') ∗ ancPivotU32Res anc xs x2) ys))))
    dsimp only [wpFnTerm]; prog_enter; prog_steps_block
    by_cases hSmall : xs.length < 33
    · prog_branch_false by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      exact Entails.trans (by sep_perm)
        (quicksortU32_small_sort_wp (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
          (ab := ab) (post := postFn) (tailPost := postFn) (d := d) (memcpyStack := memcpyStack)
          (ptr := ptr) (xs := xs) (R := ancPivotU32Res anc xs x2 ∗ emp)
          hMemcpyNone hMemcpy hSmall (fun ys hSort => Entails.trans (by sep_perm) (hClose ys hSort)))
    · prog_branch_true by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      by_cases hLim0 : limit = 0
      · prog_branch_true by rw [hLimEq, bv32_eq_zero_iff_ofNat hLim32]; exact hLim0
        exact Entails.trans (by sep_perm)
          (quicksortU32_tail_heapsort_wp (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
            (ab := ab) (post := postFn) (d := d) (ptr := ptr) (xs := xs)
            (R := ancPivotU32Res anc xs x2 ∗ ptsToUninit (ab 0) 128 ∗ emp)
            hHeapNone hHeap hLenBound (fun ys hSort => hClose ys hSort))
      · prog_branch_false by
          rw [hLimEq]
          cases h : (BitVec.ofNat 32 limit == 0#32)
          · rfl
          · exact absurd ((bv32_eq_zero_iff_ofNat hLim32).mp h) hLim0
        cases d with
        | zero => omega
        | succ d' =>
          have hRecStep : ∀ (ptr' isLess' x2' x3' : BitVec 64) (xs' : List (BitVec 32))
              (anc' : AncPivot 32) (limit' : Nat),
              limit' < d' + 1 → limit' < 2 ^ 32 → xs'.length ≤ maxLen → xs'.length < 2 ^ 60 →
              x3'.truncate 32 = BitVec.ofNat 32 limit' →
              (ptsTo ptr' .full (u32ListBytes xs') ∗ ancPivotU32Res anc' xs' x2') ⊢
                wpProgCallN arm64V4Arch .erased P ext cfg onExit (d' + 1) 0 25
                  [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
                   .int .w64 x2', .int .w64 x3', .int .w64 isLess']
                  (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys' : List (BitVec 32),
                    ⌜UnstableSortedByKey BitVec.toNat xs' ys'⌝ ∗
                    ptsTo ptr' .full (u32ListBytes ys') ∗ ancPivotU32Res anc' xs' x2') :=
            fun ptr' isLess' x2' x3' xs' anc' limit' hLt h32 hML hLB hTE =>
              ih d' (Nat.lt_succ_self d') ptr' isLess' x2' x3' xs' anc' limit'
                (by omega) h32 hML hLB hTE
          have hZExtEq : (BitVec.zeroExtend 64 (x3.truncate 32)).truncate 32 =
              BitVec.ofNat 32 limit := by rw [bv64_zeroExtend_trunc32, hLimEq]
          exact Entails.trans (by sep_perm)
            (quicksortU32_part_to_loop_wp (d := d' + 1) (ab := ab) (post := postFn) (R := emp)
              hMed3None hMed3 hRecStep
              (fun ptr' isLess' l64' a64' xs' anc' l' R' _ =>
                quicksortU32_loop_wp (ab := ab) (post := postFn)
                  hMed3None hHeapNone hMemcpyNone hMed3 hHeap hMemcpy hRecStep
                  xs'.length ptr' isLess' l64' a64' xs' anc' l' R' rfl)
              (by omega) hMaxLen hLenBound (by omega) hLimD hLim32 hZExtEq hClose)

/-! ## 5. Exported Public Theorems -/

/-- Canonical-atom `FnSpecAt` theorem for Rust 1.98.1
    `core::slice::sort::unstable::quicksort::quicksort<u32>`. -/
public theorem ruststd_quicksort_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (anc : AncPivot 32) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hStack : quicksortU32StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU32CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU32AtomId)
        (median3RecU32Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU32Sym) (heapsortU32Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU32CanonAtom.id)
      (quicksortU32Spec xs anc limit stackNeed) := by
  let med3Stack : Nat := median3StackNeed (xs.length / 8)
  let stackOf : Nat → SymId → Nat := qsortU32StackOf med3Stack memcpyStack
  let ext : Arm64EnvCtx := {
    symAddr := qsortU32SymAddr pl
    callConvs := rustStdCallConvTable
    callsInd := fun _ _ _ => False
    calls := fun s cId sp =>
      (s = 1 ∧ cId = 21 ∧ ∃ base ys iA iB iC n, n ≤ xs.length / 8 ∧
        sp = V4CallSpec.ofCallSpecExact 21 4 1 (median3RecU32Spec .full base ys iA iB iC n med3Stack)) ∨
      (s = 2 ∧ cId = 10 ∧ ∃ ys,
        sp = V4CallSpec.ofCallSpecExact 10 2 0 (heapsortU32Spec ys 0)) ∨
      (s = 3 ∧ cId = 15 ∧ ∃ dstBs srcBs,
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack))
  }
  let P : MidProg := MidProg.add MidProg.empty 0 { fn := quicksortU32_l2, cc := 25 }
  have hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf .sysv :=
    arm64ProgLinkedDepth_single (sym := 0) (ccId := 25) (cc := cc5_0) (fn := quicksortU32_l2)
      (hExt := by
        intro d s cId c sig sp hCall hLk hSig
        rcases hCall with ⟨rfl, rfl, base, ys, iA, iB, iC, n, hn, rfl⟩ |
          ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, dstBs, srcBs, rfl⟩
        · have hc : c = cc4_1 := by simpa [ext, rustStdCallConvTable] using hLk.symm
          subst hc
          have hSigEq : sig = CallSig.c 4 1 med3Stack .sysv := by
            simpa [stackOf, qsortU32StackOf] using hSig.symm.trans (callConvToCallSig?_cc4_1 med3Stack .sysv)
          subst hSigEq
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMed3 base ys iA iB iC n hn)
        · have hc : c = cc2_0 := by simpa [ext, rustStdCallConvTable] using hLk.symm
          subst hc
          have hSigEq : sig = CallSig.c 2 0 0 .sysv := by
            simpa [stackOf, qsortU32StackOf] using hSig.symm.trans (callConvToCallSig?_cc2_0 0 .sysv)
          subst hSigEq
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hHeap ys)
        · have hc : c = cc3_0 := by simpa [ext, rustStdCallConvTable] using hLk.symm
          subst hc
          have hSigEq : sig = CallSig.c 3 0 memcpyStack .sysv := by
            simpa [stackOf, qsortU32StackOf] using hSig.symm.trans (callConvToCallSig?_cc3_0 memcpyStack .sysv)
          subst hSigEq
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dstBs srcBs))
      (hCc := by rfl)
      (hLower := fun d envCtx _ _ _ hEnv =>
        quicksortU32_lower_l2 med3Stack memcpyStack d envCtx hCode hVen hEnv)
  have hStackExact : stackOf (limit + 1) 0 = quicksortU32StackNeed limit xs.length memcpyStack := rfl
  let v4Spec := V4CallSpec.ofCallSpecExact 25 5 0
    (quicksortU32Spec xs anc limit (stackOf (limit + 1) 0))
  have hOk : AbiCallOk onExit (pl.atomAddr quicksortU32CanonAtom.id) ctx
      (V4CallSpec.toAbiSpec cc5_0 (stackOf (limit + 1) 0) v4Spec) .sysv := by
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (limit + 1) (sym := 0) (ccId := 25)
      (cc := cc5_0) (sig := CallSig.c 5 0 (stackOf (limit + 1) 0) .sysv)
      (spec := v4Spec) (by rfl) (callConvToCallSig?_cc5_0 _ .sysv) ?_
    intro args
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
      quicksortU32Spec, CallSpec.fn5_void, CallSpec.a64]
    refine matchGprList_elim5 args fun ptr len x2 x3 isLess hArgs => ?_
    subst hArgs
    dsimp only [List.map, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLenEq, hLimEq, hLim32, hLenBound⟩ => ?_
    subst hLenEq
    refine Entails.trans
      (quicksortU32_wpProgCallN (P := P) (ext := ext) (cfg := { tlsBase := 0#64 })
        (onExit := fun o _ => onExit o) (maxLen := xs.length) (med3Stack := med3Stack)
        (memcpyStack := memcpyStack)
        (by simp [P, MidProg.lookup_add_eq])
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (fun base ys iA iB iC n hn => Or.inl ⟨rfl, rfl, base, ys, iA, iB, iC, n, hn, rfl⟩)
        (fun ys => Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩))
        (fun dstBs srcBs => Or.inr (Or.inr ⟨rfl, rfl, dstBs, srcBs, rfl⟩))
        limit ptr isLess x2 x3 xs anc limit (Nat.le_refl _) hLim32 (Nat.le_refl _) hLenBound hLimEq)
      (wpProgCallN_mono_k arm64V4Arch .erased P ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (limit + 1) ?_ 0 25 _)
    intro rets; change _ ⊢ _
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
    exact Entails.refl _
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 25) (nArgs := 5) (nRets := 0)
    (sn := stackNeed) (stackNeed := stackOf (limit + 1) 0)
    rfl (hStackExact.symm ▸ hStack) hOk

/-- Placement-generic `FnSpecAt` theorem for any byte-matched `quicksort<u32>` `CodeAtom`. -/
public theorem ruststd_quicksort_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (anc : AncPivot 32) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU32Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU32StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (quicksortU32Spec xs anc limit stackNeed) := by
  dsimp only [isQuicksortU32Atom] at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  let idMap := ipnsortIdMap2 canonQuicksortU32AtomId atom.id canonMedian3RecU32AtomId median3Id
  let symMap := quicksortSymMap ipnsortHeapsortU32Sym heapsortSym panicSym
  let pl' := pullPlacement0 pl idMap symMap
  have hIdSelf : atom.id = idMap quicksortU32CanonAtom.id := by
    rw [quicksortU32CanonAtom_id]; simp [idMap, ipnsortIdMap2]
  have hIdMed3 : idMap canonMedian3RecU32AtomId = median3Id := by
    simp [idMap, ipnsortIdMap2, canonQuicksortU32AtomId, canonMedian3RecU32AtomId]
  have hSymHeap : symMap ipnsortHeapsortU32Sym = heapsortSym := by
    simp [symMap, quicksortSymMap]
  have hSymMemcpy : symMap ipnsortMemcpySym = ipnsortMemcpySym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU32Sym, ipnsortMemcpySym,
      ipnsortPanicOnOrdViolationSym]
  have hCode' : ctx ⊢ CodeAtomLoaded quicksortU32CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hIdSelf rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded quicksortU32CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hIdSelf hRels)
  have hCanon := ruststd_quicksort_u32_canon_fnSpecAt (pl := pl') xs anc limit stackNeed memcpyStack
    hStack hCode' hVen'
    (fun base ys iA iB iC n hn => by
      simpa [pl', pullPlacement0, hIdMed3] using hMed3 base ys iA iB iC n hn)
    (fun ys => by simpa [pl', pullPlacement0, hSymHeap] using hHeap ys)
    (fun dstBs srcBs => by simpa [pl', pullPlacement0, hSymMemcpy] using hMemcpy dstBs srcBs)
  simpa [pl', pullPlacement0, ← hIdSelf] using hCanon

/-- Placement-generic `AbiCallOk` wrapper for any byte-matched `quicksort<u32>` `CodeAtom`. -/
public theorem ruststd_quicksort_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (anc : AncPivot 32) (limit stackNeed : Nat) (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU32Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU32StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (ys : List (BitVec 32)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32Spec .full base ys iA iB iC n (median3StackNeed (xs.length / 8))))
    (hHeap : ∀ (ys : List (BitVec 32)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32Spec ys 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (quicksortU32Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_quicksort_u32_fnSpecAt atom median3Id heapsortSym panicSym xs anc limit stackNeed
      memcpyStack hMatch hStack hCode hVen hMed3 hHeap hMemcpy)

end VerifiedLibraries.RustStd.Sort
