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
import ProofLib.Core.V4.L2
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Generated.Sort.Median3RecU64Decomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `median3_rec<u64 / usize>`

Self-recursive Tier 0 (`MidProg`) proof of
`core::slice::sort::shared::pivot::median3_rec<u64 / usize>` (`51` insns, `0` relocs,
`frameSize = 64`), returning a valid in-bounds pointer `base + 8 * idx` (`idx < xs.length`)
while preserving `ptsTo base dq (u64ListBytes xs)` unmodified.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.Median3RecU64Decomp

private def median3RecU64Sym : SymId := 0

private def median3RecU64Prog : MidProg :=
  MidProg.add MidProg.empty median3RecU64Sym { fn := median3RecU64_l2, cc := ccId_gpr 4 1 }

private def median3RecU64Ext (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr median3RecU64CanonAtom.id) rustStdCallConvTable

private def median3StackOf (d : Nat) (_ : SymId) : Nat := 64 * d

private theorem median3RecU64_lower_l2
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded median3RecU64CanonAtom pl)
    (d : Nat) (envCtx : Arm64EnvCtx)
    (hEnv : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      (median3RecU64Ext pl).callConvs.lookup cId = some c →
      callConvToCallSig? c (median3StackOf d s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit ((median3RecU64Ext pl).symAddr s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr median3RecU64CanonAtom.id)
      ctx envCtx cc4_1 (median3StackOf (d + 1) median3RecU64Sym) .sysv median3RecU64_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    median3RecU64CanonAtom pl ctx rustStdCallConvTable cc4_1
    median3RecU64_hints median3RecU64_l1 envCtx (64 * d) (fun _ => 64 * d)
    rfl (by intro l hl; exact hl) (by decide) hCode hVen median3RecU64_cert1
    (by intro _ _; exact Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [median3RecU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      dsimp only at hLk hSig hCall ⊢
      refine ⟨rfl, ?_⟩
      simpa [median3RecU64Ext, Arm64EnvCtx.empty, median3RecU64CanonAtom,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        hEnv 0 21 calleeCc sig spec hLk hSig hCall)
    (hTailTop := Or.inl (by decide))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      median3RecU64_l2 median3RecU64_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      median3RecU64_l1 median3RecU64_l2 (L2Hints.canonical .erased)
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch)
      median3RecU64_cert2
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := median3RecU64_l2)
    (fnLo := median3RecU64_l1) rfl (affine_elim ctx) hRef hL1).forget
  have hStackEq : median3RecU64_hints.frameSize + 64 * d = median3StackOf (d + 1) median3RecU64Sym := by
    have hf : median3RecU64_hints.frameSize = 64 := rfl
    dsimp only [median3StackOf]
    omega
  rwa [hStackEq] at hL2

private theorem median3RecU64_linked
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded median3RecU64CanonAtom pl) :
    Arm64ProgLinkedDepth onExit ctx median3RecU64Prog (median3RecU64Ext pl) median3StackOf .sysv :=
  arm64ProgLinkedDepth_single
    (fun _ _ _ _ _ _ hCall _ _ => False.elim hCall)
    rfl
    (fun d envCtx _ _ _ hEnv => median3RecU64_lower_l2 hCode hVen d envCtx hEnv)

private theorem driftsortMedian3Depth_pos (n : Nat) : 1 ≤ driftsortMedian3Depth n := by
  conv => rhs; unfold driftsortMedian3Depth
  dsimp only
  split <;> omega

private theorem driftsortMedian3Depth_ge8 {n : Nat} (hn : 8 ≤ n) :
    driftsortMedian3Depth n = 1 + driftsortMedian3Depth (n / 8) := by
  conv => lhs; unfold driftsortMedian3Depth
  have hlt : ¬ n < 8 := by omega
  simp [hlt]

private theorem bv64_div8 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_step4 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n >>> 3 <<< 5 = BitVec.ofNat 64 (8 * (4 * (n / 8))) := by
  rw [bv64_div8 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft]
  omega

private theorem bv64_step7 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n >>> 3 <<< 6 - BitVec.ofNat 64 n >>> 3 <<< 3 =
      BitVec.ofNat 64 (8 * (7 * (n / 8))) := by
  rw [bv64_div8 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
  omega

private theorem bv64_base_step_add (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (i + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; congr 1; omega

private def median3Inv (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64))
    (d : Nat) (args : List Val) : SepProp :=
  ∃ₛ (iA iB iC n : Nat),
    ⌜args = [.int .w64 (base + BitVec.ofNat 64 (8 * iA)),
             .int .w64 (base + BitVec.ofNat 64 (8 * iB)),
             .int .w64 (base + BitVec.ofNat 64 (8 * iC)),
             .int .w64 (BitVec.ofNat 64 n)] ∧
      iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
      iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
      xs.length < 2 ^ 60 ∧
      driftsortMedian3Depth n ≤ d + 1⌝ ∗
    ptsTo base dq (u64ListBytes xs)

/-- @[inv_witness median3Inv reachable]
    `median3Inv` is inhabited on any single-element slice at depth `0`. -/
private theorem median3Inv_init (dq : Dfrac) (base : BitVec 64) (v : BitVec 64) :
    ptsTo base dq (u64ListBytes [v]) ⊢
      median3Inv dq base [v] 0
        [.int .w64 (base + BitVec.ofNat 64 0),
         .int .w64 (base + BitVec.ofNat 64 0),
         .int .w64 (base + BitVec.ofNat 64 0),
         .int .w64 (BitVec.ofNat 64 1)] := by
  unfold median3Inv
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ (1 : Nat))
  exact pure_sepConj_intro_left ⟨rfl, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by rw [driftsortMedian3Depth.eq_def]; simp⟩ (Entails.refl _)

private def median3Post (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64))
    (_d : Nat) (_args rets : List Val) : SepProp :=
  ∃ₛ (idx : Nat),
    ⌜idx < xs.length ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (8 * idx))]⌝ ∗
    ptsTo base dq (u64ListBytes xs)

private theorem entails_post_select3 {P : SepProp} {post : List Val → SepProp}
    {sa : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tb : BitVec 64}
    {c1 c2 : Val} {vA vC vB : BitVec 64}
    (hA : P ⊢ post [.int .w64 vA])
    (hC : P ⊢ post [.int .w64 vC])
    (hB : P ⊢ post [.int .w64 vB]) :
    P ⊢ post [evalCorePureOp sa ab tb (.select (.int .w64))
        [c1, .int .w64 vA, evalCorePureOp sa ab tb (.select (.int .w64))
          [c2, .int .w64 vC, .int .w64 vB]]] := by
  cases hc1 : c1.asBool <;> cases hc2 : c2.asBool <;>
    simp [evalCorePureOp, argAt, Val.ty, hc1, hc2, hA, hC, hB]

private theorem median3RecU64_block2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {d : Nat}
    {dq : Dfrac} {base : BitVec 64} {xs : List (BitVec 64)}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {jA jB jC : Nat}
    (hjA : jA < xs.length) (hjB : jB < xs.length) (hjC : jC < xs.length)
    (hPost : ∀ j, j < xs.length →
      ptsTo base dq (u64ListBytes xs) ⊢ post [.int .w64 (base + BitVec.ofNat 64 (8 * j))]) :
    ptsTo base dq (u64ListBytes xs) ⊢
      wpBlockTerm
        (progArchN arm64V4Arch .erased median3RecU64Prog (median3RecU64Ext pl)
          { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased (median3RecU64Ext pl) { tlsBase := 0#64 } median3RecU64_l2 ab
        post post (fun o _ => onExit o) 2
        [.int .w64 (base + BitVec.ofNat 64 (8 * jA)),
         .int .w64 (base + BitVec.ofNat 64 (8 * jC)),
         .int .w64 (base + BitVec.ofNat 64 (8 * jB))] := by
  have hLenBytes : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
  prog_enter
  prog_steps_block
  exact entails_post_select3 (hPost jA hjA) (hPost jC hjC) (hPost jB hjB)

private theorem median3RecU64_wp_rec
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64)) :
    ∀ (d : Nat) (args : List Val),
      median3Inv dq base xs d args ⊢
        wpProgCallN arm64V4Arch .erased median3RecU64Prog (median3RecU64Ext pl)
          { tlsBase := 0#64 } (fun o _ => onExit o) (d + 1)
          median3RecU64Sym (ccId_gpr 4 1) args (median3Post dq base xs d args) := by
  refine arm64_wpProgCallN_rec_gen (median3Inv dq base xs) (median3Post dq base xs) ?_
  intro d args ih
  dsimp only [median3Inv]
  refine sepExists_elim fun iA => sepExists_elim fun iB => sepExists_elim fun iC =>
    sepExists_elim fun n => pure_sepConj_elim_left fun hPre => ?_
  rcases hPre with ⟨rfl, hiA, hiB, hiC, hAn, hBn, hCn, hLen, hDepth⟩
  have hPostIntro : ∀ j, j < xs.length →
      ptsTo base dq (u64ListBytes xs) ⊢
        median3Post dq base xs d
          [.int .w64 (base + BitVec.ofNat 64 (8 * iA)),
           .int .w64 (base + BitVec.ofNat 64 (8 * iB)),
           .int .w64 (base + BitVec.ofNat 64 (8 * iC)),
           .int .w64 (BitVec.ofNat 64 n)]
          [.int .w64 (base + BitVec.ofNat 64 (8 * j))] := fun j hj => by
    dsimp only [median3Post]
    refine Entails.trans ?_ (sepExists_intro _ j)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    exact sepConj_mono_left _ (pure_intro ⟨hj, rfl⟩)
  prog_inline
  intro ab _
  prog_steps_block
  split
  · exact median3RecU64_block2 hiA hiB hiC hPostIntro
  · rename_i hge
    have hn8 : 8 ≤ n := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), decide_eq_true_eq] at hge
      omega
    have hDepthGe := driftsortMedian3Depth_ge8 hn8
    have hPos := driftsortMedian3Depth_pos (n / 8)
    have hdLt : d - 1 < d := by omega
    have hSub : ∀ (i : Nat), i < xs.length → i + n ≤ xs.length →
        ptsTo base dq (u64ListBytes xs) ⊢
          wpProgCallN arm64V4Arch .erased median3RecU64Prog (median3RecU64Ext pl)
            { tlsBase := 0#64 } (fun o _ => onExit o) d
            median3RecU64Sym (ccId_gpr 4 1)
            [.int .w64 (base + BitVec.ofNat 64 (8 * i)),
             .int .w64 (base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 n >>> 3 <<< 5),
             .int .w64 (base + BitVec.ofNat 64 (8 * i) +
               (BitVec.ofNat 64 n >>> 3 <<< 6 - BitVec.ofNat 64 n >>> 3 <<< 3)),
             .int .w64 (BitVec.ofNat 64 n >>> 3)]
            (median3Post dq base xs (d - 1)
              [.int .w64 (base + BitVec.ofNat 64 (8 * i)),
               .int .w64 (base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 n >>> 3 <<< 5),
               .int .w64 (base + BitVec.ofNat 64 (8 * i) +
                 (BitVec.ofNat 64 n >>> 3 <<< 6 - BitVec.ofNat 64 n >>> 3 <<< 3)),
               .int .w64 (BitVec.ofNat 64 n >>> 3)]) := fun i hi hin => by
      refine Entails.trans ?_ (ih (d - 1) _ hdLt)
      dsimp only [median3Inv]
      refine Entails.trans ?_ (sepExists_intro _ i)
      refine Entails.trans ?_ (sepExists_intro _ (i + 4 * (n / 8)))
      refine Entails.trans ?_ (sepExists_intro _ (i + 7 * (n / 8)))
      refine Entails.trans ?_ (sepExists_intro _ (n / 8))
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ (pure_intro ?_))
      refine ⟨?_, hi, by omega, by omega, by omega, by omega, by omega, hLen, by omega⟩
      rw [bv64_step4 (by omega), bv64_step7 (by omega), bv64_div8 (by omega),
        bv64_base_step_add, bv64_base_step_add]
    prog_steps_block
    prog_call! (hSub iA hiA hAn)
    intro retsA
    refine Entails.trans (sepConj_elim_left _ emp) ?_
    dsimp only [median3Post]
    refine sepExists_elim fun jA => pure_sepConj_elim_left fun ⟨hjA, hrA⟩ => ?_
    subst hrA; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    prog_steps_block
    prog_call! (hSub iB hiB hBn)
    intro retsB
    refine Entails.trans (sepConj_elim_left _ emp) ?_
    dsimp only [median3Post]
    refine sepExists_elim fun jB => pure_sepConj_elim_left fun ⟨hjB, hrB⟩ => ?_
    subst hrB; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    prog_steps_block
    prog_call! (hSub iC hiC hCn)
    intro retsC
    refine Entails.trans (sepConj_elim_left _ emp) ?_
    dsimp only [median3Post]
    refine sepExists_elim fun jC => pure_sepConj_elim_left fun ⟨hjC, hrC⟩ => ?_
    subst hrC; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hLenBytes : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
    prog_steps_block
    prog_enter; prog_steps_block
    exact entails_post_select3 (hPostIntro jA hjA) (hPostIntro jC hjC) (hPostIntro jB hjB)

private theorem matchGprList_succ_elim {n : Nat} {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ v rest, args = .int .w64 v :: rest → matchGprList n rest (fun vs => k (v :: vs)) ⊢ Q) :
    matchGprList (n + 1) args k ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons hd tl =>
    cases hd with
    | int w v =>
      cases w with
      | w64 => exact h v tl rfl
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

private theorem matchGprList_zero_elim {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : args = [] → k [] ⊢ Q) :
    matchGprList 0 args k ⊢ Q := by
  cases args with
  | nil => exact h rfl
  | cons _ _ => exact pure_elim False.elim

private theorem matchGprList_4_elim {args : List Val} {k : List (BitVec 64) → SepProp}
    {Q : SepProp}
    (h : ∀ a b c d : BitVec 64, args = [.int .w64 a, .int .w64 b, .int .w64 c, .int .w64 d] →
      k [a, b, c, d] ⊢ Q) :
    matchGprList 4 args k ⊢ Q :=
  matchGprList_succ_elim fun a _ h0 =>
    matchGprList_succ_elim fun b _ h1 =>
      matchGprList_succ_elim fun c _ h2 =>
        matchGprList_succ_elim fun d _ h3 =>
          matchGprList_zero_elim fun h4 => by
            subst h4; subst h3; subst h2; subst h1; subst h0
            exact h a b c d rfl

/-! ## Exported Public Specifications -/

public theorem ruststd_median3_rec_u64_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64)) (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded median3RecU64CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr median3RecU64CanonAtom.id)
      (median3RecU64Spec dq base xs iA iB iC n stackNeed) := by
  let spec := median3RecU64Spec dq base xs iA iB iC n stackNeed
  let v4Spec := V4CallSpec.ofCallSpecExact (ccId_gpr 4 1) 4 1 spec
  have hAbiOk := abiCallOk_of_wpProgCallN_noTpidr
    (median3RecU64_linked hCode hVen) (sym := median3RecU64Sym)
    (ccId := ccId_gpr 4 1) (cc := cc4_1) (spec := v4Spec)
    (driftsortMedian3Depth n + 1) rfl (callConvToCallSig?_cc4_1 _) fun args => by
      dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec]
      refine matchGprList_4_elim fun pA pB pC aN hArgs => ?_
      subst hArgs
      dsimp only [spec, median3RecU64Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hpA, hpB, hpC, haN, hiA, hiB, hiC, hAn, hBn, hCn, hLen⟩ => ?_
      subst hpA; subst hpB; subst hpC; subst haN
      let initArgs : List Val :=
        [.int .w64 (base + BitVec.ofNat 64 (8 * iA)),
         .int .w64 (base + BitVec.ofNat 64 (8 * iB)),
         .int .w64 (base + BitVec.ofNat 64 (8 * iC)),
         .int .w64 (BitVec.ofNat 64 n)]
      refine Entails.trans
        (Q := wpProgCallN arm64V4Arch .erased median3RecU64Prog (median3RecU64Ext pl)
          { tlsBase := 0#64 } (fun o _ => onExit o) (driftsortMedian3Depth n + 1)
          median3RecU64Sym (ccId_gpr 4 1) initArgs
          (median3Post dq base xs (driftsortMedian3Depth n) initArgs))
        ?_
        (wpProgCallN_mono_k arm64V4Arch .erased median3RecU64Prog
          (median3RecU64Ext pl) { tlsBase := 0#64 } (fun o _ => onExit o)
          (driftsortMedian3Depth n + 1) ?_ median3RecU64Sym (ccId_gpr 4 1) initArgs)
      · refine Entails.trans ?_ (median3RecU64_wp_rec pl dq base xs (driftsortMedian3Depth n) initArgs)
        dsimp only [median3Inv]
        refine Entails.trans ?_ (sepExists_intro _ iA)
        refine Entails.trans ?_ (sepExists_intro _ iB)
        refine Entails.trans ?_ (sepExists_intro _ iC)
        refine Entails.trans ?_ (sepExists_intro _ n)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ (pure_intro ?_))
        exact ⟨rfl, hiA, hiB, hiC, hAn, hBn, hCn, hLen, Nat.le_succ _⟩
      · intro rets
        dsimp only [median3Post]
        refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨hidx, hrets⟩ => ?_
        subst hrets
        dsimp only [matchGprList, spec, median3RecU64Spec, CallSpec.fn4, CallSpec.a64,
          CallSpec.listGetD, AbiVal.as64, List.map]
        refine Entails.trans ?_ (sepExists_intro _ idx)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono_left _ (pure_intro ⟨hidx, rfl⟩))
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl hStack hAbiOk

public theorem ruststd_median3_rec_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isMedian3RecU64Atom atom = true)
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64)) (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (median3RecU64Spec dq base xs iA iB iC n stackNeed) := by
  simp only [isMedian3RecU64Atom, isZeroRelocSortAtom, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at hMatch
  rcases hMatch with ⟨⟨hbytes, hrels⟩, halign⟩
  let idMap := ipnsortIdMap1 canonMedian3RecU64AtomId atom.id
  let pl' := pullPlacement0 pl idMap id
  have hid : atom.id = idMap median3RecU64CanonAtom.id := by
    simp [idMap, ipnsortIdMap1, median3RecU64CanonAtom, canonMedian3RecU64AtomId]
  have hrels' : atom.relocs = median3RecU64CanonAtom.relocs.map (remapReloc0 idMap id) := by
    simpa [median3RecU64CanonAtom] using hrels
  have hCode' : ctx ⊢ CodeAtomLoaded median3RecU64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hid rfl halign hbytes hrels' rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded median3RecU64CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hid hrels')
  have hRes := ruststd_median3_rec_u64_canon_fnSpecAt (onExit := onExit) (pl := pl')
    dq base xs iA iB iC n stackNeed hStack hCode' hVen'
  simpa [pl', pullPlacement0, idMap, ipnsortIdMap1, median3RecU64CanonAtom,
    canonMedian3RecU64AtomId] using hRes

public theorem ruststd_median3_rec_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isMedian3RecU64Atom atom = true)
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 64)) (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (median3RecU64Spec dq base xs iA iB iC n stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_median3_rec_u64_fnSpecAt atom hMatch dq base xs iA iB iC n stackNeed hStack hCode hVen)

end VerifiedLibraries.RustStd.Sort
