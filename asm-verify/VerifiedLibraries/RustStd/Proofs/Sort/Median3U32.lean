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
import VerifiedLibraries.RustStd.Generated.Sort.Median3RecU32Decomp

/-!
# ProofLib V5 Self-Recursive Proof of Rust 1.98.1 `median3_rec<u32>`

Verifies `core::slice::sort::shared::pivot::median3_rec` on ascending `u32` (`51` insns,
`frameSize = 64`, `0` local allocas, `3` self-recursive PC-relative calls) using ProofLib V5
Tier 0 (`MidProg`) depth-indexed self-recursion (`arm64ProgLinkedDepth_single`,
`arm64_wpProgCallN_rec_gen`, `fnSpecAt_of_wpProgCallN_noTpidr`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.Median3RecU32Decomp

/-! ## 1. L0 → L1 → L2 Lowering Certificate & `MidProg` -/

private def median3RecU32Prog : MidProg :=
  MidProg.add MidProg.empty 0 { fn := median3RecU32_l2, cc := 21 }

private theorem median3RecU32_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (d : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU32CanonAtom pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc)
        (sig : CallSig) (sp : V4CallSpec SepProp),
      rustStdCallConvTable.lookup cId = some c →
      callConvToCallSig? c (64 * d) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3RecU32CanonAtom.id) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr median3RecU32CanonAtom.id)
      ctx envCtx cc4_1 (64 * (d + 1)) .sysv median3RecU32_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded median3RecU32CanonAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hNoTls : fnUsesTlsBase median3RecU32_l1 = false := by decide
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    median3RecU32CanonAtom pl ctx rustStdCallConvTable cc4_1
    median3RecU32_hints median3RecU32_l1 envCtx
    (64 * d) (fun _ => 64 * d)
    rfl (fun _ hl => hl) hNoTls hCode hVen median3RecU32_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [median3RecU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      exact hEnvCalls 0 21 calleeCc sig spec hLk hSig hCall)
    (hTailTop := Or.inl (by decide))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      median3RecU32_l2 median3RecU32_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      median3RecU32_l1 median3RecU32_l2 (L2.L2Hints.canonical .erased)
      (L2.rodataCtxOk_nil arm64V4Arch emp) (L2.rawTableConsistent_empty arm64V4Arch)
      median3RecU32_cert2
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := median3RecU32_l2)
    (fnLo := median3RecU32_l1) rfl (affine_elim ctx) hRef hL1).forget
  have hSn : median3RecU32_hints.frameSize + 64 * d = 64 * (d + 1) := by
    dsimp [median3RecU32_hints]; omega
  simpa [hSn] using hL2

/-! ## 2. Arithmetic & Block-2 Median Helpers -/

private theorem u32_addr_offset (base : BitVec 64) (i off : Nat) :
    (base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (i + off)) := by
  have h1 : BitVec.ofNat 64 (4 * (i + off)) =
      BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * off) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, BitVec.add_assoc]

private theorem u32_lsr3_eq {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem u32_shl4_eq {m : Nat} (hm : 16 * m < 2 ^ 64) :
    BitVec.ofNat 64 m <<< 4 = BitVec.ofNat 64 (4 * (4 * m)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u32_sub_28_eq {m : Nat} (hm : 32 * m < 2 ^ 64) :
    (BitVec.ofNat 64 m <<< 5) - (BitVec.ofNat 64 m <<< 2) =
      BitVec.ofNat 64 (4 * (7 * m)) := by
  apply BitVec.eq_of_toNat_eq
  have h5 : (BitVec.ofNat 64 m <<< 5).toNat = 32 * m := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (BitVec.ofNat 64 m <<< 2).toNat = 4 * m := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hR : (BitVec.ofNat 64 (4 * (7 * m))).toNat = 28 * m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_sub, h5, h2, hR]
  have h1 : 2 ^ 64 - 4 * m + 32 * m = 2 ^ 64 + 28 * m := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem u32_ret_select3 {P : SepProp} {base : BitVec 64} {xs : List (BitVec 32)}
    {jA jB jC : Nat} (hjA : jA < xs.length) (hjB : jB < xs.length) (hjC : jC < xs.length)
    (b1 b2 : Bool) :
    P ⊢ ∃ₛ idx : Nat,
      ⌜idx < xs.length ∧
        [Val.int .w64 (if b1 = true then base + BitVec.ofNat 64 (4 * jA)
          else if b2 = true then base + BitVec.ofNat 64 (4 * jC)
          else base + BitVec.ofNat 64 (4 * jB))] =
          [Val.int .w64 (base + BitVec.ofNat 64 (4 * idx))]⌝ ∗ P := by
  cases b1
  · cases b2
    · refine Entails.trans ?_ (sepExists_intro _ jB)
      exact pure_sepConj_intro_left ⟨hjB, rfl⟩ (Entails.refl _)
    · refine Entails.trans ?_ (sepExists_intro _ jC)
      exact pure_sepConj_intro_left ⟨hjC, rfl⟩ (Entails.refl _)
  · refine Entails.trans ?_ (sepExists_intro _ jA)
    exact pure_sepConj_intro_left ⟨hjA, rfl⟩ (Entails.refl _)

private theorem median3RecU32_blk2
    {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx) (d : Nat)
    (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 32))
    {jA jB jC : Nat}
    (hjA : jA < xs.length) (hjB : jB < xs.length) (hjC : jC < xs.length)
    (hLen : xs.length < 2 ^ 60) :
    ptsTo base dq (u32ListBytes xs) ⊢
      wpBlockTerm
        (progArchN arm64V4Arch .erased median3RecU32Prog ext { tlsBase := 0#64 }
          (fun o _ => onExit o) d)
        .erased ext { tlsBase := 0#64 } median3RecU32_l2 ab
        (fun rets =>
          ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (4 * idx))]⌝ ∗
            ptsTo base dq (u32ListBytes xs))
        (fun rets =>
          ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (4 * idx))]⌝ ∗
            ptsTo base dq (u32ListBytes xs))
        (fun o _ => onExit o) 2
        [.int .w64 (base + BitVec.ofNat 64 (4 * jA)),
         .int .w64 (base + BitVec.ofNat 64 (4 * jC)),
         .int .w64 (base + BitVec.ofNat 64 (4 * jB))] := by
  have hBound : 4 * xs.length ≤ 2 ^ 64 := by omega
  prog_steps_block
  rw [u32Array_split3 base dq xs jA hjA hBound]
  prog_load
  rw [← u32Array_split3 base dq xs jA hjA hBound]
  rw [u32Array_split3 base dq xs jB hjB hBound]
  prog_load
  rw [← u32Array_split3 base dq xs jB hjB hBound]
  rw [u32Array_split3 base dq xs jC hjC hBound]
  prog_load
  rw [← u32Array_split3 base dq xs jC hjC hBound]
  prog_steps_block
  exact u32_ret_select3 hjA hjB hjC _ _

/-! ## 3. Depth-Indexed `MidProg` Verification -/

private theorem median3RecU32_wpProgCallN
    {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 32)) :
    ∀ (d : Nat) (args : List Val),
      (∃ₛ iA : Nat, ∃ₛ iB : Nat, ∃ₛ iC : Nat, ∃ₛ n : Nat,
        ⌜args = [.int .w64 (base + BitVec.ofNat 64 (4 * iA)),
                 .int .w64 (base + BitVec.ofNat 64 (4 * iB)),
                 .int .w64 (base + BitVec.ofNat 64 (4 * iC)),
                 .int .w64 (BitVec.ofNat 64 n)] ∧
          driftsortMedian3Depth n ≤ d + 1 ∧
          iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
          iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
          xs.length < 2 ^ 60⌝ ∗
        ptsTo base dq (u32ListBytes xs)) ⊢
      wpProgCallN arm64V4Arch .erased median3RecU32Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (d + 1) 0 21 args
        (fun rets =>
          ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (4 * idx))]⌝ ∗
            ptsTo base dq (u32ListBytes xs)) := by
  refine arm64_wpProgCallN_rec_gen
    (inv := fun d args =>
      ∃ₛ iA : Nat, ∃ₛ iB : Nat, ∃ₛ iC : Nat, ∃ₛ n : Nat,
        ⌜args = [.int .w64 (base + BitVec.ofNat 64 (4 * iA)),
                 .int .w64 (base + BitVec.ofNat 64 (4 * iB)),
                 .int .w64 (base + BitVec.ofNat 64 (4 * iC)),
                 .int .w64 (BitVec.ofNat 64 n)] ∧
          driftsortMedian3Depth n ≤ d + 1 ∧
          iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
          iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
          xs.length < 2 ^ 60⌝ ∗
        ptsTo base dq (u32ListBytes xs))
    (post := fun _ _ rets =>
      ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (4 * idx))]⌝ ∗
        ptsTo base dq (u32ListBytes xs)) ?_
  intro d args ih
  refine sepExists_elim fun iA => sepExists_elim fun iB =>
    sepExists_elim fun iC => sepExists_elim fun n => ?_
  refine pure_sepConj_elim_left fun
    ⟨hArgs, hDepth, hiA, hiB, hiC, hAn, hBn, hCn, hLen⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_steps_block
  have hn64 : n < 2 ^ 64 := by omega
  by_cases hn8 : n < 8
  · have hUlt : (BitVec.ofNat 64 n).ult 8#64 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      exact decide_eq_true hn8
    simp only [hUlt, ↓reduceIte]
    exact median3RecU32_blk2 ext d ab dq base xs hiA hiB hiC hLen
  · have hUlt : (BitVec.ofNat 64 n).ult 8#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      exact decide_eq_false hn8
    simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    have hDepthEq : driftsortMedian3Depth n = 1 + driftsortMedian3Depth (n / 8) := by
      conv => lhs; unfold driftsortMedian3Depth
      simp [hn8]
    have hPos : 1 ≤ driftsortMedian3Depth (n / 8) := by
      conv => rhs; unfold driftsortMedian3Depth
      dsimp only
      split <;> omega
    have hdLt : d - 1 < d := by omega
    have hDepthSub : driftsortMedian3Depth (n / 8) ≤ (d - 1) + 1 := by omega
    let m : Nat := n / 8
    have hm32 : 32 * m < 2 ^ 64 := by omega
    have hm16 : 16 * m < 2 ^ 64 := by omega
    rw [u32_lsr3_eq hn64]
    change _ ⊢ wpOps _ _ _ _ _ _ _ _ _
    rw [show BitVec.ofNat 64 (n / 8) = BitVec.ofNat 64 m from rfl,
      u32_shl4_eq hm16, u32_sub_28_eq hm32]
    rw [u32_addr_offset base iA (4 * m), u32_addr_offset base iA (7 * m)]
    have hCallA := ih (d - 1)
      [.int .w64 (base + BitVec.ofNat 64 (4 * iA)),
       .int .w64 (base + BitVec.ofNat 64 (4 * (iA + 4 * m))),
       .int .w64 (base + BitVec.ofNat 64 (4 * (iA + 7 * m))),
       .int .w64 (BitVec.ofNat 64 m)] hdLt
    prog_call! hCallA
    · exact ⟨rfl, hDepthSub, hiA, by omega, by omega, by omega, by omega, by omega, hLen⟩
    · intro retsA
      rw [sepConj_emp]
      refine sepExists_elim fun jA => pure_sepConj_elim_left fun ⟨hjA, hRetsA⟩ => ?_
      subst hRetsA
      prog_steps_block
      rw [u32_addr_offset base iB (4 * m), u32_addr_offset base iB (7 * m)]
      have hCallB := ih (d - 1)
        [.int .w64 (base + BitVec.ofNat 64 (4 * iB)),
         .int .w64 (base + BitVec.ofNat 64 (4 * (iB + 4 * m))),
         .int .w64 (base + BitVec.ofNat 64 (4 * (iB + 7 * m))),
         .int .w64 (BitVec.ofNat 64 m)] hdLt
      prog_call! hCallB
      · exact ⟨rfl, hDepthSub, hiB, by omega, by omega, by omega, by omega, by omega, hLen⟩
      · intro retsB
        rw [sepConj_emp]
        refine sepExists_elim fun jB => pure_sepConj_elim_left fun ⟨hjB, hRetsB⟩ => ?_
        subst hRetsB
        prog_steps_block
        rw [u32_addr_offset base iC (4 * m), u32_addr_offset base iC (7 * m)]
        have hCallC := ih (d - 1)
          [.int .w64 (base + BitVec.ofNat 64 (4 * iC)),
           .int .w64 (base + BitVec.ofNat 64 (4 * (iC + 4 * m))),
           .int .w64 (base + BitVec.ofNat 64 (4 * (iC + 7 * m))),
           .int .w64 (BitVec.ofNat 64 m)] hdLt
        prog_call! hCallC
        · exact ⟨rfl, hDepthSub, hiC, by omega, by omega, by omega, by omega, by omega, hLen⟩
        · intro retsC
          rw [sepConj_emp]
          refine sepExists_elim fun jC => pure_sepConj_elim_left fun ⟨hjC, hRetsC⟩ => ?_
          subst hRetsC
          prog_pure_n 4
          dsimp only [wpOps, wpTerm, envGetList, List.map, envGet]
          exact median3RecU32_blk2 ext d ab dq base xs hjA hjB hjC hLen

/-! ## 4. Public `FnSpecAt` & `AbiCallOk` Contracts -/

public section

/-- Placement-generic `FnSpecAt` for canonical `median3RecU32CanonAtom`. -/
theorem ruststd_median3_rec_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 32))
    (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU32CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr median3RecU32CanonAtom.id)
      (median3RecU32Spec dq base xs iA iB iC n stackNeed) := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr median3RecU32CanonAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := rustStdCallConvTable }
  let stackOf : Nat → SymId → Nat := fun d _ => 64 * d
  have hCc : ext.callConvs.lookup 21 = some cc4_1 := rfl
  have hLinked : Arm64ProgLinkedDepth onExit ctx median3RecU32Prog ext stackOf .sysv :=
    arm64ProgLinkedDepth_single
      (hExt := fun _ _ _ _ _ _ hCall _ _ => False.elim hCall)
      (hCc := hCc)
      (hLower := fun d envCtx _ _ _ hEnvCalls =>
        median3RecU32_lower_l2 pl ctx envCtx d hCode
          (fun s cId c sig sp hLk hSig hCall => hEnvCalls s cId c sig sp hLk hSig hCall))
  let d0 : Nat := driftsortMedian3Depth n
  let topSpec := median3RecU32Spec dq base xs iA iB iC n stackNeed
  have hAbi : AbiCallOk onExit (ext.symAddr 0) ctx
      (V4CallSpec.toAbiSpec cc4_1 (stackOf (d0 + 1) 0)
        (V4CallSpec.ofCallSpecExact 21 4 1 topSpec)) .sysv := by
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (d0 + 1) hCc
      (callConvToCallSig?_cc4_1 (stackOf (d0 + 1) 0) .sysv) ?_
    intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, topSpec, median3RecU32Spec,
      CallSpec.fn4]
    refine matchGprList_elim 4 args _
      (fun a => wpProgCallN arm64V4Arch .erased median3RecU32Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (d0 + 1) 0 21 a
        (fun rets => matchGprList 4 a fun _ => matchGprList 1 rets fun rs =>
          ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ CallSpec.a64 (rs.map AbiVal.gpr) 0 = base + BitVec.ofNat 64 (4 * idx)⌝ ∗
            ptsTo base dq (u32ListBytes xs)))
      fun argVals hLen => ?_
    rcases argVals with _ | ⟨pA, _ | ⟨pB, _ | ⟨pC, _ | ⟨aN, _ | _⟩⟩⟩⟩
    all_goals try (simp at hLen)
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList]
    refine pure_sepConj_elim_left fun
      ⟨hpA, hpB, hpC, haN, hiA, hiB, hiC, hAn, hBn, hCn, hLenXs⟩ => ?_
    subst hpA; subst hpB; subst hpC; subst haN
    have hWp := median3RecU32_wpProgCallN (onExit := onExit) ext dq base xs d0
      [.int .w64 (base + BitVec.ofNat 64 (4 * iA)),
       .int .w64 (base + BitVec.ofNat 64 (4 * iB)),
       .int .w64 (base + BitVec.ofNat 64 (4 * iC)),
       .int .w64 (BitVec.ofNat 64 n)]
    refine Entails.trans ?_ (Entails.trans hWp ?_)
    · refine Entails.trans ?_ (sepExists_intro _ iA)
      refine Entails.trans ?_ (sepExists_intro _ iB)
      refine Entails.trans ?_ (sepExists_intro _ iC)
      refine Entails.trans ?_ (sepExists_intro _ n)
      exact pure_sepConj_intro_left
        ⟨rfl, by omega, hiA, hiB, hiC, hAn, hBn, hCn, hLenXs⟩
        (Entails.refl _)
    · refine wpProgCallN_mono_k arm64V4Arch .erased median3RecU32Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (d0 + 1) ?_ 0 21 _
      intro rets
      refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨hIdx, hRets⟩ => ?_
      subst hRets
      dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
      refine Entails.trans ?_ (sepExists_intro _ idx)
      exact pure_sepConj_intro_left ⟨hIdx, rfl⟩ (Entails.refl _)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 21) (nArgs := 4) (nRets := 1)
    (sn := stackNeed) (stackNeed := stackOf (d0 + 1) 0) (spec := topSpec)
    rfl (by dsimp [stackOf, d0, median3StackNeed] at hStack ⊢; exact hStack) hAbi

/-- Placement-generic `FnSpecAt` for any `CodeAtom` matching `isMedian3RecU32Atom`. -/
theorem ruststd_median3_rec_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 32))
    (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hMatch : isMedian3RecU32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (median3RecU32Spec dq base xs iA iB iC n stackNeed) := by
  have hM : atom.bytes = median3RecU32CanonAtom.bytes ∧
      atom.relocs.isEmpty = true ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isMedian3RecU32Atom isZeroRelocSortAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := ipnsortIdMap1 canonMedian3RecU32AtomId atom.id
  let pl' := pullPlacement0 pl idMap id
  have hEntry : pl'.atomAddr median3RecU32CanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (ipnsortIdMap1 canonMedian3RecU32AtomId atom.id canonMedian3RecU32AtomId) = _
    simp [ipnsortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded median3RecU32CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := idMap) (symMap := id)
      (by change atom.id = ipnsortIdMap1 canonMedian3RecU32AtomId atom.id canonMedian3RecU32AtomId
          simp [ipnsortIdMap1])
      rfl hM.2.2 hM.1
      (by rw [List.isEmpty_iff.mp hM.2.1]; rfl) rfl)
  rw [← hEntry]
  exact ruststd_median3_rec_u32_canon_fnSpecAt dq base xs iA iB iC n stackNeed hStack hCodeCanon

/-- Placement-generic `AbiCallOk` wrapper for any `CodeAtom` matching `isMedian3RecU32Atom`. -/
theorem ruststd_median3_rec_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (dq : Dfrac) (base : BitVec 64) (xs : List (BitVec 32))
    (iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hMatch : isMedian3RecU32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (median3RecU32Spec dq base xs iA iB iC n stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_median3_rec_u32_fnSpecAt atom dq base xs iA iB iC n stackNeed hStack hMatch hCode)

end

end VerifiedLibraries.RustStd.Sort
