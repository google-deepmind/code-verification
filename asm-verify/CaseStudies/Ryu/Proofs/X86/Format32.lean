/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables

import CaseStudies.Ryu.Generated.RyuX86EntryCerts
import CaseStudies.Ryu.Generated.RyuX86Format32Certs
import CaseStudies.Ryu.Proofs.Math.F2DFields
import CaseStudies.Ryu.Proofs.Math.F2DEquiv
import CaseStudies.Ryu.Proofs.Math.Render32Length
import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
import CaseStudies.Ryu.Proofs.X86.Format32.Common
import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.X86.Format32.PrettyCase12
import CaseStudies.Ryu.Proofs.X86.Format32.PrettySci
import CaseStudies.Ryu.Proofs.X86.Format32.PrettyPlain
import CaseStudies.Ryu.Proofs.X86.Format32.Step4
import CaseStudies.Ryu.Proofs.X86.Format32.Step3Pos
import CaseStudies.Ryu.Proofs.X86.Format32.Step3Neg
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proofs of `format32` and `ryu_format_f32` (`CaseStudies.Ryu.Proofs.X86.Format32`)

Verifies `rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom` and `ryu_format_f32Atom` over arbitrary
`pl : LinkPlacement` using ProofLib V5 (`MidProg` / `X86ProgLinked` → `ABI.FnSpecAt`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AtomSep (Dfrac)
open AsmCore (FpFormat fpFormat32)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Ryu.Generated.RyuX86EntryCerts
open scoped X86.SepNotation

private theorem f32_unpack_fields (x : BitVec 32) : fpFormat32.unpackRaw x.toNat = (decide (2 ^ 31 ≤ x.toNat), x.toNat / 2 ^ 23 % 2 ^ 8, x.toNat % 2 ^ 23) := by
  have hx := x.isLt; refine Prod.ext ?_ (CaseStudies.Ryu.F2DFields.unpack32_snd x)
  simp only [FpFormat.unpackRaw, fpFormat32, Nat.shiftRight_eq_div_pow]; by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega
private theorem f32_abs_sle_iff (x : BitVec 32) :
    (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = true ↔ (fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false) := by
  have hx := x.isLt; have hAnd : (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  have hSle : (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = true ↔ x.toNat % 2 ^ 31 ≤ 0x7f7fffff := by
    simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, hAnd, BitVec.toNat_ofNat]
    have hlt1 : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    simp only [show 2 * (x.toNat % 2 ^ 31) < 2 ^ 32 by omega, show 2 * (0x7f7fffff % 2 ^ 32) < 2 ^ 32 by decide, ↓reduceIte, decide_eq_true_eq]; omega
  rw [hSle]; simp only [FpFormat.isNaNRaw, FpFormat.isInfRaw, f32_unpack_fields, FpFormat.maxExp, Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]; dsimp only [fpFormat32]; omega
private theorem f32_mant_eq_zero_iff (x : BitVec 32) : (x &&& 0x007fffff#32 == 0#32) = true ↔ x.toNat % 2 ^ 23 = 0 := by
  have hAnd : (x &&& 0x007fffff#32).toNat = x.toNat % 2 ^ 23 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 23
  exact ⟨fun h => by rw [← hAnd, beq_iff_eq.mp h]; rfl, fun h => beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hAnd, h]; rfl))⟩
private theorem f32_slt_zero_iff (x : BitVec 32) : x.slt 0#32 = true ↔ 2 ^ 31 ≤ x.toNat := by have hx := x.isLt; simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> simp <;> omega
private theorem f32_zero_sle_iff (x : BitVec 32) : (0#32).sle x = true ↔ x.toNat < 2 ^ 31 := by have hx := x.isLt; simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> simp <;> omega
private theorem render32_of_nan (x : BitVec 32) (hSpec : ¬ (fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false)) (hMant : x.toNat % 2 ^ 23 ≠ 0) : render32 x = ascii!"NaN" := by
  have hNan : fpFormat32.isNaNRaw x.toNat = true := by
    cases hN : fpFormat32.isNaNRaw x.toNat with
    | true => rfl
    | false => cases hI : fpFormat32.isInfRaw x.toNat with | false => exact absurd ⟨hN, hI⟩ hSpec | true => simp only [FpFormat.isInfRaw, f32_unpack_fields, Bool.and_eq_true, beq_iff_eq] at hI; exact absurd hI.2 hMant
  simp [render32, renderFloat, ryuFormat32, hNan]
private theorem render32_of_inf (x : BitVec 32) (hSpec : ¬ (fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false)) (hMant : x.toNat % 2 ^ 23 = 0) :
    render32 x = if 2 ^ 31 ≤ x.toNat then ascii!"-inf" else ascii!"inf" := by
  have hNan : fpFormat32.isNaNRaw x.toNat = false := by simp only [FpFormat.isNaNRaw, f32_unpack_fields, Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact Or.inr hMant
  have hInf : fpFormat32.isInfRaw x.toNat = true := by cases hI : fpFormat32.isInfRaw x.toNat with | true => rfl | false => exact absurd ⟨hNan, hI⟩ hSpec
  simp [render32, renderFloat, ryuFormat32, f32_unpack_fields, hNan, hInf]
private theorem ptsTo_prefix_wand (p : BitVec 64) (buf : List (BitVec 8)) (n : Nat) (hLen : buf.length ≤ 2 ^ 64) :
    X86.ptsTo p .full buf ⊢ X86.ptsTo p .full (buf.take n) ∗ (X86.ptsTo p .full (buf.take n) -∗ X86.ptsTo p .full buf) := by
  rw [show X86.ptsTo p .full buf = (X86.ptsTo p .full (buf.take n) ∗ X86.ptsTo (p + BitVec.ofNat 64 (buf.take n).length) .full (buf.drop n)) by rw [← X86.ptsTo_append (by simp; omega), List.take_append_drop]]
  exact X86.sepConj_mono_right _ (X86.sepImp_intro (by sep_perm))
private theorem ryu_ro_ret {ctx : X86.SepProp} {p ptr rlen : BitVec 64} {buf0 bs : List (BitVec 8)}
    (hBufLen : buf0.length = ryuBufferBytes) (hNe : bs ≠ []) (hEq : rlen.toNat = bs.length) (hLe : rlen.toNat ≤ ryuMaxF32Len) (hRo : ctx ⊢ X86.ptsTo ptr .discarded bs) :
    (ctx ∗ X86.ptsTo p .full buf0) ⊢ X86.sepExists fun dq => X86.sepExists fun buf1 =>
      ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = bs.length ∧ rlen.toNat ≤ ryuMaxF32Len ∧ ptr.toNat + rlen.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsTo ptr dq bs ∗ (X86.ptsTo ptr dq bs -∗ X86.ptsTo p .full buf1) := by
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hRo (X86.assert_pure_left (X86.ptsTo_va_bound hNe)))) ?_
  rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hBound => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.discarded)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf0)
  exact X86.pure_sepConj_intro_left ⟨hBufLen, hEq, hLe, by rwa [hEq]⟩ (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.sepConj_elim_left _ _)))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

public section

/-- Whole-atom ProofLib V5 proof for `ryu_format_f32Atom` over abstract `format32` contract. -/
theorem ryu_format_f32_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] (x : BitVec 32) (buf0 : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded ryu_format_f32Atom pl) (hStrs : ctx ⊢ RyuRoStrsCtx pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hFmtDef : pl.isUndefWeakTarget (.sym "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format32" false) = false)
    (hFmt : ∀ buf0, FnSpecAt runCfg (pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format32") ctx (format32FnSpec x buf0 tls)) :
    FnSpecAt runCfg (pl.atomAddr ryu_format_f32Atom.id) ctx (ryuFormatF32FnSpec x buf0 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr ryu_format_f32Atom.id else if s = 1 then pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId
        else if s = 2 then pl.atomAddr cst4AtomId else if s = 3 then pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId
        else pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format32"
      callConvs := x86CertCallConvTable, calls := fun s cId sp => s = 4 ∧ cId = ccSysvFloat1 ∧ ∃ b0, sp = format32Spec x b0
      callsInd := fun _ _ _ => False, ctx := ctx, ctxPers := inferInstance, stackOf := fun s => if s = 0 then 96 else 80, tls := tls }
  let P : MidProg := MidProg.empty.add 0 ryu_format_f32Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysvFloat1Ret2Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, b0, rfl⟩; rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysvFloat1Cc] at hLk; cases hLk; exact hFmt b0
    · refine ryu_format_f32LowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by simp only [ryu_format_f32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hFmtDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGot => by simp only [ryu_format_f32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; cases hGot
          calleeStacks := fun c hc => by simp only [ryu_format_f32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp [env, ryu_format_f32Cert]
          dataRefAddrs := fun d hd => by simp only [ryu_format_f32Cert, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, by rw [hSym]; simp [env]; rfl⟩
          dataRefGotSlots := fun d hd hGot => by simp only [ryu_format_f32Cert, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp at hGot
          callIndSound := fun h => by simp [ryu_format_f32Cert] at h
          switchTables := fun _ h => by simp [ryu_format_f32Cert] at h }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysvFloat1Ret2Cc fun args => ?_
  dsimp only [ryuFormatF32Spec]; split
  · rename_i p v
    refine X86.Entails.trans (by sep_perm : (ctx ∗ (⌜_⌝ ∗ X86.ptsTo p .full buf0)) ⊢ (⌜v.truncate 32 = x ∧ buf0.length = ryuBufferBytes ∧ p.toNat + ryuBufferBytes ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ (ctx ∗ X86.ptsTo p .full buf0))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hx, hBufLen, hVa⟩ => wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    have hVTrunc : (v.truncate 64).truncate 32 = x := by rw [show (v.truncate 64).truncate 32 = v.truncate 32 by simp [BitVec.truncate], hx]
    prog_steps; norm_l2; split
    · rename_i hFin; rw [hVTrunc] at hFin; have ⟨hNotNan, hNotInf⟩ := (f32_abs_sle_iff x).mp hFin; prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 4) (cc := ccSysvFloat1) (spec := format32Spec x buf0) (F := ctx)
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) ⟨rfl, rfl, buf0, rfl⟩ ?_ (fun rets => ?_)
      · change (ctx ∗ X86.ptsTo p .full buf0) ⊢ (format32Spec x buf0).pre _ ∗ ctx
        dsimp only [format32Spec, envGetList, envGet]; simp only [List.reverse, List.reverseAux, List.map_cons, List.map_nil]; norm_l2
        exact X86.Entails.trans (by sep_perm : (ctx ∗ X86.ptsTo p .full buf0) ⊢ (X86.ptsTo p .full buf0 ∗ ctx))
          (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨hx, hNotNan, hNotInf, hBufLen, Nat.le_trans hVa (by decide)⟩ X86.Entails.rfl))
      · rw [show envGetList [Val.v128 v, Val.int W.w64 p] [L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] 0)), L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] (L2.Fact.resolveAlias [] 1))].reverse =
            [Val.int W.w64 p, Val.v128 v] by dsimp only [envGetList, envGet, List.reverse, List.reverseAux, List.map]; norm_l2]
        change ((format32Spec x buf0).post [Val.int W.w64 p, Val.v128 v] rets ∗ ctx) ⊢ _; dsimp only [format32Spec]; split
        · rename_i _ _ p' _ rlen hEq; cases hEq
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.sepExists_elim fun buf1 => X86.pure_sepConj_elim_left fun ⟨hLen1, hRlenEq, hRlenLe, hTake⟩ => ?_)
          prog_steps; refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.full); refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf1)
          have hRlenBuf : rlen.toNat ≤ ryuBufferBytes := Nat.le_trans hRlenLe (by decide : ryuMaxF32Len ≤ ryuBufferBytes)
          refine X86.pure_sepConj_intro_left ⟨hLen1, hRlenEq, hRlenLe, Nat.le_trans (Nat.add_le_add_left hRlenBuf _) hVa⟩ ?_
          have hSplit := ptsTo_prefix_wand p buf1 rlen.toNat (by rw [hLen1]; decide); rwa [hTake] at hSplit
        · exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
    · rename_i hSpec; rw [hVTrunc] at hSpec ⊢
      have hNotFin : ¬ (fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false) := fun h => hSpec ((f32_abs_sle_iff x).mpr h)
      prog_steps; norm_l2
      have hSym : ∀ s, (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).symAddr env.toV4 s = env.symAddr s := fun s => by
        simp [progArch, midArch, x86V4Arch, x86V4ArchWith, X86EnvCtx.toV4]
      simp only [BitVec.and_self, hSym, evalCmpPred, L2.cmpPredInvert]; dsimp only [env]
      by_cases hMant : x.toNat % 2 ^ 23 = 0
      · simp only [(f32_mant_eq_zero_iff x).mpr hMant, ↓reduceIte]; have hRend := render32_of_inf x hNotFin hMant
        by_cases hSign : 2 ^ 31 ≤ x.toNat
        · have hSle : (0#32).sle x = false := by cases h : (0#32).sle x with | false => rfl | true => have := (f32_zero_sle_iff x).mp h; omega
          simp only [(f32_slt_zero_iff x).mpr hSign, hSle, Bool.false_eq_true, ↓reduceIte, show bvInsertBits 0 8 0#64 1#64 + 3#64 = 4#64 by decide]; rw [hRend]; simp only [hSign, ↓reduceIte]
          exact ryu_ro_ret hBufLen (by decide) (by decide) (by decide) (X86.Entails.trans hStrs (by unfold RyuRoStrsCtx; exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_left _ _) (ro_neg_inf_loaded pl))))
        · have hSlt : x.slt 0#32 = false := by cases h : x.slt 0#32 with | false => rfl | true => exact absurd ((f32_slt_zero_iff x).mp h) hSign
          simp only [hSlt, (f32_zero_sle_iff x).mpr (by omega), Bool.false_eq_true, ↓reduceIte, show bvInsertBits 0 8 0#64 0#64 + 3#64 = 3#64 by decide]; rw [hRend]; simp only [hSign, ↓reduceIte]
          exact ryu_ro_ret hBufLen (by decide) (by decide) (by decide) (X86.Entails.trans hStrs (by unfold RyuRoStrsCtx; exact X86.Entails.trans (X86.sepConj_elim_left _ _) (ro_inf_loaded pl)))
      · have hMantNe : (x &&& 0x007fffff#32 == 0#32) = false := by cases h : (x &&& 0x007fffff#32 == 0#32) with | false => rfl | true => exact absurd ((f32_mant_eq_zero_iff x).mp h) hMant
        simp only [hMantNe, Bool.false_eq_true, ↓reduceIte]; rw [render32_of_nan x hNotFin hMant]
        exact ryu_ro_ret hBufLen (by decide) (by decide) (by decide) (X86.Entails.trans hStrs (by unfold RyuRoStrsCtx; exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_right _ _) (ro_nan_loaded pl))))
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

/-! ## `format32` Entry, Zero Path & Dispatch to Step 3 (`B0`, `B1`, `B7`, `B8`, `B2`) -/

open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.X86.Format32

private theorem f32_mant_extract (x : BitVec 32) : BitVec.zeroExtend 64 (x &&& 0x007fffff#32) = BitVec.ofNat 64 (x.toNat % 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, show (0x007fffff#32 : BitVec 32).toNat = 2 ^ 23 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod x.toNat 23, BitVec.toNat_ofNat]
private theorem f32_exp_extract (x : BitVec 32) : BitVec.zeroExtend 64 (BitVec.truncate 8 (x >>> 23)) = BitVec.ofNat 64 (x.toNat / 2 ^ 23 % 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq; have hlt : x.toNat / 2 ^ 23 % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat / 2 ^ 23 % 2 ^ 8 < 2 ^ 64)]
private theorem f32_sign_shr31 (x : BitVec 32) : BitVec.zeroExtend 64 ((x >>> 31) + 3#32) = BitVec.ofNat 64 ((decide (2 ^ 31 ≤ x.toNat)).toNat + 3) := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  have hShr : (x >>> 31).toNat = (decide (2 ^ 31 ≤ x.toNat)).toNat := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, hShr, BitVec.toNat_ofNat]; cases decide (2 ^ 31 ≤ x.toNat) <;> decide
private theorem bv32_or_zero_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ((BitVec.ofNat 32 a ||| BitVec.ofNat 32 b) == 0#32) = decide (a = 0 ∧ b = 0) := by
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]; intro heq
    have hZ : ∀ z : BitVec 32, (∀ i, i < 32 → z.getLsbD i = false) → z = 0#32 := fun z hz => BitVec.eq_of_getLsbD_eq fun i hi => by simp [hz i hi]
    have ha0 := congrArg BitVec.toNat (hZ _ fun i _ => by have h1 := congrArg (·.getLsbD i) heq; simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1; exact h1.1)
    have hb0 := congrArg BitVec.toNat (hZ _ fun i _ => by have h1 := congrArg (·.getLsbD i) heq; simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1; exact h1.2)
    exact h ⟨by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] using ha0, by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hb0⟩
private theorem bv32_or_ne_zero_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ((BitVec.ofNat 32 a ||| BitVec.ofNat 32 b) != 0#32) = decide (a ≠ 0 ∨ b ≠ 0) := by
  have h := bv32_or_zero_iff ha hb; by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; decide
  · simp only [show a ≠ 0 ∨ b ≠ 0 by omega, decide_true, bne, show ((BitVec.ofNat 32 a ||| BitVec.ofNat 32 b) == 0#32) = false by simpa [hab] using h, Bool.not_false]
private theorem render32_of_zero (x : BitVec 32) (hNotNan : fpFormat32.isNaNRaw x.toNat = false) (hNotInf : fpFormat32.isInfRaw x.toNat = false) (hZero : x.toNat % 2 ^ 23 = 0 ∧ x.toNat / 2 ^ 23 % 2 ^ 8 = 0) :
    render32 x = signBytes (decide (2 ^ 31 ≤ x.toNat)) ++ ascii!"0.0" := by
  have hIsZero : fpFormat32.isZeroRaw x.toNat = true := by simp [FpFormat.isZeroRaw, f32_unpack_fields, hZero.1, hZero.2]
  simp only [render32, renderFloat, ryuFormat32, f32_unpack_fields, hNotNan, hNotInf, hIsZero, Bool.false_eq_true, ↓reduceIte]; cases decide (2 ^ 31 ≤ x.toNat) <;> rfl
private theorem render32_of_fin_nz (x : BitVec 32) (hNotNan : fpFormat32.isNaNRaw x.toNat = false) (hNotInf : fpFormat32.isInfRaw x.toNat = false) (hNz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0) :
    render32 x = ryuLayout32 (decide (2 ^ 31 ≤ x.toNat)) (f2d (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8)).1 (f2d (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8)).2 := by
  have hNotZero : fpFormat32.isZeroRaw x.toNat = false := by simp only [FpFormat.isZeroRaw, f32_unpack_fields, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact hNz.symm
  have hEq := CaseStudies.Ryu.f2d_eq_chooseDecimal32 x (by simp [hNotNan]) (by simp [hNotInf]) (by simp [hNotZero])
  simp only [render32, renderFloat, ryuFormat32, f32_unpack_fields, hNotNan, hNotInf, hNotZero, Bool.false_eq_true, ↓reduceIte]
  change ryuLayout32 _ (chooseDecimal32 x).1 (chooseDecimal32 x).2 = _; rw [← hEq]; rfl
private theorem f32_exp_lt255 (x : BitVec 32) (hNotNan : fpFormat32.isNaNRaw x.toNat = false) (hNotInf : fpFormat32.isInfRaw x.toNat = false) : x.toNat / 2 ^ 23 % 2 ^ 8 < 255 := by
  have hlt : x.toNat / 2 ^ 23 % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide); have hMax : fpFormat32.maxExp = 255 := rfl
  by_cases hm : x.toNat % 2 ^ 23 = 0
  · simp only [FpFormat.isInfRaw, f32_unpack_fields, hm, beq_self_eq_true, Bool.and_true, beq_eq_false_iff_ne] at hNotInf; omega
  · simp only [FpFormat.isNaNRaw, f32_unpack_fields, Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hNotNan
    exact Or.elim hNotNan (fun h => by omega) (fun h => absurd h hm)

private theorem fmt32_zero_b8 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64} {buf : List (BitVec 8)}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes) (hNotNan : fpFormat32.isNaNRaw x.toNat = false) (hNotInf : fpFormat32.isInfRaw x.toNat = false)
    (hZero : x.toNat % 2 ^ 23 = 0 ∧ x.toNat / 2 ^ 23 % 2 ^ 8 = 0) (hSignBuf : buf.take (decide (2 ^ 31 ≤ x.toNat)).toNat = signBytes (decide (2 ^ 31 ≤ x.toNat))) :
    (fmt32RoTables pl ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.ptsTo p .full buf) ⊢ fmt32WpL2 runCfg pl ctx tls x p ab 8 [.int .w64 p, .int .w64 (BitVec.ofNat 64 (decide (2 ^ 31 ≤ x.toNat)).toNat), .int .w64 (BitVec.zeroExtend 64 x)] := by
  let sign := decide (2 ^ 31 ≤ x.toNat); have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe : sign.toNat ≤ 1 := sign_toNat_le1 sign
  dsimp only [fmt32WpL2, fmt32Arch]; prog_steps_block
  refine wp_store_buf_u8 (off := sign.toNat + 2) (b := 0x30#8) (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]) (by rfl) (by omega) ?_
  dsimp only [fmt32Arch]; prog_steps_block
  have hLen1 : (AtomSep.Pure.writeSlice buf (sign.toNat + 2) [0x30#8]).length = ryuBufferBytes := by simp only [AtomSep.Pure.writeSlice, List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
  refine wp_store_buf_u16 (off := sign.toNat) (b0 := 0x30#8) (b1 := 0x2e#8) (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; rfl) (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; decide) (by rw [hLen1]; omega) ?_
  dsimp only [fmt32Arch]; prog_steps_block; prog_steps_block; rw [f32_sign_shr31 x]
  dsimp only [fmt32Post, midAllocaRes, midAllocaResAux, x86V4Arch, x86V4ArchWith]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans ?_ (X86.bupd_intro _))
  refine X86.sepConj_mono (X86.pure_sepConj_intro_left hBound (by change X86.ptsToUninit (ab 0) 24 ⊢ X86.ptsToUninit (ab 0) 24 ∗ X86.emp; sep_perm)) ?_
  let buf2 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice buf (sign.toNat + 2) [0x30#8]) sign.toNat [0x30#8, 0x2e#8]
  have hLen2 : buf2.length = ryuBufferBytes := by simp only [buf2, AtomSep.Pure.writeSlice, List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
  have hRend := render32_of_zero x hNotNan hNotInf hZero
  have hRlen : (BitVec.ofNat 64 (sign.toNat + 3)).toNat = (render32 x).length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hRend, List.length_append, signBytes_length]; rfl
  have hTake : buf2.take (BitVec.ofNat 64 (sign.toNat + 3)).toNat = render32 x := by
    have hBufEq : buf2 = AtomSep.Pure.writeSlice buf sign.toNat (ascii!"0.0") := write_append buf [0x30#8, 0x2e#8] [0x30#8] sign.toNat (by simp; omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hBufEq, hRend]
    have hTw := take_write buf (ascii!"0.0") sign.toNat (by simp [hLen]; omega); dsimp only [List.length_cons, List.length_nil] at hTw; rw [hTw]; exact congrArg (· ++ _) hSignBuf
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf2)
  exact X86.pure_sepConj_intro_left ⟨hLen2, hRlen, by rw [hRlen]; exact CaseStudies.Ryu.render32_length_le_16 x, hTake⟩ X86.Entails.rfl

private theorem fmt32_b2_mant_add {mant : Nat} (h : mant < 2 ^ 23) : BitVec.truncate 32 (BitVec.ofNat 64 mant + 0x0000000000800000#64) = BitVec.ofNat 32 (2 ^ 23 + mant) := by
  have hC8m : BitVec.setWidth 32 (0x0000000000800000#64 : BitVec 64) = BitVec.ofNat 32 (2 ^ 23) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x0000000000800000 < 2 ^ 64)]
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by omega), show BitVec.setWidth 32 (BitVec.ofNat 64 mant) = BitVec.ofNat 32 mant from bv32_trunc_ofNat64 (by omega), hC8m, ← BitVec.ofNat_add]; congr 1; omega

private theorem fmt32_b2_e2_sub {exp : Nat} (h : exp < 255) : BitVec.truncate 32 (BitVec.ofNat 64 exp + 0xffffffffffffff68#64) = BitVec.ofInt 32 ((exp : Int) - 152) := by
  have hC : BitVec.setWidth 32 (0xffffffffffffff68#64 : BitVec 64) = -(BitVec.ofNat 32 152) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0xffffffffffffff68 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 152 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 152 < 2 ^ 32)]
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by omega), show BitVec.setWidth 32 (BitVec.ofNat 64 exp) = BitVec.ofNat 32 exp from bv32_trunc_ofNat64 (by omega), hC, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_sub, BitVec.toInt_ofInt, show (152#32 : BitVec 32).toInt = 152 from rfl, BitVec.toInt_eq_toNat_bmod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : exp < 2 ^ 32), show (exp : Int).bmod (2 ^ 32) = exp from Int.bmod_eq_of_le (by omega) (by omega)]

private theorem fmt32_b2_mv {m2 : Nat} (h : m2 < 2 ^ 24) : BitVec.truncate 32 (BitVec.ofNat 64 m2 <<< 2) = BitVec.ofNat 32 (4 * m2) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m2 * 2 ^ 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m2 * 2 ^ 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 4 * m2 < 2 ^ 32)]; omega

private theorem fmt32_b2_mp {m2 : Nat} (h : m2 < 2 ^ 24) : BitVec.truncate 32 ((BitVec.ofNat 64 m2 <<< 2) + 2#64) = BitVec.ofNat 32 (4 * m2 + 2) := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by omega), show BitVec.setWidth 32 (BitVec.ofNat 64 m2 <<< 2) = BitVec.ofNat 32 (4 * m2) from fmt32_b2_mv h,
    show BitVec.setWidth 32 2#64 = BitVec.ofNat 32 2 from rfl, ← BitVec.ofNat_add]

private theorem fmt32_b2_mm {m2 mmShift : Nat} (h1 : 1 ≤ m2) (h2 : m2 < 2 ^ 24) (h3 : mmShift ≤ 1) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (~~~BitVec.zeroExtend 32 (BitVec.ofNat 8 mmShift)) + (BitVec.ofNat 64 m2 <<< 2)) = BitVec.ofNat 32 (4 * m2 - 1 - mmShift) := by
  have hNot : ~~~BitVec.zeroExtend 32 (BitVec.ofNat 8 mmShift) = BitVec.ofNat 32 (2 ^ 32 - 1 - mmShift) :=
    (by decide : ∀ m ≤ 1, ~~~BitVec.zeroExtend 32 (BitVec.ofNat 8 m) = BitVec.ofNat 32 (2 ^ 32 - 1 - m)) mmShift h3
  rw [hNot, bv64_zext32_ofNat32 (by omega), BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by omega),
    show BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ 32 - 1 - mmShift)) = BitVec.ofNat 32 (2 ^ 32 - 1 - mmShift) from bv32_trunc_ofNat64 (by omega),
    show BitVec.setWidth 32 (BitVec.ofNat 64 m2 <<< 2) = BitVec.ofNat 32 (4 * m2) from fmt32_b2_mv h2, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ 32 - 1 - mmShift + 4 * m2 = (4 * m2 - 1 - mmShift) + 2 ^ 32 by omega, Nat.add_mod_right]

private theorem fmt32_b2_slt_e2 {ex : Nat} (h1 : 1 ≤ ex) (h2 : ex < 255) : (BitVec.ofInt 32 ((ex : Int) - 152)).slt 0#32 = decide (ex < 152) := by
  have hBmod : ((ex : Int) - 152).bmod (2 ^ 32) = (ex : Int) - 152 := Int.bmod_eq_of_le (by omega) (by omega)
  simp only [BitVec.slt, BitVec.toInt_ofInt, show (0#32 : BitVec 32).toInt = 0 from rfl, hBmod]; by_cases h : ex < 152 <;> simp [h] <;> omega
private theorem bv32_and_self_eq0 {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 32 n &&& BitVec.ofNat 32 n) == 0#32) = decide (n = 0) := by rw [BitVec.and_self]; exact bv32_eq_iff hn (by decide)
private theorem bv32_and_self_ne0 {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 32 n &&& BitVec.ofNat 32 n) != 0#32) = decide (n ≠ 0) := by rw [bne, bv32_and_self_eq0 hn]; by_cases h0 : n = 0 <;> simp [h0]

private theorem fmt32_b2 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64} {buf : List (BitVec 8)}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes) (hNotNan : fpFormat32.isNaNRaw x.toNat = false) (hNotInf : fpFormat32.isInfRaw x.toNat = false)
    (hNz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0) (hSignBuf : buf.take (decide (2 ^ 31 ≤ x.toNat)).toNat = signBytes (decide (2 ^ 31 ≤ x.toNat))) :
    (fmt32RoTables pl ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.ptsTo p .full buf) ⊢ fmt32WpL2 runCfg pl ctx tls x p ab 2 [.int .w64 (BitVec.ofNat 64 (x.toNat % 2 ^ 23)), .int .w64 (BitVec.ofNat 64 (x.toNat / 2 ^ 23 % 2 ^ 8)), .int .w64 p, .int .w64 (BitVec.ofNat 64 (decide (2 ^ 31 ≤ x.toNat)).toNat)] := by
  let mant := x.toNat % 2 ^ 23; let exp := x.toNat / 2 ^ 23 % 2 ^ 8; let sign := decide (2 ^ 31 ≤ x.toNat)
  have hMantLt : mant < 2 ^ 23 := Nat.mod_lt _ (by decide); have hExpLt : exp < 255 := f32_exp_lt255 x hNotNan hNotInf
  have hM2Bnd := CaseStudies.Ryu.F2DFields.m2_bounds mant exp hMantLt hExpLt hNz; have hExBnd := CaseStudies.Ryu.F2DFields.exOf_bounds exp hExpLt
  have hSane := CaseStudies.Ryu.f2dStep3_sane mant exp hMantLt hExpLt hNz; have hF2dBnd := CaseStudies.Ryu.f2d_bounds mant exp hMantLt hExpLt hNz
  have hOutBase : Fmt32OutSpec x ab sign buf (f2d mant exp).1 (f2d mant exp).2 := ⟨hBound, hLen, hF2dBnd.1, hF2dBnd.2.1, hF2dBnd.2.2.1, hF2dBnd.2.2.2, hSignBuf, render32_of_fin_nz x hNotNan hNotInf hNz⟩
  let m2 := f2dM2 mant exp; let mmShift := f2dMmShift mant exp; let ex := CaseStudies.Ryu.F2DFields.f2dExOf exp
  rw [show X86.ptsToUninit (ab 0) 24 = (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) by
    rw [X86.ptsToUninit_add (addr := ab 0) (by decide : 16 + 8 ≤ 2 ^ 64), X86.ptsToUninit_add (addr := ab 0) (by decide : 8 + 8 ≤ 2 ^ 64), X86.sepConj_assoc]]
  have hM2Eq : (if (BitVec.ofNat 32 exp &&& BitVec.ofNat 32 exp) == 0#32 then BitVec.ofNat 32 mant else BitVec.ofNat 32 (2 ^ 23 + mant)) = BitVec.ofNat 32 m2 := by
    rw [bv32_and_self_eq0 (by omega)]; dsimp only [m2, f2dM2]; by_cases h : exp = 0 <;> simp [h]
  have hE2Eq : (if (BitVec.ofNat 32 exp &&& BitVec.ofNat 32 exp) != 0#32 then BitVec.ofInt 32 ((exp : Int) - 152) else 0xffffff69#32) = BitVec.ofInt 32 ((ex : Int) - 152) := by
    rw [bv32_and_self_ne0 (by omega)]; dsimp only [ex, CaseStudies.Ryu.F2DFields.f2dExOf]; by_cases h : exp = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
  have hMmShift8 : (BitVec.truncate 8 (if (BitVec.ofNat 32 exp).ult 2#32 = true then 1#64 else 0#64) ||| BitVec.truncate 8 (if ((BitVec.ofNat 32 mant &&& BitVec.ofNat 32 mant) != 0#32) = true then 1#64 else 0#64)) = BitVec.ofNat 8 mmShift := by
    rw [bv32_ult_iff (by omega) (by decide), bv32_and_self_ne0 (by omega)]; dsimp only [mmShift, f2dMmShift]
    by_cases h1 : mant = 0 <;> by_cases h2 : exp ≤ 1 <;> simp [h1, h2, show exp < 2 ↔ exp ≤ 1 by omega] <;> decide
  dsimp only [fmt32WpL2, fmt32Arch]; prog_steps_block 1; prog_steps_block 2; prog_pure_n 18
  rw [bv32_trunc_ofNat64 (by omega : exp < 2 ^ 32), bv32_trunc_ofNat64 (by omega : mant < 2 ^ 32), fmt32_b2_mant_add hMantLt, hM2Eq, bv64_zext32_ofNat32 (by omega : m2 < 2 ^ 32), fmt32_b2_e2_sub hExpLt, hE2Eq]
  prog_pure_n 21
  rw [bv32_trunc_ofNat64 (by omega : exp < 2 ^ 32), bv32_trunc_ofNat64 (by omega : mant < 2 ^ 32), fmt32_b2_mv hM2Bnd.2.1, fmt32_b2_mp hM2Bnd.2.1, bv64_zext32_ofNat32 (by omega : 4 * m2 < 2 ^ 32), bv64_zext32_ofNat32 (by omega : 4 * m2 + 2 < 2 ^ 32)]
  prog_steps_block 1; prog_pure_n 14; rw [hMmShift8]; prog_steps_block
  rw [fmt32_b2_mm hM2Bnd.1 hM2Bnd.2.1 hM2Bnd.2.2.1, bv64_zext32_ofNat32 (by omega : 4 * m2 - 1 - mmShift < 2 ^ 32), bv64_zext32_ofNat32 (by omega : 4 * m2 < 2 ^ 32), bv64_zext32_ofNat32 (by omega : 4 * m2 + 2 < 2 ^ 32), fmt32_b2_slt_e2 hExBnd.1 hExBnd.2]
  refine X86.Entails.trans (by unfold fmt32Spill; sep_perm : (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗ X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗ fmt32RoTables pl ∗ X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo p .full buf) ⊢ (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf)) ?_
  have hPrettyBase : Fmt32PrettyCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2d mant exp).1 (f2d mant exp).2 :=
    fun _ _ => fmt32_pretty_b58 hOutBase (fmt32_c1_b60 hOutBase) (fmt32_c2_b69 hOutBase) (fmt32_pretty_sci_b99 hOutBase)
  have hStep3Eq := CaseStudies.Ryu.F2DFields.f2dStep3_eq mant exp; split
  · rename_i hNeg; have hLt152 := of_decide_eq_true hNeg
    have hS3 : f2dStep3 mant exp = f2dStep3Neg (152 - ex) m2 mmShift (m2 % 2 == 0) := by rw [hStep3Eq]; simp only [ex, m2, mmShift, show ¬ 152 ≤ ex by omega, ↓reduceIte]
    have hF2dEq : f2d mant exp = f2dStep4 (f2dStep3Neg (152 - ex) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0) := by unfold f2d; rw [hS3]
    have hd2' : (f2dStep4 (f2dStep3Neg (152 - ex) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).1 < 10 ^ 9 := by rw [← hF2dEq]; exact hF2dBnd.2.1
    have hPretty' : Fmt32PrettyCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf
        (f2dStep4 (f2dStep3Neg (152 - ex) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).1
        (f2dStep4 (f2dStep3Neg (152 - ex) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).2 := by rwa [← hF2dEq]
    rw [show BitVec.zeroExtend 64 (BitVec.ofInt 32 ((ex : Int) - 152)) = BitVec.ofNat 64 (2 ^ 32 - (152 - ex)) by apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; rw [show (((ex : Int) - 152) % ((2 ^ 32 : Nat) : Int)).toNat = 2 ^ 32 - (152 - ex) by omega, Nat.mod_eq_of_lt (by omega)]]
    exact fmt32_wp_from_l2 (fmt32_step3_neg_b9 (me2 := 152 - ex) (m2 := m2) (mmShift := mmShift) (by omega) (by omega) hM2Bnd.2.1 hM2Bnd.2.2.1 (trunc_w8_insertBits_low8 _ _) (by rw [← hS3]; exact hSane)
      (fmt32_common_b35 hd2' hPretty') (fmt32_general_b42 hd2' hPretty'))
  · rename_i hPos; have hGe152 : 152 ≤ ex := Decidable.byContradiction fun hc => hPos (decide_eq_true (by omega))
    have hS3 : f2dStep3 mant exp = f2dStep3Pos (ex - 152) m2 mmShift (m2 % 2 == 0) := by rw [hStep3Eq]; simp only [ex, m2, mmShift, hGe152, ↓reduceIte]
    have hF2dEq : f2d mant exp = f2dStep4 (f2dStep3Pos (ex - 152) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0) := by unfold f2d; rw [hS3]
    have hd2' : (f2dStep4 (f2dStep3Pos (ex - 152) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).1 < 10 ^ 9 := by rw [← hF2dEq]; exact hF2dBnd.2.1
    have hPretty' : Fmt32PrettyCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf
        (f2dStep4 (f2dStep3Pos (ex - 152) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).1
        (f2dStep4 (f2dStep3Pos (ex - 152) m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)).2 := by rwa [← hF2dEq]
    rw [show BitVec.zeroExtend 64 (BitVec.ofInt 32 ((ex : Int) - 152)) = BitVec.ofNat 64 (ex - 152) by apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; rw [show (((ex : Int) - 152) % ((2 ^ 32 : Nat) : Int)).toNat = ex - 152 by omega, Nat.mod_eq_of_lt (by omega)]]
    exact fmt32_wp_from_l2 (fmt32_step3_pos_b3 (e2 := ex - 152) (m2 := m2) (mmShift := mmShift) (by omega) hM2Bnd.1 hM2Bnd.2.1 hM2Bnd.2.2.1 (by rw [← hS3]; exact hSane)
      (fmt32_common_b35 hd2' hPretty') (fmt32_general_b42 hd2' hPretty'))

public section

/-- Whole-atom ProofLib V5 proof for `rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom`. -/
theorem format32_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx] (x : BitVec 32) (buf0 : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom pl) (hDigit : ctx ⊢ RODataAtomLoaded digitTableAtom pl) (hPow5 : ctx ⊢ RODataAtomLoaded pow5SplitAtom pl)
    (hInvPow5 : ctx ⊢ RODataAtomLoaded invPow5SplitAtom pl) (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded (AsmCore.leBytes64 (pl.symAddr "memmove")))
    (hMemmove : ∀ buf bs dstOff srcOff, FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveFnSpec buf bs dstOff srcOff tls)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom.id) ctx (format32FnSpec x buf0 tls) := by
  have hLinked := fmt32Linked (runCfg := runCfg) (tls := tls) hCode hNoExt hMemmoveDef hMemmoveGot hMemmove
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysvFloat1Cc fun args => ?_; dsimp only [format32Spec]; split
  · rename_i p v
    refine X86.Entails.trans (by sep_perm : (ctx ∗ (⌜_⌝ ∗ X86.ptsTo p .full buf0)) ⊢ (⌜v.truncate 32 = x ∧ fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false ∧ buf0.length = ryuBufferBytes ∧ p.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗ (ctx ∗ X86.ptsTo p .full buf0))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hx, hNotNan, hNotInf, hBufLen, _⟩ => ?_
    have hRo : ctx ⊢ fmt32RoTables pl := by
      unfold fmt32RoTables; rw [X86.pers_dup ctx]; refine X86.sepConj_mono (X86.Entails.trans hDigit (ro_digit_table_loaded pl)) ?_
      rw [X86.pers_dup ctx]; exact X86.sepConj_mono (X86.Entails.trans hPow5 (ro_pow5_split_loaded pl)) (X86.Entails.trans hInvPow5 (ro_inv_pow5_split_loaded pl))
    refine X86.Entails.trans (X86.sepConj_mono_left _ hRo) (wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_)
    refine X86.Entails.trans (by change ((fmt32RoTables pl ∗ X86.ptsTo p .full buf0) ∗ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp)) ⊢ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ (fmt32RoTables pl ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.ptsTo p .full buf0)); sep_perm) ?_
    refine X86.pure_sepConj_elim_left fun hBound => ?_
    have hPostEq : (fun rets : List Val => x86V4Arch.logic.bupd (x86V4Arch.logic.sepConj (midAllocaRes x86V4Arch.logic rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn.allocas ab) ((format32Spec x buf0).post [Val.int W.w64 p, Val.v128 v] rets))) = fmt32Post x p ab := by
      funext rets; dsimp only [format32Spec, fmt32Post]; cases rets with | nil => rfl | cons r rs => cases r with | int w _ => cases w <;> cases rs <;> rfl | bool _ => rfl | v128 _ => rfl
    dsimp only [wpFnTerm]
    refine Eq.subst (motive := fun post => (fmt32RoTables pl ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.ptsTo p .full buf0) ⊢ wpBlockTerm (fmt32Arch runCfg pl ctx tls) LeakModel.erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn ab post post (fun o _ => runCfg.onExit o) rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn.entry [Val.int W.w64 p, Val.v128 v]) hPostEq.symm ?_
    change _ ⊢ fmt32Wp runCfg pl ctx tls x p ab 0 [.int .w64 p, .v128 v]; apply fmt32_wp_to_l2
    have hVTrunc : (v.truncate 64).truncate 32 = x := by rw [show (v.truncate 64).truncate 32 = v.truncate 32 by simp [BitVec.truncate], hx]
    dsimp only [fmt32WpL2, fmt32Arch]; prog_steps_block; dsimp only [W.bits]
    rw [hVTrunc, show ((23#32 : BitVec 32).toNat % 32) = 23 from rfl, f32_mant_extract x, f32_exp_extract x]
    have hMantLt : x.toNat % 2 ^ 23 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hExpLt : x.toNat / 2 ^ 23 % 2 ^ 8 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide); split
    · rename_i hNeg; have hSign : decide (2 ^ 31 ≤ x.toNat) = true := decide_eq_true ((f32_slt_zero_iff x).mp hNeg)
      prog_steps_block
      refine wp_store_buf_u8 (off := 0) (b := 0x2d#8) (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; simp) (by rfl) (by rw [hBufLen]; decide) ?_
      dsimp only [fmt32Arch]; prog_steps_block; rw [bv32_trunc_ofNat64 hMantLt, bv32_trunc_ofNat64 hExpLt, bv32_or_ne_zero_iff hExpLt hMantLt]
      have hBuf1Len : (AtomSep.Pure.writeSlice buf0 0 [0x2d#8]).length = ryuBufferBytes := by simp only [AtomSep.Pure.writeSlice, List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, hBufLen]; decide
      have hSignBuf1 : (AtomSep.Pure.writeSlice buf0 0 [0x2d#8]).take (decide (2 ^ 31 ≤ x.toNat)).toNat = signBytes (decide (2 ^ 31 ≤ x.toNat)) := by rw [hSign]; simpa [signBytes] using take_write buf0 [0x2d#8] 0 (by rw [hBufLen]; decide)
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (decide (2 ^ 31 ≤ x.toNat)).toNat by rw [hSign]; rfl]; split
      · rename_i hNz; exact fmt32_b2 hBound hBuf1Len hNotNan hNotInf (of_decide_eq_true hNz).symm hSignBuf1
      · rename_i hZ; exact fmt32_zero_b8 hBound hBuf1Len hNotNan hNotInf ⟨Decidable.byContradiction fun hc => hZ (decide_eq_true (Or.inr hc)), Decidable.byContradiction fun hc => hZ (decide_eq_true (Or.inl hc))⟩ hSignBuf1
    · rename_i hNonNeg; have hSign : decide (2 ^ 31 ≤ x.toNat) = false := by cases h : decide (2 ^ 31 ≤ x.toNat) with | false => rfl | true => exact absurd ((f32_slt_zero_iff x).mpr (of_decide_eq_true h)) hNonNeg
      prog_steps_block; rw [bv32_trunc_ofNat64 hMantLt, bv32_trunc_ofNat64 hExpLt, bv32_or_zero_iff hExpLt hMantLt]
      have hSignBuf0 : buf0.take (decide (2 ^ 31 ≤ x.toNat)).toNat = signBytes (decide (2 ^ 31 ≤ x.toNat)) := by rw [hSign]; rfl
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (decide (2 ^ 31 ≤ x.toNat)).toNat by rw [hSign]; rfl]; split
      · rename_i hZ; exact fmt32_zero_b8 hBound hBufLen hNotNan hNotInf (of_decide_eq_true hZ).symm hSignBuf0
      · rename_i hNz; exact fmt32_b2 hBound hBufLen hNotNan hNotInf (if h1 : x.toNat % 2 ^ 23 = 0 then Or.inr fun h2 => hNz (decide_eq_true ⟨h2, h1⟩) else Or.inl h1) hSignBuf0
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Ryu.X86
