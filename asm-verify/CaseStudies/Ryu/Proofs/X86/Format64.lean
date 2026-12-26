/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables

import CaseStudies.Ryu.Generated.RyuX86EntryCerts
import CaseStudies.Ryu.Proofs.X86.Format64.Common
import CaseStudies.Ryu.Proofs.X86.Format64.Step3
import CaseStudies.Ryu.Proofs.X86.Format64.Step3Pos
import CaseStudies.Ryu.Proofs.X86.Format64.Step4
import CaseStudies.Ryu.Proofs.X86.Format64.Pretty
import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas
import CaseStudies.Ryu.Proofs.Math.D2DEquiv
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proofs of `format64` and `ryu_format_f64` (`CaseStudies.Ryu.Proofs.X86.Format64`)

Verifies `rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom` and `ryu_format_f64Atom` over arbitrary
`pl : LinkPlacement` using ProofLib V5 (`MidProg` / `X86ProgLinked` → `ABI.FnSpecAt`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AsmCore
open AtomSep (Dfrac)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Ryu.Generated.RyuX86EntryCerts
open CaseStudies.Ryu.D2DEquiv
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, W.bits, evalBinOp])

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term))

private theorem unpackRaw64_eq (x : BitVec 64) :
    fpFormat64.unpackRaw x.toNat =
      (decide (x.toNat / 2 ^ 63 ≠ 0), x.toNat / 2 ^ 52 % 2 ^ 11, x.toNat % 2 ^ 52) := by
  have hx := x.isLt
  unfold FpFormat.unpackRaw fpFormat64
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, show 11 + 52 = 63 from rfl, Nat.and_one_is_mod]
  have h1 : x.toNat / 2 ^ 63 % 2 = x.toNat / 2 ^ 63 := Nat.mod_eq_of_lt (by omega)
  have h2 : (x.toNat / 2 ^ 63 != 0) = decide (x.toNat / 2 ^ 63 ≠ 0) := by
    by_cases h : x.toNat / 2 ^ 63 = 0 <;> simp [h]
  simp only [h1, h2]

private theorem isNaN_isInf_64 (x : BitVec 64) :
    fpFormat64.isNaNRaw x.toNat = (decide (x.toNat / 2 ^ 52 % 2 ^ 11 = 2047) && decide (x.toNat % 2 ^ 52 ≠ 0)) ∧
    fpFormat64.isInfRaw x.toNat = (decide (x.toNat / 2 ^ 52 % 2 ^ 11 = 2047) && decide (x.toNat % 2 ^ 52 = 0)) := by
  unfold FpFormat.isNaNRaw FpFormat.isInfRaw
  rw [unpackRaw64_eq]
  have hmax : fpFormat64.maxExp = 2047 := rfl
  simp only [hmax]
  constructor <;> (by_cases h1 : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 <;> by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h1, h2])

private theorem abs64_sle_maxFinite_iff (x : BitVec 64) :
    ((0x7fffffffffffffff#64 &&& x).sle 0x7fefffffffffffff#64 = true) ↔
      (fpFormat64.isNaNRaw x.toNat = false ∧ fpFormat64.isInfRaw x.toNat = false) := by
  have hx := x.isLt
  have hAnd : (0x7fffffffffffffff#64 &&& x).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.and_comm, BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hSle : (0x7fffffffffffffff#64 &&& x).sle 0x7fefffffffffffff#64 =
      decide (x.toNat % 2 ^ 63 ≤ 0x7fefffffffffffff) := by
    simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, hAnd,
      show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl]
    have hlt1 : 2 * (x.toNat % 2 ^ 63) < 2 ^ 64 := by omega
    have hlt2 : 2 * 0x7fefffffffffffff < 2 ^ 64 := by decide
    simp only [hlt1, hlt2, ↓reduceIte, Int.ofNat_le]
  obtain ⟨hNaN, hInf⟩ := isNaN_isInf_64 x
  rw [hSle, decide_eq_true_eq, hNaN, hInf]
  have hEq : x.toNat % 2 ^ 63 / 2 ^ 52 = x.toNat / 2 ^ 52 % 2 ^ 11 := by
    have : 2 ^ 63 = 2 ^ 11 * 2 ^ 52 := by decide
    omega
  by_cases he : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · by_cases hm : x.toNat % 2 ^ 52 = 0 <;> simp [he, hm] <;> omega
  · simp [he]; omega

private theorem shl12_eq_zero_iff (x : BitVec 64) :
    ((x <<< 12) == 0#64) = true ↔ x.toNat % 2 ^ 52 = 0 := by
  have hx := x.isLt
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (0#64).toNat = 0 from rfl]
  have hpow : 2 ^ 64 = 2 ^ 52 * 2 ^ 12 := by decide
  rw [hpow, Nat.mul_mod_mul_right]
  omega

private theorem slt_zero_iff_sign (x : BitVec 64) :
    (x.slt 0#64 = true) ↔ (x.toNat / 2 ^ 63 = 1) := by
  have hx := x.isLt
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, show (0#64).toNat = 0 from rfl,
    show 2 * 0 < 2 ^ 64 by decide, ↓reduceIte, decide_eq_true_eq]
  split <;> omega

private theorem sge_zero_iff_not_sign (x : BitVec 64) :
    BitVec.sle 0#64 x = decide (x.toNat / 2 ^ 63 = 0) := by
  have hx := x.isLt
  simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, show (0#64).toNat = 0 from rfl,
    show 2 * 0 < 2 ^ 64 by decide, ↓reduceIte]
  split <;> (simp only [decide_eq_decide]; omega)

private theorem render64_nonFinite (x : BitVec 64)
    (hNonFin : ¬(fpFormat64.isNaNRaw x.toNat = false ∧ fpFormat64.isInfRaw x.toNat = false)) :
    render64 x =
      if x.toNat % 2 ^ 52 = 0 then
        if x.toNat / 2 ^ 63 = 1 then ascii!"-inf" else ascii!"inf"
      else ascii!"NaN" := by
  have hx := x.isLt
  obtain ⟨hNaN, hInf⟩ := isNaN_isInf_64 x
  rw [hNaN, hInf] at hNonFin
  have hexp : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 :=
    Classical.byContradiction fun hne => hNonFin (by simp [hne])
  unfold render64 renderFloat ryuFormat64
  rw [unpackRaw64_eq, hNaN, hInf]
  by_cases hm : x.toNat % 2 ^ 52 = 0
  · simp only [hexp, hm, decide_true, Bool.and_true, ↓reduceIte]
    have hsign : (x.toNat / 2 ^ 63 ≠ 0) ↔ (x.toNat / 2 ^ 63 = 1) := by omega
    by_cases hs : x.toNat / 2 ^ 63 = 1
    · simp [hs]
    · simp [hs, mt hsign.mp hs]
  · simp [hexp, hm]

private theorem ptsTo_prefix_wand (p : BitVec 64) (buf1 : List (BitVec 8)) (n : Nat)
    (hle : n ≤ buf1.length) (h264 : buf1.length ≤ 2 ^ 64) :
    X86.ptsTo p .full buf1 ⊢
      (X86.ptsTo p .full (buf1.take n) ∗
        (X86.ptsTo p .full (buf1.take n) -∗ X86.ptsTo p .full buf1)) := by
  rw [X86.ptsTo_split hle h264]
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  sep_perm

private theorem d2dStep3_lt64 (mant exp : Nat) :
    let s := d2dStep3 mant exp
    s.vr < 2 ^ 64 ∧ s.vp < 2 ^ 64 ∧ s.vm < 2 ^ 64 := by
  have hm : ∀ a mul j, mulShift64 a mul j < 2 ^ 64 := fun _ _ _ => Nat.mod_lt _ (by decide)
  have hw : ∀ a b, wsub64 a b < 2 ^ 64 := fun _ _ => Nat.mod_lt _ (by decide)
  have hPos : ∀ e2 m2 mms ab, (d2dStep3Pos e2 m2 mms ab).vr < 2 ^ 64 ∧
      (d2dStep3Pos e2 m2 mms ab).vp < 2 ^ 64 ∧ (d2dStep3Pos e2 m2 mms ab).vm < 2 ^ 64 := by
    intro e2 m2 mms ab; unfold d2dStep3Pos; dsimp only
    by_cases h1 : log10Pow2 e2 - (if 3 < e2 then 1 else 0) ≤ 21
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 4 * m2 % 5 = 0
      · simp only [h2, ↓reduceIte]; exact ⟨hm _ _ _, hm _ _ _, hm _ _ _⟩
      · simp only [h2, ↓reduceIte]
        cases ab <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨hm _ _ _, hw _ _, hm _ _ _⟩
        · exact ⟨hm _ _ _, hm _ _ _, hm _ _ _⟩
    · simp only [h1, ↓reduceIte]; exact ⟨hm _ _ _, hm _ _ _, hm _ _ _⟩
  have hNeg : ∀ me2 m2 mms ab, (d2dStep3Neg me2 m2 mms ab).vr < 2 ^ 64 ∧
      (d2dStep3Neg me2 m2 mms ab).vp < 2 ^ 64 ∧ (d2dStep3Neg me2 m2 mms ab).vm < 2 ^ 64 := by
    intro me2 m2 mms ab; unfold d2dStep3Neg; dsimp only
    by_cases h1 : log10Pow5 me2 - (if 1 < me2 then 1 else 0) ≤ 1
    · simp only [h1, ↓reduceIte]
      cases ab <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨hm _ _ _, hw _ _, hm _ _ _⟩
      · exact ⟨hm _ _ _, hm _ _ _, hm _ _ _⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : log10Pow5 me2 - (if 1 < me2 then 1 else 0) < 63 <;>
        simp only [h2, ↓reduceIte] <;> exact ⟨hm _ _ _, hm _ _ _, hm _ _ _⟩
  dsimp only; rw [d2dStep3_eq]
  by_cases h : 1077 ≤ exOf exp
  · simp only [h, ↓reduceIte]; exact hPos _ _ _ _
  · simp only [h, ↓reduceIte]; exact hNeg _ _ _ _

private theorem e2_bv_eq (exp : Nat) (hExp : exp < 2047)
    (c1077 c1076 : BitVec 64) (hc1 : c1077 = -1077#64) (hc2 : BitVec.truncate 32 c1076 = -1076#32) :
    (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32
          (BitVec.truncate 32 (BitVec.ofNat 64 exp) &&& BitVec.truncate 32 (BitVec.ofNat 64 exp)) 0#32 = true
     then BitVec.truncate 32 (BitVec.ofNat 64 exp + c1077)
     else BitVec.truncate 32 c1076) =
      BitVec.ofInt 32 ((exOf exp : Int) - 1077) := by
  subst hc1; rw [hc2, BitVec.and_self]
  simp only [L2.cmpPredInvert, evalCmpPred, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  by_cases he : exp = 0
  · subst he; unfold exOf; simp only [↓reduceIte]
    rw [show ((1 : Nat) : Int) - 1077 = -(1076 : Int) by omega, BitVec.ofInt_neg]; rfl
  · have hcond : (BitVec.ofNat 32 exp != 0#32) = true := by
      simp only [bne_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : exp < 2 ^ 32)] at this; exact he this
    simp only [hcond, ↓reduceIte]
    unfold exOf; simp only [he, ↓reduceIte]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 exp + (-1077#64)) =
          BitVec.ofNat 32 exp - 1077#32 by
          rw [← BitVec.sub_eq_add_neg]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega,
        BitVec.sub_eq_add_neg,
        show BitVec.ofNat 32 exp = BitVec.ofInt 32 (exp : Int) from rfl,
        show (1077#32 : BitVec 32) = BitVec.ofInt 32 1077 from rfl,
        ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl

private theorem mmShift_bv_eq (mant exp : Nat) (hMant : mant < 2 ^ 52) (hExp : exp < 2047) :
    (BitVec.truncate 8 (if (BitVec.truncate 32 (BitVec.ofNat 64 exp)).ult (BitVec.truncate 32 2#64) = true
        then 1#64 else 0#64) |||
     BitVec.truncate 8 (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64
        (BitVec.ofNat 64 mant &&& BitVec.ofNat 64 mant) 0#64 = true then 1#64 else 0#64)) =
      BitVec.ofNat 8 (d2dMmShift mant exp) := by
  have hUlt : (BitVec.truncate 32 (BitVec.ofNat 64 exp)).ult (BitVec.truncate 32 2#64) = decide (exp ≤ 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : exp < 2 ^ 32), show 2 % 2 ^ 32 = 2 from rfl, decide_eq_true_eq]
    omega
  have hMne : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64
      (BitVec.ofNat 64 mant &&& BitVec.ofNat 64 mant) 0#64 = decide (mant ≠ 0) := by
    rw [BitVec.and_self]
    simp only [L2.cmpPredInvert, evalCmpPred]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro hne hm0; subst hm0; exact hne rfl
    · intro hm0 heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mant < 2 ^ 64)] at this; exact hm0 this
  rw [hUlt, hMne]; unfold d2dMmShift
  by_cases hm : mant = 0 <;> by_cases he : exp ≤ 1 <;> simp [hm, he]

public section

set_option maxRecDepth 4096 in
/-- Whole-atom ProofLib V5 correctness proof for `ryu_format_f64Atom`. -/
theorem ryu_format_f64_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (x : BitVec 64) (buf0 : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded ryu_format_f64Atom pl)
    (hStrs : ctx ⊢ RyuRoStrsCtx pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hFmtDef : pl.isUndefWeakTarget (.sym "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format64" false) = false)
    (hFmt : ∀ buf0, FnSpecAt runCfg (pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format64") ctx
      (format64FnSpec x buf0 tls)) :
    FnSpecAt runCfg (pl.atomAddr ryu_format_f64Atom.id) ctx (ryuFormatF64FnSpec x buf0 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr ryu_format_f64Atom.id
        else if s = 1 then pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId
        else if s = 2 then pl.atomAddr cst4AtomId
        else if s = 3 then pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId
        else pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format64"
      calls := fun s cId sp =>
        s = 4 ∧ cId = ccSysvFloat1 ∧ ∃ b0, sp = (format64FnSpec x b0 tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 96 else 80
      tls := tls }
  let P : MidProg := MidProg.empty.add 0 ryu_format_f64Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysvFloat1Ret2Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, b0, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysvFloat1Cc] at hLk
      cases hLk
      exact hFmt b0
    · refine ryu_format_f64LowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [ryu_format_f64Cert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl
            exact ⟨hFmtDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGot => by
            simp only [ryu_format_f64Cert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl; simp at hGot
          calleeStacks := fun c hc => by
            simp only [ryu_format_f64Cert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl; simp [env, ryu_format_f64Cert]
          dataRefAddrs := fun d hd => by
            simp only [ryu_format_f64Cert, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;>
              exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [ryu_format_f64Cert, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> simp at hGot
          callIndSound := fun h => by simp [ryu_format_f64Cert] at h
          switchTables := fun _ h => by simp [ryu_format_f64Cert] at h }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysvFloat1Ret2Cc fun args => ?_
  dsimp only [ryuFormatF64Spec]; split
  · rename_i p v
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (⌜v.truncate 64 = x ∧ buf0.length = ryuBufferBytes ∧
        p.toNat + ryuBufferBytes ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ X86.ptsTo p .full buf0)) ⊢
      (⌜v.truncate 64 = x ∧ buf0.length = ryuBufferBytes ∧
        p.toNat + ryuBufferBytes ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ (ctx ∗ X86.ptsTo p .full buf0))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hv, hLen, hVa⟩ => ?_
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps; norm_l2
    have hTrunc : BitVec.truncate W.w64.bits (BitVec.truncate 64 v) = x := by
      simpa [W.bits] using hv
    rw [hTrunc]; split
    · -- Finite branch: call `format64(p, v)`
      rename_i hFin
      obtain ⟨hNan, hInf⟩ := (abs64_sle_maxFinite_iff x).mp hFin
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 4)
        (cc := ccSysvFloat1) (spec := (format64FnSpec x buf0 tls).spec) (F := X86.emp)
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, buf0, rfl⟩ ?_ (fun rets => ?_)
      · change _ ⊢ (_ ∗ _)
        dsimp only [format64FnSpec, format64Spec, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by sep_perm : X86.ptsTo p .full buf0 ⊢ (X86.ptsTo p .full buf0 ∗ X86.emp)) ?_
        have h264 : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := by decide
        exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
          ⟨hv, hNan, hInf, hLen, by omega⟩ X86.Entails.rfl)
      · dsimp only [format64FnSpec, format64Spec]
        cases rets with
        | nil => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
        | cons r0 rs =>
          cases r0 with
          | int w rlen =>
            cases w <;> try exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
            cases rs with
            | cons _ _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
            | nil =>
              refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
              refine X86.sepExists_elim fun buf1 => X86.pure_sepConj_elim_left
                fun ⟨hLen1, hRLen, hRMax, hTake⟩ => ?_
              prog_steps
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.full)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf1)
              have hMaxLe : ryuMaxF64Len ≤ ryuBufferBytes := by decide
              have hVaRet : p.toNat + rlen.toNat ≤ X86_USER_VA_LIMIT.toNat := by omega
              refine X86.pure_sepConj_intro_left ⟨hLen1, hRLen, hRMax, hVaRet⟩ ?_
              rw [← hTake]
              exact ptsTo_prefix_wand p buf1 rlen.toNat (by omega) (by rw [hLen1]; decide)
          | _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
    · -- Non-finite branch (`NaN`, `inf`, `-inf`): return persistent `.rodata` slice
      rename_i hNonFin
      have hNotFin : ¬(fpFormat64.isNaNRaw x.toNat = false ∧ fpFormat64.isInfRaw x.toNat = false) :=
        fun h => hNonFin ((abs64_sle_maxFinite_iff x).mpr h)
      have hRender := render64_nonFinite x hNotFin
      prog_steps
      dsimp only
      let A := progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      have hEnv1 : A.symAddr env.toV4 1 =
          pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId := rfl
      have hEnv2 : A.symAddr env.toV4 2 = pl.atomAddr cst4AtomId := rfl
      have hEnv3 : A.symAddr env.toV4 3 =
          pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId := rfl
      rw [hEnv1, hEnv2, hEnv3]
      by_cases hm : x.toNat % 2 ^ 52 = 0
      · have hShl : ((x <<< 12) == 0#64) = true := (shl12_eq_zero_iff x).mpr hm
        by_cases hs : x.toNat / 2 ^ 63 = 1
        · -- `"-inf"`
          have hSlt : x.slt 0#64 = true := (slt_zero_iff_sign x).mpr hs
          have hSge : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w64 x 0#64 = false := by
            simp only [L2.cmpPredInvert, evalCmpPred, sge_zero_iff_not_sign x]
            simp [show x.toNat / 2 ^ 63 ≠ 0 by omega]
          have hR : render64 x = ascii!"-inf" := by rw [hRender]; simp [hm, hs]
          simp only [BitVec.and_self, hSlt, hSge, hShl, ↓reduceIte, Bool.false_eq_true]
          have hIns : bvInsertBits 0 8 0#64 1#64 + 3#64 = 4#64 := by decide
          rw [hIns]
          have hRo : ctx ⊢ X86.ptsTo (pl.atomAddr cst4AtomId) .discarded ascii!"-inf" :=
            X86.Entails.trans hStrs (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_left _ _) (ro_neg_inf_loaded pl)))
          refine X86.Entails.trans (X86.sepConj_mono_left _ hRo) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _
            (X86.assert_pure_left (X86.ptsTo_va_bound (by decide : ascii!"-inf" ≠ [])))) ?_
          rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hRoVa => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.discarded)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf0)
          rw [hR]
          refine X86.pure_sepConj_intro_left ⟨hLen, by decide, by decide, by simpa [W.bits] using hRoVa⟩ ?_
          exact X86.sepConj_mono_right _ (X86.sepImp_intro (X86.sepConj_elim_left _ _))
        · -- `"inf"`
          have hx := x.isLt
          have hs0 : x.toNat / 2 ^ 63 = 0 := by omega
          have hSlt : x.slt 0#64 = false := Bool.eq_false_iff.mpr fun h => hs ((slt_zero_iff_sign x).mp h)
          have hSge : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w64 x 0#64 = true := by
            simp only [L2.cmpPredInvert, evalCmpPred, sge_zero_iff_not_sign x]; simp [hs0]
          have hR : render64 x = ascii!"inf" := by rw [hRender]; simp [hm, hs]
          simp only [BitVec.and_self, hSlt, hSge, hShl, ↓reduceIte, Bool.false_eq_true]
          have hIns : bvInsertBits 0 8 0#64 0#64 + 3#64 = 3#64 := by decide
          rw [hIns]
          have hRo : ctx ⊢ X86.ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId)
              .discarded ascii!"inf" :=
            X86.Entails.trans hStrs (X86.Entails.trans (X86.sepConj_elim_left _ _) (ro_inf_loaded pl))
          refine X86.Entails.trans (X86.sepConj_mono_left _ hRo) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _
            (X86.assert_pure_left (X86.ptsTo_va_bound (by decide : ascii!"inf" ≠ [])))) ?_
          rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hRoVa => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.discarded)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf0)
          rw [hR]
          refine X86.pure_sepConj_intro_left ⟨hLen, by decide, by decide, by simpa [W.bits] using hRoVa⟩ ?_
          exact X86.sepConj_mono_right _ (X86.sepImp_intro (X86.sepConj_elim_left _ _))
      · -- `"NaN"`
        have hShl : ((x <<< 12) == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hm ((shl12_eq_zero_iff x).mp h)
        have hR : render64 x = ascii!"NaN" := by rw [hRender]; simp [hm]
        simp only [hShl, Bool.false_eq_true, ↓reduceIte]
        have hRo : ctx ⊢ X86.ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId)
            .discarded ascii!"NaN" :=
          X86.Entails.trans hStrs (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (ro_nan_loaded pl)))
        refine X86.Entails.trans (X86.sepConj_mono_left _ hRo) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.assert_pure_left (X86.ptsTo_va_bound (by decide : ascii!"NaN" ≠ [])))) ?_
        rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hRoVa => ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ Dfrac.discarded)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf0)
        rw [hR]
        refine X86.pure_sepConj_intro_left ⟨hLen, by decide, by decide, by simpa [W.bits] using hRoVa⟩ ?_
        exact X86.sepConj_mono_right _ (X86.sepImp_intro (X86.sepConj_elim_left _ _))
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

set_option maxRecDepth 16384 in
/-- Whole-atom ProofLib V5 correctness proof for `format64Atom`. -/
theorem format64_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (x : BitVec 64) (buf0 : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom pl)
    (hDigit : ctx ⊢ RODataAtomLoaded digitTableAtom pl)
    (hPow5 : ctx ⊢ RODataAtomLoaded pow5SplitAtom pl)
    (hInvPow5 : ctx ⊢ RODataAtomLoaded invPow5SplitAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded
      (AsmCore.leBytes64 (pl.symAddr "memmove")))
    (hMemmove : ∀ buf bs dstOff srcOff,
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveFnSpec buf bs dstOff srcOff tls))
    (hWm : ∀ buf bs d off,
      FnSpecAt runCfg (pl.atomAddr rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom.id)
        ctx (writeMantissaLongFnSpec buf bs d off tls)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom.id) ctx
      (format64FnSpec x buf0 tls) := by
  have hLinked := Format64.f64Linked hCode hNoExt hMemmoveDef hMemmoveGot hMemmove hWm
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysvFloat1Cc fun args => ?_
  dsimp only [format64Spec]; split
  · rename_i p v
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (⌜v.truncate 64 = x ∧ fpFormat64.isNaNRaw x.toNat = false ∧
        fpFormat64.isInfRaw x.toNat = false ∧ buf0.length = ryuBufferBytes ∧
        p.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗ X86.ptsTo p .full buf0)) ⊢
      (⌜v.truncate 64 = x ∧ fpFormat64.isNaNRaw x.toNat = false ∧
        fpFormat64.isInfRaw x.toNat = false ∧ buf0.length = ryuBufferBytes ∧
        p.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗ (ctx ∗ X86.ptsTo p .full buf0))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hv, hNan, hInf, hLen, hWrap⟩ => ?_
    have hPost0 : (format64Spec x buf0).post [.int .w64 p, .v128 v] =
      (fun rets => match rets with
        | [.int .w64 rlen] =>
          ∃ₛ buf1 : List (BitVec 8),
            ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = (render64 x).length ∧
             rlen.toNat ≤ ryuMaxF64Len ∧ buf1.take rlen.toNat = render64 x⌝ ∗
            X86.ptsTo p .full buf1
        | _ => ⌜False⌝) := by
      funext rets
      rcases rets with _ | ⟨r0, rs⟩
      · rfl
      · cases r0 with
        | int w _ => cases w <;> cases rs <;> rfl
        | _ => cases rs <;> rfl
    refine (congrArg (fun Q => (ctx ∗ X86.ptsTo p .full buf0) ⊢
      wpProgCall x86V4Arch .erased Format64.f64Prog (Format64.f64Env pl ctx tls).toV4
        (Format64.f64Env pl ctx tls).callCfg (fun o _ => runCfg.onExit o) 0 ccSysvFloat1
        [.int .w64 p, .v128 v] Q) hPost0).mpr ?_
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    change ((ctx ∗ X86.ptsTo p .full buf0) ∗ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp)) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ (ctx ∗ X86.ptsTo p .full buf0 ∗ X86.ptsToUninit (ab 0) 24))) ?_
    refine X86.pure_sepConj_elim_left fun hAllocaBound => ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (Format64.f64Ro_of_atoms hInvPow5 hPow5 hDigit)) ?_
    change _ ⊢ wpFnTerm (Format64.f64Arch runCfg pl ctx tls) .erased
      (Format64.f64Env pl ctx tls).toV4 (Format64.f64Env pl ctx tls).callCfg
      Format64.f64Fn ab (Format64.f64Post x p ab) (Format64.f64Post x p ab)
      (fun o _ => runCfg.onExit o) [.int .w64 p, .v128 v]
    have hTrunc : BitVec.truncate W.w64.bits (BitVec.truncate 64 v) = x := by
      simpa [W.bits] using hv
    have hSign : ∀ (sign : Bool) (bufS : List (BitVec 8)),
        sign = decide (x.toNat / 2 ^ 63 ≠ 0) →
        bufS.length = ryuBufferBytes →
        bufS.take sign.toNat = Format64Pretty.signBytes sign →
        bufS = AtomSep.Pure.writeSlice buf0 0 (Format64Pretty.signBytes sign) →
        (Format64.f64Ro pl ∗ X86.ptsTo p .full bufS ∗ X86.ptsToUninit (ab 0) 24) ⊢
          Format64.f64Wp runCfg pl ctx tls x p ab 3
            [.int .w64 (BitVec.ofNat 64 (x.toNat % 2 ^ 52)),
             .int .w64 (BitVec.ofNat 64 (x.toNat / 2 ^ 52 % 2 ^ 11)),
             .int .w64 x, .int .w64 0xfffffffffffff#64, .int .w64 p,
             .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
      intro sign bufS hSignDef hBufSLen hBufSTake hBufSEq
      unfold Format64.f64Wp
      prog_steps; norm_l2
      let mant : Nat := x.toNat % 2 ^ 52
      let exp : Nat := x.toNat / 2 ^ 52 % 2 ^ 11
      change _ ⊢ if
          (BitVec.truncate 8 (if (BitVec.ofNat 64 mant &&& BitVec.ofNat 64 mant == 0#64) = true then 1#64 else 0#64) &&&
            BitVec.truncate 8 (if (BitVec.truncate 32 (BitVec.ofNat 64 exp) &&& BitVec.truncate 32 (BitVec.ofNat 64 exp) == 0#32) = true then 1#64 else 0#64) == 0#8) = true then
        Format64.f64Wp runCfg pl ctx tls x p ab 5
          [.int .w64 (BitVec.ofNat 64 mant), .int .w64 (BitVec.ofNat 64 exp),
           .int .w64 0xfffffffffffff#64, .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)]
      else
        Format64.f64Wp runCfg pl ctx tls x p ab 4
          [.int .w64 x, .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)]
      have hMantLt : mant < 2 ^ 52 := Nat.mod_lt _ (by decide)
      have hExpLt : exp < 2047 := by
        obtain ⟨hNaN', hInf'⟩ := isNaN_isInf_64 x
        rw [hNaN'] at hNan; rw [hInf'] at hInf
        have hexp2048 : exp < 2048 := Nat.mod_lt _ (by decide)
        by_cases h2047 : exp = 2047
        · by_cases hm0 : mant = 0
          · simp [h2047, hm0, exp, mant] at hInf
          · simp [h2047, hm0, exp, mant] at hNan
        · omega
      have hMantZero : ((BitVec.ofNat 64 mant &&& BitVec.ofNat 64 mant) == 0#64) = decide (mant = 0) := by
        simp only [BitVec.and_self]
        by_cases hm : mant = 0
        · simp [hm]
        · simp only [hm, decide_false, Bool.eq_false_iff]
          intro heq
          have hto := congrArg BitVec.toNat (eq_of_beq heq)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mant < 2 ^ 64)] at hto
          exact hm hto
      have hExpZero : ((BitVec.truncate 32 (BitVec.ofNat 64 exp) &&&
          BitVec.truncate 32 (BitVec.ofNat 64 exp)) == 0#32) = decide (exp = 0) := by
        simp only [BitVec.and_self, BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
        by_cases he : exp = 0
        · simp [he]
        · simp only [he, decide_false, Bool.eq_false_iff]
          intro heq
          have hto := congrArg BitVec.toNat (eq_of_beq heq)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : exp < 2 ^ 32)] at hto
          exact he hto
      rw [hMantZero, hExpZero]
      by_cases hZero : mant = 0 ∧ exp = 0
      · -- Zero fast-path (`blk 4`): write `"0.0"` and return `sign + 3`
        rcases hZero with ⟨hm0, he0⟩
        simp only [hm0, he0, decide_true, ↓reduceIte]
        have hCondF : ((BitVec.truncate 8 1#64 &&& BitVec.truncate 8 1#64) == 0#8) = false := by decide
        rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold Format64.f64Wp; prog_steps
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo p .full bufS ∗ (Format64.f64Ro pl ∗ X86.ptsToUninit (ab 0) 24))) ?_
        have hOff2 : p + BitVec.ofNat 64 sign.toNat + 2#64 = p + BitVec.ofNat 64 (sign.toNat + 2) := by
          rw [BitVec.add_assoc, BitVec.ofNat_add]
        refine Format64.f64_store_writeSlice (off := sign.toNat + 2) (src := [0x30#8])
          (by simp only [envGet]; norm_l2; exact hOff2) (by rfl) (by rw [hBufSLen]; cases sign <;> decide) ?_
        prog_steps
        have hLen1 : (AtomSep.Pure.writeSlice bufS (sign.toNat + 2) [0x30#8]).length = ryuBufferBytes := by
          rw [AtomSep.Pure.writeSlice_length (by rw [hBufSLen]; cases sign <;> decide), hBufSLen]
        refine Format64.f64_store_writeSlice (off := sign.toNat) (src := [0x30#8, 0x2e#8])
          (by simp [envGet]) (by simp only [envGet]; norm_l2; decide) (by rw [hLen1]; cases sign <;> decide) ?_
        prog_steps; norm_l2
        let buf1 := AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice bufS (sign.toNat + 2) [0x30#8]) sign.toNat [0x30#8, 0x2e#8]
        have hLen2 : buf1.length = ryuBufferBytes := by
          rw [AtomSep.Pure.writeSlice_length (by rw [hLen1]; cases sign <;> decide), hLen1]
        have hBuf1Eq : buf1 = AtomSep.Pure.writeSlice bufS sign.toNat ascii!"0.0" := by
          apply List.ext_getElem
          · rw [hLen2, AtomSep.Pure.writeSlice_length (by rw [hBufSLen]; cases sign <;> decide), hBufSLen]
          · intro j hj1 hj2
            have hGet := Format64Pretty.getD_writeSlice (AtomSep.Pure.writeSlice bufS (sign.toNat + 2) [0x30#8])
              [0x30#8, 0x2e#8] sign.toNat j 0#8 (by rw [hLen1]; cases sign <;> decide)
            have hGet2 := Format64Pretty.getD_writeSlice bufS [0x30#8] (sign.toNat + 2) j 0#8
              (by rw [hBufSLen]; cases sign <;> decide)
            have hGet3 := Format64Pretty.getD_writeSlice bufS ascii!"0.0" sign.toNat j 0#8
              (by rw [hBufSLen]; cases sign <;> decide)
            have hLHS : buf1[j] = buf1.getD j 0#8 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
            have hRHS : (AtomSep.Pure.writeSlice bufS sign.toNat ascii!"0.0")[j] =
                (AtomSep.Pure.writeSlice bufS sign.toNat ascii!"0.0").getD j 0#8 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
            rw [hLHS, hRHS]; dsimp only [buf1]
            rw [hGet, hGet2, hGet3]
            by_cases h0 : j = sign.toNat
            · subst h0; simp
            · by_cases h1 : j = sign.toNat + 1
              · subst h1; simp
              · by_cases h2 : j = sign.toNat + 2
                · subst h2; simp
                · have hc1 : ¬(sign.toNat ≤ j ∧ j < sign.toNat + 2) := by omega
                  have hc2 : ¬(sign.toNat + 2 ≤ j ∧ j < sign.toNat + 2 + 1) := by omega
                  have hc3 : ¬(sign.toNat ≤ j ∧ j < sign.toNat + 3) := by omega
                  simp [hc1, hc2, hc3]
        have hRenderZ : render64 x = Format64Pretty.signBytes sign ++ ascii!"0.0" := by
          unfold render64 renderFloat ryuFormat64
          have hIsZ : fpFormat64.isZeroRaw x.toNat = true := by
            unfold FpFormat.isZeroRaw; rw [unpackRaw64_eq]; simp [hm0, he0, mant, exp]
          rw [unpackRaw64_eq, hNan, hInf, hIsZ, ← hSignDef]
          cases sign <;> rfl
        have hShr63 : (x >>> ((BitVec.ofNat 64 (63#8).toNat).toNat % 64)) + 3#64 =
            BitVec.ofNat 64 (sign.toNat + 3) := by
          have hx := x.isLt
          have hS : x.toNat / 2 ^ 63 = sign.toNat := by
            rw [hSignDef]; by_cases h : x.toNat / 2 ^ 63 = 0 <;> simp [h] <;> omega
          apply BitVec.eq_of_toNat_eq
          rw [show (BitVec.ofNat 64 (63#8).toNat).toNat % 64 = 63 from rfl,
            BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hS,
            show (3#64).toNat = 3 from rfl, BitVec.toNat_ofNat]
        rw [hShr63]
        refine X86.Entails.trans (by sep_perm :
          (X86.ptsTo p .full buf1 ∗ (Format64.f64Ro pl ∗ X86.ptsToUninit (ab 0) 24)) ⊢
          (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsTo p .full buf1)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (Format64.f64Alloca_reclaim_uninit ab hAllocaBound)) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.sepConj_mono_right _ ?_))
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf1)
        refine X86.pure_sepConj_intro_left ⟨hLen2, ?_, ?_, ?_⟩ X86.Entails.rfl
        · rw [hRenderZ, List.length_append, Format64Pretty.signBytes_length]
          cases sign <;> decide
        · cases sign <;> decide
        · rw [show (BitVec.ofNat 64 (sign.toNat + 3)).toNat = sign.toNat + (ascii!"0.0").length by
              cases sign <;> decide,
            hBuf1Eq, Format64Pretty.take_write bufS ascii!"0.0" sign.toNat (by rw [hBufSLen]; cases sign <;> decide),
            hBufSTake, hRenderZ]
      · -- Non-zero finite float (`blk 5`)
        have hCondT : ((BitVec.truncate 8 (if decide (mant = 0) = true then 1#64 else 0#64) &&&
            BitVec.truncate 8 (if decide (exp = 0) = true then 1#64 else 0#64)) == 0#8) = true := by
          by_cases hm : mant = 0
          · have he : exp ≠ 0 := fun h => hZero ⟨hm, h⟩
            simp [hm, he]
          · simp [hm]
        rw [hCondT]; simp only [↓reduceIte]
        unfold Format64.f64Wp; prog_steps
        let m2 := d2dM2 mant exp
        have hM2Val : (if (BitVec.truncate 32 (BitVec.ofNat 64 exp) &&&
            BitVec.truncate 32 (BitVec.ofNat 64 exp) == 0#32) = true then BitVec.ofNat 64 mant
            else 0xfffffffffffff#64 + BitVec.ofNat 64 mant + 1#64) = BitVec.ofNat 64 m2 := by
          rw [hExpZero]; unfold m2 d2dM2
          by_cases he : exp = 0
          · simp [he]
          · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
        rw [hM2Val, show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl,
          show Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 m2)) = AsmCore.leBytes64 (BitVec.ofNat 64 m2) from rfl,
          show Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 sign.toNat)) = AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat) from rfl]
        norm_l2
        have hNz : mant ≠ 0 ∨ exp ≠ 0 := by omega
        obtain ⟨hm1, hm2, hmms, _⟩ := m2_bounds mant exp hMantLt hExpLt hNz
        have hZeroRaw : fpFormat64.isZeroRaw x.toNat = false := by
          unfold FpFormat.isZeroRaw; rw [unpackRaw64_eq x]
          by_cases he0 : exp = 0 <;> by_cases hm0 : mant = 0 <;> simp [mant, exp, he0, hm0] at hZero ⊢
        let mms := d2dMmShift mant exp
        let s := d2dStep3 mant exp
        have ⟨hvrLt, hvpLt, hvmLt⟩ := d2dStep3_lt64 mant exp
        have hSane : s.Sane := d2dStep3_sane mant exp hMantLt hExpLt hNz
        have ⟨hd1, hd2, hk1, hk2⟩ := d2d_bounds mant exp hMantLt hExpLt hNz
        have hRenderDk : render64 x = ryuLayout64 sign (d2dStep4 s (m2 % 2 == 0)).1 (d2dStep4 s (m2 % 2 == 0)).2 := by
          have hDkEq : d2dStep4 s (m2 % 2 == 0) = chooseDecimal64 x := by
            simpa [s, m2, mant, exp, d2d64, d2d] using
              d2d_eq_chooseDecimal64 x (by simp [hNan]) (by simp [hInf]) (by simp [hZeroRaw])
          unfold render64 renderFloat ryuLayout64
          rw [show ryuFormat64.fp = fpFormat64 from rfl, unpackRaw64_eq x, ← hSignDef,
              hNan, hInf, hZeroRaw]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show chooseDecimal fpFormat64 x.toNat = chooseDecimal64 x from rfl, ← hDkEq]
        have hCont49 : ∀ (upReg junk1 junk2 : BitVec 64) (vr removed : Nat),
            vr < 2 ^ 64 → removed < 2 ^ 30 →
            (vr + upReg.toNat % 2) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 →
            s.e10 + (removed : Int) = (d2dStep4 s (m2 % 2 == 0)).2 →
            (Format64.f64Ro pl ∗ Format64.f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
              X86.ptsTo p .full bufS) ⊢
            Format64.f64Wp runCfg pl ctx tls x p ab 49
              [.int .w64 upReg, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
               .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 vr),
               .int .w64 junk1, .int .w64 junk2, .int .w64 p,
               .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
          intro upReg junk1 junk2 vr removed _ _ hD hK
          rw [hBufSEq]
          exact Format64.pretty_correct m2 vr removed (d2dStep4 s (m2 % 2 == 0)).1 s.e10
            (d2dStep4 s (m2 % 2 == 0)).2 upReg junk1 junk2 hAllocaBound hLen hWrap
            hd1 hd2 hk1 hk2 hD hK hRenderDk
        have hCommon : s.vmTz = false → s.vrTz = false →
            (Format64.f64Ro pl ∗ Format64.f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
              X86.ptsTo p .full bufS) ⊢
            Format64.f64Wp runCfg pl ctx tls x p ab 30
              [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
               .int .w64 0xcccccccccccccccd#64, .int .w64 (BitVec.ofNat 64 s.vr),
               .int .w64 (BitVec.ofNat 64 s.vm), .int .w64 (BitVec.ofNat 64 s.vp)] :=
          fun hVmF hVrF => Format64.step4_common_correct m2 s hvrLt hvpLt hvmLt hVmF hVrF hCont49
        have hGeneral : (s.vmTz = true ∨ s.vrTz = true) →
            ∀ (vmTzReg vrTzReg : BitVec 64),
              vmTzReg.truncate 8 = BitVec.ofNat 8 s.vmTz.toNat →
              vrTzReg.truncate 8 = BitVec.ofNat 8 s.vrTz.toNat →
              (Format64.f64Ro pl ∗ Format64.f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
                X86.ptsTo p .full bufS) ⊢
              Format64.f64Wp runCfg pl ctx tls x p ab 32
                [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
                 .int .w64 0xcccccccccccccccd#64, .int .w64 (BitVec.ofNat 64 s.vr),
                 .int .w64 vmTzReg, .int .w64 (BitVec.ofNat 64 s.vm),
                 .int .w64 (BitVec.ofNat 64 s.vp), .int .w64 vrTzReg] :=
          fun hGen vmR vrR hVmR hVrR =>
            Format64.step4_general_correct m2 s vmR vrR hvrLt hvpLt hvmLt hGen hSane hVmR hVrR hCont49
        refine X86.Entails.trans (by unfold Format64.f64Stack3; sep_perm :
          _ ⊢ (Format64.f64Ro pl ∗ Format64.f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
            X86.ptsTo p .full bufS)) ?_
        rw [e2_bv_eq exp hExpLt _ _ (by decide) (by decide), mmShift_bv_eq mant exp hMantLt hExpLt]
        have hShl2 : BitVec.ofNat 64 m2 <<< 2 = BitVec.ofNat 64 (4 * m2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          omega
        have hZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 8 mms) = BitVec.ofNat 64 mms := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hZ32 : BitVec.zeroExtend 32 (BitVec.ofNat 8 mms) = BitVec.ofNat 32 mms := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hexB : 1 ≤ exOf exp ∧ exOf exp < 2047 := by unfold exOf; split <;> omega
        have hSlt0 : (BitVec.ofInt 32 ((exOf exp : Int) - 1077)).slt 0#32 = decide (exOf exp < 1077) := by
          simp only [BitVec.slt, BitVec.toInt_ofInt,
            Format64Pretty.t_bmod32 ((exOf exp : Int) - 1077) (by omega) (by omega),
            show (0#32).toInt = 0 from rfl]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        rw [hShl2, hZ64, hZ32, hSlt0]
        by_cases hNegE2 : exOf exp < 1077
        · simp only [hNegE2, decide_true, ↓reduceIte]
          have hStep3Eq : s = d2dStep3Neg (1077 - exOf exp) m2 mms (m2 % 2 == 0) := by
            show d2dStep3 mant exp = _; rw [d2dStep3_eq]
            simp only [show ¬(1077 ≤ exOf exp) by omega, ↓reduceIte]; rfl
          rw [show (exOf exp : Int) - 1077 = -((1077 - exOf exp : Nat) : Int) by omega]
          exact Format64.step3_neg_correct (1077 - exOf exp) m2 mms (by omega) (by omega) hm1 hm2 hmms
            (by rw [← hStep3Eq]; exact hCommon) (by rw [← hStep3Eq]; exact hGeneral)
        · simp only [hNegE2, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStep3Eq : s = d2dStep3Pos (exOf exp - 1077) m2 mms (m2 % 2 == 0) := by
            show d2dStep3 mant exp = _; rw [d2dStep3_eq]
            simp only [show 1077 ≤ exOf exp by omega, ↓reduceIte]; rfl
          have hZPos : BitVec.zeroExtend 64 (BitVec.ofInt 32 ((exOf exp : Int) - 1077)) =
              BitVec.ofNat 64 (exOf exp - 1077) := by
            rw [show (exOf exp : Int) - 1077 = ((exOf exp - 1077 : Nat) : Int) by omega,
                show BitVec.ofInt 32 ((exOf exp - 1077 : Nat) : Int) = BitVec.ofNat 32 (exOf exp - 1077) from rfl]
            apply BitVec.eq_of_toNat_eq; simp; omega
          rw [hZPos]
          exact Format64.step3_pos_correct (exOf exp - 1077) m2 mms (by omega) hm1 hm2 hmms
            (by rw [← hStep3Eq]; exact hCommon) (by rw [← hStep3Eq]; exact hGeneral)
    prog_steps
    rw [hTrunc]
    have hMantEq : x &&& 0xfffffffffffff#64 = BitVec.ofNat 64 (x.toNat % 2 ^ 52) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 52 < 2 ^ 64)]
    have hExpEq : BitVec.zeroExtend 64 ((x >>> 52).truncate 32 &&& 0x7ff#32) =
        BitVec.ofNat 64 (x.toNat / 2 ^ 52 % 2 ^ 11) := by
      have hx := x.isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, show (0x7ff#32).toNat = 2 ^ 11 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
      have hlt : x.toNat / 2 ^ 52 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : x.toNat / 2 ^ 52 % 2 ^ 11 < 2 ^ 64)]
    split
    · -- `x < 0`: write `'-'` at `p + 0`, `signIdx = 1`
      rename_i hNeg
      have hs1 : x.toNat / 2 ^ 63 = 1 := (slt_zero_iff_sign x).mp hNeg
      prog_steps
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo p .full buf0 ∗ (Format64.f64Ro pl ∗ X86.ptsToUninit (ab 0) 24))) ?_
      refine Format64.f64_store_writeSlice (off := 0) (src := [0x2d#8])
        (by simp [envGet]) (by rfl) (by rw [hLen]; decide) ?_
      prog_finish_block; norm_l2
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (Format64.f64Ro pl ∗ X86.ptsTo p .full (AtomSep.Pure.writeSlice buf0 0 [0x2d#8]) ∗
          X86.ptsToUninit (ab 0) 24)) ?_
      have hShr : (BitVec.ofNat 64 (52#8).toNat).toNat % 64 = 52 := rfl
      rw [hShr, hMantEq, hExpEq]
      exact hSign true (AtomSep.Pure.writeSlice buf0 0 [0x2d#8])
        (by simp [hs1])
        (by rw [AtomSep.Pure.writeSlice_length (by rw [hLen]; decide), hLen])
        (by rw [show (true).toNat = 0 + ([0x2d#8] : List (BitVec 8)).length from rfl,
            Format64Pretty.take_write buf0 [0x2d#8] 0 (by rw [hLen]; decide)]; rfl)
        rfl
    · -- `x ≥ 0`: `signIdx = 0`
      rename_i hPos
      have hx := x.isLt
      have hs0 : x.toNat / 2 ^ 63 = 0 := by
        have hne : x.toNat / 2 ^ 63 ≠ 1 := fun h => hPos ((slt_zero_iff_sign x).mpr h)
        omega
      prog_steps_block; norm_l2
      have hShr : (BitVec.ofNat 64 (52#8).toNat).toNat % 64 = 52 := rfl
      rw [hShr, hMantEq, hExpEq]
      exact hSign false buf0 (by simp [hs0]) hLen rfl
        (by unfold AtomSep.Pure.writeSlice; simp [Format64Pretty.signBytes])
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Ryu.X86
