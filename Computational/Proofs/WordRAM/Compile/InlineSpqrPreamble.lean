/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
meta import Lean

/-!
# Inline SPQR message preamble parser (`spqrParsePreamble`, lane L1e)

Untrusted. Macro-free inline entry for `spqrParsePreamble`
(`B 32 → .opt (.prod U8 (.prod U64 (.prod U32 (B 32))))`, `cost = 4`), at `64 ≤ w`.
Proved in one pass via `SpqrAssemble` (`detTAt_csym*`) and `DetTAt`/`DetTB`,
delivering both `atomicSpqrPreambleTbl_OK` and `atomicSpqrPreambleTbl_OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !isArithProp ty then continue
      if !(← Lean.Meta.isProp ty) then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN MsgPreamble decodeVarintLoop decode_varint msg_preamble msgPreamble)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP wideSum_of_smallP GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5
  rdCode rdCode_length copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem encode_bv_length wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB encode_bytes_dB and_one_of_testBit)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length encode_eq_fl fl_append fl_drop SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 DetTAt DetTB
  detTAt_intro detTB_toDetB detTB_toBlockExitsTouched detTAt_done detTAt_reidx
  detTAt_step_detBT4 detTAt_step_detBT4_end detTAt_step_detBT4Ex detTAt_step_detTB
  detTAt_step_detTB_end detTAt_rawIte_true detTAt_rawIte_false detTAt_rawIte_true_seq
  detTAt_rawIte_false_seq detTAt_while rdCode_detBT4 seg_loop_detBT4 csym_reg_keep
  detTAt_csym detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisperFinOpt whisperFinOpt_length whisperFinOpt_detBT4)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched InlineOp.OKT InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure LEB128 model & `msgPreamble` characterization -/

@[expose] def pmaskAt (i : Nat) : Nat := let is9 := 1 - (57 - 7 * i); (1 <<< (7 - 6 * is9)) - 1

@[expose] def vStep (i : Nat) (sl : List (BitVec 8)) (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (out, used, act, ok) := st
  let pres := if used < sl.length then 1 else 0
  let b := (sl.getD used 0#8).toNat
  let step := act * pres; let cont := b >>> 7; let doneNow := step * (1 - cont)
  (out ||| (((b &&& pmaskAt i) * step) <<< (7 * i)), used + step, step * cont, ok + doneNow)

@[expose] def vIter : Nat → Nat → List (BitVec 8) → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, _, _, st => st
  | k + 1, i, sl, st => vIter k (i + 1) sl (vStep i sl st)

private theorem pmaskAt_lt_nine {i : Nat} (hi : i < 9) : pmaskAt i = 127 := by
  unfold pmaskAt; rw [show 1 - (57 - 7 * i) = 0 by pm_omega]; decide

private theorem chunk_lt_pow64 {i b step : Nat} (hi : i < 10) (hstep : step ≤ 1) :
    ((b &&& pmaskAt i) * step) <<< (7 * i) < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have mul_and (m : Nat) : (b &&& m) * step ≤ m :=
    le_trans (Nat.mul_le_mul_left _ hstep) (by rw [Nat.mul_one]; exact Nat.and_le_right)
  by_cases hi9 : i < 9
  · rw [pmaskAt_lt_nine hi9]
    exact lt_of_le_of_lt (Nat.mul_le_mul (mul_and 127) (Nat.pow_le_pow_right (by norm_num) (by pm_omega : 7 * i ≤ 56))) (by norm_num)
  · obtain rfl : i = 9 := by pm_omega
    rw [show pmaskAt 9 = 1 by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (mul_and 1)) (by norm_num)

private theorem vStep_bounds {i : Nat} (hi : i < 10) (sl : List (BitVec 8))
    {out used act ok : Nat} (hout : out < 2 ^ 64) (hused : used ≤ sl.length) (hao : act + ok ≤ 1) :
    let st' := vStep i sl (out, used, act, ok)
    st'.1 < 2 ^ 64 ∧ st'.2.1 ≤ sl.length ∧ st'.2.2.1 + st'.2.2.2 ≤ 1 := by
  dsimp only [vStep]
  have hstep : act * (if used < sl.length then 1 else 0) ≤ 1 := by split_ifs <;> pm_omega
  have hb := (sl.getD used 0#8).isLt
  have hcont : (sl.getD used 0#8).toNat >>> 7 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  refine ⟨Nat.or_lt_two_pow hout (chunk_lt_pow64 hi hstep), by split_ifs <;> pm_omega, ?_⟩
  rcases (show act = 0 ∨ act = 1 by pm_omega) with rfl | rfl
  · simp; pm_omega
  · by_cases hlt : used < sl.length <;> simp [hlt] <;> pm_omega

private theorem vIter_bounds : ∀ (k i : Nat) (sl : List (BitVec 8)) (st : Nat × Nat × Nat × Nat),
    i + k ≤ 10 → st.1 < 2 ^ 64 → st.2.1 ≤ sl.length → st.2.2.1 + st.2.2.2 ≤ 1 →
    let r := vIter k i sl st; r.1 < 2 ^ 64 ∧ r.2.1 ≤ sl.length ∧ r.2.2.1 + r.2.2.2 ≤ 1
  | 0, _, _, _, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | k + 1, i, sl, ⟨_, _, _, _⟩, hik, h1, h2, h3 =>
    let hb := vStep_bounds (by pm_omega) sl h1 h2 h3
    vIter_bounds k (i + 1) sl _ (by pm_omega) hb.1 hb.2.1 hb.2.2

private theorem vIter_succ_right : ∀ (n i : Nat) (sl : List (BitVec 8)) (st : Nat × Nat × Nat × Nat),
    vIter (n + 1) i sl st = vStep (i + n) sl (vIter n i sl st)
  | 0, _, _, _ => by simp [vIter]
  | n + 1, i, sl, st => by
    rw [vIter, vIter_succ_right n (i + 1) sl (vStep i sl st), ← vIter, show i + 1 + n = i + (n + 1) by pm_omega]

private theorem vIter_inactive : ∀ (k i : Nat) (sl : List (BitVec 8)) (out used ok : Nat),
    vIter k i sl (out, used, 0, ok) = (out, used, 0, ok)
  | 0, _, _, _, _, _ => rfl
  | k + 1, i, sl, out, used, ok => by
    rw [vIter, show vStep i sl (out, used, 0, ok) = (out, used, 0, ok) by simp [vStep]]
    exact vIter_inactive k (i + 1) sl out used ok

private theorem bv_or_shift_toNat (out : BitVec 64) (b : BitVec 8) {i : Nat} (hi : i < 10) :
    (out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))).toNat =
      out.toNat ||| ((b.toNat &&& pmaskAt i) <<< (7 * i)) := by
  have hchunk : (b.toNat &&& pmaskAt i) <<< (7 * i) < 2 ^ 64 := by
    simpa using chunk_lt_pow64 (b := b.toNat) (step := 1) hi le_rfl
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht64 : t < 64
  · rw [Nat.testBit_or]; change (out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))).getLsbD t = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show out.getLsbD t = out.toNat.testBit t from rfl, Nat.testBit_shiftLeft]
    congr 1; simp only [ht64, decide_true, Bool.true_and]
    by_cases hti : t < 7 * i
    · simp [hti, show ¬ (t ≥ 7 * i) by pm_omega]
    · simp only [hti, decide_false, Bool.not_false, show t ≥ 7 * i by pm_omega, decide_true, Bool.true_and]
      set u := t - 7 * i
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, Nat.testBit_and, show decide (u < 64) = true by simp; pm_omega, Bool.true_and]
      by_cases hi9 : i < 9
      · rw [show pmaskAt i = 2 ^ 7 - 1 from pmaskAt_lt_nine hi9, Nat.testBit_two_pow_sub_one]
        by_cases hu8 : u < 8
        · have h7f : (0x7f#8).getLsbD u = decide (u < 7) := by interval_cases u <;> decide
          rw [h7f]; rfl
        · simp [BitVec.getLsbD_of_ge b u (by pm_omega), show ¬ u < 7 by pm_omega]
      · obtain rfl : i = 9 := by pm_omega
        rw [show u = 0 by pm_omega, show pmaskAt 9 = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp only [show 0 < 1 by decide, decide_true, Bool.and_true, show (0x7f#8).getLsbD 0 = true by decide]; rfl
  · have hpow : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by pm_omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.or_lt_two_pow out.isLt hchunk) hpow)]

private theorem bv8_high_zero_iff (b : BitVec 8) : (b &&& 0x80#8 = 0#8) ↔ b.toNat >>> 7 = 0 := by
  have hlt := b.isLt
  have hsh : b.toNat >>> 7 = 0 ∨ b.toNat >>> 7 = 1 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  rw [← BitVec.toNat_inj, BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
  have h128 : ∀ i, i ≠ 7 → Nat.testBit 128 i = false := fun i hi => by
    by_cases h8 : i < 8
    · interval_cases i <;> first | contradiction | decide
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by pm_omega)))
  rcases hsh with h0 | h1
  · have htb : b.toNat.testBit 7 = false := by simp [Nat.testBit, h0]
    have heq : b.toNat &&& 128 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i = 7
      · subst hi; simp [htb]
      · simp [h128 i hi]
    simp [heq, h0]
  · have htb : b.toNat.testBit 7 = true := by simp [Nat.testBit, h1]
    have hne : b.toNat &&& 128 ≠ 0 := fun hz => by
      have := congrArg (fun x => x.testBit 7) hz
      simp [Nat.testBit_and, htb, show Nat.testBit 128 7 = true by decide] at this
    simp [hne, h1]

private theorem vIter_active : ∀ (k i : Nat), i + k = 10 → 1 ≤ k →
    ∀ (sl : List (BitVec 8)) (out : BitVec 64) (used : Nat), used ≤ sl.length →
    match decodeVarintLoop i out (sl.drop used) with
    | some (res, rem) => ∃ c, used + c ≤ sl.length ∧ sl.drop (used + c) = rem ∧
        vIter k i sl (out.toNat, used, 1, 0) = (res.toNat, used + c, 0, 1)
    | none => (vIter k i sl (out.toNat, used, 1, 0)).2.2.2 = 0
  | 0, _, _, hk, _, _, _, _ => absurd hk (by pm_omega)
  | k' + 1, i, hik, _, sl, out, used, hused => by
    by_cases hlt : used < sl.length
    · rw [List.drop_eq_getElem_cons hlt]; set b := sl[used]
      let out' : BitVec 64 := out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
      have hout' : out'.toNat = out.toNat ||| ((b.toNat &&& pmaskAt i) <<< (7 * i)) := bv_or_shift_toNat out b (by pm_omega)
      simp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN]
      by_cases hterm : b &&& 0x80#8 = 0#8
      · have hcont0 : b.toNat >>> 7 = 0 := (bv8_high_zero_iff b).mp hterm
        simp only [hterm, ↓reduceIte]
        have hs : vStep i sl (out.toNat, used, 1, 0) = (out'.toNat, used + 1, 0, 1) := by
          dsimp only [b] at hcont0 hout'; simp [vStep, hlt, hcont0, hout']
        exact ⟨1, by pm_omega, rfl, by rw [vIter, hs, vIter_inactive]⟩
      · have hb256 := b.isLt; have hne : b.toNat >>> 7 ≠ 0 := fun h0 => hterm ((bv8_high_zero_iff b).mpr h0)
        have hcont1 : b.toNat >>> 7 = 1 := by rw [Nat.shiftRight_eq_div_pow] at hne ⊢; pm_omega
        have hs : vStep i sl (out.toNat, used, 1, 0) = (out'.toNat, used + 1, 1, 0) := by
          dsimp only [b] at hcont1 hout'; simp [vStep, hlt, hcont1, hout']
        simp only [hterm, ↓reduceIte]
        by_cases hk0 : k' = 0
        · subst hk0; simp only [show i + 1 = 10 by pm_omega, ↓reduceIte]; rw [vIter, hs, vIter]
        · simp only [show i + 1 ≠ 10 by pm_omega, ↓reduceIte]; rw [vIter, hs]
          have ih := vIter_active k' (i + 1) (by pm_omega) (by pm_omega) sl out' (used + 1) (by pm_omega)
          cases hdec : decodeVarintLoop (i + 1) out' (sl.drop (used + 1)) with
          | none => rwa [hdec] at ih
          | some p =>
            rcases p with ⟨res, rem⟩; rw [hdec] at ih; obtain ⟨c, hc1, hc2, hc3⟩ := ih
            exact ⟨1 + c, by pm_omega, by rwa [show used + (1 + c) = used + 1 + c by pm_omega],
              by rwa [show used + (1 + c) = used + 1 + c by pm_omega]⟩
    · obtain rfl : used = sl.length := by pm_omega
      rw [List.drop_length]; simp only [decodeVarintLoop]
      rw [vIter, show vStep i sl (out.toNat, sl.length, 1, 0) = (out.toNat, sl.length, 0, 0) by simp [vStep], vIter_inactive]

private theorem decodeVarintLoop_suffix : ∀ (i : Nat) (out : BitVec 64) (sl : List (BitVec 8)) {res : BitVec 64} {rem : List (BitVec 8)},
    decodeVarintLoop i out sl = some (res, rem) → rem.length ≤ sl.length
  | _, _, [], _, _, h => by simp [decodeVarintLoop] at h
  | i, out, _ :: rest, res, rem, h => by
    simp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN] at h; split at h
    · cases h; simp
    · by_cases hi10 : i + 1 = 10
      · simp [hi10] at h
      · simp only [hi10, ↓reduceIte] at h; exact le_trans (decodeVarintLoop_suffix (i + 1) _ rest h) (by simp)

private theorem encode_drop_at (msg : List (BitVec 8)) (p : Nat) (hp : p ≤ msg.length) :
    (BitCodec.encode msg).drop (9 * p) = BitCodec.encode (msg.drop p) := by
  conv_lhs => rw [← List.take_append_drop p msg, encode_eq_fl, fl_append, List.append_assoc, ← encode_eq_fl]
  rw [← (show (fl (msg.take p)).length = 9 * p by rw [fl_length, List.length_take, Nat.min_eq_left hp]), List.drop_left]

private theorem word0_ver {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat) (v : BitVec 8)
    (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (v :: rest)).length = BitCodec.encode (v :: rest)) :
    (m0 a &&& 511) >>> 1 = v.toNat := by
  have hsb := (unpackWords_eq_iff_sb (by pm_omega) m0 a (BitCodec.encode (v :: rest))).mp hunp
  have hand : m0 a &&& 511 = 1 + 2 * v.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi9 : i < 9
    · simp only [hi9, decide_true, Bool.and_true]
      have hbit := hsb i (by rw [enc_len]; simp; pm_omega); unfold sb at hbit
      rw [Nat.div_eq_of_lt (by pm_omega : i < w), Nat.mod_eq_of_lt (by pm_omega : i < w), Nat.add_zero] at hbit; rw [hbit]
      cases i with
      | zero => simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList, Nat.testBit_zero]
      | succ k =>
        rw [Nat.testBit_succ, show (1 + 2 * v.toNat) / 2 = v.toNat by pm_omega]
        change (BitCodec.encode v ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; pm_omega) = v.toNat.testBit k
        rw [List.getElem_append_left (by rw [encode_bv_length]; pm_omega)]; simp only [BitCodec.encode]
        have hk8 : k < 8 := by pm_omega
        interval_cases k <;> simp [BitVec.getElem_eq_testBit_toNat]
    · simp only [hi9, decide_false, Bool.and_false]
      have hv := v.isLt; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 9 ≤ i by pm_omega)
      exact (Nat.testBit_lt_two_pow (by pm_omega)).symm
  rw [hand, Nat.shiftRight_eq_div_pow]; pm_omega

private theorem msgPreamble_rem_le (msg : List (BitVec 8)) {pr : MsgPreamble}
    (hok : msgPreamble msg = .ok pr) : pr.remaining.length ≤ msg.length := by
  cases msg with
  | nil => simp only [msgPreamble, msg_preamble, Except.ok.injEq] at hok; subst hok; simp
  | cons v rest =>
    simp only [msgPreamble, msg_preamble, decode_varint, Bind.bind, Except.bind] at hok
    rcases h1 : decodeVarintLoop 0 0#64 rest with _ | ⟨ep, r1⟩
    · simp [h1] at hok
    · rw [h1] at hok; dsimp only at hok; have := decodeVarintLoop_suffix 0 0#64 rest h1
      split_ifs at hok
      rcases h2 : decodeVarintLoop 0 0#64 r1 with _ | ⟨idx64, r2⟩
      · simp [h2] at hok
      · rw [h2] at hok; dsimp only at hok; have := decodeVarintLoop_suffix 0 0#64 r1 h2
        split_ifs at hok; cases hok; simp; pm_omega

/-! ## 2. Machine code (`274` instructions, `0` wide bits) -/

@[expose] def spqrExtra (n : Nat) : Nat := 38 * n + 1350

@[expose] def spqrPrologue (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 u5, .load xA xA, .load u2 xA,
   .bin .add xA xA u5, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u3 u5 xMask,
   .bin .sub xMask u3 u5, .bin .add xMask u3 xMask, .const xB 9, .bin .shiftLeft xB u5 xB,
   .bin .sub xB xB u5, .const u3 1]

@[expose] def verAndInit1 : List (RAMInstr numRegs) :=
  [.load u4 xA, .bin .and u4 u4 xB, .const u5 1, .bin .shiftRight u4 u4 u5, .bin .add u1 regHp u5,
   .store u1 u4, .const xD 0, .const xP 0, .const xS 9, .const u5 7, .const xE 10, .bin .mul xE xE u5, .const xF 2]

@[expose] def vfixA : List (RAMInstr numRegs) :=
  [.const u1 1, .const u5 7, .bin .and u2 u3 u1, .bin .shiftRight u3 u3 u1, .bin .shiftRight u4 xF u1,
   .bin .and xF xF u1, .bin .mul u2 u4 u2, .bin .shiftRight u4 u3 u5, .bin .sub u5 u1 u4,
   .bin .mul u5 u2 u5, .bin .add xF xF u5, .bin .mul u4 u2 u4, .bin .add u4 u4 u4, .bin .add xF xF u4]

@[expose] def vfixB : List (RAMInstr numRegs) :=
  [.const u4 8, .const u5 7, .bin .mul u4 u4 u5, .bin .add u4 u4 u1, .bin .sub u4 u4 xP,
   .bin .sub u4 u1 u4, .const u5 6, .bin .mul u4 u5 u4, .const u5 7, .bin .sub u4 u5 u4,
   .bin .shiftLeft u4 u1 u4, .bin .sub u4 u4 u1, .bin .and u3 u3 u4, .bin .mul u3 u3 u2,
   .bin .shiftLeft u3 u3 xP, .bin .or xD xD u3, .const u4 9, .bin .mul u2 u4 u2, .bin .add xS xS u2, .bin .add xP xP u5]

@[expose] def vbodyCode : List (RAMInstr numRegs) := rdCode ++ (vfixA ++ vfixB)
@[expose] def spqrVarLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xP xE) (oL + 55) :: vbodyCode ++ [.jump oL]

@[expose] def betweenPasses : List (RAMInstr numRegs) :=
  [.const u5 3, .bin .add u1 regHp u5, .store u1 xD, .const u5 1, .bin .and u2 xF u5, .bin .sub u3 u5 xD,
   .bin .sub u3 u5 u3, .bin .mul xF u2 u3, .bin .add xF xF xF, .const xD 0, .const xP 0]

@[expose] def checkPass2 : List (RAMInstr numRegs) :=
  [.const u5 5, .bin .add u1 regHp u5, .store u1 xD, .const u4 1, .bin .and u2 xF u4, .const u5 4,
   .const u3 8, .bin .mul u5 u5 u3, .bin .shiftRight u3 xD u5, .bin .sub u3 u4 u3, .bin .mul u3 u2 u3]

@[expose] def spqrParseNonEmpty (oNE : Nat) : List (RAMInstr numRegs) :=
  verAndInit1 ++ (spqrVarLoop (oNE + 13) ++ (betweenPasses ++ (spqrVarLoop (oNE + 79) ++ checkPass2)))

@[expose] def emptyPrep : List (RAMInstr numRegs) :=
  [.const u4 0, .const u5 1, .bin .add u1 regHp u5, .store u1 u4, .const u5 3, .bin .add u1 regHp u5,
   .store u1 u4, .const u5 5, .bin .add u1 regHp u5, .store u1 u4, .const xS 0, .const u3 1, .const u4 1]

@[expose] def spqrInvalidArm (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .const u2 0, .store u1 u2]

@[expose] def validHeadersA : List (RAMInstr numRegs) :=
  [.const u2 8, .store regHp u2, .bin .mul u3 u2 u2, .const u5 2, .bin .add u1 regHp u5, .store u1 u3,
   .const u5 4, .bin .mul u3 u5 u2, .bin .add u1 regHp u5, .store u1 u3, .const u5 6, .bin .add u4 regHp u5,
   .store u4 u1, .const u5 13, .bin .add u3 regHp u5, .const u5 7, .bin .add u1 regHp u5, .store u1 u3,
   .bin .add u1 regHp u2, .const u5 2, .bin .add u3 regHp u5, .store u1 u3]

@[expose] def validHeadersB : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add u2 regHp u5, .store u2 u4, .const u5 10, .bin .add u4 regHp u5, .store u4 regHp,
   .const u5 11, .bin .add u2 regHp u5, .store u2 u1, .const u5 12, .bin .add xF regHp u5, .store xF u4,
   .const u5 1, .bin .add regHp xF u5, .bin .sub u2 xA u5, .load u2 u2, .bin .sub u3 u2 xS, .store regHp u3,
   .bin .sub xE u2 u5, .bin .add xD regHp u5, .const xP 0, .store xD xP]

@[expose] def spqrValidTail (dst oValid : Nat) : List (RAMInstr numRegs) :=
  (validHeadersA ++ validHeadersB) ++ (copyLoop (oValid + 44) ++ whisperFinOpt dst)

@[expose] def spqrInnerIte (dst oInner : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oInner + 6) :: (spqrInvalidArm dst ++ (.jump (oInner + 98) :: spqrValidTail dst (oInner + 6)))

@[expose] def spqrPreambleFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  (spqrPrologue w dst ++ (.branch (.eq u2 u3) (oF + 163) :: (spqrParseNonEmpty (oF + 17) ++ (.jump (oF + 176) :: emptyPrep)))) ++
    spqrInnerIte dst (oF + 176)

@[simp] theorem spqrPrologue_length (w dst : Nat) : (spqrPrologue w dst).length = 16 := rfl
@[simp] theorem vbodyCode_length : vbodyCode.length = 53 := by simp [vbodyCode, vfixA, vfixB]
@[simp] theorem spqrVarLoop_length (oL : Nat) : (spqrVarLoop oL).length = 55 := by simp [spqrVarLoop]
@[simp] theorem spqrParseNonEmpty_length (oNE : Nat) : (spqrParseNonEmpty oNE).length = 145 := by
  simp [spqrParseNonEmpty, verAndInit1, betweenPasses, checkPass2]
@[simp] theorem spqrValidTail_length (dst oValid : Nat) : (spqrValidTail dst oValid).length = 92 := by
  simp [spqrValidTail, validHeadersA, validHeadersB]
@[simp] theorem spqrInnerIte_length (dst oInner : Nat) : (spqrInnerIte dst oInner).length = 98 := by
  simp [spqrInnerIte, spqrInvalidArm]
@[simp] theorem spqrPreambleFin_length (w dst oF : Nat) : (spqrPreambleFin w dst oF).length = 274 := by
  simp [spqrPreambleFin, emptyPrep]

/-! ## 3. Single-pass `csym` / `DetTB` specifications -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local macro "upd_ne" : tactic =>
  `(tactic| (
    try simp (discharger := csym_dec) only [Function.update_self,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne0]
    repeat (first
      | rw [Function.update_self]
      | rw [Function.update_of_ne (by first | decide | pm_omega)])))

local macro "p_fits" hw:term:max hfit:term:max : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | with_reducible assumption
    | (apply fits_mono $hfit; unfold spqrExtra; pm_omega)
    | (apply fits_mono $hfit; pm_omega) | (apply fits_64 $hw; first | decide | pm_omega)))

local macro "p_touch" : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | pm_omega))

private structure VarInv (w fp hp a S0 : Nat) (sl : List (BitVec 8)) (m : Nat → Nat) (q0 : Nat)
    (st : Nat × Nat × Nat × Nat) (k : Nat) (c : RAMCfg numRegs) : Prop where
  hk10 : k ≤ 10
  hout : st.1 < 2 ^ 64
  hused : st.2.1 ≤ sl.length
  hao : st.2.2.1 + st.2.2.2 ≤ 1
  hq : c.queries = q0
  hm : c.data.mem = m
  hfp : c.data.regs regFp = fp
  hhp : c.data.regs regHp = hp
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hA : c.data.regs xA = a
  hE : c.data.regs xE = 70
  hB : c.data.regs xB = 511
  hxD : c.data.regs xD = st.1
  hxS : c.data.regs xS = S0 + 9 * st.2.1
  hxP : c.data.regs xP = 7 * (10 - k)
  hxF : c.data.regs xF = 2 * st.2.2.1 + st.2.2.2

private structure ProloguePost (w fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = q0
  hfp : c.data.regs regFp = fp
  hhp : c.data.regs regHp = hp
  hm : c.data.mem = m0
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 511
  hA : c.data.regs xA = x + 1
  hu1 : c.data.regs u1 = fp + dst
  hu2 : c.data.regs u2 = m0 x
  hu3 : c.data.regs u3 = 1

private structure ParsedMid (w fp hp x : Nat) (msg : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = q0
  hfp : c.data.regs regFp = fp
  hhp : c.data.regs regHp = hp
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 511
  hA : c.data.regs xA = x + 1
  hu4 : c.data.regs u4 = 1
  hlow : ∀ a, a < hp → c.data.mem a = m0 a
  hpm : match msgPreamble msg with
    | .ok pr =>
      c.data.regs u3 = 1 ∧ ∃ p0, p0 ≤ msg.length ∧ msg.drop p0 = pr.remaining ∧ c.data.regs xS = 9 * p0 ∧
        c.data.mem (hp + 1) = pr.version.toNat ∧ c.data.mem (hp + 3) = pr.epoch.toNat ∧ c.data.mem (hp + 5) = pr.index.toNat
    | .error _ => c.data.regs u3 = 0

private abbrev SpqrPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (msg : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + spqrExtra msg.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem
    (.opt (.prod (.base .u8) (.prod (.base .u64) (.prod (.base .u32) (.base (.bytes 32))))))
    ((atomicPureOps ℓ Pt).eval .spqrParsePreamble msg) (c'.data.mem (fp + dst))

private theorem spqrVarLoop_detTB (oL : Nat) (hb : BlockAt p oL (spqrVarLoop oL))
    (fp hp a S0 B : Nat) (sl : List (BitVec 8)) (m : Nat → Nat) (q0 act0 : Nat) (hw : 64 ≤ w)
    (hfa : Fits w (a + (S0 + 9 * sl.length) / w + 1)) (hfS0 : Fits w (S0 + 9 * sl.length + 9))
    (haB : a + (S0 + 9 * sl.length) / w + 1 < B)
    (hsb_sl : ∀ t (ht : t < 9 * sl.length + 1), sb w m a (S0 + t) = (BitCodec.encode sl)[t]'(by rw [enc_len]; exact ht)) :
    DetTB (spec := spec) w M p oL 55 (VarInv w fp hp a S0 sl m q0 (0, 0, act0, 0) 10)
      (fun _ c' => VarInv w fp hp a S0 sl m q0 (vIter 10 0 sl (0, 0, act0, 0)) 0 c') 551 (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  have hb' : BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 55)] ++ (vbodyCode ++ [.jump oL])) := by simpa [spqrVarLoop] using hb
  have hj : p[oL + 1 + 53]? = some (.jump oL) := by
    have := hb'.right.right.singleton; simpa only [List.length_singleton, vbodyCode_length, Nat.add_assoc] using this
  have hbody : BlockAt p (oL + 1) (rdCode ++ (vfixA ++ vfixB)) := hb'.right.left
  let stAt (k : Nat) := vIter (10 - k) 0 sl (0, 0, act0, 0)
  refine detTAt_intro fun c0 hc0 => detTAt_while (α := Nat) (.eq xP xE)
    (fun k c => VarInv w fp hp a S0 sl m q0 (stAt k) k c) (fun k => k) (fun k => k * 55 + 1) hb'.left.singleton hj
    (fun _ _ _ h => by cases h; constructor <;> assumption) 10 hc0
    (fun k hk0 => by subst hk0; exact ⟨by pm_omega, fun _ _ hI => by simp [condHolds, hI.hE, hI.hxP]⟩)
    (fun k hkpos => ?_) (fun k_end c_end hk0 hc_end => by subst hk0; exact detTAt_done hc_end)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by pm_omega⟩
  refine ⟨fun _ _ hI => by have := hI.hk10; simp [condHolds, hI.hE, hI.hxP]; pm_omega, k', 53, by pm_omega, by pm_omega, fun c hI => ?_⟩
  rcases hst : stAt (k' + 1) with ⟨out, used, act, ok⟩; rw [hst] at hI
  have ⟨hk10, hout, hused, hao, hq0, hm0, hfp, hhp, hW, hM, hA, hE, hB, hxD, hxS, hxP, hxF⟩ := hI
  dsimp only at hout hused hao hxD hxS hxF
  let i := 10 - (k' + 1); have hi : i < 10 := by pm_omega
  let S := S0 + 9 * used; let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hdivS : S / w ≤ (S0 + 9 * sl.length) / w := Nat.div_le_div_right (by pm_omega)
  have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by pm_omega)
  have hpres : g &&& 1 ≤ 1 := Nat.and_le_right
  have hb256 : g >>> 1 < 256 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hcont : (g >>> 1) >>> 7 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hact_sh : (2 * act + ok) >>> 1 = act := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hok_and : (2 * act + ok) &&& 1 = ok := by rw [Nat.and_one_is_mod]; pm_omega
  have hstep : act * (g &&& 1) ≤ 1 := by rcases (show act = 0 ∨ act = 1 by pm_omega) with rfl | rfl <;> [simp; simpa using hpres]
  have hdone : (act * (g &&& 1)) * (1 - ((g >>> 1) >>> 7)) ≤ 1 := by rcases (show act * (g &&& 1) = 0 ∨ act * (g &&& 1) = 1 by pm_omega) with h | h <;> (rw [h]; pm_omega)
  have hnext : (act * (g &&& 1)) * ((g >>> 1) >>> 7) ≤ 1 := by rcases (show act * (g &&& 1) = 0 ∨ act * (g &&& 1) = 1 by pm_omega) with h | h <;> (rw [h]; pm_omega)
  refine detTAt_step_detBT4 (rdCode_detBT4 (N := 9) hbody.left a S B (by pm_omega) (fits_mono hfa (by pm_omega))
      (fits_mono hfS0 (by pm_omega)) (by pm_omega) le_rfl) ⟨hW, hM, hA, hxS, hB⟩ le_rfl
    (fun c1 ⟨hq1, hm1, hK1, hu3⟩ => ?_) rfl (by simp) (by pm_omega)
  rw [hm0] at hu3; have hu3' : c1.data.regs u3 = g := hu3
  have hxF1 : c1.data.regs xF = 2 * act + ok := (hK1 xF (by decide)).trans hxF
  refine detTAt_csym_ns 14 hbody.right.left (by csym_run_d vfixA)
    (by csym_eval [hu3', hxF1, hact_sh, hok_and]
        (try repeat' with_reducible refine And.intro ?_ ?_)
        all_goals first | exact True.intro | (apply fits_64 hw; pm_omega))
    (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_)
    rfl (hL := by simp [rdCode_length]) (hT := by pm_omega)
  have hu1_2 : c2.data.regs u1 = 1 := by csym_reg hr2 []
  have hu2_2 : c2.data.regs u2 = act * (g &&& 1) := by csym_reg hr2 [hu3', hxF1, hact_sh]
  have hu3_2 : c2.data.regs u3 = g >>> 1 := by csym_reg hr2 [hu3']
  have hxF2 : c2.data.regs xF = 2 * ((act * (g &&& 1)) * ((g >>> 1) >>> 7)) + (ok + (act * (g &&& 1)) * (1 - ((g >>> 1) >>> 7))) := by
    csym_reg hr2 [hu3', hxF1, hact_sh, hok_and]; pm_omega
  have hxD2 : c2.data.regs xD = out := (csym_reg_keep hr2 xD).trans ((hK1 xD (by decide)).trans hxD)
  have hxS2 : c2.data.regs xS = S := (csym_reg_keep hr2 xS).trans ((hK1 xS (by decide)).trans hxS)
  have hxP2 : c2.data.regs xP = 7 * i := (csym_reg_keep hr2 xP).trans ((hK1 xP (by decide)).trans hxP)
  have hshl_wid : 1 <<< (7 - 6 * (1 - (57 - 7 * i))) ≤ 128 := by
    rcases (show 7 - 6 * (1 - (57 - 7 * i)) = 7 ∨ 7 - 6 * (1 - (57 - 7 * i)) = 1 by pm_omega) with h | h <;> (rw [h]; decide)
  have hpm : (1 <<< (7 - 6 * (1 - (57 - 7 * i)))) - 1 = pmaskAt i := rfl
  have hand_pm : (g >>> 1) &&& pmaskAt i ≤ 127 := le_trans Nat.and_le_right (by rw [← hpm]; pm_omega)
  have hmul_pm : ((g >>> 1) &&& pmaskAt i) * (act * (g &&& 1)) ≤ 127 := le_trans (Nat.mul_le_mul_left _ hstep) (by pm_omega)
  have hchunk64 := chunk_lt_pow64 (b := g >>> 1) hi hstep
  have hor64 := Nat.or_lt_two_pow hout hchunk64
  have h57 : 56 + 1 = 57 := rfl
  refine detTAt_csym_ns_end hbody.right.right (by csym_run_d vfixB)
    (by csym_eval [hu1_2, hu2_2, hu3_2, hxD2, hxS2, hxP2, h57]
        (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
          | exact True.intro | (apply fits_mono hfS0; pm_omega) | (apply fits_64 hw; pm_omega)
          | (rw [hpm]; apply fits_64 hw; pm_omega))
    (by csym_eval []) (fun c3 hq3 hr3 hm3 => ?_) rfl (hL := by simp [rdCode_length]) (hT := by simp [rdCode_length])
  have hpres_eq : (g &&& 1) = (if used < sl.length then 1 else 0) := by
    rw [and_one_of_testBit, rdVal_sb hw0 m a S 9 0 (by pm_omega) (by pm_omega), show S + 0 = S0 + 9 * used by pm_omega,
      hsb_sl (9 * used) (by pm_omega), show (BitCodec.encode sl)[9 * used]'(by rw [enc_len]; pm_omega) =
        (frameF sl.length (dB sl))[9 * used]'(by rw [frameF_length]; pm_omega) by simp only [encode_bytes_dB], frameF_getElem]
    by_cases hu_lt : used < sl.length
    · simp [hu_lt, show 9 * used ≠ 9 * sl.length by pm_omega]
    · rw [show used = sl.length by pm_omega]; simp
  have hb_when : used < sl.length → g >>> 1 = (sl.getD used 0#8).toNat := fun hu_lt => by
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht8 : t < 8
    · rw [Nat.testBit_shiftRight, rdVal_sb hw0 m a S 9 (1 + t) (by pm_omega) (by pm_omega), show S + (1 + t) = S0 + (9 * used + 1 + t) by pm_omega,
        hsb_sl (9 * used + 1 + t) (by pm_omega), show (BitCodec.encode sl)[9 * used + 1 + t]'(by rw [enc_len]; pm_omega) =
          (frameF sl.length (dB sl))[9 * used + 1 + t]'(by rw [frameF_length]; pm_omega) by simp only [encode_bytes_dB], frameF_getElem]
      simp only [show 9 * used + 1 + t ≠ 9 * sl.length by pm_omega, ite_false, show (9 * used + 1 + t) % 9 = t + 1 by pm_omega,
        show (9 * used + 1 + t) / 9 = used by pm_omega, show t + 1 ≠ 0 by pm_omega, show 8 * used + (t + 1) - 1 = 8 * used + t by pm_omega]
      unfold dB; rw [show (8 * used + t) / 8 = used by pm_omega, show (8 * used + t) % 8 = t by pm_omega]; rfl
    · have hpow : 256 ≤ 2 ^ t := le_trans (by norm_num : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by pm_omega))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb256 hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le (sl.getD used 0#8).isLt hpow)]
  have hst_next : stAt k' = vStep i sl (out, used, act, ok) := by
    rw [← hst]; show vIter (10 - k') 0 sl _ = _; rw [show 10 - k' = i + 1 by pm_omega, vIter_succ_right, Nat.zero_add]
  have hvB := vStep_bounds hi sl hout hused hao; rw [hst_next]
  exact ⟨by pm_omega, hvB.1, hvB.2.1, hvB.2.2, hq3.trans (hq2.trans (hq1.trans hq0)), hm3.trans (hm2.trans (hm1.trans hm0)),
    (csym_reg_keep hr3 regFp).trans ((csym_reg_keep hr2 regFp).trans ((hK1 regFp (by decide)).trans hfp)),
    (csym_reg_keep hr3 regHp).trans ((csym_reg_keep hr2 regHp).trans ((hK1 regHp (by decide)).trans hhp)),
    (csym_reg_keep hr3 xW).trans ((csym_reg_keep hr2 xW).trans ((hK1 xW (by decide)).trans hW)),
    (csym_reg_keep hr3 xMask).trans ((csym_reg_keep hr2 xMask).trans ((hK1 xMask (by decide)).trans hM)),
    (csym_reg_keep hr3 xA).trans ((csym_reg_keep hr2 xA).trans ((hK1 xA (by decide)).trans hA)),
    (csym_reg_keep hr3 xE).trans ((csym_reg_keep hr2 xE).trans ((hK1 xE (by decide)).trans hE)),
    (csym_reg_keep hr3 xB).trans ((csym_reg_keep hr2 xB).trans ((hK1 xB (by decide)).trans hB)),
    by csym_reg hr3 [hu1_2, hu2_2, hu3_2, hxD2, hxP2, h57]
       rw [show 1 <<< (7 - 6 * (1 - (57 - 7 * i))) - 1 = pmaskAt i from hpm]
       by_cases hu_lt : used < sl.length <;> simp [vStep, i, hpres_eq, hu_lt, hb_when],
    by csym_reg hr3 [hu2_2, hxS2]; rw [hpres_eq]; dsimp only [vStep]; pm_omega,
    by csym_reg hr3 [hxP2]; rw [show 10 - k' = i + 1 by pm_omega]; pm_omega,
    by rw [(csym_reg_keep hr3 xF).trans hxF2]; by_cases hu_lt : used < sl.length <;> simp [vStep, hpres_eq, hu_lt, hb_when]⟩

private theorem sb_slice_of_blob {m0 m : Nat → Nat} {hbase hp x p0 : Nat} {msg : List (BitVec 8)}
    (hw0 : 0 < w) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg))
    (hlow : ∀ a, a < hp → m a = m0 a) (hp0 : p0 ≤ msg.length) :
    ∀ t (ht : t < 9 * (msg.drop p0).length + 1),
      sb w m (x + 1) (9 * p0 + t) = (BitCodec.encode (msg.drop p0))[t]'(by rw [enc_len]; exact ht) := by
  intro t ht
  have htot : 9 * p0 + t < (BitCodec.encode msg).length := by rw [enc_len]; rw [List.length_drop] at ht; pm_omega
  have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) (BitCodec.encode msg)).mp hBlob.2.2.2 (9 * p0 + t) htot
  have hle := hBlob.2.2.1
  rw [show sb w m (x + 1) (9 * p0 + t) = sb w m0 (x + 1) (9 * p0 + t) by unfold sb; rw [hlow _ (by have := div_lt_wordsFor hw0 htot; pm_omega)], hsrc]
  have ed := encode_drop_at msg p0 hp0
  rw [← (show ((BitCodec.encode msg).drop (9 * p0))[t]'(by rw [List.length_drop, enc_len]; rw [List.length_drop] at ht; pm_omega) =
    (BitCodec.encode (msg.drop p0))[t]'(by rw [enc_len]; exact ht) by simp only [ed]), List.getElem_drop]

private theorem spqrParseNonEmpty_detTB (oNE : Nat) (hb : BlockAt p oNE (spqrParseNonEmpty oNE))
    (q0 fp hp hbase dst x B : Nat) (v : BitVec 8) (rest : List (BitVec 8)) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra (v :: rest).length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode (v :: rest))) (hB : hp + 6 ≤ B) :
    DetTB (spec := spec) w M p oNE 145 (ProloguePost w fp hp dst x m0 q0)
      (fun _ c' => ParsedMid w fp hp x (v :: rest) m0 q0 c') 1137 (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob
  have hfit' := hfit; unfold spqrExtra at hfit'; have hlen_vr : (v :: rest).length = rest.length + 1 := rfl
  rw [hlen_vr] at hLx hxh hfit'; have hz_src := Nat.zero_le (9 * (rest.length + 1) / w)
  have hver := word0_ver (by pm_omega) m0 (x + 1) v rest hBlob.2.2.2
  have hand511 : m0 (x + 1) &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hshv : (m0 (x + 1) &&& 511) >>> 1 < 256 := by rw [hver]; exact v.isLt
  let m1 := Function.update m0 (hp + 1) v.toNat
  have hlow1 : ∀ a, a < hp → m1 a = m0 a := fun a ha => Function.update_of_ne (by pm_omega) ..
  have hst1_bnds := vIter_bounds 10 0 rest (0, 0, 1, 0) le_rfl (by norm_num) (Nat.zero_le _) (by decide)
  generalize hst1_def : vIter 10 0 rest (0, 0, 1, 0) = st1 at hst1_bnds
  let ok_ep := st1.2.2.2 * (if st1.1 = 0 then 0 else 1)
  let S1 := 9 + 9 * st1.2.1; let p1 := 1 + st1.2.1; let sl2 := (v :: rest).drop p1
  let m2 := Function.update m1 (hp + 3) st1.1
  have hlow2 : ∀ a, a < hp → m2 a = m0 a := fun a ha => by dsimp only [m2]; rw [Function.update_of_ne (by pm_omega)]; exact hlow1 a ha
  have hp1_le : p1 ≤ (v :: rest).length := by have := hst1_bnds.2.1; rw [hlen_vr]; dsimp only [p1]; pm_omega
  have hS1_eq : S1 = 9 * p1 := by show 9 + 9 * st1.2.1 = 9 * (1 + st1.2.1); pm_omega
  have hsl2_len : p1 + sl2.length = rest.length + 1 := by show p1 + ((v :: rest).drop p1).length = _; rw [List.length_drop, hlen_vr]; pm_omega
  generalize hst2_def : vIter 10 0 sl2 (0, 0, ok_ep, 0) = st2
  refine detTAt_intro fun c hc => ?_
  refine detTAt_csym 13 hb.left (by csym_run_d verAndInit1)
    (by csym_eval [hc.hhp, hc.hm, hc.hB, hc.hA]; p_fits hw hfit')
    (by csym_eval [hc.hhp, hc.hA]; p_touch) (fun c1 hq1 hr1 hm1 => ?_)
  have hc1 : VarInv w fp hp (x + 1) 9 rest m1 q0 (0, 0, 1, 0) 10 c1 :=
    ⟨by pm_omega, by norm_num, Nat.zero_le _, by decide, hq1.trans hc.hq,
     by csym_eval [hc.hhp, hc.hm, hc.hB, hc.hA, hver] at hm1; exact hm1,
     (csym_reg_keep hr1 regFp).trans hc.hfp, (csym_reg_keep hr1 regHp).trans hc.hhp,
     (csym_reg_keep hr1 xW).trans hc.hW, (csym_reg_keep hr1 xMask).trans hc.hM,
     (csym_reg_keep hr1 xA).trans hc.hA, by csym_reg hr1 [], (csym_reg_keep hr1 xB).trans hc.hB,
     by csym_reg hr1 [], by csym_reg hr1 [], by csym_reg hr1 [], by csym_reg hr1 []⟩
  have hloop1 := spqrVarLoop_detTB (spec := spec) (M := M) (oNE + 13) hb.right.left fp hp (x + 1) 9 B rest m1 q0 1 hw
    (fits_mono hfit' (by rw [show 9 + 9 * rest.length = 9 * (rest.length + 1) by pm_omega]; pm_omega))
    (fits_mono hfit' (by pm_omega))
    (by rw [show 9 + 9 * rest.length = 9 * (rest.length + 1) by pm_omega]; pm_omega)
    (sb_slice_of_blob (m := m1) hw0 hBlob hlow1 (p0 := 1) (by simp))
  rw [hst1_def] at hloop1
  refine detTAt_step_detTB hloop1 hc1 le_rfl (fun c2 hc2 => ?_) rfl (by pm_omega) (by pm_omega)
  have hok_and1 : (2 * st1.2.2.1 + st1.2.2.2) &&& 1 = st1.2.2.2 := by have := hc2.hao; rw [Nat.and_one_is_mod]; pm_omega
  have hnz1 : 1 - (1 - st1.1) = (if st1.1 = 0 then 0 else 1) := by split <;> pm_omega
  have hmul1 : st1.2.2.2 * (if st1.1 = 0 then 0 else 1) ≤ 1 := by have := hc2.hao; split <;> pm_omega
  have h1a := hc2.hout
  refine detTAt_csym 11 hb.right.right.left (by csym_run_d betweenPasses)
    (by csym_eval [hc2.hhp, hc2.hxD, hc2.hxF, hok_and1, hnz1]; p_fits hw hfit')
    (by csym_eval [hc2.hhp]; p_touch) (fun c3 hq3 hr3 hm3 => ?_)
    (ho := rfl) (hL := by pm_omega) (hT := by pm_omega)
  have hc3 : VarInv w fp hp (x + 1) S1 sl2 m2 q0 (0, 0, ok_ep, 0) 10 c3 :=
    ⟨by pm_omega, by norm_num, Nat.zero_le _, by dsimp only [ok_ep]; pm_omega, hq3.trans hc2.hq,
     by csym_eval [hc2.hhp, hc2.hm, hc2.hxD] at hm3; exact hm3,
     (csym_reg_keep hr3 regFp).trans hc2.hfp, (csym_reg_keep hr3 regHp).trans hc2.hhp,
     (csym_reg_keep hr3 xW).trans hc2.hW, (csym_reg_keep hr3 xMask).trans hc2.hM,
     (csym_reg_keep hr3 xA).trans hc2.hA, (csym_reg_keep hr3 xE).trans hc2.hE,
     (csym_reg_keep hr3 xB).trans hc2.hB, by csym_reg hr3 [],
     by rw [(csym_reg_keep hr3 xS).trans hc2.hxS]; dsimp only [S1]; pm_omega,
     by csym_reg hr3 [], by csym_reg hr3 [hc2.hxD, hc2.hxF, hok_and1, hnz1]; dsimp only [ok_ep]; pm_omega⟩
  have hloop2 := spqrVarLoop_detTB (spec := spec) (M := M) (oNE + 79) hb.right.right.right.left fp hp (x + 1) S1 B sl2 m2 q0 ok_ep hw
    (fits_mono hfit' (by rw [hS1_eq, show 9 * p1 + 9 * sl2.length = 9 * (rest.length + 1) by pm_omega]; pm_omega))
    (fits_mono hfit' (by pm_omega))
    (by rw [hS1_eq, show 9 * p1 + 9 * sl2.length = 9 * (rest.length + 1) by pm_omega]; pm_omega)
    (by rw [hS1_eq]; exact sb_slice_of_blob (m := m2) hw0 hBlob hlow2 hp1_le)
  rw [hst2_def] at hloop2
  refine detTAt_step_detTB hloop2 hc3 le_rfl (fun c4 hc4 => ?_) rfl (by pm_omega) (by pm_omega)
  have h2a := hc4.hout; have h2b := hc4.hao
  have hok_and2 : (2 * st2.2.2.1 + st2.2.2.2) &&& 1 = st2.2.2.2 := by rw [Nat.and_one_is_mod]; pm_omega
  have hshr2 : st2.1 >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hlt32 : 1 - (st2.1 >>> 32) = (if st2.1 < 2 ^ 32 then 1 else 0) := by rw [Nat.shiftRight_eq_div_pow]; split <;> pm_omega
  have hmul2 : st2.2.2.2 * (if st2.1 < 2 ^ 32 then 1 else 0) ≤ 1 := by split <;> pm_omega
  refine detTAt_csym_end hb.right.right.right.right (by csym_run_d checkPass2)
    (by csym_eval [hc4.hhp, hc4.hxD, hc4.hxF, hok_and2, hlt32]; p_fits hw hfit')
    (by csym_eval [hc4.hhp]; p_touch) (fun c5 hq5 hr5 hm5 => ?_) (ho := rfl) (hL := rfl) (hT := by pm_omega)
  csym_eval [hc4.hhp, hc4.hm, hc4.hxD] at hm5
  have hu3' : c5.data.regs u3 = st2.2.2.2 * (if st2.1 < 2 ^ 32 then 1 else 0) := by csym_reg hr5 [hc4.hxD, hc4.hxF, hok_and2, hlt32]
  have hxS' : c5.data.regs xS = S1 + 9 * st2.2.1 := (csym_reg_keep hr5 xS).trans hc4.hxS
  refine ⟨hq5.trans hc4.hq, (csym_reg_keep hr5 regFp).trans hc4.hfp, (csym_reg_keep hr5 regHp).trans hc4.hhp,
    (csym_reg_keep hr5 xW).trans hc4.hW, (csym_reg_keep hr5 xMask).trans hc4.hM,
    (csym_reg_keep hr5 xB).trans hc4.hB, (csym_reg_keep hr5 xA).trans hc4.hA, by csym_reg hr5 [],
    fun a ha => by rw [hm5, Function.update_of_ne (by pm_omega)]; exact hlow2 a ha, ?_⟩
  have hAct1 := vIter_active 10 0 rfl (by pm_omega) rest 0#64 0 (Nat.zero_le _)
  simp only [List.drop_zero, BitVec.toNat_ofNat, Nat.zero_mod, hst1_def] at hAct1
  change match msg_preamble (v :: rest) with | .ok pr => _ | .error _ => _; simp only [msg_preamble, decode_varint]
  cases hdec1 : decodeVarintLoop 0 0#64 rest with
  | none =>
    rw [hdec1] at hAct1; have hok_ep0 : ok_ep = 0 := by simp [ok_ep, hAct1]
    simp [Bind.bind, Except.bind, hu3', show st2 = (0, 0, 0, 0) by rw [← hst2_def, hok_ep0, vIter_inactive]]
  | some p_ep =>
    rcases p_ep with ⟨ep, rest1⟩; rw [hdec1] at hAct1; obtain ⟨c1', hc1_le, hc1_drop, hst1_eq⟩ := hAct1
    simp only [Nat.zero_add] at hc1_le hc1_drop hst1_eq; simp only [Bind.bind, Except.bind]
    by_cases hep0 : ep = 0#64
    · subst hep0; simp only [↓reduceIte]
      have hok_ep0 : ok_ep = 0 := by simp [ok_ep, hst1_eq]
      simp [hu3', show st2 = (0, 0, 0, 0) by rw [← hst2_def, hok_ep0, vIter_inactive]]
    · simp only [hep0, ↓reduceIte]; have hep_nz : ep.toNat ≠ 0 := fun hz => hep0 (BitVec.eq_of_toNat_eq hz)
      have hok_ep1 : ok_ep = 1 := by simp [ok_ep, hst1_eq, hep_nz]
      have hsl2_eq : sl2 = rest1 := by show (v :: rest).drop (1 + st1.2.1) = rest1; rw [show st1.2.1 = c1' by rw [hst1_eq], Nat.add_comm 1 c1', List.drop_succ_cons, hc1_drop]
      have hAct2 := vIter_active 10 0 rfl (by pm_omega) sl2 0#64 0 (Nat.zero_le _)
      simp only [List.drop_zero, BitVec.toNat_ofNat, Nat.zero_mod, hsl2_eq] at hAct2
      cases hdec2 : decodeVarintLoop 0 0#64 rest1 with
      | none =>
        rw [hdec2] at hAct2; simp [hu3', show st2.2.2.2 = 0 by rw [← hst2_def, hok_ep1, hsl2_eq]; exact hAct2]
      | some p_idx =>
        rcases p_idx with ⟨idx64, rest2⟩; rw [hdec2] at hAct2; obtain ⟨c2', hc2_le, hc2_drop, hst2_eq⟩ := hAct2
        simp only [Nat.zero_add] at hc2_le hc2_drop hst2_eq
        have hst2' : st2 = (idx64.toNat, c2', 0, 1) := by rw [← hst2_def, hok_ep1, hsl2_eq, hst2_eq]
        by_cases hidx_lt : idx64.toNat < 2 ^ 32
        · simp only [hidx_lt, ↓reduceIte]
          refine ⟨by rw [hu3', hst2']; dsimp only; split_ifs; pm_omega, 1 + c1' + c2',
            by rw [hlen_vr]; have : rest1.length = rest.length - c1' := (by rw [← hc1_drop, List.length_drop]); pm_omega,
            by rw [show 1 + c1' + c2' = (c1' + 1) + c2' by pm_omega, ← List.drop_drop, List.drop_succ_cons, hc1_drop, hc2_drop],
            by rw [hxS']; show 9 + 9 * st1.2.1 + 9 * st2.2.1 = _; rw [hst1_eq, hst2']; dsimp only; pm_omega,
            by rw [hm5]; dsimp only [m2, m1]; upd_ne,
            by rw [hm5]; dsimp only [m2]; upd_ne; rw [hst1_eq],
            by rw [hm5, Function.update_self, hst2']; symm; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hidx_lt]⟩
        · simp only [hidx_lt, ↓reduceIte]; rw [hu3', hst2']; dsimp only; split_ifs; pm_omega

private theorem bv_word_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp' ptr : Nat}
    {m : Nat → Nat} {k : Nat} (b : AtomicSort) (v : BitVec k) (hden : (atomicSig ℓ Pt).den b = BitVec k)
    (henc : ∀ x : (atomicSig ℓ Pt).den b, (@sEnc (atomicSig ℓ Pt) _) b x = BitCodec.encode (cast hden x))
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) (hw : 64 ≤ w) (h0 : 0 < ptr) (hlo : hbase ≤ ptr) (hhi : ptr + 2 ≤ hp')
    (hm0 : m ptr = k) (hm1 : m (ptr + 1) = v.toNat) :
    Computational.Proofs.WordRAM.Compile.Interface.Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _)
      hbase hp' m (.base b) (cast hden.symm v) ptr :=
  wordBlob_repr (by rw [henc, cast_cast, cast_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hk1 (by pm_omega) (fits_of_le64 hw (by pm_omega)) h0 hlo hhi hm0 hm1

private theorem validHeaders_detTB (msg : List (BitVec 8)) (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr)
    (oValid hbase q0 fp hp x B : Nat) (m0 : Nat → Nat) (hb : BlockAt p oValid (validHeadersA ++ validHeadersB))
    (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra msg.length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg)) (hB : hp + spqrExtra msg.length ≤ B) :
    DetTB (spec := spec) w M p oValid 44 (ParsedMid w fp hp x msg m0 q0)
      (fun _ c2 => ∃ p0 mB, p0 + pr.remaining.length = msg.length ∧ msg.drop p0 = pr.remaining ∧
        (∀ y, y < hp → mB y = m0 y) ∧
        mB hp = 8 ∧ mB (hp + 1) = pr.version.toNat ∧ mB (hp + 2) = 64 ∧ mB (hp + 3) = pr.epoch.toNat ∧
        mB (hp + 4) = 32 ∧ mB (hp + 5) = pr.index.toNat ∧ mB (hp + 6) = hp + 4 ∧ mB (hp + 7) = hp + 13 ∧
        mB (hp + 8) = hp + 2 ∧ mB (hp + 9) = hp + 6 ∧ mB (hp + 10) = hp ∧ mB (hp + 11) = hp + 8 ∧ mB (hp + 12) = hp + 10 ∧
        SegSt w fp (hp + 13) (9 * pr.remaining.length + 1) mB q0 (fun _ => false) 0 c2 ∧
        c2.data.regs xA = x + 1 ∧ c2.data.regs xS = 9 * p0 ∧
        c2.data.regs xE = 9 * msg.length ∧ c2.data.regs xF = hp + 12) 44 (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob; have hz_src := Nat.zero_le (9 * msg.length / w)
  have hfit' := hfit; unfold spqrExtra at hfit' hB
  have hbB : BlockAt p (oValid + 22) validHeadersB := by simpa [validHeadersA] using hb.right
  refine detTAt_intro fun c hc => ?_
  have hpm := hc.hpm; rw [hok] at hpm; obtain ⟨_, p0, hp0_le, hp0_drop, hS_eq, hm1_v, hm3_e, hm5_i⟩ := hpm
  have hrem_len : p0 + pr.remaining.length = msg.length := by rw [← hp0_drop, List.length_drop]; pm_omega
  refine detTAt_csym 22 hb.left (by csym_run_d validHeadersA)
    (by csym_eval [hc.hhp]; p_fits hw hfit') (by csym_eval [hc.hhp]; p_touch)
    (fun c1 hq1 hr1 hm1 => ?_)
  csym_eval [hc.hhp] at hm1
  have hlowA : ∀ y, y < hp → c1.data.mem y = m0 y := fun y hy => by rw [hm1]; upd_ne; exact hc.hlow y hy
  have hmAx : c1.data.mem x = 9 * msg.length + 1 := by rw [hlowA x (by pm_omega), hLx]
  have hhp1 : c1.data.regs regHp = hp := (csym_reg_keep hr1 regHp).trans hc.hhp
  have hA1 : c1.data.regs xA = x + 1 := (csym_reg_keep hr1 xA).trans hc.hA
  have hS1 : c1.data.regs xS = 9 * p0 := (csym_reg_keep hr1 xS).trans hS_eq
  have hu41 : c1.data.regs u4 = hp + 6 := by csym_reg hr1 [hc.hhp]
  have hu11 : c1.data.regs u1 = hp + 8 := by csym_reg hr1 [hc.hhp]
  have hx_sub : x + 1 - 1 = x := by pm_omega
  set mB := Function.update (Function.update (Function.update (Function.update c1.data.mem (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10)
  have hB_rd : Function.update (Function.update (Function.update (Function.update c1.data.mem (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10) x = 9 * msg.length + 1 := by upd_ne; exact hmAx
  refine detTAt_csym_end hbB (by csym_run_d validHeadersB)
    (by csym_eval [hhp1, hA1, hS1, hu41, hu11, hx_sub, hB_rd, Nat.add_assoc, Nat.reduceAdd]; p_fits hw hfit')
    (by csym_eval [hhp1, hA1, hx_sub, Nat.add_assoc, Nat.reduceAdd]; p_touch) (fun c2 hq2 hr2 hm2 => ?_)
  csym_eval [hhp1, hA1, hS1, hu41, hu11, hx_sub, hB_rd, Nat.add_assoc, Nat.reduceAdd] at hm2
  refine ⟨p0, mB, hrem_len, hp0_drop, fun y hy => by dsimp only [mB]; upd_ne; exact hlowA y hy,
    by dsimp only [mB]; rw [hm1]; upd_ne, by dsimp only [mB]; rw [hm1]; upd_ne; exact hm1_v,
    by dsimp only [mB]; rw [hm1]; upd_ne, by dsimp only [mB]; rw [hm1]; upd_ne; exact hm3_e,
    by dsimp only [mB]; rw [hm1]; upd_ne, by dsimp only [mB]; rw [hm1]; upd_ne; exact hm5_i,
    by dsimp only [mB]; rw [hm1]; upd_ne, by dsimp only [mB]; rw [hm1]; upd_ne,
    by dsimp only [mB]; rw [hm1]; upd_ne, by dsimp only [mB]; upd_ne,
    by dsimp only [mB]; upd_ne, by dsimp only [mB]; upd_ne, by dsimp only [mB]; upd_ne,
    ⟨hq2.trans (hq1.trans hc.hq), (csym_reg_keep hr2 regFp).trans ((csym_reg_keep hr1 regFp).trans hc.hfp),
     by csym_reg hr2 [hhp1, Nat.add_assoc, Nat.reduceAdd],
     (csym_reg_keep hr2 xW).trans ((csym_reg_keep hr1 xW).trans hc.hW),
     (csym_reg_keep hr2 xMask).trans ((csym_reg_keep hr1 xMask).trans hc.hM),
     (csym_reg_keep hr2 xB).trans ((csym_reg_keep hr1 xB).trans hc.hB),
     by csym_reg hr2 [hhp1, Nat.add_assoc, Nat.reduceAdd], by csym_reg hr2 [],
     fun z hz => by rw [hm2]; upd_ne,
     by rw [hm2]; upd_ne; pm_omega, fun _ hi => by pm_omega,
     by rw [hm2, show hp + 13 + 1 + 0 / w = hp + 14 by simp, Function.update_self]; simp⟩,
    (csym_reg_keep hr2 xA).trans hA1, (csym_reg_keep hr2 xS).trans hS1,
    by csym_reg hr2 [hhp1, hA1, hu41, hu11, hx_sub, hB_rd]; pm_omega, by csym_reg hr2 [hhp1]⟩

private theorem spqrPost_of_valid (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr)
    (dst hbase q0 fp hp x p0 : Nat) (m0 mB m3 : Nat → Nat) (c4 : RAMCfg numRegs)
    (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra msg.length))
    (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg))
    (hrem_len : p0 + pr.remaining.length = msg.length) (hp0_drop : msg.drop p0 = pr.remaining)
    (hMB_lo : ∀ a, a < hp → mB a = m0 a)
    (hmB0 : mB hp = 8) (hmB1 : mB (hp + 1) = pr.version.toNat) (hmB2 : mB (hp + 2) = 64)
    (hmB3 : mB (hp + 3) = pr.epoch.toNat) (hmB4 : mB (hp + 4) = 32) (hmB5 : mB (hp + 5) = pr.index.toNat)
    (hmB6 : mB (hp + 6) = hp + 4) (hmB7 : mB (hp + 7) = hp + 13) (hmB8 : mB (hp + 8) = hp + 2)
    (hmB9 : mB (hp + 9) = hp + 6) (hmB10 : mB (hp + 10) = hp) (hmB11 : mB (hp + 11) = hp + 8)
    (hmB12 : mB (hp + 12) = hp + 10)
    (hlow3 : ∀ a, a < hp + 13 → m3 a = mB a) (hhd3 : m3 (hp + 13) = 9 * pr.remaining.length + 1)
    (hbits3 : ∀ i, i < 0 + 9 * pr.remaining.length →
      sb w m3 (hp + 13 + 1) i = if i < 0 then false else sb w mB (x + 1) (9 * p0 + (i - 0)))
    (hinv3 : m3 (hp + 13 + 1 + (0 + 9 * pr.remaining.length) / w) < 2 ^ ((0 + 9 * pr.remaining.length) % w))
    (hq4 : c4.queries = q0) (hF4 : c4.data.regs regFp = fp)
    (hH4 : c4.data.regs regHp = hp + 13 + 1 + wordsFor w (9 * pr.remaining.length + 1))
    (hm4' : c4.data.mem = Function.update m3 (fp + dst) (hp + 12)) :
    SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0 c4 := by
  have hw0 : 0 < w := by clear * - hw; pm_omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  let rem := pr.remaining; let Lb := 9 * rem.length + 1
  have hWl := wordsFor_le_self (w := w) (L := Lb) hw0
  have hWl1 : 1 ≤ wordsFor w Lb := by
    unfold wordsFor; simp only [show w ≠ 0 by clear * - hw0; pm_omega, ↓reduceIte]
    exact Nat.div_pos (by clear * - hw0; dsimp only [Lb]; pm_omega) hw0
  have hLb_enc : (BitCodec.encode rem).length = Lb := enc_len rem
  have hm_low : ∀ k, k < 13 → Function.update m3 (fp + dst) (hp + 12) (hp + k) = mB (hp + k) :=
    fun k hk => by rw [Function.update_of_ne (by clear * - hdst hbh hk; pm_omega), hlow3 (hp + k) (by clear * - hk; pm_omega)]
  have heval : (atomicPureOps ℓ Pt).eval .spqrParsePreamble msg = some (pr.version, (pr.epoch, (pr.index, pr.remaining))) := by
    change (match msgPreamble msg with
      | .ok pr' => some (pr'.version, (pr'.epoch, (pr'.index, pr'.remaining.take msg.length)))
      | .error _ => none) = _
    rw [hok]; dsimp only; rw [List.take_of_length_le (msgPreamble_rem_le msg hok)]
  have hhp_hi : hp + 13 + 1 + wordsFor w Lb ≤ hp + spqrExtra msg.length := by
    clear * - hrem_len hWl; unfold spqrExtra; dsimp only [Lb, rem] at hWl ⊢; pm_omega
  have hsrc : ∀ i, i < 9 * p0 + 9 * rem.length → x + 1 + i / w < hp := fun i hi => by
    have := Nat.div_le_div_right (c := w) (show i ≤ 9 * msg.length by clear * - hrem_len hi; dsimp only [rem] at hi; pm_omega)
    clear * - hxh this; pm_omega
  have ⟨h0_12, hb_12, hu_12, h0_10, hb_10, hu_10, h0_0, hu_0, h0_8, hb_8, hu_8, h0_2, hb_2, hu_2,
        h0_6, hb_6, hu_6, h0_4, hb_4, hu_4, h0_13, hb_13, hne_13, hlt_14⟩ :
      0 < hp + 12 ∧ hbase ≤ hp + 12 ∧ hp + 12 + 1 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 10 ∧ hbase ≤ hp + 10 ∧ hp + 10 + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp ∧ hp + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 8 ∧ hbase ≤ hp + 8 ∧ hp + 8 + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 2 ∧ hbase ≤ hp + 2 ∧ hp + 2 + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 6 ∧ hbase ≤ hp + 6 ∧ hp + 6 + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 4 ∧ hbase ≤ hp + 4 ∧ hp + 4 + 2 ≤ hp + 13 + 1 + wordsFor w Lb ∧
      0 < hp + 13 ∧ hbase ≤ hp + 13 ∧ hp + 13 ≠ fp + dst ∧ fp + dst < hp + 13 + 1 := by
    clear * - hdst hbh hWl1; pm_omega
  have hfit_rem : Fits w Lb := fits_mono hfit (by clear * - hrem_len; unfold spqrExtra; dsimp only [Lb, rem]; pm_omega)
  have hBlob_rem : BlobAt w (Function.update m3 (fp + dst) (hp + 12)) hbase (hp + 13 + 1 + wordsFor w Lb) (hp + 13) (BitCodec.encode rem) := by
    refine ⟨by rw [Function.update_of_ne hne_13, hhd3, hLb_enc], hb_13, by rw [hLb_enc], ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
    have hsbm : sb w (Function.update m3 (fp + dst) (hp + 12)) ((hp + 13) + 1) i = sb w m3 ((hp + 13) + 1) i := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt_14 (Nat.le_add_right _ _)))]
    have hgd : (BitCodec.encode rem)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode rem).getD i false := by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
    rw [hsbm, hgd]
    by_cases hi9 : i < 9 * rem.length
    · rw [hbits3 i (Nat.zero_add _ ▸ hi9)]
      rw [ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero,
        show sb w mB (x + 1) (9 * p0 + i) = sb w m0 (x + 1) (9 * p0 + i) by unfold sb; rw [hMB_lo _ (hsrc (9 * p0 + i) (by clear * - hi9; pm_omega))],
        sb_blob_fl hw0 hBlob (9 * p0 + i) (by clear * - hrem_len hi9; dsimp only [rem] at hi9; pm_omega),
        ← gD_drop, ← fl_drop, hp0_drop, enc_gD_fl rem hi9]
    · obtain rfl : i = 9 * rem.length := by clear * - hi hi9; dsimp only [Lb, rem] at hi hi9 ⊢; pm_omega
      rw [enc_gD_last rem]; unfold sb; rw [Nat.zero_add] at hinv3; exact testBit_false_of_lt_pow hinv3 le_rfl
  refine ⟨hq4, hF4, by rw [hH4]; clear * -; pm_omega, by rw [hH4]; exact hhp_hi,
    fun a ha hne => by rw [hm4', Function.update_of_ne hne, hlow3 a (by clear * - ha; pm_omega), hMB_lo a ha], ?_⟩
  rw [hH4, hm4', heval, Function.update_self]
  refine ⟨h0_12, hb_12, hu_12, ?_⟩
  rw [(hm_low 12 (by decide)).trans hmB12]
  refine ⟨h0_10, hb_10, hu_10,
    by rw [(hm_low 10 (by decide)).trans hmB10]
       exact bv_word_repr .u8 pr.version rfl (fun _ => rfl) (by decide) (by decide) hw h0_0 hbh hu_0
         (by simpa using (hm_low 0 (by decide)).trans hmB0) ((hm_low 1 (by decide)).trans hmB1),
    by rw [(hm_low 11 (by decide)).trans hmB11]
       refine ⟨h0_8, hb_8, hu_8,
         by rw [(hm_low 8 (by decide)).trans hmB8]
            exact bv_word_repr .u64 pr.epoch rfl (fun _ => rfl) (by decide) (by decide) hw h0_2 hb_2 hu_2
              ((hm_low 2 (by decide)).trans hmB2) ((hm_low 3 (by decide)).trans hmB3),
         by rw [(hm_low 9 (by decide)).trans hmB9]
            refine ⟨h0_6, hb_6, hu_6,
              by rw [(hm_low 6 (by decide)).trans hmB6]
                 exact bv_word_repr .u32 pr.index rfl (fun _ => rfl) (by decide) (by decide) hw h0_4 hb_4 hu_4
                   ((hm_low 4 (by decide)).trans hmB4) ((hm_low 5 (by decide)).trans hmB5),
              by rw [(hm_low 7 (by decide)).trans hmB7]
                 exact ⟨h0_13, hLb_enc ▸ hfit_rem, hBlob_rem⟩⟩⟩⟩

private theorem spqrValidTail_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr) (dst oValid : Nat) (hb : BlockAt p oValid (spqrValidTail dst oValid))
    (hbase q0 fp hp x B : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra msg.length))
    (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg)) (hB : hp + spqrExtra msg.length ≤ B) :
    DetTB (spec := spec) w M p oValid 92 (ParsedMid w fp hp x msg m0 q0)
      (fun _ c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0 c')
      (44 + (pr.remaining.length * 38 + 1) + 10) (fun _ => B) := by
  have hw0 : 0 < w := by clear * - hw; pm_omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hfit' := hfit; unfold spqrExtra at hfit' hB
  have hbL : BlockAt p (oValid + 44) (copyLoop (oValid + 44)) := by simpa [validHeadersA, validHeadersB] using hb.right.left
  have hbF : BlockAt p (oValid + 44 + 38) (whisperFinOpt dst) := by simpa [validHeadersA, validHeadersB, copyLoop_length] using hb.right.right
  let rem := pr.remaining; let Lb := 9 * rem.length + 1
  refine detTAt_intro fun c hc => detTAt_step_detTB
    (validHeaders_detTB msg pr hok oValid hbase q0 fp hp x B m0 hb.left hw hfit hBlob hB) hc le_rfl
    (fun c2 ⟨p0, mB, hrem_len, hp0_drop, hMB_lo, hmB0, hmB1, hmB2, hmB3, hmB4, hmB5, hmB6, hmB7, hmB8, hmB9, hmB10, hmB11, hmB12, hseg, hA2, hS2, hE2, hxF2⟩ => ?_)
  have hd_rem : (9 * rem.length) / w ≤ 9 * rem.length := Nat.div_le_self _ _
  have hS9 : 9 * p0 + 9 * rem.length = 9 * msg.length := by clear * - hrem_len; dsimp only [rem]; pm_omega
  have hsrc : ∀ i, i < 9 * p0 + 9 * rem.length → x + 1 + i / w < hp := fun i hi => by
    have := Nat.div_le_div_right (c := w) (show i ≤ 9 * msg.length by clear * - hS9 hi; pm_omega); clear * - hxh this; pm_omega
  refine detTAt_step_detBT4Ex (seg_loop_detBT4 (spec := spec) (M := M) (oL := oValid + 44) (Nbound := oValid + 82)
      hbL fp (hp + 13) Lb B mB q0 (fun _ => false) 0 (x + 1) (9 * p0) rem.length (hp + 12) (by clear * - hw; pm_omega)
      (by rw [hS9]; exact fits_mono hfit' (by clear * - hxh; pm_omega)) (by rw [hS9]; exact fits_mono hfit' (by clear * - hxh; pm_omega))
      (fits_mono hfit' (by clear * - hrem_len; dsimp only [rem]; pm_omega))
      (by rw [Nat.zero_add]; exact fits_mono hfit' (by dsimp only [rem] at hd_rem ⊢; clear * - hrem_len hd_rem; pm_omega))
      (fun i hi => by have := hsrc i hi; clear * - this; pm_omega)
      (by rw [Nat.zero_add]; dsimp only [rem] at hd_rem ⊢; clear * - hrem_len hd_rem hB; pm_omega) le_rfl)
    ⟨hseg, hA2, hS2, hE2.trans hS9.symm, hxF2⟩ le_rfl
    (fun c3 ⟨⟨hq3, hF3, hH3, hW3, _, _, _, _, hlow3, hhd3, hbits3, hinv3⟩, hxF3⟩ => ?_)
    (by clear * -; pm_omega) (by simp only [copyLoop_length]; clear * -; pm_omega) (by dsimp only [rem]; clear * -; pm_omega)
  refine detTAt_step_detBT4_end (whisperFinOpt_detBT4 (oValid + 44 + 38) dst hbF fp (hp + 13) Lb (hp + 12) B (by clear * - hw; pm_omega)
      (by dsimp only [Lb]; clear * -; pm_omega) (fits_mono hfit' (by dsimp only [Lb, rem]; clear * - hrem_len; pm_omega))
      (fits_mono hfit' (by clear * - hdst hbh; pm_omega))
      (fits_mono hfit' (by simp only [Lb, Nat.add_sub_cancel]; dsimp only [rem] at hd_rem ⊢; clear * - hrem_len hd_rem; pm_omega))
      (by clear * - hdst hbh hB; pm_omega)
      (by dsimp only [Lb, rem] at hd_rem ⊢; clear * - hdst hbh hrem_len hd_rem hB; pm_omega))
    ⟨hF3, hH3, hW3, hxF3, hhd3⟩ le_rfl
    (fun c4 ⟨hq4, hF4, hH4, hm4'⟩ => spqrPost_of_valid ℓ Pt msg pr hok dst hbase q0 fp hp x p0 m0 mB
      c3.data.mem c4 hw hfit hdst hbh hBlob hrem_len hp0_drop hMB_lo hmB0 hmB1 hmB2 hmB3 hmB4 hmB5 hmB6
      hmB7 hmB8 hmB9 hmB10 hmB11 hmB12 hlow3 hhd3 hbits3 hinv3 (hq4.trans hq3) hF4 hH4 hm4')
    (by simp only [copyLoop_length]) (by simp only [whisperFinOpt_length, copyLoop_length]) (by dsimp only [rem]; clear * -; pm_omega)

private theorem spqrPreambleFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (spqrPreambleFin w dst oF)) :
    DetTB (spec := spec) w M p oF 274
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + spqrExtra msg.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode msg))
      (fun c c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (c.data.regs regFp) (c.data.regs regHp) dst msg c.data.mem c.queries c')
      (spqrExtra msg.length) (fun c => c.data.regs regHp + spqrExtra msg.length) := by
  have hw0 : 0 < w := by pm_omega
  have hw1 : 1 ≤ w := by pm_omega
  have h1 : BlockAt p oF (spqrPrologue w dst ++ ([RAMInstr.branch (.eq u2 u3) (oF + 163)] ++
      (spqrParseNonEmpty (oF + 17) ++ ([RAMInstr.jump (oF + 176)] ++ emptyPrep)))) := hblk.left
  have h2 : BlockAt p (oF + 176) ([RAMInstr.branch (.eq u3 u4) (oF + 176 + 6)] ++
      (spqrInvalidArm dst ++ ([RAMInstr.jump (oF + 176 + 98)] ++ spqrValidTail dst (oF + 176 + 6)))) :=
    blk_r 176 hblk (by simp [spqrPrologue, emptyPrep])
  have hBr1 : p[oF + 16]? = some (.branch (.eq u2 u3) (oF + 16 + 145 + 2)) := h1.right.left.singleton
  have hJmp1 : p[oF + 16 + 1 + 145]? = some (.jump (oF + 16 + (145 + 2 + 13))) := h1.right.right.right.left.singleton
  have hBr2 : p[oF + 176]? = some (.branch (.eq u3 u4) (oF + 176 + 4 + 2)) := h2.left.singleton
  have hJmp2 : p[oF + 176 + 1 + 4]? = some (.jump (oF + 176 + (4 + 2 + 92))) := h2.right.right.left.singleton
  refine detTAt_intro fun c ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set x := m0 (fp + (dst + 1)); let B := hp + spqrExtra msg.length
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob; have hz_src := Nat.zero_le (9 * msg.length / w)
  have hPhase2 : ∀ c2, ParsedMid w fp hp x msg m0 q0 c2 →
      DetTAt (spec := spec) w M p (oF + 176) 98 c2
        (SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0) (spqrExtra msg.length - 1155) B := by
    intro c2 hc2; cases hpm : msgPreamble msg with
    | ok pr =>
      have hrem_le := msgPreamble_rem_le msg hpm
      have hcond : condHolds c2 (.eq u3 u4) = true := by have h := hc2.hpm; rw [hpm] at h; simp [condHolds, h.1, hc2.hu4]
      refine detTAt_rawIte_true hBr2 hJmp2 hcond ?_ (by pm_omega) (by unfold spqrExtra; pm_omega)
      exact detTAt_step_detTB_end (spqrValidTail_detTB ℓ Pt msg pr hpm dst (oF + 176 + 6) h2.right.right.right hbase q0 fp hp x B m0 hw hfit (by pm_omega) hbh hBlob le_rfl)
        (by cases hc2; constructor <;> assumption) le_rfl (fun _ h => h) rfl rfl (by unfold spqrExtra; pm_omega)
    | error _ =>
      have hcond : condHolds c2 (.eq u3 u4) = false := by have h := hc2.hpm; rw [hpm] at h; simp [condHolds, h, hc2.hu4]
      refine detTAt_rawIte_false hBr2 hJmp2 hcond ?_ (by pm_omega) (by unfold spqrExtra; pm_omega)
      refine detTAt_csym_end h2.right.left (by csym_run_d spqrInvalidArm)
        (by csym_eval [goto, hc2.hfp]; p_fits hw hfit) (by csym_eval [goto, hc2.hfp]; dsimp only [B]; unfold spqrExtra; pm_omega)
        (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by unfold spqrExtra; pm_omega)
      csym_eval [goto, hc2.hfp] at hm3; dsimp only [SpqrPost, goto, atomicPureOps, AtomicPureOp.eval]
      exact ⟨hq3.trans hc2.hq, (csym_reg_keep hr3 regFp).trans hc2.hfp, by rw [(csym_reg_keep hr3 regHp).trans hc2.hhp],
        by rw [(csym_reg_keep hr3 regHp).trans hc2.hhp]; pm_omega,
        fun a ha hne => by rw [hm3, Function.update_of_ne hne]; exact hc2.hlow a ha,
        by rw [hpm, hm3, Function.update_self]; rfl⟩
  have hsh_lt : 1 <<< (w - 1) < 2 ^ w := shift_one_lt (by pm_omega)
  have hsh_sub_lt : (1 <<< (w - 1)) - 1 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ 1) hsh_lt
  have hsh_full_lt : (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) < 2 ^ w := shift_mask_full_lt hw1
  have hfp_c : c.data.regs regFp = fp := rfl; have hfd1 : fp + dst + 1 = fp + (dst + 1) := by pm_omega
  have hxm0 : c.data.mem (fp + (dst + 1)) = x := rfl
  refine detTAt_csym_ns 16 h1.left (by csym_run_d spqrPrologue)
    (by csym_eval [hfp_c, hfd1, hxm0]
        (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
          | exact True.intro | exact hsh_lt | exact hsh_sub_lt | exact hsh_full_lt
          | exact (Nat.lt_two_pow_self : Fits w w)
          | exact (lt_of_le_of_lt (Nat.sub_le w 1) Nat.lt_two_pow_self : Fits w (w - 1))
          | (apply fits_64 hw; pm_omega) | (apply fits_mono hfit; unfold spqrExtra; pm_omega))
    (by csym_eval [hfp_c, hfd1, hxm0]; unfold spqrExtra; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first | exact True.intro | pm_omega)
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by decide) (by unfold spqrExtra; pm_omega)
  have hc1 : ProloguePost w fp hp dst x m0 q0 c1 :=
    ⟨hq1, csym_reg_keep hr1 regFp, csym_reg_keep hr1 regHp, hm1, by csym_reg hr1 [],
     by csym_reg hr1 []; exact shift_mask_full hw1, by csym_reg hr1 []; decide,
     by csym_reg hr1 [hfp_c, hfd1, hxm0], by csym_reg hr1 [hfp_c], by csym_reg hr1 [hfp_c, hfd1, hxm0]; rfl, by csym_reg hr1 []⟩
  cases msg with
  | nil =>
    have hm1' : m0 x = 1 := by simpa using hLx
    refine detTAt_rawIte_true_seq (lIte := 160) (tT := 13) hBr1 hJmp1 (by simp [condHolds, hc1.hu2, hc1.hu3, hm1'])
      ?_ (by pm_omega) (by pm_omega) (by unfold spqrExtra; pm_omega)
    refine detTAt_csym_end h1.right.right.right.right (by csym_run_d emptyPrep)
      (by csym_eval [goto, hc1.hhp]; p_fits hw hfit)
      (by csym_eval [goto, hc1.hhp]; unfold spqrExtra; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first | exact True.intro | pm_omega)
      (fun c2 hq2 hr2 hm2 => ?_) (ho := by simp [spqrPrologue_length, spqrParseNonEmpty_length]) rfl (by decide)
    csym_eval [goto, hc1.hhp, hc1.hm] at hm2
    have hpm2 : ParsedMid w fp hp x [] m0 q0 c2 :=
      ⟨hq2.trans hc1.hq, (csym_reg_keep hr2 regFp).trans hc1.hfp, (csym_reg_keep hr2 regHp).trans hc1.hhp,
       (csym_reg_keep hr2 xW).trans hc1.hW, (csym_reg_keep hr2 xMask).trans hc1.hM,
       (csym_reg_keep hr2 xB).trans hc1.hB, (csym_reg_keep hr2 xA).trans hc1.hA, by csym_reg hr2 [],
       fun a ha => by rw [hm2]; upd_ne,
       by simp only [msgPreamble, msg_preamble]
          exact ⟨by csym_reg hr2 [], 0, le_rfl, rfl, by csym_reg hr2 [],
            by rw [hm2]; upd_ne; rfl, by rw [hm2]; upd_ne; rfl, by rw [hm2]; upd_ne; rfl⟩⟩
    exact detTAt_reidx (hPhase2 c2 hpm2) (by pm_omega) (by pm_omega) (by unfold spqrExtra; pm_omega)
  | cons v rest =>
    have hm_ne1 : m0 x ≠ 1 := by simp at hLx; pm_omega
    refine detTAt_rawIte_false_seq (lIte := 160) (tE := 1137) hBr1 hJmp1
      (by simp only [condHolds, hc1.hu2, hc1.hu3, decide_eq_false_iff_not]; exact hm_ne1)
      ?_ (by pm_omega) (by pm_omega) (by unfold spqrExtra; pm_omega)
    exact detTAt_step_detTB_end (spqrParseNonEmpty_detTB (oF + 17) h1.right.right.left q0 fp hp hbase dst x B v rest m0 hw hfit hBlob (by unfold B spqrExtra; pm_omega))
      (by cases hc1; constructor <;> assumption) le_rfl
      (fun c2 hc2 => detTAt_reidx (hPhase2 (goto c2 (oF + 16 + (145 + 2 + 13))) (by cases hc2; constructor <;> assumption))
        (by pm_omega) (by pm_omega) (by unfold spqrExtra; pm_omega))
      (by pm_omega) (by pm_omega)

theorem spqrPreambleFin_exitsTouched (msg : List (BitVec 8)) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (spqrPreambleFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 274
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + spqrExtra msg.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode msg))
      (fun c => c.data.regs regHp + spqrExtra msg.length) :=
  detTB_toBlockExitsTouched (spqrPreambleFin_detTB (spec := spec) (M := M) 0 Unit msg hbase dst room oF hroom hw hblk)

end Det

/-! ## 4. Zero wide bits (`wideSum N = 0`), `GenOK`, `InlineTbl.OK`, and `InlineTbl.OKT` -/

section Table

private theorem sp_spqrPreambleFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : oF + 274 ≤ N) :
    SmallP N (spqrPreambleFin w dst oF) := by smallp_auto

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeSpqrPreamble (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrPreambleFin w dst oF)

private theorem gen_spqrPreamble [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrParsePreamble))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrPreamble w ga la) (la + 274) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra (a.eval ρ).length) (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrParsePreamble a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqrPreamble, codeUn, List.length_append, hlA, spqrPreambleFin_length],
    fun ρ => tA ρ + spqrExtra (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; pm_omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrPreamble, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrParsePreamble a) a
    offs dst room oP la 274 tA (fun ρ => spqrExtra (a.eval ρ).length) (by pm_omega)
    (okA p offs (dst + 1) (room - 1) oP (by pm_omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := detTB_toDetB (spqrPreambleFin_detTB (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by pm_omega) hw (blk_r la hblk (hlA offs (dst + 1) oP)))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def spqrParsePreambleOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .spqrParsePreamble where
  code := codeSpqrPreamble w; len := (· + 274); req := opReq; x msg := spqrExtra msg.length

@[expose] def atomicSpqrPreambleTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrParsePreamble => some (spqrParsePreambleOp ℓ Pt w)
  | _ => none

private theorem atomicSpqrPreambleTbl_supp (w : Nat) :
    ∀ o io, atomicSpqrPreambleTbl ℓ Pt w o = some io → ∃ h : o = .spqrParsePreamble, h ▸ io = spqrParsePreambleOp ℓ Pt w := by
  intro o io h; cases o with | spqrParsePreamble => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSpqrPreambleTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrPreambleTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrPreambleTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_spqrPreamble ℓ Pt hw a ga la ra Xa hA

theorem spqrParsePreambleOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrParsePreambleOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicSpqrPreambleTbl_OK ℓ Pt w B hw .spqrParsePreamble _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => spqrPreambleFin w dst oF) 274 (fun ρ => spqrExtra (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, spqrParsePreambleOp, Nat.mul_add]; pm_omega) (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  exact (spqrPreambleFin_exitsTouched (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun _ _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hr⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩) (fun _ _ _ => le_rfl)

theorem atomicSpqrPreambleTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrPreambleTbl ℓ Pt w) := by
  intro o io h; cases o with | spqrParsePreamble => cases h; exact spqrParsePreambleOp_OKT ℓ Pt w B hw | _ => cases h

theorem atomicSpqrPreambleTbl_covers_spqrParsePreamble (w : Nat) :
    (atomicSpqrPreambleTbl ℓ Pt w).Covers AtomicPureOp.spqrParsePreamble :=
  Option.some_ne_none _

theorem atomicSpqrPreambleTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v ≤ s .spqrParsePreamble v) :
    TblBnd (atomicSpqrPreambleTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 274 N (fun _ => 0) :=
  singleTbl_bnd (atomicSpqrPreambleTbl_supp ℓ Pt w)
    (fun v => by
      have := hs v
      have hio : (v.length + 31) / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v := by unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; pm_omega
      show spqrExtra v.length ≤ 1377 * 4 + 1377 * s .spqrParsePreamble v; unfold spqrExtra; pm_omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; pm_omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨spqrPreambleFin_length .., (wideSum_of_smallP hN (sp_spqrPreambleFin hN hwN (by pm_omega) ho)).le⟩) le_rfl)

theorem atomicSpqrPreambleTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v ≤ s .spqrParsePreamble v) :
    TblBnd (atomicSpqrPreambleTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 274 N (fun _ => 88) :=
  (atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
