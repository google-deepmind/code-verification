/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import StreamAppendRegs, ProgAt, ramExec appear in public signatures
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec

/-!
# Shared 21-Instruction Packed Bit-Slice Copy Loop (`AutoLinkNativeBitLoop`)

Untrusted proof-compression helper for `Computational/Proofs/WordRAM/Link/**`.
Provides the unified loop specification `bitCopyLoop_exec` shared by `bitSliceAppendCode`
(`TransducerLink2`) and `dropPrefixPackCode` (`BankedChainLinkers`), matching the loop body of
`streamAppendCode` (`NativePhaseReloc`) and eliminating duplicated per-instruction loop proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMProgram
  bitsToNat packBits unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (StreamAppendRegs and_two_pow_div
  bitsToNat_append_single exec_branch_eq_false exec_branch_eq_true exec_jump exec_store
  packBits_length tailBits tailBits_length tailBits_nil tail_word_lt tail_word_writeWords
  unpackWords_getElem unpackWords_length wordsFor_gt_div_of_lt wordsFor_mono writeWords_out
  writeWords_packBits_snoc)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightTouched)

/-- Canonical `21`-instruction bit-slice copy loop starting at `loopPC` (exit at `loopPC + 21`),
identical to the loop bodies of `streamAppendCode`, `bitSliceAppendCode`, and `dropPrefixPackCode`. -/
@[expose] def bitCopyLoopCode {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (loopPC : ℕ) : RAMProgram r :=
  let o := loopPC + 1
  [ .branch (.eq rIdx rSrcLen) (loopPC + 21),
    .bin .mod rTmp1 rIdx rW,
    .bin .shiftLeft rTmp1 rOne rTmp1,
    .bin .div rTmp2 rIdx rW,
    .bin .add rTmp2 rSrcBase rTmp2,
    .load rTmp2 rTmp2,
    .bin .and rTmp2 rTmp2 rTmp1,
    .bin .div rTmp1 rTmp2 rTmp1,
    .bin .add rIdx rIdx rOne,
    .bin .div rTmp3 rDstLen rW,
    .bin .add rTmp3 rDstBase rTmp3,
    .bin .mod rTmp2 rDstLen rW,
    .branch (.eq rTmp2 rZero) (o + 13),
    .jump (o + 14),
    .store rTmp3 rZero,
    .bin .shiftLeft rTmp1 rTmp1 rTmp2,
    .load rTmp2 rTmp3,
    .bin .or rTmp2 rTmp2 rTmp1,
    .store rTmp3 rTmp2,
    .bin .add rDstLen rDstLen rOne,
    .jump loopPC ]

@[simp] theorem bitCopyLoopCode_length {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (loopPC : ℕ) :
    (bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3
      loopPC).length = 21 := rfl

private theorem progAt_slice {r : ℕ} {p seg : RAMProgram r} {basePC off len : ℕ}
    (hP : ProgAt p basePC seg) (sub : RAMProgram r)
    (hLen : sub.length = len) (hOff : off + len ≤ seg.length)
    (hEq : ∀ i (hi : i < len), seg[off + i]'(by omega) = sub[i]'(by omega)) :
    ProgAt p (basePC + off) sub := fun i hi => by
  have hi' : i < len := by omega
  have h1 := hP (off + i) (by omega)
  rw [show basePC + off + i = basePC + (off + i) by omega, h1, hEq i hi']

/-- Universal execution specification for `bitCopyLoopCode` (`21` instructions, `≤ 21 * rem + 1`
steps): copies bits `startIdx .. r0 rSrcLen - 1` from `(rSrcBase, rSrcLen)` onto packed bit stream
`acc` at `(rDstBase, rDstLen)`. -/
theorem bitCopyLoop_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime loopPC : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    (hw : 0 < w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p loopPC (bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 loopPC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ) (startIdx : ℕ) (acc : List Bool)
    (hStartLe : startIdx ≤ r0 rSrcLen)
    (hZero : r0 rZero = 0) (hOne : r0 rOne = 1) (hW : r0 rW = w)
    (hDisj : r0 rSrcBase + wordsFor w (r0 rSrcLen) ≤ r0 rDstBase ∨
      r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx)) ≤ r0 rSrcBase)
    (hFitSLen : Fits w (r0 rSrcLen))
    (hFitSAddr : Fits w (r0 rSrcBase + wordsFor w (r0 rSrcLen)))
    (hFitDLen : Fits w (acc.length + (r0 rSrcLen - startIdx)))
    (hFitDAddr : Fits w (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx)))) :
    let bs := unpackWords w m0 (r0 rSrcBase) (r0 rSrcLen)
    ∀ (rem idx : ℕ) (c : RAMCfg r),
      startIdx ≤ idx →
      idx + rem = r0 rSrcLen →
      c.pc = loopPC →
      c.data.regs rIdx = idx →
      c.data.regs rDstLen = acc.length + (idx - startIdx) →
      c.data.mem = writeWords m0 (r0 rDstBase)
        (packBits w (acc ++ (bs.drop startIdx).take (idx - startIdx))) →
      (∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
        Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx))) →
      c.time + (21 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = loopPC + 21 ∧
        c'.data.regs rDstLen = acc.length + (r0 rSrcLen - startIdx) ∧
        c'.data.mem = writeWords m0 (r0 rDstBase) (packBits w (acc ++ bs.drop startIdx)) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
          Finset.Ico (r0 rDstBase)
            (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx))) ∧
        c'.time ≤ c.time + (21 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c'.data.regs rg = r0 rg := by
  intro bs
  have hbs_len : bs.length = r0 rSrcLen := unpackWords_length hw m0 (r0 rSrcBase) (r0 rSrcLen)
  have hnd := hR.mut_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hDL_I, hDL_1, hDL_2, hDL_3⟩, ⟨hI_1, hI_2, hI_3⟩, ⟨h1_2, h1_3⟩, h2_3, -⟩ := hnd
  have hNeRO : ∀ x y : Fin r, x ∈ [rSrcBase, rSrcLen, rDstBase, rZero, rOne, rW] →
      y ∈ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → x ≠ y := by
    intro x y hx hy heq; subst heq; exact hR.ro_disjoint x hx hy
  let o := loopPC + 1
  let bH1 : RAMProgram r :=
    [ .branch (.eq rIdx rSrcLen) (loopPC + 21),
      .bin .mod rTmp1 rIdx rW, .bin .shiftLeft rTmp1 rOne rTmp1,
      .bin .div rTmp2 rIdx rW, .bin .add rTmp2 rSrcBase rTmp2, .load rTmp2 rTmp2 ]
  let bH2 : RAMProgram r :=
    [ .bin .and rTmp2 rTmp2 rTmp1, .bin .div rTmp1 rTmp2 rTmp1, .bin .add rIdx rIdx rOne,
      .bin .div rTmp3 rDstLen rW, .bin .add rTmp3 rDstBase rTmp3, .bin .mod rTmp2 rDstLen rW ]
  let bTail : RAMProgram r :=
    [ .bin .shiftLeft rTmp1 rTmp1 rTmp2, .load rTmp2 rTmp3,
      .bin .or rTmp2 rTmp2 rTmp1, .store rTmp3 rTmp2, .bin .add rDstLen rDstLen rOne ]
  have hPH1 : ProgAt p loopPC bH1 := by
    simpa only [Nat.add_zero] using progAt_slice (off := 0) (len := 6) hProg bH1 rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
  have hPH2 : ProgAt p (o + 5) bH2 := by
    exact progAt_slice (off := 6) (len := 6) hProg bH2 rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
  have hpo11 : p[o + 11]? = some (.branch (.eq rTmp2 rZero) (o + 13)) := hProg 12 (by simp)
  have hpo12 : p[o + 12]? = some (.jump (o + 14)) := hProg 13 (by simp)
  have hpo13 : p[o + 13]? = some (.store rTmp3 rZero) := hProg 14 (by simp)
  have hPTail : ProgAt p (o + 14) (bTail ++ [.jump loopPC]) := by
    exact progAt_slice (off := 15) (len := 6) hProg (bTail ++ [.jump loopPC]) rfl (by simp)
      fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
  have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have h1_lt_pow : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have n1_O : rOne ≠ rTmp1 := hNeRO _ _ (by simp) (by simp)
  have nI_1 : rIdx ≠ rTmp1 := hI_1
  have nW_1 : rW ≠ rTmp1 := hNeRO _ _ (by simp) (by simp)
  have nSB_2 : rSrcBase ≠ rTmp2 := hNeRO _ _ (by simp) (by simp)
  have nSB_1 : rSrcBase ≠ rTmp1 := hNeRO _ _ (by simp) (by simp)
  have nI_2 : rIdx ≠ rTmp2 := hI_2
  have nO_2 : rOne ≠ rTmp2 := hNeRO _ _ (by simp) (by simp)
  have nDL_I : rDstLen ≠ rIdx := hDL_I
  have nDL_1 : rDstLen ≠ rTmp1 := hDL_1
  have nDL_2 : rDstLen ≠ rTmp2 := hDL_2
  have nDL_3 : rDstLen ≠ rTmp3 := hDL_3
  have nW_I : rW ≠ rIdx := hNeRO _ _ (by simp) (by simp)
  have nW_2 : rW ≠ rTmp2 := hNeRO _ _ (by simp) (by simp)
  have nW_3 : rW ≠ rTmp3 := hNeRO _ _ (by simp) (by simp)
  have nDB_3 : rDstBase ≠ rTmp3 := hNeRO _ _ (by simp) (by simp)
  have nDB_I : rDstBase ≠ rIdx := hNeRO _ _ (by simp) (by simp)
  have nDB_1 : rDstBase ≠ rTmp1 := hNeRO _ _ (by simp) (by simp)
  have nDB_2 : rDstBase ≠ rTmp2 := hNeRO _ _ (by simp) (by simp)
  have n3_2 : rTmp3 ≠ rTmp2 := Ne.symm h2_3
  have n3_1 : rTmp3 ≠ rTmp1 := Ne.symm h1_3
  have n1_2 : rTmp1 ≠ rTmp2 := h1_2
  have n1_3 : rTmp1 ≠ rTmp3 := h1_3
  have n1_I : rTmp1 ≠ rIdx := Ne.symm hI_1
  have nI_3 : rIdx ≠ rTmp3 := hI_3
  have nI_DL : rIdx ≠ rDstLen := Ne.symm hDL_I
  have nZ_2 : rZero ≠ rTmp2 := hNeRO _ _ (by simp) (by simp)
  have nZ_3 : rZero ≠ rTmp3 := hNeRO _ _ (by simp) (by simp)
  have nZ_I : rZero ≠ rIdx := hNeRO _ _ (by simp) (by simp)
  have nZ_1 : rZero ≠ rTmp1 := hNeRO _ _ (by simp) (by simp)
  have nO_3 : rOne ≠ rTmp3 := hNeRO _ _ (by simp) (by simp)
  have nO_I : rOne ≠ rIdx := hNeRO _ _ (by simp) (by simp)
  intro rem
  induction rem with
  | zero =>
      intro idx c hStIdx hsum hpc hIdx hDL hMem hFrame hTc hTime
      have hidx : idx = r0 rSrcLen := by omega
      subst hidx
      have hSL : c.data.regs rSrcLen = r0 rSrcLen := hFrame rSrcLen (hR.ro_disjoint rSrcLen (by simp))
      let c₁ := RAMCfg.mk (loopPC + 21) c.data (c.time + 1) c.queries c.touched
      have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
        exec_branch_eq_true c (by rw [hpc]; exact hProg 0 (by simp)) (by rw [hIdx, hSL]) (by omega)
      have htake : (bs.drop startIdx).take (r0 rSrcLen - startIdx) = bs.drop startIdx :=
        List.take_of_length_le (by simp [hbs_len])
      rw [htake] at hMem
      exact ⟨c₁, hs1, rfl, hDL, hMem, rfl, hTc, by dsimp [c₁]; omega, hFrame⟩
  | succ rem ih =>
      intro idx c hStIdx hsum hpc hIdx hDL hMem hFrame hTc hTime
      have hidx_lt : idx < r0 rSrcLen := by omega
      have hRO_SB : c.data.regs rSrcBase = r0 rSrcBase := hFrame _ (hR.ro_disjoint _ (by simp))
      have hRO_SL : c.data.regs rSrcLen = r0 rSrcLen := hFrame _ (hR.ro_disjoint _ (by simp))
      have hRO_DB : c.data.regs rDstBase = r0 rDstBase := hFrame _ (hR.ro_disjoint _ (by simp))
      have hRO_Z : c.data.regs rZero = 0 := (hFrame _ (hR.ro_disjoint _ (by simp))).trans hZero
      have hRO_1 : c.data.regs rOne = 1 := (hFrame _ (hR.ro_disjoint _ (by simp))).trans hOne
      have hRO_W : c.data.regs rW = w := (hFrame _ (hR.ro_disjoint _ (by simp))).trans hW
      have hIdxMod_lt : idx % w < w := Nat.mod_lt idx hw
      have hPowMod_lt : 2 ^ (idx % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hIdxMod_lt
      have hIdxDiv_lt : idx / w < wordsFor w (r0 rSrcLen) := wordsFor_gt_div_of_lt hw hidx_lt
      let srcWord := m0 (r0 rSrcBase + idx / w)
      let b : Bool := bs[idx]'(by rw [hbs_len]; exact hidx_lt)
      have hb_eq : srcWord.testBit (idx % w) = b :=
        (unpackWords_getElem hw m0 (r0 rSrcBase) (r0 rSrcLen) idx hidx_lt).symm
      let dLen := acc.length + (idx - startIdx)
      let curAcc := acc ++ (bs.drop startIdx).take (idx - startIdx)
      have hcur_len : curAcc.length = dLen := by
        dsimp only [curAcc, dLen]
        rw [List.length_append, List.length_take, List.length_drop, hbs_len]; omega
      have hNextAcc : acc ++ (bs.drop startIdx).take (idx + 1 - startIdx) = curAcc ++ [b] := by
        dsimp only [curAcc, b]
        rw [List.append_assoc]; congr 1
        have hSub : idx + 1 - startIdx = (idx - startIdx) + 1 := by omega
        rw [hSub, List.take_succ_eq_append_getElem (by rw [List.length_drop, hbs_len]; omega)]
        simp only [List.getElem_drop, show startIdx + (idx - startIdx) = idx by omega]
      have hReadSrc : c.data.mem (r0 rSrcBase + idx / w) = srcWord := by
        rw [hMem, writeWords_out]
        rw [packBits_length hw]
        have hwf_le := wordsFor_mono w (show curAcc.length ≤ acc.length + (r0 rSrcLen - startIdx) by omega)
        rcases hDisj with hd | hd
        · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hIdxDiv_lt _) hd)
        · exact Or.inr (le_trans (Nat.add_le_add_left hwf_le _) (le_trans hd (Nat.le_add_right _ _)))
      have hBitVal : (srcWord &&& (1 <<< (idx % w))) / (1 <<< (idx % w)) = if b then 1 else 0 := by
        rw [Nat.one_shiftLeft, and_two_pow_div, hb_eq]
      have hdLen_lt : dLen < acc.length + (r0 rSrcLen - startIdx) := by dsimp [dLen]; omega
      have hdDiv_lt : dLen / w < wordsFor w (acc.length + (r0 rSrcLen - startIdx)) :=
        wordsFor_gt_div_of_lt hw hdLen_lt
      have hdMod_lt : dLen % w < w := Nat.mod_lt dLen hw
      let bitN := if b then 1 else 0
      let shVal := bitN <<< (dLen % w)
      have hFitShVal : Fits w shVal := by
        unfold Fits; dsimp only [shVal, bitN]
        cases b
        · simp [Nat.two_pow_pos w]
        · simpa [Nat.one_shiftLeft] using Nat.pow_lt_pow_right (by omega) hdMod_lt
      -- 1. Head part 1 (`loopPC .. o + 4`, 6 steps):
      let r5 : Fin r → ℕ :=
        Function.update (Function.update c.data.regs rTmp1 (1 <<< (idx % w))) rTmp2 srcWord
      let c5 : RAMCfg r :=
        ⟨o + 5, ⟨r5, c.data.mem⟩, c.time + 6, c.queries, insert (r0 rSrcBase + idx / w) c.touched⟩
      have hsH1 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bH1)
        hPH1 hpc
        (by
          simp only [bH1, AutoLinkNativeRamExec.straightOk, AutoLinkNativeRamExec.ramCondProp,
            RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne n1_O, Function.update_of_ne nI_1, Function.update_of_ne nW_1,
            Function.update_of_ne nSB_2, Function.update_of_ne nSB_1,
            hIdx, hRO_SL, hRO_W, hRO_1, hRO_SB]
          refine ⟨by omega, lt_of_lt_of_le hIdxMod_lt hlt_pow.le,
            by unfold Fits; simpa [Nat.one_shiftLeft] using hPowMod_lt,
            by unfold Fits at hFitSLen ⊢; have := Nat.div_le_self idx w; omega,
            by unfold Fits at hFitSAddr ⊢; omega, trivial⟩)
        (by dsimp [bH1]; omega)
      have hC5Eq : RAMCfg.mk (loopPC + bH1.length) (straightData bH1 c.data)
          (c.time + bH1.length) c.queries (straightTouched bH1 c.data c.touched) = c5 := by
        have hReg5 : (straightData bH1 c.data).regs = r5 := by
          funext rg
          simp only [bH1, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne n1_O, Function.update_of_ne nI_1, Function.update_of_ne nW_1,
            Function.update_of_ne nSB_2, Function.update_of_ne nSB_1,
            hIdx, hRO_W, hRO_1, hRO_SB, hReadSrc, r5]
          by_cases h2 : rg = rTmp2
          · subst h2; simp
          · by_cases h1 : rg = rTmp1
            · subst h1; simp [Function.update_of_ne h2]
            · simp [Function.update_of_ne h2, Function.update_of_ne h1]
        have hTc5 : straightTouched bH1 c.data c.touched = insert (r0 rSrcBase + idx / w) c.touched := by
          simp only [bH1, straightTouched, RAMData.set, RAMBinOp.eval,
            Function.update_self, Function.update_of_ne n1_O, Function.update_of_ne nI_1,
            Function.update_of_ne nW_1, Function.update_of_ne nSB_2, Function.update_of_ne nSB_1,
            hIdx, hRO_W, hRO_SB]
        have hData5 : straightData bH1 c.data = ⟨r5, c.data.mem⟩ := by rw [← hReg5]; rfl
        dsimp only [c5, o]; rw [hData5, hTc5]; rfl
      have hStep1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c5 :=
        hsH1.trans (congrArg _ hC5Eq)
      -- 2. Head part 2 (`o + 5 .. o + 10`, 6 steps):
      let r11 : Fin r → ℕ :=
        Function.update
          (Function.update
            (Function.update
              (Function.update c.data.regs rTmp1 bitN)
              rIdx (idx + 1))
            rTmp3 (r0 rDstBase + dLen / w))
          rTmp2 (dLen % w)
      let c11 : RAMCfg r := ⟨o + 11, ⟨r11, c.data.mem⟩, c5.time + 6, c.queries, c5.touched⟩
      have hR5_I : r5 rIdx = idx := by simp [r5, Function.update_of_ne nI_2, Function.update_of_ne nI_1, hIdx]
      have hR5_O : r5 rOne = 1 := by simp [r5, Function.update_of_ne nO_2, Function.update_of_ne n1_O, hRO_1]
      have hR5_W : r5 rW = w := by simp [r5, Function.update_of_ne nW_2, Function.update_of_ne nW_1, hRO_W]
      have hR5_DL : r5 rDstLen = dLen := by simp [r5, Function.update_of_ne nDL_2, Function.update_of_ne nDL_1, hDL, dLen]
      have hR5_DB : r5 rDstBase = r0 rDstBase := by simp [r5, Function.update_of_ne nDB_2, Function.update_of_ne nDB_1, hRO_DB]
      have hR5_T1 : r5 rTmp1 = 1 <<< (idx % w) := by simp [r5, Function.update_of_ne n1_2]
      have hR5_T2 : r5 rTmp2 = srcWord := by simp [r5]
      have hsH2 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bH2)
        hPH2 (c := c5) rfl
        (by
          simp only [bH2, c5, AutoLinkNativeRamExec.straightOk, RAMData.set,
            RAMBinOp.eval, Function.update_self, Function.update_of_ne n1_2,
            Function.update_of_ne nI_1, Function.update_of_ne nI_2, Function.update_of_ne n1_O,
            Function.update_of_ne nO_2, Function.update_of_ne nDL_I, Function.update_of_ne nDL_1,
            Function.update_of_ne nDL_2, Function.update_of_ne nDL_3, Function.update_of_ne nW_I,
            Function.update_of_ne nW_1, Function.update_of_ne nW_2, Function.update_of_ne nW_3,
            Function.update_of_ne nDB_3, Function.update_of_ne nDB_I, Function.update_of_ne nDB_1,
            Function.update_of_ne nDB_2, hR5_T1, hR5_T2, hR5_I, hR5_O, hR5_W, hR5_DL, hR5_DB,
            hBitVal]
          refine ⟨by unfold Fits; rw [Nat.one_shiftLeft]; exact lt_of_le_of_lt Nat.and_le_right hPowMod_lt,
            by unfold Fits; cases b <;> simp [h1_lt_pow, Nat.two_pow_pos w],
            by unfold Fits at hFitSLen ⊢; omega,
            by unfold Fits at hFitDLen ⊢; have := Nat.div_le_self dLen w; omega,
            by unfold Fits at hFitDAddr ⊢; omega,
            lt_of_lt_of_le hdMod_lt hlt_pow.le, trivial⟩)
        (by dsimp [bH2, c5]; omega)
      have hC11Eq : RAMCfg.mk (o + 5 + bH2.length) (straightData bH2 c5.data)
          (c5.time + bH2.length) c5.queries (straightTouched bH2 c5.data c5.touched) = c11 := by
        have hReg11 : (straightData bH2 c5.data).regs = r11 := by
          funext rg
          simp only [bH2, c5, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne n1_2, Function.update_of_ne nI_1, Function.update_of_ne nI_2,
            Function.update_of_ne n1_O, Function.update_of_ne nO_2, Function.update_of_ne nDL_I,
            Function.update_of_ne nDL_1, Function.update_of_ne nDL_2, Function.update_of_ne nDL_3,
            Function.update_of_ne nW_I, Function.update_of_ne nW_1, Function.update_of_ne nW_2,
            Function.update_of_ne nW_3, Function.update_of_ne nDB_3, Function.update_of_ne nDB_I,
            Function.update_of_ne nDB_1, Function.update_of_ne nDB_2,
            hR5_T1, hR5_T2, hR5_I, hR5_O, hR5_W, hR5_DL, hR5_DB, hBitVal, r11, bitN]
          by_cases h2 : rg = rTmp2
          · subst h2; simp
          · by_cases h3 : rg = rTmp3
            · subst h3; simp [Function.update_of_ne h2]
            · by_cases hI : rg = rIdx
              · subst hI; simp [Function.update_of_ne h2, Function.update_of_ne h3]
              · by_cases h1 : rg = rTmp1
                · subst h1; simp [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne hI]
                · simp [r5, Function.update_of_ne h2, Function.update_of_ne h3,
                    Function.update_of_ne hI, Function.update_of_ne h1]
        have hData11 : straightData bH2 c5.data = ⟨r11, c.data.mem⟩ := by rw [← hReg11]; rfl
        dsimp only [c11, bH2, straightTouched]
        rw [hData11]; rfl
      have hStep2 : ramExec (spec := spec) w p maxTime c5 = ramExec (spec := spec) w p maxTime c11 :=
        hsH2.trans (congrArg _ hC11Eq)
      have h11_T1 : c11.data.regs rTmp1 = bitN := by
        simp [c11, r11, Function.update_of_ne n1_2, Function.update_of_ne n1_3, Function.update_of_ne n1_I]
      have h11_T2 : c11.data.regs rTmp2 = dLen % w := by simp [c11, r11]
      have h11_T3 : c11.data.regs rTmp3 = r0 rDstBase + dLen / w := by
        simp [c11, r11, Function.update_of_ne n3_2]
      have h11_Idx : c11.data.regs rIdx = idx + 1 := by
        simp [c11, r11, Function.update_of_ne nI_2, Function.update_of_ne nI_3]
      have h11_Z : c11.data.regs rZero = 0 := by
        simp [c11, r11, Function.update_of_ne nZ_2, Function.update_of_ne nZ_3,
          Function.update_of_ne nZ_I, Function.update_of_ne nZ_1, hRO_Z]
      have h11_O : c11.data.regs rOne = 1 := by
        simp [c11, r11, Function.update_of_ne nO_2, Function.update_of_ne nO_3,
          Function.update_of_ne nO_I, Function.update_of_ne n1_O, hRO_1]
      have h11_DL : c11.data.regs rDstLen = dLen := by
        simp [c11, r11, Function.update_of_ne nDL_2, Function.update_of_ne nDL_3,
          Function.update_of_ne nDL_I, Function.update_of_ne nDL_1, hDL, dLen]
      -- 3. Branch at `o + 11`: zero-init fresh destination word iff `dLen % w = 0` (2 steps):
      have hBranch14 :
          ∃ c14 : RAMCfg r,
            ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c14 ∧
            c14.pc = o + 14 ∧ c14.data.regs = r11 ∧ c14.queries = c.queries ∧
            c14.time = c.time + 14 ∧
            c14.touched ⊆ insert (r0 rDstBase + dLen / w) c5.touched ∧
            c14.data.mem (r0 rDstBase + dLen / w) ||| shVal = bitsToNat (tailBits w curAcc ++ [b]) ∧
            Function.update c14.data.mem (r0 rDstBase + dLen / w)
              (bitsToNat (tailBits w curAcc ++ [b])) =
              writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
        by_cases hmod0 : dLen % w = 0
        · let c13 := RAMCfg.mk (o + 13) c11.data (c11.time + 1) c11.queries c11.touched
          let c14 := RAMCfg.mk (o + 14)
            ⟨r11, Function.update c.data.mem (r0 rDstBase + dLen / w) 0⟩
            (c13.time + 1) c13.queries (insert (r0 rDstBase + dLen / w) c13.touched)
          have hb1 : ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c13 :=
            exec_branch_eq_true c11 hpo11 (by rw [h11_T2, h11_Z, hmod0]) (by dsimp [c11, c5]; omega)
          have hb2 : ramExec (spec := spec) w p maxTime c13 = ramExec (spec := spec) w p maxTime c14 :=
            exec_store c13 hpo13 h11_T3 h11_Z (by dsimp [c13, c11, c5]; omega)
          have hmodAcc : curAcc.length % w = 0 := by rwa [hcur_len]
          refine ⟨c14, hb1.trans hb2, rfl, rfl, rfl, rfl,
            Finset.Subset.refl _, ?_, ?_⟩
          · dsimp only [c14, shVal, bitN]
            rw [Function.update_self, tailBits_nil hmodAcc, hmod0]; cases b <;> simp [bitsToNat]
          · dsimp only [c14]
            rw [Function.update_idem, hMem, ← hcur_len, writeWords_packBits_snoc hw]
        · let c12 := RAMCfg.mk (o + 12) c11.data (c11.time + 1) c11.queries c11.touched
          let c14 := RAMCfg.mk (o + 14) c12.data (c12.time + 1) c12.queries c12.touched
          have hb1 : ramExec (spec := spec) w p maxTime c11 = ramExec (spec := spec) w p maxTime c12 :=
            exec_branch_eq_false c11 hpo11 (by rw [h11_T2, h11_Z]; exact hmod0) (by dsimp [c11, c5]; omega)
          have hb2 : ramExec (spec := spec) w p maxTime c12 = ramExec (spec := spec) w p maxTime c14 :=
            exec_jump c12 hpo12 (by dsimp [c12, c11, c5]; omega)
          have hmodAcc : curAcc.length % w ≠ 0 := by rwa [hcur_len]
          refine ⟨c14, hb1.trans hb2, rfl, rfl, rfl, rfl,
            Finset.subset_insert _ _, ?_, ?_⟩
          · dsimp only [c14, c12, c11, shVal, bitN]
            rw [hMem, ← hcur_len, tail_word_writeWords hw m0 (r0 rDstBase) curAcc hmodAcc,
              bitsToNat_append_single, tailBits_length]
          · dsimp only [c14, c12, c11]
            rw [hMem, ← hcur_len, writeWords_packBits_snoc hw]
      obtain ⟨c14, hs14, hpc14, hregs14, hq14, ht14, htc14, hOrWord, hUpdMem⟩ := hBranch14
      -- 4. Straight-line tail + jump back to `loopPC` (`o + 14 .. o + 19`, 6 steps):
      let newW := bitsToNat (tailBits w curAcc ++ [b])
      let r20 : Fin r → ℕ :=
        Function.update (Function.update (Function.update r11 rTmp1 shVal) rTmp2 newW) rDstLen (dLen + 1)
      let c20 : RAMCfg r :=
        ⟨loopPC, ⟨r20, writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b]))⟩,
          c14.time + 6, c14.queries, insert (r0 rDstBase + dLen / w) c14.touched⟩
      have h14_T1 : c14.data.regs rTmp1 = bitN := by rw [hregs14]; exact h11_T1
      have h14_T2 : c14.data.regs rTmp2 = dLen % w := by rw [hregs14]; exact h11_T2
      have h14_T3 : c14.data.regs rTmp3 = r0 rDstBase + dLen / w := by rw [hregs14]; exact h11_T3
      have h14_DL : c14.data.regs rDstLen = dLen := by rw [hregs14]; exact h11_DL
      have h14_O : c14.data.regs rOne = 1 := by rw [hregs14]; exact h11_O
      have hsTail := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime)
        (is := bTail) hPTail hpc14
        (by
          simp only [bTail, AutoLinkNativeRamExec.straightOk, RAMData.set,
            RAMBinOp.eval, Function.update_self, Function.update_of_ne n3_1,
            Function.update_of_ne n1_2, Function.update_of_ne nDL_2,
            Function.update_of_ne nDL_1, Function.update_of_ne nO_2, Function.update_of_ne n1_O,
            h14_T1, h14_T2, h14_T3, h14_DL, h14_O]
          exact ⟨hFitShVal, by rw [show _ ||| shVal = newW from hOrWord]; exact tail_word_lt hw curAcc b,
            by unfold Fits at hFitDLen ⊢; dsimp [dLen]; omega, trivial⟩)
        (by dsimp [bTail]; omega)
      have hC20Eq : RAMCfg.mk loopPC (straightData bTail c14.data)
          (c14.time + (bTail.length + 1)) c14.queries (straightTouched bTail c14.data c14.touched) = c20 := by
        have hReg20 : (straightData bTail c14.data).regs = r20 := by
          funext rg
          simp only [bTail, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne n3_1, Function.update_of_ne n1_2, Function.update_of_ne n3_2,
            Function.update_of_ne nDL_2, Function.update_of_ne nDL_1, Function.update_of_ne nO_2,
            Function.update_of_ne n1_O, h14_T1, h14_T2, h14_T3, h14_DL, h14_O, r20]
          rw [show c14.data.mem (r0 rDstBase + dLen / w) ||| shVal = newW from hOrWord, hregs14]
          by_cases hDL' : rg = rDstLen
          · subst hDL'; simp
          · by_cases h2 : rg = rTmp2
            · subst h2; simp [Function.update_of_ne hDL']
            · by_cases h1 : rg = rTmp1
              · subst h1; simp [Function.update_of_ne hDL', Function.update_of_ne h2, shVal]
              · simp [Function.update_of_ne hDL', Function.update_of_ne h2, Function.update_of_ne h1]
        have hMem20 : (straightData bTail c14.data).mem =
            writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
          simp only [bTail, straightData, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne n3_1, Function.update_of_ne n1_2, Function.update_of_ne n3_2,
            h14_T1, h14_T2, h14_T3]
          rw [show c14.data.mem (r0 rDstBase + dLen / w) ||| shVal = newW from hOrWord]
          exact hUpdMem
        have hTc20 : straightTouched bTail c14.data c14.touched =
            insert (r0 rDstBase + dLen / w) c14.touched := by
          simp only [bTail, straightTouched, RAMData.set, RAMBinOp.eval,
            Function.update_self, Function.update_of_ne n3_1, Function.update_of_ne n3_2,
            h14_T3, Finset.insert_idem]
        have hData20 : straightData bTail c14.data =
            ⟨r20, writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b]))⟩ := by
          rw [← hReg20, ← hMem20]
        dsimp only [c20]; rw [hData20, hTc20]; rfl
      have hStep4 : ramExec (spec := spec) w p maxTime c14 = ramExec (spec := spec) w p maxTime c20 :=
        hsTail.trans (congrArg _ hC20Eq)
      have hFr20 : ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c20.data.regs rg = r0 rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        obtain ⟨hA, hI, h1, h2, h3⟩ := hrg
        simp only [c20, r20, r11, Function.update_of_ne hA, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne hI]
        exact hFrame rg (by simp [hA, hI, h1, h2, h3])
      have h20_Idx : c20.data.regs rIdx = idx + 1 := by
        simp only [c20, r20, Function.update_of_ne nI_DL, Function.update_of_ne nI_2,
          Function.update_of_ne nI_1]
        exact h11_Idx
      have h20_DL : c20.data.regs rDstLen = acc.length + (idx + 1 - startIdx) := by
        simp only [c20, r20, Function.update_self, dLen]; omega
      have h20_Tc : c20.touched ⊆
          t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcLen)) ∪
          Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (acc.length + (r0 rSrcLen - startIdx))) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx14
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdDiv_lt _⟩)
        · rcases Finset.mem_insert.1 (htc14 hx14) with rfl | hx5
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdDiv_lt _⟩)
          · rcases Finset.mem_insert.1 hx5 with rfl | hxc
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hIdxDiv_lt _⟩))
            · exact hTc hxc
      obtain ⟨c_end, hsEnd, hpcE, hDLE, hMemE, hqE, hTcE, htE, hFrE⟩ :=
        ih (idx + 1) c20 (by omega) (by omega) rfl h20_Idx h20_DL
          (by dsimp [c20]; rw [hNextAcc]) hFr20 h20_Tc (by dsimp [c20]; omega)
      exact ⟨c_end, hStep1.trans (hStep2.trans (hs14.trans (hStep4.trans hsEnd))),
        hpcE, hDLE, hMemE, hqE.trans hq14, hTcE, by dsimp [c20] at htE; omega, hFrE⟩

end Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop
