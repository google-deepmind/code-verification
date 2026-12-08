/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import linkRegs, CapMode, ProgAt, CoupPure, OracleRAMTransducer appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import HubCtx, BankedChain, linkGameAdv1, linkPrefixAdv2 build on TransducerCompose
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-! # Banked Multi-Stage Word-RAM Chain & `PrimHub` Execution Specifications (`BankedChainLink`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainLink

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMData RAMProgram ShortAnsAt packBits restrictAnsAt
  specAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (straightOk straightData
  straightTouched straightWrittenRegs straightHasStore straightHasMem
  straightData_regs_of_not_mem straightData_mem_of_no_store straightTouched_of_no_mem
  ramExec_straight ramExec_straight_jump)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec capReg capReg_ne_fA
  capReg_ne_fR capReg_ne_sys fA fR fR_injective fR_ne_fA leafBitTag linkRegs modeNumClasses
  packBits_length packBits_mem_lt queryDispatchCode queryDispatchLen regALen regAOut regAPtr
  regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3
  regW regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length
  wordsFor_ge wordsFor_le wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubFlipTagEntryPC hubFlipTagPairCode
  hubFlipTagPairCode_length hubLiftInr2EntryPC hubLiftInr2PostSubCode hubLiftInr2PostSubCode_length
  hubLiftInr2PreSubCode hubLiftInr2PreSubCode_length hubLiftInrRawEntryPC hubLiftInrRawPairCode
  hubLiftInrRawPairCode_length hubPassEntryCode hubPassEntryCode_length hubPassEntryPC hubRetTreePC
  hubStripFalseEntryPC hubStripFalsePairCode hubStripFalsePairCode_length idxTableCode
  idxTableCode_exec idxTableCode_length primHubTailCode queryDispatch_exec_short regHubCaller
  regHubSaveOut regHubWrap wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length)

/-! ## §1. 5-Way `O(words)` `PrimHub` Execution Specifications & Glue Bit Bounds -/

section PrimHubExec

/-- Register preservation predicate across any `PrimHub` invocation (with `clsL` decremented). -/
@[expose] def IsHubSavedReg {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    (rg : Fin (linkRegs r_R r_A)) : Prop :=
  rg ∉ ([regHubWrap hr, regHubSaveOut hr, capReg clsL, regStage, regALen, regAOut,
    regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused] : List _)

theorem isHubSavedReg_sys {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) {k : ℕ} (hk : k < 22)
    (hNot69 : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9)
    (hNotSc : k ≠ 5 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧
      k ≠ 18 ∧ k ≠ 19 ∧ k ≠ 20 ∧ k ≠ 21) :
    IsHubSavedReg (r_A := r_A) hr clsL (sysReg k hk) := by
  unfold IsHubSavedReg; ram_not_mem [regHubWrap, regHubSaveOut]

theorem isHubSavedReg_regZero {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regZero :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regOne {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regOne :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regW {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regW :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regRetIdx {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regRetIdx :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_fR {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) (j : Fin r_R)
    (hj1 : j.val ≠ 1) (hj2 : j.val ≠ 2) :
    IsHubSavedReg (r_A := r_A) hr clsL (fR j) := by
  unfold IsHubSavedReg; ram_not_mem [regHubWrap, regHubSaveOut]

theorem isHubSavedReg_fA {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) (j : Fin r_A) :
    IsHubSavedReg hr clsL (fA j) := by
  unfold IsHubSavedReg; ram_not_mem [regHubWrap, regHubSaveOut]

theorem isHubSavedReg_otherCap {r_R r_A : ℕ} (hr : 3 ≤ r_R) {clsL c' : Fin 4} (hNe : c' ≠ clsL) :
    IsHubSavedReg (r_A := r_A) hr clsL (capReg c') := by
  have hNeV : c'.val ≠ clsL.val := fun h => hNe (Fin.ext h)
  unfold IsHubSavedReg; ram_not_mem [regHubWrap, regHubSaveOut]

private theorem not_mem_post_mid_fR {r_R r_A : ℕ} (i : Fin r_R) (clsL : Fin 4) :
    fR (r_A := r_A) i ∉ ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) := by
  ram_not_mem

private theorem not_mem_shift_fR {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A) i ∉ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2] : List _) ∧
    fR (r_A := r_A) i ∉ ([regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] : List _) :=
  ⟨by ram_not_mem, by ram_not_mem⟩

/-- Writing `packBits w bs` preserves `< 2 ^ w` on every memory cell. -/
theorem writeWords_packBits_lt {w : ℕ} {mem : ℕ → ℕ}
    (hMem : ∀ a, mem a < 2 ^ w) (dst : ℕ) (bs : List Bool) :
    ∀ a, writeWords mem dst (packBits w bs) a < 2 ^ w := fun a => by
  by_cases ha : dst ≤ a ∧ a < dst + (packBits w bs).length
  · have hlt : a - dst < (packBits w bs).length := by omega
    rw [show a = dst + (a - dst) by omega, writeWords_in mem dst _ (a - dst) hlt]
    exact packBits_mem_lt bs (List.getElem_mem hlt)
  · rw [writeWords_out mem dst _ a (by omega)]; exact hMem a

theorem unpackWords_update_out {w : ℕ} (m : ℕ → ℕ) (addr v src len : ℕ)
    (hOut : addr < src ∨ src + wordsFor w len ≤ addr) :
    unpackWords w (Function.update m addr v) src len = unpackWords w m src len :=
  unpackWords_congr w src len fun _ _ => Function.update_of_ne (by omega) _ _

theorem decode_sum_inl_cons {α β : Type} [BitCodec α] [BitCodec β]
    {rest rem : List Bool} {a : α} (h : BitCodec.decode (α := α) rest = some (a, rem)) :
    BitCodec.decode (α := α ⊕ β) (false :: rest) = some (.inl a, rem) := by simp [BitCodec.decode, h]

theorem decode_sum_inr_cons {α β : Type} [BitCodec α] [BitCodec β]
    {rest rem : List Bool} {b : β} (h : BitCodec.decode (α := β) rest = some (b, rem)) :
    BitCodec.decode (α := α ⊕ β) (true :: rest) = some (.inr b, rem) := by simp [BitCodec.decode, h]

theorem decode_sum_eq_inl {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α} (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    1 ≤ bs.length ∧ bs.head? = some false ∧ BitCodec.decode (α := α) (bs.drop 1) = some (a, rem) := by
  rcases bs with _ | ⟨b0, rest⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', tail⟩, ha, heq⟩ := h; cases heq; exact ⟨by simp, rfl, ha⟩
    · simp [BitCodec.decode] at h

/-- Validated static context for a unified `queryDispatchCode` + `primHubTailCode` instance. -/
structure HubCtx {r_R r_A : ℕ} (hr : 3 ≤ r_R) (w maxTime abortPC dPC : ℕ)
    (mode : CapMode) (hubBuf1 hubBuf2 bufWords : ℕ)
    (retTargets : List ℕ) (faultPC : ℕ)
    (p : RAMProgram (linkRegs r_R r_A)) : Prop where
  hw : 3 ≤ w
  hNotU : mode ≠ .uncapped
  hDisp : ProgAt p dPC (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC)
  hTail : ProgAt p (dPC + queryDispatchLen mode)
    (primHubTailCode hr hubBuf1 hubBuf2 dPC (dPC + queryDispatchLen mode) retTargets faultPC)
  hBufPos : 4 ≤ bufWords
  hBufDisj : hubBuf1 + bufWords ≤ hubBuf2
  hFitBuf1End : Fits w (hubBuf1 + bufWords)
  hFitBuf2End : Fits w (hubBuf2 + bufWords)
  hFitDPC : Fits w dPC
  hRetsFit : retTargets.length < 2 ^ w

/-- Extract all 8 sub-program `ProgAt` certificates from `HubCtx.hTail`. -/
theorem HubCtx.subProgs {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p) :
    let afterDPC := dPC + queryDispatchLen mode
    ProgAt p afterDPC
      (idxTableCode (regHubWrap hr) regTmp1 0
        [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388]
        faultPC) ∧
    ProgAt p (afterDPC + 11) (hubPassEntryCode hr dPC) ∧
    ProgAt p (afterDPC + 15) (hubStripFalsePairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 81) (hubLiftInr2PreSubCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 174) (hubLiftInr2PostSubCode hr hubBuf1 hubBuf2 afterDPC) ∧
    ProgAt p (afterDPC + 260) (hubLiftInrRawPairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 325) (hubFlipTagPairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 447) (idxTableCode (regHubCaller hr) regTmp1 0 retTargets faultPC) := by
  dsimp only; set afterDPC := dPC + queryDispatchLen mode
  have hAll : ProgAt p afterDPC (primHubTailCode hr hubBuf1 hubBuf2 dPC afterDPC retTargets faultPC) := H.hTail
  unfold primHubTailCode at hAll
  obtain ⟨h06, h70⟩ := ProgAt.split_append hAll; obtain ⟨h05, h60⟩ := ProgAt.split_append h06
  obtain ⟨h04, h50⟩ := ProgAt.split_append h05; obtain ⟨h03, h40⟩ := ProgAt.split_append h04
  obtain ⟨h02, h30⟩ := ProgAt.split_append h03; obtain ⟨h01, h20⟩ := ProgAt.split_append h02
  obtain ⟨h0, h10⟩ := ProgAt.split_append h01
  refine ⟨h0,
    by simpa [List.length_append, idxTableCode_length] using h10,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length] using h20,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
        hubStripFalsePairCode_length] using h30,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
        hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length] using h40,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
        hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
        hubLiftInr2PostSubCode_length] using h50,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
        hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
        hubLiftInr2PostSubCode_length, hubLiftInrRawPairCode_length] using h60,
    by simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
        hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
        hubLiftInr2PostSubCode_length, hubLiftInrRawPairCode_length,
        hubFlipTagPairCode_length] using h70⟩

/-- Post-dispatch jump-table targets indexed by `wrapIdx : Fin 5`. -/
@[expose] def hubPostTargets (afterDPC : ℕ) : List ℕ :=
  [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388]

/-- Common post-condition of a `PrimHub` call returning `bits` at `retPC` within `stepBound`. -/
abbrev HubNextOK {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    (w hubBuf1 hubBuf2 bufWords retPC stepBound : ℕ)
    (c nextC : RAMCfg (linkRegs r_R r_A)) (bits : List Bool) : Prop :=
  nextC.pc = retPC ∧
  nextC.data.regs regOutLen = bits.length ∧
  nextC.data.regs regAOut = c.data.regs regAOut ∧
  nextC.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
  (∀ rg : Fin (linkRegs r_R r_A),
    IsHubSavedReg hr clsL rg → nextC.data.regs rg = c.data.regs rg) ∧
  (∀ j (hj : j < (packBits w bits).length),
    nextC.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
  (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
    (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
    nextC.data.mem a = c.data.mem a) ∧
  (∀ a, nextC.data.mem a < 2 ^ w) ∧
  nextC.queries = c.queries + 1 ∧
  nextC.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
    Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
    Finset.Ico (c.data.regs regAOut) (c.data.regs regAOut + (packBits w bits).length) ∪
    Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
  nextC.time ≤ stepBound

abbrev HubRetOK {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    (w maxTime hubBuf1 hubBuf2 bufWords retPC stepBound callerID : ℕ)
    (c c_ret : RAMCfg (linkRegs r_R r_A)) (bits : List Bool) : Prop :=
  HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords retPC stepBound c c_ret bits ∧
  c_ret.time + 2 * (callerID + 1) ≤ maxTime ∧
  c_ret.time + 2 * (callerID + 1) ≤ stepBound

/-- Generic factored `PrimHub` execution combinator: combines any deterministic pre-shim
(`c → c_d`), the shared `queryDispatch_exec_short` at `dPC`, the `wrapIdx` post-dispatch table,
any deterministic post-shim (`c_w ans → c_ret`), and the `callerID` return table (`retTargets`). -/
theorem hubExec_of_pre_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    (wrapIdx : Fin 5) {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {q : spec.Domain} {rem : List Bool} (hPred : clsPred clsL q = true)
    {ansBudget : spec.Domain → ℕ}
    (callerBits : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → List Bool)
    (stepBound : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → ℕ)
    (c c_d : RAMCfg (linkRegs r_R r_A))
    (_ : c.data.regs regZero = 0) (_ : c.data.regs regOne = 1)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hsPre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d)
    (hpcPre : c_d.pc = dPC)
    (hHWPre : c_d.data.regs (regHubWrap hr) = wrapIdx.val)
    (hZPre : c_d.data.regs regZero = 0) (hOPre : c_d.data.regs regOne = 1)
    (hCapPre : c_d.data.regs (capReg clsL) = c.data.regs (capReg clsL))
    (_ : ∀ rg : Fin (linkRegs r_R r_A),
      IsHubSavedReg hr clsL rg → c_d.data.regs rg = c.data.regs rg)
    (hLenFitPre : Fits w (c_d.data.regs regALen))
    (hInFitPre : Fits w (c_d.data.regs regTmp1 + wordsFor w (c_d.data.regs regALen)))
    (hMemFitsPre : ∀ a, c_d.data.mem a < 2 ^ w)
    (_ : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a)
    (hDecPre : BitCodec.decode (α := spec.Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (q, rem))
    (hqPre : c_d.queries = c.queries)
    (_ : c_d.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
      Finset.Ico (c.data.regs regAPtr)
        (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
      Finset.Ico hubBuf1 (hubBuf2 + bufWords))
    (hDispPreTime : c_d.time + 12 + wordsFor w (c_d.data.regs regALen) ≤ maxTime)
    (hDispAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w rawBits.length ∧ Fits w (c_d.data.regs regTmp2 + (packBits w rawBits).length) ∧
      c_d.time + 12 + 2 * (wrapIdx.val + 1) + wordsFor w (c_d.data.regs regALen) +
        (packBits w rawBits).length ≤ maxTime)
    (hPostStep : ∀ (ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a })
        (c_w : RAMCfg (linkRegs r_R r_A)),
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let afterDPC := dPC + queryDispatchLen mode
      c_w.pc = (hubPostTargets afterDPC)[wrapIdx.val]'(by simp [hubPostTargets]) →
      c_w.data.regs regOutLen = rawBits.length →
      c_w.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 →
      (∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) →
        c_w.data.regs rg = c_d.data.regs rg) →
      c_w.data.mem = writeWords c_d.data.mem (c_d.data.regs regTmp2) (packBits w rawBits) →
      (∀ a, c_w.data.mem a < 2 ^ w) →
      c_w.queries = c.queries + 1 →
      c_w.touched ⊆ insert (c_d.data.regs regTmp1) c_d.touched ∪
        Finset.Ico (c_d.data.regs regTmp1)
          (c_d.data.regs regTmp1 + wordsFor w (c_d.data.regs regALen)) ∪
        Finset.Ico (c_d.data.regs regTmp2)
          (c_d.data.regs regTmp2 + (packBits w rawBits).length) →
      c_w.time ≤ c_d.time + 12 + 2 * (wrapIdx.val + 1) +
        wordsFor w (c_d.data.regs regALen) + (packBits w rawBits).length →
      ∃ c_ret : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c_w = ramExec (spec := spec) w p maxTime c_ret ∧
        HubRetOK hr clsL w maxTime hubBuf1 hubBuf2 bufWords (hubRetTreePC afterDPC)
          (stepBound ans) callerID c c_ret (callerBits ans)) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (stepBound ans) c (nextC ans) (callerBits ans) := by
  obtain ⟨hWrapTbl, -, -, -, -, -, -, hRetTbl⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  have hTagPre : leafBitTag mode clsL (c_d.data.mem (c_d.data.regs regTmp1)) :=
    hMode.decode_tag hCls hDecPre hPred
  obtain ⟨midC, hSimQ, hMid⟩ :=
    queryDispatch_exec_short (spec := spec) (ansBudget := ansBudget) (maxTime := maxTime)
      (by have := H.hw; omega) H.hNotU hCls H.hDisp c_d hpcPre hZPre hOPre
      (by rw [hCapPre]; exact hCapPos) (by rw [hCapPre]; exact hCapFit)
      hLenFitPre hInFitPre (hMemFitsPre _) hTagPre hDecPre
      (fun ans => by obtain ⟨h1, h2, h3⟩ := hDispAnsFit ans; exact ⟨h1, h2, by omega⟩) hDispPreTime
  have hAll : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      ∃ c_end : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime (midC ans) = ramExec (spec := spec) w p maxTime c_end ∧
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (stepBound ans) c c_end (callerBits ans) := by
    intro ans
    obtain ⟨hpcM, hOLM, hCapM, hFrM, hMemM, hqM, hTcM, htM⟩ := hMid ans
    obtain ⟨_, _, hTAns⟩ := hDispAnsFit ans
    have hHWM : (midC ans).data.regs (regHubWrap hr) = wrapIdx.val :=
      (hFrM _ (by simp [regHubWrap, (sysReg_ne_fR _ _ _).symm, (capReg_ne_fR clsL _).symm])).trans hHWPre
    have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) H.hw)
    obtain ⟨c_w, hsW, hpcW, hFrW, hMemW, hqW, hTcW, htW⟩ :=
      idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
        (sysReg_ne_fR _ _ _).symm 0 wrapIdx.val afterDPC faultPC
        (hubPostTargets afterDPC) (by simp [hubPostTargets]) hWrapTbl (midC ans) hpcM
        (by simpa [regHubWrap] using hHWM) (by unfold Fits; omega) (by omega)
    have hT1NeOL : regOutLen (r_R := r_R) (r_A := r_A) ≠ regTmp1 := sysReg_ne (by decide)
    have hT1NeAO : regAOut (r_R := r_R) (r_A := r_A) ≠ regTmp1 := sysReg_ne (by decide)
    have hT1NeCap : capReg (r_R := r_R) (r_A := r_A) clsL ≠ regTmp1 :=
      capReg_ne_sys clsL (k := 16) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c_ret, hsPost, ⟨hpcRet, hOLRet, hAORet, hCapRet, hSavedRet,
        hMemInRet, hMemOutRet, hMemFitsRet, hqRet, hTcRet, _⟩, hTRetMax, hTRetBnd⟩ :=
      hPostStep ans c_w hpcW ((hFrW regOutLen hT1NeOL).trans hOLM)
        ((hFrW (capReg clsL) hT1NeCap).trans (hCapM.trans (by rw [hCapPre])))
        (fun rg hNot => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
          exact (hFrW rg hNot.2.2.2.1).trans (hFrM rg (by simp [hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.2])))
        (by rw [hMemW, hMemM]) (fun a => by rw [hMemW, hMemM]; exact writeWords_packBits_lt hMemFitsPre _ _ a)
        (by rw [hqW, hqM, hqPre]) (by rw [hTcW]; exact hTcM) (by rw [htW]; omega)
    have hHCRet : c_ret.data.regs (regHubCaller hr) = callerID :=
      (hSavedRet (regHubCaller hr) (isHubSavedReg_fR hr clsL ⟨0, by omega⟩ (by simp) (by simp))).trans hHC
    obtain ⟨c_end, hsR, hpcR, hFrR, hMemR, hqR, hTcR, htR⟩ :=
      idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
        (sysReg_ne_fR _ _ _).symm 0 callerID (afterDPC + 447) faultPC retTargets hCaller
        hRetTbl c_ret (by simpa [hubRetTreePC] using hpcRet) (by simpa [regHubCaller] using hHCRet)
        (by unfold Fits; have := H.hRetsFit; omega) hTRetMax
    exact ⟨c_end, hsW.trans (hsPost.trans hsR), hpcR, (hFrR regOutLen hT1NeOL).trans hOLRet,
      (hFrR regAOut hT1NeAO).trans hAORet, (hFrR (capReg clsL) hT1NeCap).trans hCapRet,
      fun rg hSaved => (hFrR rg (fun h => hSaved (by simp [h]))).trans (hSavedRet rg hSaved),
      fun j hj => by rw [hMemR]; exact hMemInRet j hj,
      fun a hOutH hOutO => by rw [hMemR]; exact hMemOutRet a hOutH hOutO,
      fun a => by rw [hMemR]; exact hMemFitsRet a,
      by rw [hqR]; exact hqRet, by rw [hTcR]; exact hTcRet, by rw [htR]; exact hTRetBnd⟩
  classical
  refine ⟨fun ans => (hAll ans).choose, ?_, fun ans => (hAll ans).choose_spec.2⟩
  rw [hsPre, hSimQ]; exact bind_congr fun ans => by rw [(hAll ans).choose_spec.1]

/-! ### Shared Hub Scratch Frame & Factored Pre/Post Buffer Pipeline -/

private abbrev hubScratchMid {r_R r_A : ℕ} : List (Fin (linkRegs r_R r_A)) :=
  [regStage, regALen, regAOut, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
    regCur, regSrcB, regPaused]

private abbrev hubScratchAll {r_R r_A : ℕ} (hr : 3 ≤ r_R) : List (Fin (linkRegs r_R r_A)) :=
  regHubWrap hr :: regHubSaveOut hr :: hubScratchMid

private theorem hub_not_mid_of_not_all {r_R r_A : ℕ} {hr : 3 ≤ r_R}
    {rg : Fin (linkRegs r_R r_A)} (h : rg ∉ hubScratchAll hr) : rg ∉ hubScratchMid :=
  fun hm => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

private theorem hub_saved_not_all {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {rg : Fin (linkRegs r_R r_A)} (h : IsHubSavedReg hr clsL rg) : rg ∉ hubScratchAll hr := by
  intro hm; apply h
  simp only [hubScratchAll, hubScratchMid, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem hub_saved_not_mid {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {rg : Fin (linkRegs r_R r_A)} (h : IsHubSavedReg hr clsL rg) : rg ∉ hubScratchMid :=
  hub_not_mid_of_not_all (hub_saved_not_all h)

private theorem hub_cap_not_all {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) clsL ∉ hubScratchAll hr := by
  ram_not_mem [hubScratchAll, hubScratchMid, regHubWrap, regHubSaveOut]

private theorem hub_cap_not_mid {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) clsL ∉ hubScratchMid :=
  hub_not_mid_of_not_all (hub_cap_not_all hr clsL)

private theorem hub_sys_not_all {r_R r_A : ℕ} (hr : 3 ≤ r_R) {k : ℕ} (hk : k < 5) :
    sysReg (r_R := r_R) (r_A := r_A) k (by omega) ∉ hubScratchAll hr := by
  ram_not_mem [hubScratchAll, hubScratchMid, regHubWrap, regHubSaveOut]

private theorem hub_sys_not_mid {r_R r_A : ℕ} {k : ℕ} (hk : k < 5) :
    sysReg (r_R := r_R) (r_A := r_A) k (by omega) ∉ hubScratchMid := by
  ram_not_mem [hubScratchMid]

private theorem hub_fR_not_mid {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A) i ∉ hubScratchMid := by
  ram_not_mem [hubScratchMid]

private theorem hub_fr_subset {r : ℕ} {d₁ d₂ : RAMData r} {L₁ L₂ : List (Fin r)}
    (hFr : ∀ rg, rg ∉ L₁ → d₂.regs rg = d₁.regs rg) (hSub : ∀ x ∈ L₁, x ∈ L₂) :
    ∀ rg, rg ∉ L₂ → d₂.regs rg = d₁.regs rg :=
  fun rg hNot => hFr rg (fun hm => hNot (hSub rg hm))

private theorem hub_fr_postMid {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {d₁ d₂ : RAMData (linkRegs r_R r_A)}
    (hFr : ∀ rg, rg ∉ ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) →
      d₂.regs rg = d₁.regs rg) :
    ∀ rg, IsHubSavedReg hr clsL rg → d₂.regs rg = d₁.regs rg :=
  fun rg hS => hFr rg fun hm => hS (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem hub_mem_out_write {w : ℕ} {m : ℕ → ℕ} {hubBuf1 hubBuf2 bufWords dst a : ℕ}
    {bs : List Bool} (hOut : a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a)
    (hLo : hubBuf1 ≤ dst) (hHi : dst + (packBits w bs).length ≤ hubBuf2 + bufWords) :
    writeWords m dst (packBits w bs) a = m a :=
  writeWords_out m dst (packBits w bs) a (by omega)

/-- Pre-dispatch pipeline invariant over `(hubBuf1, hubBuf2)` after entry/mid shift steps. -/
private structure HubPreInv {r_R r_A : ℕ} (hr : 3 ≤ r_R) (w hubBuf1 hubBuf2 bufWords : ℕ)
    (c0 c : RAMCfg (linkRegs r_R r_A)) (curBuf wIdx : ℕ) (bits : List Bool) : Prop where
  hSO : c.data.regs (regHubSaveOut hr) = c0.data.regs regAOut
  hHW : c.data.regs (regHubWrap hr) = wIdx
  hSB : c.data.regs regSrcB = bits.length
  hUnp : unpackWords w c.data.mem curBuf bits.length = bits
  hMemOut : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c.data.mem a = c0.data.mem a
  hMemFits : ∀ a, c.data.mem a < 2 ^ w
  hQ : c.queries = c0.queries
  hTc : c.touched ⊆ insert (c0.data.regs regAPtr) c0.touched ∪
    Finset.Ico (c0.data.regs regAPtr) (c0.data.regs regAPtr + wordsFor w (c0.data.regs regALen)) ∪
    Finset.Ico hubBuf1 (hubBuf2 + bufWords)
  hFr : ∀ rg, rg ∉ hubScratchAll hr → c.data.regs rg = c0.data.regs rg

/-- Post-dispatch pipeline invariant over `(hubBuf1, hubBuf2)` before the final exit shift. -/
private structure HubPostInv {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    (w hubBuf1 hubBuf2 bufWords : ℕ) (c0 c : RAMCfg (linkRegs r_R r_A))
    (curBuf : ℕ) (bits : List Bool) (fromSB : Bool) : Prop where
  hSO : c.data.regs (regHubSaveOut hr) = c0.data.regs regAOut
  hCap : c.data.regs (capReg clsL) = c0.data.regs (capReg clsL) - 1
  hLen : (if fromSB then c.data.regs regSrcB else c.data.regs regOutLen) = bits.length
  hUnp : unpackWords w c.data.mem curBuf bits.length = bits
  hMemOut : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c.data.mem a = c0.data.mem a
  hMemFits : ∀ a, c.data.mem a < 2 ^ w
  hQ : c.queries = c0.queries + 1
  hTc : c.touched ⊆ insert (c0.data.regs regAPtr) c0.touched ∪
    Finset.Ico (c0.data.regs regAPtr) (c0.data.regs regAPtr + wordsFor w (c0.data.regs regALen)) ∪
    Finset.Ico hubBuf1 (hubBuf2 + bufWords)
  hSaved : ∀ rg, IsHubSavedReg hr clsL rg → c.data.regs rg = c0.data.regs rg

private theorem hub_tc_buf_step {S₁ S₂ A : Finset ℕ} {hB1 hB2 bW a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW))
    (h₂ : S₂ ⊆ S₁ ∪ Finset.Ico a₁ a₂ ∪ Finset.Ico b₁ b₂)
    (ha1 : hB1 ≤ a₁) (ha2 : a₂ ≤ hB2 + bW) (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₂ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₂ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | _) | _
  · exact (Finset.mem_union.1 (h₁ h0)).imp_right Finset.mem_Ico.1
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem hub_tc_entry (hB1 hB2 bW : ℕ) {S₀ S₁ : Finset ℕ} {aPtr aLen b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ S₀ ∪ Finset.Ico aPtr aLen ∪ Finset.Ico b₁ b₂)
    (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₁ ⊆ insert aPtr S₀ ∪ Finset.Ico aPtr aLen ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₁ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | hI) | _
  · exact Or.inl (Or.inl (Finset.mem_insert_of_mem h0))
  · exact Or.inl (Or.inr hI)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem hub_tc_exit {S₁ S₂ A Out : Finset ℕ} {hB1 hB2 bW b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW))
    (h₂ : S₂ ⊆ S₁ ∪ Finset.Ico b₁ b₂ ∪ Out)
    (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₂ ⊆ A ∪ Out ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₂ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | _) | hO
  · rcases Finset.mem_union.1 (h₁ h0) with hA | hBuf
    · exact Or.inl (Or.inl hA)
    · exact Or.inr (Finset.mem_Ico.1 hBuf)
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl (Or.inr hO)

local macro "hub_upd" : tactic =>
  `(tactic| (
    try dsimp only [straightData, straightTouched, RAMData.set, regHubWrap, regHubSaveOut]
    repeat (first
      | rw [Function.update_self]
      | rw [Function.update_of_ne (sysReg_ne (by decide))]
      | rw [Function.update_of_ne (sysReg_ne_fR _ _ _)]
      | rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm])))

private theorem packBits_cons_len_le {w : ℕ} (hw0 : 0 < w) (b : Bool) (xs : List Bool) :
    (packBits w (b :: xs)).length ≤ (packBits w xs).length + 1 := by
  rw [packBits_length hw0, packBits_length hw0, List.length_cons, wordsFor_succ hw0]
  exact Nat.add_le_add_right (wordsFor_ge hw0 xs.length) 1

private theorem packBits_cons_len_eq {w : ℕ} (hw0 : 0 < w) (b₁ b₂ : Bool) (xs : List Bool) :
    (packBits w (b₁ :: xs)).length = (packBits w (b₂ :: xs)).length := by
  rw [packBits_length hw0, packBits_length hw0, List.length_cons, List.length_cons]

private theorem packBits_cons_div_succ {w : ℕ} (hw0 : 0 < w) (b : Bool) (xs : List Bool) :
    xs.length / w + 1 = (packBits w (b :: xs)).length := by
  rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]

private theorem sub_one_div_le_wordsFor {w m : ℕ} (hw0 : 0 < w) :
    (m - 1) / w ≤ wordsFor w m :=
  le_trans (wordsFor_ge hw0 _) (wordsFor_mono w (Nat.sub_le _ 1))

private theorem sub_one_div_succ_eq {w m : ℕ} (hw0 : 0 < w) (hm : 1 ≤ m) :
    (m - 1) / w + 1 = wordsFor w m := by
  rw [← wordsFor_succ hw0, Nat.sub_add_cancel hm]

private structure HubBuf (w hubBuf1 hubBuf2 bufWords : ℕ) : Prop where
  hw : 3 ≤ w
  hPos : 4 ≤ bufWords
  hDisj : hubBuf1 + bufWords ≤ hubBuf2
  hFit1 : Fits w (hubBuf1 + bufWords)
  hFit2 : Fits w (hubBuf2 + bufWords)

private abbrev HubZOW {r_R r_A : ℕ} (w : ℕ) (c : RAMCfg (linkRegs r_R r_A)) : Prop :=
  c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 ∧ c.data.regs regW = w

private theorem HubBuf.buf_bounds {w b1 b2 bw b : ℕ} (B : HubBuf w b1 b2 bw) (hb : b = b1 ∨ b = b2) :
    b1 ≤ b ∧ b + bw ≤ b2 + bw ∧ Fits w (b + bw) := by
  have := B.hDisj; rcases hb with rfl | rfl <;> exact ⟨by omega, by omega, by first | exact B.hFit1 | exact B.hFit2⟩

section HubPipeline

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime basePC hubBuf1 hubBuf2 bufWords : ℕ}
  {p : RAMProgram (linkRegs r_R r_A)}

private theorem hubCore_shl (src dst dstWords : ℕ)
    (tagBit : Bool) (hd : RAMProgram (linkRegs r_R r_A)) (L : List (Fin (linkRegs r_R r_A)))
    (hw : 3 ≤ w) (hProg : ProgAt p basePC (hd ++ wordShiftLeft1Code (basePC + hd.length)))
    (bs : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hOk : straightOk w hd c.data) (hNoStore : straightHasStore hd = false) (hNoMem : straightHasMem hd = false)
    (hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ L)
    (hSubShl : ∀ x ∈ ([regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] : List _), x ∈ L)
    (hSOP : (straightData hd c.data).regs regOutPtr = src)
    (hSOL : (straightData hd c.data).regs regOutLen = bs.length)
    (hSSt : (straightData hd c.data).regs regStage = dst)
    (hSPa : (straightData hd c.data).regs regPaused = if tagBit then 1 else 0)
    (hZOW : HubZOW w ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length, c.queries, c.touched⟩)
    (hUnp : unpackWords w c.data.mem src bs.length = bs)
    (hFitLen1 : Fits w (bs.length + 1)) (hFitSrc : Fits w (src + wordsFor w bs.length))
    (hFitDst : Fits w (dst + dstWords)) (hDstLe : bs.length / w + 1 ≤ dstWords)
    (hDisj : src + wordsFor w bs.length ≤ dst ∨ dst + dstWords ≤ src)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + hd.length + 16 + 11 * (bs.length / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + hd.length + 26 ∧ c'.data.regs regSrcB = bs.length + 1 ∧
      c'.data.mem = writeWords c.data.mem dst (packBits w (tagBit :: bs)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico src (src + wordsFor w bs.length) ∪ Finset.Ico dst (dst + dstWords) ∧
      c'.time ≤ c.time + hd.length + 16 + 11 * (bs.length / w) ∧
      (∀ i : Fin r_R, c'.data.regs (fR i) = (straightData hd c.data).regs (fR i)) ∧
      ∀ rg, rg ∉ L → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hHd, hShl⟩ := ProgAt.split_append hProg
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length, c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc hOk (by omega)
  have hSMem : s.data.mem = c.data.mem := straightData_mem_of_no_store hd c.data hNoStore
  have hSTc : s.touched = c.touched := straightTouched_of_no_mem hd c.data c.touched hNoMem
  obtain ⟨c_sl, hsSl, hpcSl, _, hSBSl, hMemSl, hqSl, hTcSl, htSl, hFrSl⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) (by omega) hShl tagBit s rfl
      hZOW.1 hZOW.2.1 hZOW.2.2 hSPa (by rw [hSOL]; exact hFitLen1)
      (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt]; rcases hDisj with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; exact hFitSrc)
      (by rw [hSSt, hSOL]; unfold Fits at hFitDst ⊢; omega) (by rw [hSOL]; dsimp [s]; omega)
  refine ⟨c_sl, hsHd.trans hsSl, hpcSl, by rw [hSBSl, hSOL],
    by rw [hMemSl, hSMem, hSOP, hSOL, hSSt, hUnp],
    fun a => by rw [hMemSl, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a, hqSl,
    fun x hx => by
      have hx' := hTcSl hx; rw [hSTc, hSOP, hSOL, hSSt] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSl; dsimp [s] at htSl; omega,
    fun i => hFrSl _ (not_mem_shift_fR i).2,
    fun rg hNot => (hub_fr_subset hFrSl hSubShl rg hNot).trans (hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd rg hNot)⟩

private theorem hubCore_shr (src dst dstWords : ℕ)
    (hd : RAMProgram (linkRegs r_R r_A)) (L : List (Fin (linkRegs r_R r_A)))
    (hw : 3 ≤ w) (hProg : ProgAt p basePC (hd ++ wordShiftRight1PackCode (basePC + hd.length)))
    (bs : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hOk : straightOk w hd c.data)
    (hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ L)
    (hSubShr : ∀ x ∈ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2] : List _), x ∈ L)
    (hSOP : (straightData hd c.data).regs regOutPtr = src)
    (hSOL : (straightData hd c.data).regs regOutLen = bs.length)
    (hSSt : (straightData hd c.data).regs regStage = dst)
    (hZOW : HubZOW w ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length, c.queries, c.touched⟩)
    (hSMemFits : ∀ a, (straightData hd c.data).mem a < 2 ^ w)
    (hSUnp : unpackWords w (straightData hd c.data).mem src bs.length = bs)
    (hSTc : straightTouched hd c.data c.touched ⊆ c.touched ∪ Finset.Ico dst (dst + dstWords))
    (hPos : 1 ≤ bs.length) (hFitLen : Fits w bs.length)
    (hFitSrc : Fits w (src + wordsFor w bs.length))
    (hFitDst : Fits w (dst + dstWords)) (hDstLe : wordsFor w (bs.length - 1) ≤ dstWords)
    (hDisj : src + wordsFor w bs.length ≤ dst ∨ dst + dstWords ≤ src)
    (hTime : c.time + hd.length + 14 + 11 * ((bs.length - 1) / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + hd.length + 24 ∧ c'.data.regs regSrcB = bs.length - 1 ∧
      c'.data.mem = writeWords (straightData hd c.data).mem dst (packBits w (bs.drop 1)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico src (src + wordsFor w bs.length) ∪ Finset.Ico dst (dst + dstWords) ∧
      c'.time ≤ c.time + hd.length + 14 + 11 * ((bs.length - 1) / w) ∧
      (∀ i : Fin r_R, c'.data.regs (fR i) = (straightData hd c.data).regs (fR i)) ∧
      ∀ rg, rg ∉ L → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hHd, hShr⟩ := ProgAt.split_append hProg
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length, c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc hOk (by omega)
  obtain ⟨c_sh, hsSh, hpcSh, _, hSBSh, hMemSh, hqSh, hTcSh, htSh, hFrSh⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (by omega) hShr s rfl
      hZOW.1 hZOW.2.1 hZOW.2.2 (by rw [hSOL]; exact hPos) (by rw [hSOL]; exact hFitLen) (fun _ _ => hSMemFits _)
      (by rw [hSOP, hSOL, hSSt]; rcases hDisj with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; exact hFitSrc)
      (by rw [hSSt, hSOL]; unfold Fits at hFitDst ⊢; omega) (by rw [hSOL]; dsimp [s]; omega)
  refine ⟨c_sh, hsHd.trans hsSh, hpcSh, by rw [hSBSh, hSOL],
    by rw [hMemSh, hSOP, hSOL, hSSt, hSUnp],
    fun a => by rw [hMemSh]; exact writeWords_packBits_lt hSMemFits _ _ a, hqSh,
    fun x hx => by
      have hx' := hTcSh hx; rw [hSOP, hSOL, hSSt] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact (Finset.mem_union.1 (hSTc h0)).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Finset.mem_Ico.1 h))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSh; dsimp [s] at htSh; omega,
    fun i => hFrSh _ (not_mem_shift_fR i).1,
    fun rg hNot => (hub_fr_subset hFrSh hSubShr rg hNot).trans (hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd rg hNot)⟩

private theorem hubPre_entryShr {wIdx : ℕ} (zeroFirst : Bool) (B : HubBuf w hubBuf1 hubBuf2 bufWords) (hWIdx : wIdx ≤ 4)
    (hProg : ProgAt p basePC
      (([.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
         .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage hubBuf1] ++
        if zeroFirst then [.store regStage regZero] else []) ++
       wordShiftRight1PackCode (basePC + (if zeroFirst then 6 else 5))))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC) (hZOW : HubZOW w c)
    (hbs1 : 1 ≤ c.data.regs regALen) (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨ hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + (if zeroFirst then 20 else 19) + 11 * ((c.data.regs regALen - 1) / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + (if zeroFirst then 30 else 29) ∧
      c'.time ≤ c.time + (if zeroFirst then 20 else 19) + 11 * ((c.data.regs regALen - 1) / w) ∧
      HubPreInv hr w hubBuf1 hubBuf2 bufWords c c' hubBuf1 wIdx
        ((unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1) := by
  have hw0 : 0 < w := by have := B.hw; omega
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) B.hw)
  let hd : RAMProgram (linkRegs r_R r_A) :=
    [.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
     .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage hubBuf1] ++
    if zeroFirst then [.store regStage regZero] else []
  have hHdLen : hd.length = if zeroFirst then 6 else 5 := by cases zeroFirst <;> rfl
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchAll hr := by
    cases zeroFirst <;> simp [hd, straightWrittenRegs, hubScratchAll, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hSMem : (straightData hd c.data).mem = if zeroFirst then Function.update c.data.mem hubBuf1 0 else c.data.mem := by
    cases zeroFirst
    · exact straightData_mem_of_no_store _ c.data rfl
    · simp only [hd, ↓reduceIte, List.cons_append, List.nil_append, straightData, RAMData.set]; hub_upd; rw [hZOW.1]
  have hSMemFits : ∀ a, (straightData hd c.data).mem a < 2 ^ w := fun a => by
    rw [hSMem]; cases zeroFirst
    · exact hMemFits a
    · by_cases ha : a = hubBuf1
      · subst ha; simp
      · simp [Function.update_of_ne ha, hMemFits a]
  have hBS := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
  have hWfSub : wordsFor w (c.data.regs regALen - 1) ≤ bufWords := le_trans (wordsFor_mono w (Nat.sub_le _ 1)) hInBuf
  obtain ⟨c', hs, hpc', hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shr (spec := spec) (maxTime := maxTime) (c.data.regs regAPtr) hubBuf1 bufWords hd (hubScratchAll hr) B.hw
      (by cases zeroFirst <;> simpa [hd, Nat.add_assoc] using hProg)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) c hpc
      (by have := B.hFit1; cases zeroFirst <;> exact ⟨by unfold Fits; omega, by unfold Fits at this ⊢; omega, trivial⟩)
      hSubHd (by simp [hubScratchAll, hubScratchMid])
      (by cases zeroFirst <;> (simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; hub_upd))
      (by rw [hBS]; cases zeroFirst <;> (simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; hub_upd))
      (by cases zeroFirst <;> (simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; hub_upd))
      ⟨(hFrHd regZero (hub_sys_not_all hr (by decide))).trans hZOW.1,
       (hFrHd regOne (hub_sys_not_all hr (by decide))).trans hZOW.2.1,
       (hFrHd regW (hub_sys_not_all hr (by decide))).trans hZOW.2.2⟩
      hSMemFits
      (by rw [hBS, hSMem]; cases zeroFirst
          · rfl
          · exact unpackWords_update_out c.data.mem hubBuf1 0 _ _
              (by have := B.hDisj; have := B.hPos; rcases hInDisj with h | h <;> [right; left] <;> omega))
      (by cases zeroFirst
          · rw [straightTouched_of_no_mem _ c.data c.touched rfl]; exact Finset.subset_union_left
          · intro x hx
            simp only [hd, ↓reduceIte, List.cons_append, List.nil_append, straightTouched, RAMData.set, Function.update_self, Finset.mem_insert] at hx
            exact hx.elim (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by have := B.hPos; omega⟩)) (Finset.mem_union_left _))
      (by omega) (by rw [hBS]; exact hLenFit) (by rw [hBS]; exact hInFit) B.hFit1 (by rw [hBS]; exact hWfSub)
      (by rw [hBS]; have := B.hDisj; rcases hInDisj with h | h <;> [left; right] <;> omega)
      (by rw [hBS, hHdLen]; cases zeroFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  have hDropLen : ((unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1).length = c.data.regs regALen - 1 := by
    rw [List.length_drop, hBS]
  refine ⟨c', hs, by rw [hpc', hHdLen]; cases zeroFirst <;> rfl,
    by rw [hBS, hHdLen] at ht'; cases zeroFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht' ⊢ <;> omega,
    ⟨(hFR ⟨2, hr⟩).trans (by cases zeroFirst <;> (simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; hub_upd; rw [Function.update_of_ne (by simp [fR, Fin.ext_iff])]; simp)),
     (hFR ⟨1, by omega⟩).trans (by cases zeroFirst <;> (simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; hub_upd)),
     by rw [hSB, hBS, hDropLen], by rw [hMem']; exact unpackWords_writeWords_packBits hw0 _ _ _,
     fun a ha => by
       have := B.hDisj; have := B.hPos
       rw [hMem', hub_mem_out_write ha le_rfl (by rw [packBits_length hw0, hDropLen]; omega), hSMem]
       cases zeroFirst
       · rfl
       · exact Function.update_of_ne (by omega) _ _,
     hFits', hQ', hub_tc_entry hubBuf1 hubBuf2 bufWords (by rw [hBS] at hTc'; exact hTc') le_rfl (by have := B.hDisj; omega), hFr⟩⟩

private theorem hubPre_entryShl {wIdx : ℕ} (tagBit : Bool) (B : HubBuf w hubBuf1 hubBuf2 bufWords) (hWIdx : wIdx ≤ 4)
    (hProg : ProgAt p basePC
      ([.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
        .copy regOutPtr regAPtr, .copy regOutLen regALen,
        .const regStage hubBuf2, .const regPaused (if tagBit then 1 else 0)] ++
       wordShiftLeft1Code (basePC + 6)))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC) (hZOW : HubZOW w c)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨ hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + 22 + 11 * (c.data.regs regALen / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 32 ∧ c'.time ≤ c.time + 22 + 11 * (c.data.regs regALen / w) ∧
      HubPreInv hr w hubBuf1 hubBuf2 bufWords c c' hubBuf2 wIdx
        (tagBit :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) := by
  have hw0 : 0 < w := by have := B.hw; omega
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) B.hw)
  let hd : RAMProgram (linkRegs r_R r_A) :=
    [.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx, .copy regOutPtr regAPtr,
     .copy regOutLen regALen, .const regStage hubBuf2, .const regPaused (if tagBit then 1 else 0)]
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchAll hr := by simp [hd, straightWrittenRegs, hubScratchAll, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hBS := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
  have hDiv1 : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) := (wordsFor_succ hw0 _).symm
  obtain ⟨c', hs, hpc', hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shl (spec := spec) (maxTime := maxTime) (c.data.regs regAPtr) hubBuf2 bufWords tagBit hd (hubScratchAll hr) B.hw
      (by simpa [hd, Nat.add_assoc] using hProg) (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) c hpc
      ⟨by unfold Fits; omega, by have := B.hFit2; unfold Fits at this ⊢; omega,
       by unfold Fits; cases tagBit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, trivial⟩
      rfl rfl hSubHd (by simp [hubScratchAll, hubScratchMid])
      (by dsimp [hd]; hub_upd) (by rw [hBS]; dsimp [hd]; hub_upd) (by dsimp [hd]; hub_upd) (by dsimp [hd]; hub_upd)
      ⟨(hFrHd regZero (hub_sys_not_all hr (by decide))).trans hZOW.1,
       (hFrHd regOne (hub_sys_not_all hr (by decide))).trans hZOW.2.1,
       (hFrHd regW (hub_sys_not_all hr (by decide))).trans hZOW.2.2⟩
      (by rw [hBS]) (by rw [hBS]; exact hLenFit1) (by rw [hBS]; exact hInFit) B.hFit2 (by rw [hBS, hDiv1]; exact hInBuf1)
      (by rw [hBS]; have := B.hDisj; rcases hInDisj with h | h <;> [left; right] <;> omega)
      hMemFits (by rw [hBS]; dsimp [hd]; omega)
  refine ⟨c', hs, by simpa [hd] using hpc', by rw [hBS] at ht'; dsimp [hd] at ht'; omega,
    ⟨(hFR ⟨2, hr⟩).trans (by dsimp [hd, regHubSaveOut, regHubWrap]; hub_upd; rw [Function.update_of_ne (by simp [fR, Fin.ext_iff])]; simp),
     (hFR ⟨1, by omega⟩).trans (by dsimp [hd, regHubWrap]; hub_upd),
     by rw [hSB, List.length_cons], by rw [hMem']; exact unpackWords_writeWords_packBits hw0 _ _ _,
     fun a ha => by have := B.hDisj; rw [hMem', hub_mem_out_write ha (by omega) (by rw [packBits_length hw0, List.length_cons, hBS]; omega)],
     hFits', hQ', hub_tc_entry hubBuf1 hubBuf2 bufWords (by rw [hBS] at hTc'; exact hTc') (by have := B.hDisj; omega) le_rfl, hFr⟩⟩

private theorem hubPre_midShl {srcBuf dstBuf wIdx : ℕ} (tagBit : Bool) (B : HubBuf w hubBuf1 hubBuf2 bufWords)
    (hSrcB : srcBuf = hubBuf1 ∨ srcBuf = hubBuf2) (hDstB : dstBuf = hubBuf1 ∨ dstBuf = hubBuf2) (hNeB : srcBuf ≠ dstBuf)
    (hProg : ProgAt p basePC
      ([.const regOutPtr srcBuf, .copy regOutLen regSrcB,
        .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)] ++
       wordShiftLeft1Code (basePC + 4)))
    {bs : List Bool} {c0 c : RAMCfg (linkRegs r_R r_A)}
    (hInv : HubPreInv hr w hubBuf1 hubBuf2 bufWords c0 c srcBuf wIdx bs) (hpc : c.pc = basePC) (hZOW : HubZOW w c0)
    (hFitLen1 : Fits w (bs.length + 1)) (hBuf1 : bs.length / w + 1 ≤ bufWords)
    (hTime : c.time + 20 + 11 * (bs.length / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 30 ∧ c'.time ≤ c.time + 20 + 11 * (bs.length / w) ∧
      HubPreInv hr w hubBuf1 hubBuf2 bufWords c0 c' dstBuf wIdx (tagBit :: bs) := by
  have hw0 : 0 < w := by have := B.hw; omega
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) B.hw)
  obtain ⟨hSrcLo, hSrcHi, hFitSrcEnd⟩ := B.buf_bounds hSrcB
  obtain ⟨hDstLo, hDstHi, hFitDstEnd⟩ := B.buf_bounds hDstB
  have hDisjBuf : srcBuf + bufWords ≤ dstBuf ∨ dstBuf + bufWords ≤ srcBuf := by
    have := B.hDisj; rcases hSrcB with rfl | rfl <;> rcases hDstB with rfl | rfl <;> first | exact absurd rfl hNeB | left; omega | right; omega
  let hd : RAMProgram (linkRegs r_R r_A) :=
    [.const regOutPtr srcBuf, .copy regOutLen regSrcB, .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)]
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchMid := by simp [hd, straightWrittenRegs, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hWfLe : wordsFor w bs.length ≤ bufWords := le_trans (wordsFor_le hw0 bs.length) hBuf1
  obtain ⟨c', hs, hpc', hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shl (spec := spec) (maxTime := maxTime) srcBuf dstBuf bufWords tagBit hd hubScratchMid B.hw
      (by simpa [hd, Nat.add_assoc] using hProg) bs c hpc
      ⟨by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega,
       by unfold Fits; cases tagBit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, trivial⟩
      rfl rfl hSubHd (by simp [hubScratchMid])
      (by dsimp [hd]; hub_upd) (by dsimp [hd]; hub_upd; exact hInv.hSB) (by dsimp [hd]; hub_upd) (by dsimp [hd]; hub_upd)
      ⟨(hFrHd regZero (hub_sys_not_mid (by decide))).trans ((hInv.hFr regZero (hub_sys_not_all hr (by decide))).trans hZOW.1),
       (hFrHd regOne (hub_sys_not_mid (by decide))).trans ((hInv.hFr regOne (hub_sys_not_all hr (by decide))).trans hZOW.2.1),
       (hFrHd regW (hub_sys_not_mid (by decide))).trans ((hInv.hFr regW (hub_sys_not_all hr (by decide))).trans hZOW.2.2)⟩
      hInv.hUnp hFitLen1 (by unfold Fits at hFitSrcEnd ⊢; omega) hFitDstEnd hBuf1
      (by rcases hDisjBuf with h | h <;> [left; right] <;> omega) hInv.hMemFits (by dsimp [hd]; omega)
  refine ⟨c', hs, by simpa [hd] using hpc', by dsimp [hd] at ht'; omega,
    ⟨(hFR ⟨2, hr⟩).trans ((hFrHd _ (hub_fR_not_mid _)).trans hInv.hSO),
     (hFR ⟨1, by omega⟩).trans ((hFrHd _ (hub_fR_not_mid _)).trans hInv.hHW),
     by rw [hSB, List.length_cons], by rw [hMem']; exact unpackWords_writeWords_packBits hw0 _ _ _,
     fun a ha => by rw [hMem', hub_mem_out_write ha hDstLo (by rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]; omega)]; exact hInv.hMemOut a ha,
     hFits', hQ'.trans hInv.hQ, hub_tc_buf_step hInv.hTc hTc' hSrcLo (by omega) hDstLo hDstHi,
     fun rg hNot => (hFr rg (hub_not_mid_of_not_all hNot)).trans (hInv.hFr rg hNot)⟩⟩

/-- Run the 4-instruction pre-tail and feed into `hubExec_of_pre_post`, turning post-dispatch `c_w` into `HubPostInv`. -/
private theorem hubExec_from_preInv {abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {qBuf aBuf tailPC : ℕ} {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    (wrapIdx : Fin 5) {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {q : spec.Domain} {rem : List Bool} (hPred : clsPred clsL q = true)
    {ansBudget : spec.Domain → ℕ}
    (callerBits : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → List Bool)
    (stepBound : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → ℕ)
    {qBits : List Bool} {c c_pre : RAMCfg (linkRegs r_R r_A)}
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL)) (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hsPre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_pre)
    (hPreInv : HubPreInv hr w hubBuf1 hubBuf2 bufWords c c_pre qBuf wrapIdx.val qBits)
    (hpcPre : c_pre.pc = tailPC)
    (hTail : ProgAt p tailPC [.const regTmp1 qBuf, .copy regALen regSrcB, .const regTmp2 aBuf, .jump dPC])
    (hQLo : hubBuf1 ≤ qBuf) (hQHi : qBuf + bufWords ≤ hubBuf2 + bufWords)
    (hALo : hubBuf1 ≤ aBuf) (hAHi : aBuf + bufWords ≤ hubBuf2 + bufWords)
    (hFitQEnd : Fits w (qBuf + bufWords)) (hFitAEnd : Fits w (aBuf + bufWords))
    (hQLenFit : Fits w qBits.length) (hQBuf : wordsFor w qBits.length ≤ bufWords)
    (hDecQ : BitCodec.decode (α := spec.Domain) qBits = some (q, rem))
    (hPreDispTime : c_pre.time + 16 + wordsFor w qBits.length ≤ maxTime)
    (hAnsPre : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w rawBits.length ∧ (packBits w rawBits).length ≤ bufWords ∧
      c_pre.time + 16 + 2 * (wrapIdx.val + 1) + wordsFor w qBits.length + (packBits w rawBits).length ≤ maxTime)
    (hPost : ∀ (ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a })
        (c_w : RAMCfg (linkRegs r_R r_A)),
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let afterDPC := dPC + queryDispatchLen mode
      c_w.pc = (hubPostTargets afterDPC)[wrapIdx.val]'(by simp [hubPostTargets]) →
      HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c c_w aBuf rawBits false →
      c_w.time ≤ c_pre.time + 16 + 2 * (wrapIdx.val + 1) + wordsFor w qBits.length + (packBits w rawBits).length →
      ∃ c_ret : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c_w = ramExec (spec := spec) w p maxTime c_ret ∧
        HubRetOK hr clsL w maxTime hubBuf1 hubBuf2 bufWords (hubRetTreePC afterDPC)
          (stepBound ans) callerID c c_ret (callerBits ans)) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget) { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (stepBound ans) c (nextC ans) (callerBits ans) := by
  have hw0 : 0 < w := by have := H.hw; omega
  let is : RAMProgram (linkRegs r_R r_A) := [.const regTmp1 qBuf, .copy regALen regSrcB, .const regTmp2 aBuf]
  have hsTl := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := is) (target := dPC)
    hTail hpcPre ⟨by unfold Fits at hFitQEnd ⊢; omega, by unfold Fits at hFitAEnd ⊢; omega, trivial⟩ (by dsimp [is]; omega)
  let c_d : RAMCfg (linkRegs r_R r_A) := ⟨dPC, straightData is c_pre.data, c_pre.time + 4, c_pre.queries, straightTouched is c_pre.data c_pre.touched⟩
  have hFrTl := hub_fr_subset (L₂ := hubScratchMid) (straightData_regs_of_not_mem is c_pre.data) (by simp [is, straightWrittenRegs, hubScratchMid])
  have hFrAll : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    fun rg hNot => (hFrTl rg (hub_not_mid_of_not_all hNot)).trans (hPreInv.hFr rg hNot)
  have hMemD : c_d.data.mem = c_pre.data.mem := straightData_mem_of_no_store is c_pre.data rfl
  have hTcD : c_d.touched = c_pre.touched := straightTouched_of_no_mem is c_pre.data c_pre.touched rfl
  have hCdT1 : c_d.data.regs regTmp1 = qBuf := by dsimp [c_d, is]; hub_upd
  have hCdAL : c_d.data.regs regALen = qBits.length := by dsimp [c_d, is]; hub_upd; exact hPreInv.hSB
  have hCdT2 : c_d.data.regs regTmp2 = aBuf := by dsimp [c_d, is]; hub_upd
  have hCdSO : c_d.data.regs (regHubSaveOut hr) = c.data.regs regAOut := (hFrTl _ (hub_fR_not_mid _)).trans hPreInv.hSO
  have hCdHW : c_d.data.regs (regHubWrap hr) = wrapIdx.val := (hFrTl _ (hub_fR_not_mid _)).trans hPreInv.hHW
  exact hubExec_of_pre_post hMode hCaller H wrapIdx hCls hPred callerBits stepBound c c_d
    hZero hOne hHC hCapPos hCapFit (hsPre.trans hsTl) rfl hCdHW
    ((hFrAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrAll (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrAll rg (hub_saved_not_all hS))
    (by rw [hCdAL]; exact hQLenFit)
    (by rw [hCdT1, hCdAL]; unfold Fits at hFitQEnd ⊢; omega)
    (by rw [hMemD]; exact hPreInv.hMemFits) (fun a ha => by rw [hMemD]; exact hPreInv.hMemOut a ha)
    (by rw [hMemD, hCdT1, hCdAL, hPreInv.hUnp]; exact hDecQ) hPreInv.hQ
    (by rw [hTcD]; exact hPreInv.hTc) (by rw [hCdAL]; dsimp [c_d]; omega)
    (fun ans => by
      obtain ⟨h1, h2, h3⟩ := hAnsPre ans
      exact ⟨h1, by rw [hCdT2]; unfold Fits at hFitAEnd ⊢; omega, by rw [hCdAL]; dsimp [c_d]; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨_, h2, _⟩ := hAnsPre ans
      have hBufPos := H.hBufPos
      exact hPost ans c_w hpcW
        ⟨(hFrW _ (not_mem_post_mid_fR _ clsL)).trans hCdSO, hCapW, hOLW,
         by rw [hMemW, hCdT2]; exact unpackWords_writeWords_packBits hw0 _ _ _,
         fun a ha => by rw [hMemW, hCdT2, hub_mem_out_write ha hALo (by omega), hMemD]; exact hPreInv.hMemOut a ha,
         hMemFitsW, hqW,
         by intro x hx; have hx' := hTcW hx; rw [hTcD, hCdT1, hCdAL, hCdT2] at hx'
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
            rcases hx' with ((rfl | h0) | hA) | hB
            · exact Or.inr ⟨hQLo, by omega⟩
            · have h0' := hPreInv.hTc h0
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h0'; exact h0'
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩,
         fun rg hS => (hub_fr_postMid hFrW rg hS).trans (hFrAll rg (hub_saved_not_all hS))⟩
        (by rw [hCdAL] at htW; dsimp [c_d] at htW; omega))

private theorem hubPost_midShr {clsL : Fin 4} {srcBuf dstBuf : ℕ} (copySB : Bool) (B : HubBuf w hubBuf1 hubBuf2 bufWords)
    (hSrcB : srcBuf = hubBuf1 ∨ srcBuf = hubBuf2) (hDstB : dstBuf = hubBuf1 ∨ dstBuf = hubBuf2) (hNeB : srcBuf ≠ dstBuf)
    (hProg : ProgAt p basePC
      ((if copySB then [.const regOutPtr srcBuf, .copy regOutLen regSrcB, .const regStage dstBuf]
        else [.const regOutPtr srcBuf, .const regStage dstBuf]) ++
       wordShiftRight1PackCode (basePC + (if copySB then 3 else 2))))
    {bs : List Bool} {c0 c : RAMCfg (linkRegs r_R r_A)}
    (hInv : HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c0 c srcBuf bs copySB) (hpc : c.pc = basePC) (hZOW : HubZOW w c0)
    (hPos : 1 ≤ bs.length) (hFitLen : Fits w bs.length) (hBuf : wordsFor w bs.length ≤ bufWords)
    (hTime : c.time + (if copySB then 17 else 16) + 11 * ((bs.length - 1) / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + (if copySB then 27 else 26) ∧
      c'.time ≤ c.time + (if copySB then 17 else 16) + 11 * ((bs.length - 1) / w) ∧
      HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c0 c' dstBuf (bs.drop 1) true := by
  have hw0 : 0 < w := by have := B.hw; omega
  obtain ⟨hSrcLo, hSrcHi, hFitSrcEnd⟩ := B.buf_bounds hSrcB
  obtain ⟨hDstLo, hDstHi, hFitDstEnd⟩ := B.buf_bounds hDstB
  have hDisjBuf : srcBuf + bufWords ≤ dstBuf ∨ dstBuf + bufWords ≤ srcBuf := by
    have := B.hDisj; rcases hSrcB with rfl | rfl <;> rcases hDstB with rfl | rfl <;> first | exact absurd rfl hNeB | left; omega | right; omega
  let hd : RAMProgram (linkRegs r_R r_A) :=
    if copySB then [.const regOutPtr srcBuf, .copy regOutLen regSrcB, .const regStage dstBuf]
    else [.const regOutPtr srcBuf, .const regStage dstBuf]
  have hHdLen : hd.length = if copySB then 3 else 2 := by cases copySB <;> rfl
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchMid := by cases copySB <;> simp [hd, straightWrittenRegs, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hSMem : (straightData hd c.data).mem = c.data.mem := by cases copySB <;> exact straightData_mem_of_no_store _ c.data rfl
  have hWfSub : wordsFor w (bs.length - 1) ≤ bufWords := le_trans (wordsFor_mono w (Nat.sub_le _ 1)) hBuf
  obtain ⟨c', hs, hpc', hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shr (spec := spec) (maxTime := maxTime) srcBuf dstBuf bufWords hd hubScratchMid B.hw
      (by cases copySB <;> simpa [hd, Nat.add_assoc] using hProg) bs c hpc
      (by cases copySB <;> exact ⟨by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩)
      hSubHd (by simp [hubScratchMid])
      (by cases copySB <;> (dsimp [hd]; hub_upd))
      (by cases copySB <;> (dsimp [hd]; hub_upd; simpa using hInv.hLen))
      (by cases copySB <;> (dsimp [hd]; hub_upd))
      ⟨(hFrHd regZero (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regZero (isHubSavedReg_regZero hr clsL)).trans hZOW.1),
       (hFrHd regOne (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regOne (isHubSavedReg_regOne hr clsL)).trans hZOW.2.1),
       (hFrHd regW (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regW (isHubSavedReg_regW hr clsL)).trans hZOW.2.2)⟩
      (by rw [hSMem]; exact hInv.hMemFits) (by rw [hSMem]; exact hInv.hUnp)
      (by cases copySB <;> (rw [straightTouched_of_no_mem _ c.data c.touched rfl]; exact Finset.subset_union_left))
      hPos hFitLen (by unfold Fits at hFitSrcEnd ⊢; omega) hFitDstEnd hWfSub
      (by rcases hDisjBuf with h | h <;> [left; right] <;> omega)
      (by rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  refine ⟨c', hs, by rw [hpc', hHdLen]; cases copySB <;> rfl,
    by rw [hHdLen] at ht'; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht' ⊢ <;> omega,
    ⟨(hFR ⟨2, hr⟩).trans ((hFrHd _ (hub_fR_not_mid _)).trans hInv.hSO),
     (hFr (capReg clsL) (hub_cap_not_mid hr clsL)).trans hInv.hCap,
     by simpa [List.length_drop] using hSB, by rw [hMem']; exact unpackWords_writeWords_packBits hw0 _ _ _,
     fun a ha => by rw [hMem', hSMem, hub_mem_out_write ha hDstLo (by rw [packBits_length hw0, List.length_drop]; omega)]; exact hInv.hMemOut a ha,
     hFits', hQ'.trans hInv.hQ, hub_tc_buf_step hInv.hTc hTc' hSrcLo (by omega) hDstLo hDstHi,
     fun rg hS => (hFr rg (hub_saved_not_mid hS)).trans (hInv.hSaved rg hS)⟩⟩

private theorem hubPost_finishTail {clsL : Fin 4} {retPC stepBound callerID srcBuf srcW : ℕ} {fromSB : Bool}
    {inBits outBits : List Bool} {c0 c c_sh : RAMCfg (linkRegs r_R r_A)}
    (hInv : HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c0 c srcBuf inBits fromSB)
    (hTail : ProgAt p basePC [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump retPC])
    (hpc : c_sh.pc = basePC) (hSB : c_sh.data.regs regSrcB = outBits.length)
    (hSO : c_sh.data.regs (regHubSaveOut hr) = c0.data.regs regAOut)
    (hFr : ∀ rg, rg ∉ hubScratchMid → c_sh.data.regs rg = c.data.regs rg)
    (hMem : c_sh.data.mem = writeWords c.data.mem (c0.data.regs regAOut) (packBits w outBits))
    (hMemFits : ∀ a, c_sh.data.mem a < 2 ^ w) (hQ : c_sh.queries = c.queries)
    (hTc : c_sh.touched ⊆ c.touched ∪ Finset.Ico srcBuf (srcBuf + srcW) ∪
      Finset.Ico (c0.data.regs regAOut) (c0.data.regs regAOut + (packBits w outBits).length))
    (hSLo : hubBuf1 ≤ srcBuf) (hSHi : srcBuf + srcW ≤ hubBuf2 + bufWords)
    (hTMax : c_sh.time + 3 + 2 * (callerID + 1) ≤ maxTime)
    (hTBnd : c_sh.time + 3 + 2 * (callerID + 1) ≤ stepBound) :
    ∃ c_ret : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c_sh = ramExec (spec := spec) w p maxTime c_ret ∧
      HubRetOK hr clsL w maxTime hubBuf1 hubBuf2 bufWords retPC stepBound callerID c0 c_ret outBits := by
  let tl : RAMProgram (linkRegs r_R r_A) := [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr)]
  have hsTl := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := tl) (target := retPC)
    hTail hpc trivial (by dsimp [tl]; omega)
  have hFrTl := hub_fr_subset (L₂ := hubScratchMid) (straightData_regs_of_not_mem tl c_sh.data) (by simp [tl, straightWrittenRegs, hubScratchMid])
  exact ⟨_, hsTl, ⟨⟨rfl, by dsimp [tl]; hub_upd; exact hSB, by dsimp [tl]; hub_upd; exact hSO,
    (hFrTl (capReg clsL) (hub_cap_not_mid hr clsL)).trans ((hFr (capReg clsL) (hub_cap_not_mid hr clsL)).trans hInv.hCap),
    fun rg hS => (hFrTl rg (hub_saved_not_mid hS)).trans ((hFr rg (hub_saved_not_mid hS)).trans (hInv.hSaved rg hS)),
    fun j hj => by rw [straightData_mem_of_no_store tl c_sh.data rfl, hMem]; exact writeWords_in _ _ _ j hj,
    fun a h1 h2 => by rw [straightData_mem_of_no_store tl c_sh.data rfl, hMem, writeWords_out _ _ _ a h2]; exact hInv.hMemOut a h1,
    fun a => by rw [straightData_mem_of_no_store tl c_sh.data rfl]; exact hMemFits a, hQ.trans hInv.hQ,
    by rw [straightTouched_of_no_mem tl c_sh.data c_sh.touched rfl]; exact hub_tc_exit hInv.hTc hTc hSLo hSHi,
    by dsimp [tl]; omega⟩, by dsimp [tl]; omega, by dsimp [tl]; omega⟩⟩

private theorem hubPost_exitShl {clsL : Fin 4} {retPC stepBound callerID : ℕ}
    (copySB : Bool) (B : HubBuf w hubBuf1 hubBuf2 bufWords)
    (hProg : ProgAt p basePC
      ((if copySB then
          [.const regOutPtr hubBuf2, .copy regOutLen regSrcB,
           .copy regStage (regHubSaveOut hr), .const regPaused 0]
        else [.const regOutPtr hubBuf2, .copy regStage (regHubSaveOut hr), .const regPaused 0]) ++
       wordShiftLeft1Code (basePC + (if copySB then 4 else 3)) ++
       [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump retPC]))
    {inner : List Bool} {c0 c : RAMCfg (linkRegs r_R r_A)}
    (hInv : HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c0 c hubBuf2 inner copySB) (hpc : c.pc = basePC) (hZOW : HubZOW w c0)
    (hFitLen1 : Fits w (inner.length + 1)) (hBuf1 : (packBits w (false :: inner)).length ≤ bufWords)
    (hFitOut : Fits w (c0.data.regs regAOut + (packBits w (false :: inner)).length))
    (hOutDisj : c0.data.regs regAOut + (packBits w (false :: inner)).length ≤ hubBuf1 ∨ hubBuf2 + bufWords ≤ c0.data.regs regAOut)
    (hTMax : c.time + (if copySB then 23 else 22) + 11 * (inner.length / w) + 2 * (callerID + 1) ≤ maxTime)
    (hTBnd : c.time + (if copySB then 23 else 22) + 11 * (inner.length / w) + 2 * (callerID + 1) ≤ stepBound) :
    ∃ c_ret : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ret ∧
      HubRetOK hr clsL w maxTime hubBuf1 hubBuf2 bufWords retPC stepBound callerID c0 c_ret (false :: inner) := by
  have hw0 : 0 < w := by have := B.hw; omega
  let hd : RAMProgram (linkRegs r_R r_A) :=
    if copySB then [.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .copy regStage (regHubSaveOut hr), .const regPaused 0]
    else [.const regOutPtr hubBuf2, .copy regStage (regHubSaveOut hr), .const regPaused 0]
  have hHdLen : hd.length = if copySB then 4 else 3 := by cases copySB <;> rfl
  obtain ⟨h01, hTail0⟩ := ProgAt.split_append hProg
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchMid := by cases copySB <;> simp [hd, straightWrittenRegs, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hDivWf := packBits_cons_div_succ hw0 false inner
  have hWfIn : wordsFor w inner.length ≤ bufWords := le_trans (wordsFor_le hw0 inner.length) (by omega)
  obtain ⟨c_sl, hsSl, hpcSl, hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shl (spec := spec) (maxTime := maxTime) hubBuf2 (c0.data.regs regAOut)
      (packBits w (false :: inner)).length false hd hubScratchMid B.hw
      (by cases copySB <;> simpa [hd, Nat.add_assoc] using h01) inner c hpc
      (by have := B.hFit2; cases copySB <;> exact ⟨by unfold Fits at this ⊢; omega, Nat.two_pow_pos w, trivial⟩)
      (by cases copySB <;> rfl) (by cases copySB <;> rfl) hSubHd (by simp [hubScratchMid])
      (by cases copySB <;> (dsimp [hd]; hub_upd))
      (by cases copySB <;> (dsimp [hd]; hub_upd; simpa using hInv.hLen))
      (by cases copySB <;> (dsimp [hd]; hub_upd; exact hInv.hSO))
      (by cases copySB <;> (dsimp [hd]; hub_upd))
      ⟨(hFrHd regZero (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regZero (isHubSavedReg_regZero hr clsL)).trans hZOW.1),
       (hFrHd regOne (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regOne (isHubSavedReg_regOne hr clsL)).trans hZOW.2.1),
       (hFrHd regW (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regW (isHubSavedReg_regW hr clsL)).trans hZOW.2.2)⟩
      hInv.hUnp hFitLen1 (by have := B.hFit2; unfold Fits at this ⊢; omega) hFitOut (by omega)
      (by have := B.hDisj; rcases hOutDisj with h | h <;> [right; left] <;> omega) hInv.hMemFits
      (by rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTMax ⊢ <;> omega)
  obtain ⟨c_ret, hsTl, hRest⟩ :=
    hubPost_finishTail (spec := spec) (maxTime := maxTime) (stepBound := stepBound) (callerID := callerID) hInv
      (by cases copySB <;> simpa [hd, List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hTail0)
      hpcSl (by rw [hSB, List.length_cons]) ((hFR ⟨2, hr⟩).trans ((hFrHd _ (hub_fR_not_mid _)).trans hInv.hSO))
      hFr hMem' hFits' hQ' hTc' (by have := B.hDisj; omega) (by omega)
      (by rw [hHdLen] at ht'; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht' hTMax ⊢ <;> omega)
      (by rw [hHdLen] at ht'; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht' hTBnd ⊢ <;> omega)
  exact ⟨c_ret, hsSl.trans hsTl, hRest⟩

private theorem hubPost_exitShr {clsL : Fin 4} {retPC stepBound callerID : ℕ} (B : HubBuf w hubBuf1 hubBuf2 bufWords)
    (hProg : ProgAt p basePC
      ([.const regOutPtr hubBuf1, .copy regStage (regHubSaveOut hr)] ++
       wordShiftRight1PackCode (basePC + 2) ++
       [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump retPC]))
    (tagBit : Bool) {callerAns : List Bool} {c0 c : RAMCfg (linkRegs r_R r_A)}
    (hInv : HubPostInv hr clsL w hubBuf1 hubBuf2 bufWords c0 c hubBuf1 (tagBit :: callerAns) false) (hpc : c.pc = basePC) (hZOW : HubZOW w c0)
    (hFitLen1 : Fits w (callerAns.length + 1)) (hBuf1 : wordsFor w (callerAns.length + 1) ≤ bufWords)
    (hFitOut : Fits w (c0.data.regs regAOut + (packBits w callerAns).length))
    (hOutDisj : c0.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨ hubBuf2 + bufWords ≤ c0.data.regs regAOut)
    (hTMax : c.time + 19 + 11 * (callerAns.length / w) + 2 * (callerID + 1) ≤ maxTime)
    (hTBnd : c.time + 19 + 11 * (callerAns.length / w) + 2 * (callerID + 1) ≤ stepBound) :
    ∃ c_ret : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ret ∧
      HubRetOK hr clsL w maxTime hubBuf1 hubBuf2 bufWords retPC stepBound callerID c0 c_ret callerAns := by
  have hw0 : 0 < w := by have := B.hw; omega
  let hd : RAMProgram (linkRegs r_R r_A) := [.const regOutPtr hubBuf1, .copy regStage (regHubSaveOut hr)]
  obtain ⟨h01, hTail0⟩ := ProgAt.split_append hProg
  have hSubHd : ∀ x ∈ straightWrittenRegs hd, x ∈ hubScratchMid := by simp [hd, straightWrittenRegs, hubScratchMid]
  have hFrHd := hub_fr_subset (straightData_regs_of_not_mem hd c.data) hSubHd
  have hSMem : (straightData hd c.data).mem = c.data.mem := straightData_mem_of_no_store hd c.data rfl
  obtain ⟨c_sh, hsSh, hpcSh, hSB, hMem', hFits', hQ', hTc', ht', hFR, hFr⟩ :=
    hubCore_shr (spec := spec) (maxTime := maxTime) hubBuf1 (c0.data.regs regAOut)
      (packBits w callerAns).length hd hubScratchMid B.hw
      (by simpa [hd, Nat.add_assoc] using h01) (tagBit :: callerAns) c hpc
      ⟨by have := B.hFit1; unfold Fits at this ⊢; omega, trivial⟩ hSubHd (by simp [hubScratchMid])
      (by dsimp [hd]; hub_upd) (by dsimp [hd]; hub_upd; simpa using hInv.hLen) (by dsimp [hd]; hub_upd; exact hInv.hSO)
      ⟨(hFrHd regZero (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regZero (isHubSavedReg_regZero hr clsL)).trans hZOW.1),
       (hFrHd regOne (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regOne (isHubSavedReg_regOne hr clsL)).trans hZOW.2.1),
       (hFrHd regW (hub_sys_not_mid (by decide))).trans ((hInv.hSaved regW (isHubSavedReg_regW hr clsL)).trans hZOW.2.2)⟩
      (by rw [hSMem]; exact hInv.hMemFits) (by rw [hSMem]; exact hInv.hUnp)
      (by rw [straightTouched_of_no_mem hd c.data c.touched rfl]; exact Finset.subset_union_left)
      (by simp) hFitLen1 (by rw [List.length_cons]; have := B.hFit1; unfold Fits at this ⊢; omega)
      hFitOut (by rw [List.length_cons, Nat.add_sub_cancel, packBits_length hw0])
      (by rw [List.length_cons]; have := B.hDisj; rcases hOutDisj with h | h <;> [right; left] <;> omega) (by dsimp [hd]; omega)
  rw [hSMem] at hMem'
  obtain ⟨c_ret, hsTl, hRest⟩ :=
    hubPost_finishTail (spec := spec) (maxTime := maxTime) (stepBound := stepBound) (callerID := callerID) hInv
      (by simpa [hd, List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hTail0)
      hpcSh (by simpa using hSB) ((hFR ⟨2, hr⟩).trans ((hFrHd _ (hub_fR_not_mid _)).trans hInv.hSO))
      hFr (by simpa using hMem') hFits' hQ' (by simpa [List.length_cons] using hTc') le_rfl (by have := B.hDisj; omega)
      (by dsimp [hd] at ht'; omega) (by dsimp [hd] at ht'; omega)
  exact ⟨c_ret, hsSh.trans hsTl, hRest⟩

end HubPipeline

theorem hubExec_pass {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {q : spec.Domain} {rem : List Bool} (hPred : clsPred clsL q = true)
    {ansBudget : spec.Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubPassEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q, rem))
    (hAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w bits.length ∧ Fits w (c.data.regs regAOut + (packBits w bits).length) ∧
      c.time + 20 + 2 * (callerID + 1) + wordsFor w (c.data.regs regALen) +
        (packBits w bits).length ≤ maxTime)
    (hPreTime : c.time + 20 + wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (c.time + 18 + 2 * (callerID + 1) + wordsFor w (c.data.regs regALen) +
            (packBits w bits).length) c (nextC ans) bits := by
  obtain ⟨-, hPass, -, -, -, -, -, -⟩ := H.subProgs
  let is : RAMProgram (linkRegs r_R r_A) := [.const (regHubWrap hr) 0, .copy regTmp1 regAPtr, .copy regTmp2 regAOut]
  let c_d : RAMCfg (linkRegs r_R r_A) := ⟨dPC, straightData is c.data, c.time + 4, c.queries, straightTouched is c.data c.touched⟩
  have hsPre := ramExec_straight_jump (spec := spec) (maxTime := maxTime) (is := is) (target := dPC)
    (by simpa [hubPassEntryCode, is] using hPass) (by simpa [hubPassEntryPC] using hpc)
    ⟨Nat.two_pow_pos w, trivial⟩ (by dsimp [is]; omega)
  have hFrPre := hub_fr_subset (L₂ := hubScratchAll hr) (straightData_regs_of_not_mem is c.data)
    (by simp [is, straightWrittenRegs, hubScratchAll, hubScratchMid])
  have hSMem : c_d.data.mem = c.data.mem := straightData_mem_of_no_store is c.data rfl
  have hSTc : c_d.touched = c.touched := straightTouched_of_no_mem is c.data c.touched rfl
  have hCdT1 : c_d.data.regs regTmp1 = c.data.regs regAPtr := by dsimp [c_d, is, regHubWrap]; hub_upd
  have hCdT2 : c_d.data.regs regTmp2 = c.data.regs regAOut := by dsimp [c_d, is, regHubWrap]; hub_upd
  have hCdAL : c_d.data.regs regALen = c.data.regs regALen := by dsimp [c_d, is, regHubWrap]; hub_upd
  have hCdAO : c_d.data.regs regAOut = c.data.regs regAOut := by dsimp [c_d, is, regHubWrap]; hub_upd
  exact hubExec_of_pre_post hMode hCaller H ⟨0, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))
    (fun ans => c.time + 18 + 2 * (callerID + 1) + wordsFor w (c.data.regs regALen) +
      (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit hsPre rfl (by dsimp [c_d, is, regHubWrap]; hub_upd)
    ((hFrPre regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPre regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPre (capReg clsL) (hub_cap_not_all hr clsL)) (fun rg hS => hFrPre rg (hub_saved_not_all hS))
    (by rw [hCdAL]; exact hLenFit) (by rw [hCdT1, hCdAL]; exact hInFit)
    (by rw [hSMem]; exact hMemFits) (fun _ _ => by rw [hSMem])
    (by rw [hSMem, hCdT1, hCdAL]; exact hDec) rfl
    (by rw [hSTc]; exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)))
    (by rw [hCdAL]; dsimp [c_d]; omega)
    (fun ans => by obtain ⟨h1, h2, h3⟩ := hAnsFit ans; exact ⟨h1, by rwa [hCdT2], by rw [hCdAL]; dsimp [c_d]; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨_, _, hTAns⟩ := hAnsFit ans
      exact ⟨c_w, rfl, ⟨by simpa [hubPostTargets] using hpcW, hOLW, (hFrW regAOut (by ram_not_mem)).trans hCdAO, hCapW,
        fun rg hS => (hub_fr_postMid hFrW rg hS).trans (hFrPre rg (hub_saved_not_all hS)),
        fun j hj => by rw [hMemW, hCdT2]; exact writeWords_in _ _ _ j hj,
        fun a _ hOutO => by rw [hMemW, hSMem, hCdT2]; exact writeWords_out _ _ _ a hOutO,
        hMemFitsW, hqW,
        fun x hx => by have hx' := hTcW hx; rw [hSTc, hCdT1, hCdAL, hCdT2] at hx'; exact Finset.mem_union_left _ hx',
        by rw [hCdAL] at htW; dsimp [c_d] at htW; omega⟩,
        by rw [hCdAL] at htW; dsimp [c_d] at htW; omega, by rw [hCdAL] at htW; dsimp [c_d] at htW; omega⟩)

theorem hubExec_stripFalse {ι ιG : Type} {spec : OracleSpec ι} {G : OracleSpec ιG}
    [BitCodec spec.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : spec.Domain} {rem : List Bool} (hPred : clsPred clsL pq = true)
    {ansBudget : spec.Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubStripFalseEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (spec + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q')
      Fits w callerAns.length ∧
      (packBits w callerAns).length ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 40 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr pq) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range pq // ShortAnsAt spec ansBudget pq a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q')
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
            12 * (packBits w bits).length) c (nextC ans) bits := by
  have hw0 : 0 < w := by have := H.hw; omega
  have B : HubBuf w hubBuf1 hubBuf2 bufWords := ⟨H.hw, H.hBufPos, H.hBufDisj, H.hFitBuf1End, H.hFitBuf2End⟩
  have hZOW : HubZOW w c := ⟨hZero, hOne, hW⟩
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec; rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, hPair, -, -, -, -, -⟩ := H.subProgs; unfold hubStripFalsePairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair; obtain ⟨hPre01, hPreTail0⟩ := ProgAt.split_append hPreAll
  have hDivLeWf := sub_one_div_le_wordsFor hw0 (m := c.data.regs regALen)
  have hWfSub : wordsFor w (c.data.regs regALen - 1) ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (Nat.sub_le _ 1)
  obtain ⟨c_sh, hsSh, hpcSh, htSh, hPreInv⟩ :=
    hubPre_entryShr (spec := spec) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 15)
      (wIdx := 1) true B (by decide) (by simpa [List.append_assoc, Nat.add_assoc] using hPre01)
      c (by simpa [hubStripFalseEntryPC] using hpc) hZOW hbs1 hLenFit hInFit hInBuf hInDisj hMemFits (by simp only [↓reduceIte]; omega)
  simp only [↓reduceIte] at hpcSh htSh
  have hQLen : ((unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1).length =
      c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  exact hubExec_from_preInv hMode hCaller H ⟨1, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q'))
    (fun ans => c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
      12 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q'))).length)
    hZero hOne hHC hCapPos hCapFit hsSh hPreInv hpcSh
    (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPreTail0)
    le_rfl (by have := H.hBufDisj; omega) (by have := H.hBufDisj; omega) le_rfl H.hFitBuf1End H.hFitBuf2End
    (by rw [hQLen]; unfold Fits at hLenFit ⊢; omega) (by rw [hQLen]; omega) hDecDrop (by rw [hQLen]; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set rawBits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      have hCEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q') = false :: rawBits := rfl
      have hRLen : (packBits w rawBits).length ≤ (packBits w (false :: rawBits)).length := by
        rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w (by simp)
      exact ⟨by rw [hCEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega, by rw [hCEq] at hAFB; omega, by rw [hQLen]; rw [hCEq] at hAT; omega⟩)
    (fun ans c_w hpcW hPostInv htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set rawBits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      have hCEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q') = false :: rawBits := rfl
      have hRLen : (packBits w rawBits).length ≤ (packBits w (false :: rawBits)).length := by
        rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w (by simp)
      have hRDiv := packBits_cons_div_succ hw0 false rawBits
      simpa [hCEq] using hubPost_exitShl (spec := spec) (maxTime := maxTime)
        (basePC := dPC + queryDispatchLen mode + 49) (callerID := callerID) false B
        (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPostAll0)
        hPostInv (by simpa [hubPostTargets] using hpcW) hZOW
        (by simpa [hCEq] using hAF1) (by simpa [hCEq] using hAFB) (by simpa [hCEq] using hAFOut) (by simpa [hCEq] using hADisj)
        (by dsimp only at htW; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hQLen] at htW; rw [hCEq] at hAT; omega)
        (by dsimp only at htW; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hQLen] at htW; omega))

theorem hubExec_liftInrRaw {ι₀ ιP : Type} {Base : OracleSpec ι₀} {Prim : OracleSpec ιP}
    [BitCodec Base.Domain] [BitCodec Prim.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → (Base + Prim).Domain → Bool}
    (hMode : ModeSpec mode (Base + Prim) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inr pq) = true)
    {ansBudget : (Base + Prim).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubLiftInrRawEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := Prim.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (pq, rem))
    (hAnsFit : ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
      let callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 75 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
          (ramExec (spec := Base + Prim) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Base + Prim) ansBudget) (.inr (.inr pq)) :
          OracleComp (unifSpec + specAnsAt (Base + Prim) ansBudget)
            { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
            (ramExec (spec := Base + Prim) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
        let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (c.time + 67 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
            12 * (packBits w bits).length) c (nextC ans) bits := by
  have hw0 : 0 < w := by have := H.hw; omega
  have B : HubBuf w hubBuf1 hubBuf2 bufWords := ⟨H.hw, H.hBufPos, H.hBufDisj, H.hFitBuf1End, H.hFitBuf2End⟩
  have hZOW : HubZOW w c := ⟨hZero, hOne, hW⟩
  obtain ⟨-, -, -, -, -, hPair, -, -⟩ := H.subProgs; unfold hubLiftInrRawPairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair; obtain ⟨hPre01, hPreTail0⟩ := ProgAt.split_append hPreAll
  have hQDivLeWf := wordsFor_ge hw0 (c.data.regs regALen)
  have hQSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by rw [wordsFor_succ hw0]; omega
  obtain ⟨c_sl, hsSl, hpcSl, htSl, hPreInv⟩ :=
    hubPre_entryShl (spec := Base + Prim) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 260)
      (wIdx := 3) true B (by decide) (by simpa [Nat.add_assoc] using hPre01)
      c (by simpa [hubLiftInrRawEntryPC] using hpc) hZOW hLenFit1 hInFit hInBuf1 hInDisj hMemFits (by omega)
  have hQLen : (true :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length =
      c.data.regs regALen + 1 := by rw [List.length_cons, unpackWords_length hw0]
  exact hubExec_from_preInv hMode hCaller H ⟨3, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q'))
    (fun ans => c.time + 67 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
      12 * (packBits w (BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q'))).length)
    hZero hOne hHC hCapPos hCapFit hsSl hPreInv hpcSl
    (by simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0)
    (by have := H.hBufDisj; omega) le_rfl le_rfl (by have := H.hBufDisj; omega) H.hFitBuf2End H.hFitBuf1End
    (by rw [hQLen]; exact hLenFit1) (by rw [hQLen]; exact hInBuf1) (decode_sum_inr_cons hDec) (by rw [hQLen]; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') = true :: callerAns := rfl
      have hRawPackLe := packBits_cons_len_le hw0 true callerAns
      exact ⟨by rw [hRawEq, List.length_cons]; exact hAF1, by rw [hRawEq, packBits_length hw0, List.length_cons]; exact hAFB, by rw [hQLen, hRawEq]; omega⟩)
    (fun ans c_w hpcW hPostInv htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') = true :: callerAns := rfl
      have hRawPackLe := packBits_cons_len_le hw0 true callerAns
      have hCDiv : callerAns.length / w ≤ (packBits w callerAns).length := by rw [packBits_length hw0]; exact wordsFor_ge hw0 _
      exact hubPost_exitShr (spec := Base + Prim) (maxTime := maxTime)
        (basePC := dPC + queryDispatchLen mode + 296) (callerID := callerID) B
        (by simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPostAll0)
        true (by simpa [hRawEq] using hPostInv) (by simpa [hubPostTargets] using hpcW)
        hZOW hAF1 hAFB hAFOut hADisj (by dsimp only at htW; rw [hQLen, hRawEq] at htW; omega)
        (by dsimp only at htW; rw [hQLen, hRawEq] at htW; omega))

theorem hubExec_flipTag {ι₀ ιP ιG : Type}
    {Base : OracleSpec ι₀} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Base.Domain] [BitCodec Prim.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → (Base + Prim).Domain → Bool}
    (hMode : ModeSpec mode (Base + Prim) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inr pq) = true)
    {ansBudget : (Base + Prim).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubFlipTagEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
      Fits w callerAns.length ∧
      (packBits w callerAns).length ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 112 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) +
        23 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 60 + 23 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
          (ramExec (spec := Base + Prim) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Base + Prim) ansBudget) (.inr (.inr pq)) :
          OracleComp (unifSpec + specAnsAt (Base + Prim) ansBudget)
            { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
            (ramExec (spec := Base + Prim) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (c.time + 104 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) +
            23 * (packBits w bits).length) c (nextC ans) bits := by
  have hw0 : 0 < w := by have := H.hw; omega
  have B : HubBuf w hubBuf1 hubBuf2 bufWords := ⟨H.hw, H.hBufPos, H.hBufDisj, H.hFitBuf1End, H.hFitBuf2End⟩
  have hZOW : HubZOW w c := ⟨hZero, hOne, hW⟩
  have hBufDisj := H.hBufDisj; have hBufNe : hubBuf1 ≠ hubBuf2 := by have := H.hBufPos; omega
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec; rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, -, -, -, -, hPair, -⟩ := H.subProgs; unfold hubFlipTagPairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair; obtain ⟨hPre1, hPre2All0⟩ := ProgAt.split_append hPreAll
  obtain ⟨hPre2, hPreTail0⟩ := ProgAt.split_append
    (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPre2All0 :
      ProgAt p _ (([.const regOutPtr hubBuf1, .copy regOutLen regSrcB, .const regStage hubBuf2, .const regPaused 1] ++
        wordShiftLeft1Code _) ++ [.const regTmp1 hubBuf2, .copy regALen regSrcB, .const regTmp2 hubBuf1, .jump dPC]))
  obtain ⟨hPost1, hPost20⟩ := ProgAt.split_append
    (by simpa [List.length_append, wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hPostAll0 :
      ProgAt p _ (([.const regOutPtr hubBuf1, .const regStage hubBuf2] ++ wordShiftRight1PackCode _) ++
        ([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .copy regStage (regHubSaveOut hr), .const regPaused 0] ++
          wordShiftLeft1Code _ ++ [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump _])))
  set qDrop := (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1
  have hQDropLen : qDrop.length = c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  have hQSubDivLe := sub_one_div_le_wordsFor hw0 (m := c.data.regs regALen)
  have hQSubDiv1Eq := sub_one_div_succ_eq hw0 hbs1
  obtain ⟨c_p1, hsP1, hpcP1, htP1, hInv1⟩ :=
    hubPre_entryShr (spec := Base + Prim) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 325)
      (wIdx := 4) false B (by decide) (by simpa [List.append_nil, Nat.add_assoc] using hPre1)
      c (by simpa [hubFlipTagEntryPC] using hpc) hZOW hbs1 hLenFit hInFit hInBuf hInDisj hMemFits (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcP1 htP1
  obtain ⟨c_p2, hsP2, hpcP2, htP2, hInv2⟩ :=
    hubPre_midShl (spec := Base + Prim) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 354)
      true B (Or.inl rfl) (Or.inr rfl) hBufNe (by simpa [Nat.add_assoc] using hPre2) hInv1 (by omega) hZOW
      (by rw [hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit)
      (by rw [hQDropLen, hQSubDiv1Eq]; exact hInBuf) (by rw [hQDropLen]; omega)
  have hQLen : (true :: qDrop).length = c.data.regs regALen := by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]
  exact hubExec_from_preInv hMode hCaller H ⟨4, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))
    (fun ans => c.time + 104 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) +
      23 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length)
    hZero hOne hHC hCapPos hCapFit (hsP1.trans hsP2) hInv2 (by omega)
    (by simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0)
    (by omega) le_rfl le_rfl (by omega) H.hFitBuf2End H.hFitBuf1End
    (by rw [hQLen]; exact hLenFit) (by rw [hQLen]; exact hInBuf) (decode_sum_inr_cons hDecDrop)
    (by rw [hQLen]; rw [hQDropLen] at htP2; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') = true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') = false :: innerAns := rfl
      have hPackEq := packBits_cons_len_eq hw0 true false innerAns
      exact ⟨by rw [hRawEq, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1,
        by rw [hRawEq, hPackEq, ← hCallerEq]; exact hAFB,
        by rw [hQLen, hRawEq, hPackEq, ← hCallerEq]; rw [hQDropLen] at htP2; omega⟩)
    (fun ans c_w hpcW hPostInv htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') = true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') = false :: innerAns := rfl
      have hPackEq := packBits_cons_len_eq hw0 true false innerAns
      have hIDiv := packBits_cons_div_succ hw0 false innerAns
      obtain ⟨c_q1, hsQ1, hpcQ1, htQ1, hPost1⟩ :=
        hubPost_midShr (spec := Base + Prim) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 388)
          false B (Or.inl rfl) (Or.inr rfl) hBufNe (by simpa [Nat.add_assoc] using hPost1)
          (by simpa [hRawEq] using hPostInv) (by simpa [hubPostTargets] using hpcW) hZOW (by simp)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1)
          (by rw [← packBits_length hw0, hPackEq, ← hCallerEq]; exact hAFB)
          (by dsimp only at htW; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
              rw [hQLen, hRawEq, hPackEq] at htW; rw [hQDropLen] at htP2; rw [hCallerEq] at hAT; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hpcQ1 htQ1
      obtain ⟨c_ret, hsRet, hRest⟩ :=
        hubPost_exitShl (spec := Base + Prim) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 414)
          (stepBound := c.time + 104 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) + 23 * (packBits w (false :: innerAns)).length)
          (callerID := callerID) true B
          (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost20)
          (by simpa using hPost1) (by omega) hZOW
          (by simpa [hCallerEq] using hAF1) (by simpa [hCallerEq] using hAFB) (by simpa [hCallerEq] using hAFOut) (by simpa [hCallerEq] using hADisj)
          (by dsimp only at htW; simp only [↓reduceIte]; rw [hQLen, hRawEq, hPackEq] at htW; rw [hQDropLen] at htP2; rw [hCallerEq] at hAT; omega)
          (by dsimp only at htW; simp only [↓reduceIte]; rw [hQLen, hRawEq, hPackEq] at htW; rw [hQDropLen] at htP2; omega)
      exact ⟨c_ret, hsQ1.trans hsRet, by simpa [hCallerEq] using hRest⟩)

theorem hubExec_liftInr2 {ι₀ ιP ιW ιG : Type}
    {Base : OracleSpec ι₀} {Prim : OracleSpec ιP} {W : OracleSpec ιW} {G : OracleSpec ιG}
    [BitCodec Base.Domain] [BitCodec Prim.Domain] [BitCodec W.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → ((Base + Prim) + W).Domain → Bool}
    (hMode : ModeSpec mode ((Base + Prim) + W) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inl (.inr pq)) = true)
    {ansBudget : ((Base + Prim) + W).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubLiftInr2EntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
          ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
        34 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 85 + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
          ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := (Base + Prim) + W) ansBudget)
          (ramExec (spec := (Base + Prim) + W) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt ((Base + Prim) + W) ansBudget)
            (.inr (.inl (.inr pq))) :
          OracleComp (unifSpec + specAnsAt ((Base + Prim) + W) ansBudget)
            { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
                ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := (Base + Prim) + W) ansBudget)
            (ramExec (spec := (Base + Prim) + W) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
            ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
        HubNextOK hr clsL w hubBuf1 hubBuf2 bufWords (retTargets[callerID]'hCaller)
          (c.time + 139 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
            34 * (packBits w bits).length) c (nextC ans) bits := by
  have hw0 : 0 < w := by have := H.hw; omega
  have B : HubBuf w hubBuf1 hubBuf2 bufWords := ⟨H.hw, H.hBufPos, H.hBufDisj, H.hFitBuf1End, H.hFitBuf2End⟩
  have hZOW : HubZOW w c := ⟨hZero, hOne, hW⟩
  have hBufDisj := H.hBufDisj; have hBufNe : hubBuf1 ≠ hubBuf2 := by have := H.hBufPos; omega
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec; rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, -, hPreAll, hPostAll, -, -, -⟩ := H.subProgs
  unfold hubLiftInr2PreSubCode at hPreAll; unfold hubLiftInr2PostSubCode at hPostAll
  obtain ⟨hPre12, hPre3All0⟩ := ProgAt.split_append hPreAll; obtain ⟨hPre1, hPre20⟩ := ProgAt.split_append hPre12
  obtain ⟨hPre3, hPreTail0⟩ := ProgAt.split_append
    (by simpa [List.length_append, wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hPre3All0 :
      ProgAt p _ (([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .const regStage hubBuf1, .const regPaused 0] ++
        wordShiftLeft1Code _) ++ [.const regTmp1 hubBuf1, .copy regALen regSrcB, .const regTmp2 hubBuf2, .jump dPC]))
  obtain ⟨hPost12, hPost30⟩ := ProgAt.split_append hPostAll; obtain ⟨hPost1, hPost20⟩ := ProgAt.split_append hPost12
  have hLenFit : Fits w (c.data.regs regALen) := by unfold Fits at hLenFit1 ⊢; omega
  have hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords := le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1
  set qDrop := (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1
  have hQDropLen : qDrop.length = c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  have hQSubDivLe := sub_one_div_le_wordsFor hw0 (m := c.data.regs regALen)
  have hQSubDiv1Eq := sub_one_div_succ_eq hw0 hbs1
  have hQDivLe := wordsFor_ge hw0 (c.data.regs regALen)
  have hQDiv1Eq : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) := (wordsFor_succ hw0 _).symm
  have hQSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by rw [← hQDiv1Eq]; omega
  obtain ⟨c_p1, hsP1, hpcP1, htP1, hInv1⟩ :=
    hubPre_entryShr (spec := (Base + Prim) + W) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 81)
      (wIdx := 2) false B (by decide) (by simpa [List.append_nil, Nat.add_assoc] using hPre1)
      c (by simpa [hubLiftInr2EntryPC] using hpc) hZOW hbs1 hLenFit hInFit hInBuf hInDisj hMemFits (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcP1 htP1
  obtain ⟨c_p2, hsP2, hpcP2, htP2, hInv2⟩ :=
    hubPre_midShl (spec := (Base + Prim) + W) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 110)
      true B (Or.inl rfl) (Or.inr rfl) hBufNe (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPre20)
      hInv1 (by omega) hZOW (by rw [hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit)
      (by rw [hQDropLen, hQSubDiv1Eq]; exact hInBuf) (by rw [hQDropLen]; omega)
  obtain ⟨c_p3, hsP3, hpcP3, htP3, hInv3⟩ :=
    hubPre_midShl (spec := (Base + Prim) + W) (maxTime := maxTime) false B (Or.inr rfl) (Or.inl rfl) hBufNe.symm
      hPre3 hInv2 (by omega) hZOW
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit1)
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1, hQDiv1Eq]; exact hInBuf1)
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; rw [hQDropLen] at htP2; omega)
  have hQLen : (false :: true :: qDrop).length = c.data.regs regALen + 1 := by
    rw [List.length_cons, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]
  have htP3' : c_p3.time ≤ c.time + 59 + 33 * wordsFor w (c.data.regs regALen) := by
    rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1] at htP3; rw [hQDropLen] at htP2; omega
  exact hubExec_from_preInv hMode hCaller H ⟨2, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))
    (fun ans => c.time + 139 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
      34 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length)
    hZero hOne hHC hCapPos hCapFit (hsP1.trans (hsP2.trans hsP3)) hInv3 (by omega)
    (by simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0)
    le_rfl (by omega) (by omega) le_rfl H.hFitBuf1End H.hFitBuf2End
    (by rw [hQLen]; exact hLenFit1) (by rw [hQLen]; exact hInBuf1)
    (decode_sum_inl_cons (decode_sum_inr_cons hDecDrop)) (by rw [hQLen]; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inl (.inr pq), ans.1⟩ : Σ q' : ((Base + Prim) + W).Domain, ((Base + Prim) + W).Range q') = false :: true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') = false :: innerAns := rfl
      have hRawPackLe : (packBits w (false :: true :: innerAns)).length ≤ (packBits w (false :: innerAns)).length + 1 := by
        rw [packBits_cons_len_eq hw0 false true innerAns]; exact packBits_cons_len_le hw0 false (true :: innerAns)
      exact ⟨by rw [hRawEq, List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1,
        by rw [hRawEq, packBits_length hw0, List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB; exact hAFB,
        by rw [hQLen, hRawEq]; rw [hCallerEq] at hAT; omega⟩)
    (fun ans c_w hpcW hPostInv htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inl (.inr pq), ans.1⟩ : Σ q' : ((Base + Prim) + W).Domain, ((Base + Prim) + W).Range q') = false :: true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') = false :: innerAns := rfl
      have hRawPackLe : (packBits w (false :: true :: innerAns)).length ≤ (packBits w (false :: innerAns)).length + 1 := by
        rw [packBits_cons_len_eq hw0 false true innerAns]; exact packBits_cons_len_le hw0 false (true :: innerAns)
      have hIDiv := packBits_cons_div_succ hw0 false innerAns
      have hT1Div : (innerAns.length + 1) / w ≤ (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, List.length_cons]; exact wordsFor_ge hw0 _
      obtain ⟨c_q1, hsQ1, hpcQ1, htQ1, hPost1⟩ :=
        hubPost_midShr (spec := (Base + Prim) + W) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 174)
          false B (Or.inr rfl) (Or.inl rfl) hBufNe.symm (by simpa [Nat.add_assoc] using hPost1)
          (by simpa [hRawEq] using hPostInv) (by simpa [hubPostTargets] using hpcW) hZOW (by simp)
          (by rw [List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1)
          (by rw [List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB; exact hAFB)
          (by dsimp only at htW; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
              rw [hQLen, hRawEq] at htW; rw [hCallerEq] at hAT; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hpcQ1 htQ1
      obtain ⟨c_q2, hsQ2, hpcQ2, htQ2, hPost2⟩ :=
        hubPost_midShr (spec := (Base + Prim) + W) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 200)
          true B (Or.inl rfl) (Or.inr rfl) hBufNe (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost20)
          (by simpa using hPost1) (by omega) hZOW (by simp)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB; exact le_trans (wordsFor_mono w (Nat.le_succ _)) hAFB)
          (by dsimp only at htW; simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel]
              rw [hQLen, hRawEq] at htW; rw [hCallerEq] at hAT; omega)
      simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hpcQ2 htQ2
      obtain ⟨c_ret, hsRet, hRest⟩ :=
        hubPost_exitShl (spec := (Base + Prim) + W) (maxTime := maxTime) (basePC := dPC + queryDispatchLen mode + 227)
          (stepBound := c.time + 139 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w (false :: innerAns)).length)
          (callerID := callerID) true B (by simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost30)
          (by simpa using hPost2) (by omega) hZOW
          (by rw [hCallerEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega)
          (by rw [packBits_length hw0, List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB; exact le_trans (wordsFor_mono w (Nat.le_succ _)) hAFB)
          (by simpa [hCallerEq] using hAFOut) (by simpa [hCallerEq] using hADisj)
          (by dsimp only at htW; simp only [↓reduceIte]; rw [hQLen, hRawEq] at htW; rw [hCallerEq] at hAT; omega)
          (by dsimp only at htW; simp only [↓reduceIte]; rw [hQLen, hRawEq] at htW; omega)
      exact ⟨c_ret, hsQ1.trans (hsQ2.trans hsRet), by simpa [hCallerEq] using hRest⟩)

/-! ### Glue Register-Index Bounds (`RegSmall`) -/

/-- Register-index bound (`< 2 ^ 12`) satisfied by `sysReg 0..21`, `fR 0..2079`, and `fA 0..1`. -/
@[expose] def RegSmall {r : ℕ} (rg : Fin r) : Bool := decide (rg.val < 2 ^ 12)

theorem regSmall_sys {r_R r_A k : ℕ} (hk : k < 22) :
    RegSmall (sysReg (r_R := r_R) (r_A := r_A) k hk) = true :=
  decide_eq_true (by dsimp [sysReg]; omega)

theorem regSmall_cap {r_R r_A : ℕ} (cls : Fin 4) :
    RegSmall (capReg (r_R := r_R) (r_A := r_A) cls) = true := by
  rcases cls with ⟨_ | _ | _ | _ | _, h⟩ <;> first | omega | exact regSmall_sys (by decide)

theorem regSmall_fR {r_R r_A : ℕ} (i : Fin r_R) (hi : i.val < 4074) :
    RegSmall (fR (r_A := r_A) i) = true :=
  decide_eq_true (by dsimp [fR]; omega)

end PrimHubExec

end Computational.Proofs.WordRAM.Link.BankedChainLink
