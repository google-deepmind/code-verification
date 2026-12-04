/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatCtrl, flatSlot, embFlatR1, embFlatR2, fc* appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatR1GameQCode, flatR1GameRetCode appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import GlobalStateInv, BankGeom, bankSz, rChain, hubBuf1Addr, hubBuf2Addr appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx, IsHubSavedReg appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import RAMDataFits, CapMode, ModeSpec, queryDispatchLen, capReg, sysReg, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import idxTableCode, regHubCaller appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Flat-Session Primitive & Bank-Return Execution Helpers (`AutoFlatlinkSessPrim`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Factors repeated `GlobalStateInv` / `Finset.Ico` / `ramLoad` / bank-write / register-disjointness
lemmas, the 5-step `R₁` `MPrimGA` dispatch (`flatR1MPrim_step`), and the `R₁` game-return
bank-write step (`flatR1GameRet_bankStep`) across `FlatSessionPrologue{Model,Model2A,Model2B,Cli1B,Cli2B,Cli2C}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot ShortAnsAt evalRAMPhase packBits ramLoad ramRunPhase ramRunWithin restrictAnsAt
  specAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_branch_eq_true exec_const exec_jump fA fR fR_ne_fA
  linkRegs packBits_length queryDispatchLen regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono
  wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg
  isHubSavedReg_regRetIdx)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz hrChain
  hubBuf1Addr hubBuf2Addr rChain)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR2 embFlatR2_ne_flatCtrl embFlatR2_ne_sys
  fAAdv fcBank1 fcBank2 fcFuel1P fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh
  fcR1SaveQLen fcR1SaveRet fcR2SavePh flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl
  flatCtrl_ne_sys flatHybCallCode flatRShift flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank isHubSavedReg_flatCtrl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatR1GameQCode
  flatR1GameQCode_exec_mprim flatR1GameRetCode flatR1GameRetCode_exec)

/-! ## §1. Bank `GlobalStateInv`, `Finset.Ico`, `ramLoad`, and Bank-Write Helpers -/

/-- Build `GlobalStateInv w c` from a bank-mapped sub-memory `mem₀` and outside-bank fit bound. -/
theorem flatBank_mkGInv {r_A w bankBase : ℕ} {mem₀ : ℕ → ℕ}
    {c : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hMemFits₀ : ∀ a, mem₀ a < 2 ^ w)
    (hMemBank : ∀ u < bankSz w, c.data.mem (bankBase + u) = mem₀ u)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMF : ∀ a, (a < bankBase ∨ bankBase + bankSz w ≤ a) → c.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))) :
    GlobalStateInv w c :=
  { hZero := hZ, hOne := hO, hW := hW
    hMemFits := fun a => by
      by_cases hIn : bankBase ≤ a ∧ a < bankBase + bankSz w
      · have hEq : a = bankBase + (a - bankBase) := by omega
        rw [hEq, hMemBank (a - bankBase) (by omega)]; exact hMemFits₀ _
      · exact hMF a (by omega)
    hTouched := hTc, hCapsFit := hCF }

/-- Non-empty encoded bitstring packed length is positive, so `outR < bankSize` from `Finset.Ico`. -/
theorem flatOutR_lt_of_ico_cons {w bankSize outR : ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w (b :: tl)).length), x < bankSize) :
    outR < bankSize := by
  have hPos : 1 ≤ (packBits w (b :: tl)).length := by
    rw [packBits_length hw, List.length_cons, wordsFor_succ hw]; exact Nat.succ_pos _
  exact hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

/-- `outR + wsLen ≤ bankSize` from `Finset.Ico` and `outR < bankSize`. -/
theorem flatOutR_end_le_of_ico {bankSize outR wsLen : ℕ}
    (hOutLt : outR < bankSize)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + wsLen), x < bankSize) :
    outR + wsLen ≤ bankSize := by
  by_cases h0 : wsLen = 0
  · omega
  · have := hIco (outR + wsLen - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

/-- Unconditional bank-output end bound for `(if outR < bankSize then bankBase + outR else bankBase) + wsLen`. -/
theorem flatBankOut_end_le_of_ico {bankBase bankSize outR wsLen : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + wsLen), x < bankSize) :
    (if outR < bankSize then bankBase + outR else bankBase) + wsLen ≤ bankBase + bankSize := by
  by_cases h0 : wsLen = 0
  · rw [h0]; split_ifs <;> omega
  · have h1 := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have h2 := hIco (outR + wsLen - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    simp only [h1, ↓reduceIte]; omega

/-- Bank output end bound in `wordsFor` form for a non-empty bitstring `b :: tl`. -/
theorem flatBankOut_wordsFor_of_ico_cons {w bankBase bankSize outR : ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w (b :: tl)).length), x < bankSize) :
    bankBase + outR + wordsFor w (b :: tl).length ≤ bankBase + bankSize := by
  have h1 := flatOutR_lt_of_ico_cons hw hIco
  have h2 := flatOutR_end_le_of_ico h1 hIco
  rw [packBits_length hw] at h2; omega

/-- Extract all 5 fields of `c₀` from `ramLoad w snap bs = some c₀`. -/
theorem flatRamLoad_props {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
  simp only [ramLoad] at hLoad; split_ifs at hLoad
  injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Rewrite `evalRAMPhase` into `ramRunWithin` given `ramLoad w snap bs = some c₀`. -/
theorem flatEvalRAMPhase_eq_runWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs =
      (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ >>= fun res => match res with
        | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)
        | none => pure ([], RAMSnapshot.empty r)) := by
  unfold evalRAMPhase ramRunPhase; simp only [hLoad]
  exact bind_congr fun res => by cases res <;> simp

/-- Post-`HE.exec_mprim` bank write + outside-bank frame lemma (works for both Bank 1 and Bank 2). -/
theorem flatMPrim_bankWrite_eq {w bankBase outR : ℕ} {mem' mem_L mem_R : ℕ → ℕ} {ws : List ℕ}
    (hBankEnd : bankBase + bankSz w ≤ hubBuf1Addr w)
    (hOutEnd : outR + ws.length ≤ bankSz w)
    (hMemBank : ∀ u < bankSz w, mem_L (bankBase + u) = mem_R u)
    (hMemW : ∀ j (hj : j < ws.length), mem' (bankBase + outR + j) = ws[j])
    (hMemF : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
      (a < bankBase + outR ∨ bankBase + outR + ws.length ≤ a) → mem' a = mem_L a) :
    (∀ u < bankSz w, mem' (bankBase + u) = writeWords mem_R outR ws u) ∧
    (∀ a, (a < bankBase ∨ bankBase + bankSz w ≤ a) →
      (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → mem' a = mem_L a) := by
  refine ⟨fun u hu => ?_, fun a hB hH => hMemF a hH (by rcases hB with h1 | h2 <;> [left; right] <;> omega)⟩
  by_cases hIn : outR ≤ u ∧ u < outR + ws.length
  · have hW := hMemW (u - outR) (by omega)
    have hIdx : bankBase + outR + (u - outR) = bankBase + u := by omega
    rw [hIdx] at hW
    have hU : u = outR + (u - outR) := by omega
    conv_rhs => rw [hU]
    rw [hW, writeWords_in mem_R outR ws (u - outR) (by omega)]
  · rw [hMemF (bankBase + u) (Or.inl (by omega)) (by omega), hMemBank u hu,
      writeWords_out mem_R outR ws u (by omega)]

/-- Memory equalities on Bank 1, Bank 2, and Slot 2 after `flatR1GameQCode_exec_pos`. -/
theorem flatR1GameQ_mem_props {w slotWords : ℕ} {mem_q mem_rq mem₂ : ℕ → ℕ} {qBits : List Bool}
    (hw0 : 0 < w)
    (hMemRq : mem_rq = writeWords (writeWords (writeWords mem_q
        (flatSlot w slotWords 2) (packBits w (true :: qBits)))
        (flatSlot w slotWords 4) (packBits w qBits))
      (2 * bankSz w) (qBits.length :: packBits w qBits))
    (hM2 : ∀ u < bankSz w, mem_q (2 * bankSz w + u) = mem₂ u) :
    (∀ u < bankSz w, mem_rq (2 * bankSz w + u) =
      writeWords mem₂ 0 (qBits.length :: packBits w qBits) u) ∧
    (∀ u < bankSz w, mem_rq (bankSz w + u) = mem_q (bankSz w + u)) ∧
    (1 + wordsFor w qBits.length ≤ bankSz w → wordsFor w (qBits.length + 1) ≤ slotWords →
      unpackWords w mem_rq (flatSlot w slotWords 2) (qBits.length + 1) = true :: qBits) := by
  have hS2G := flatSlot_ge_three_bank w slotWords 2
  have hS4G := flatSlot_ge_three_bank w slotWords 4
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun hBank hSlot => ?_⟩
  · rw [hMemRq]
    let wsG := qBits.length :: packBits w qBits
    by_cases hIn : u < wsG.length
    · rw [writeWords_in _ (2 * bankSz w) wsG u hIn]
      conv_rhs => rw [show u = 0 + u from (Nat.zero_add u).symm]
      rw [writeWords_in _ 0 wsG u hIn]
    · rw [writeWords_out _ (2 * bankSz w) wsG (2 * bankSz w + u) (Or.inr (by omega)),
        writeWords_out _ (flatSlot w slotWords 4) _ (2 * bankSz w + u) (Or.inl (by omega)),
        writeWords_out _ (flatSlot w slotWords 2) _ (2 * bankSz w + u) (Or.inl (by omega)),
        hM2 u hu, writeWords_out _ 0 wsG u (Or.inr (by omega))]
  · rw [hMemRq,
      writeWords_out _ (2 * bankSz w) _ (bankSz w + u) (Or.inl (by omega)),
      writeWords_out _ (flatSlot w slotWords 4) _ (bankSz w + u) (Or.inl (by omega)),
      writeWords_out _ (flatSlot w slotWords 2) _ (bankSz w + u) (Or.inl (by omega))]
  · have hCong : unpackWords w mem_rq (flatSlot w slotWords 2) (qBits.length + 1) =
        unpackWords w (writeWords mem_q (flatSlot w slotWords 2) (packBits w (true :: qBits)))
          (flatSlot w slotWords 2) (true :: qBits).length := by
      refine unpackWords_congr w (flatSlot w slotWords 2) (qBits.length + 1) fun j hj => ?_
      rw [hMemRq,
        writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [packBits_length hw0]; omega)),
        writeWords_out _ (flatSlot w slotWords 4) _ _ (Or.inl (by unfold flatSlot; omega))]
    exact hCong.trans (unpackWords_writeWords_packBits hw0 _ _ _)

/-! ## §2. Uniform Value-Based Register Disjointness Helpers -/

theorem flatCtrl_not_mem_sys_list {r_A c : ℕ} (hc : c < 32)
    {xs : List (Fin (linkRegs rChain (flatRShift + r_A)))}
    (h : ∀ x ∈ xs, x.val < 22) : flatCtrl (r_A := r_A) c hc ∉ xs := fun hm => by
  have hlt := h _ hm; simp [flatCtrl, fA] at hlt; omega

theorem flatCtrl_not_mem_rqRegs {r_A c : ℕ} (hc : c < 32)
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hF : flatCtrl (r_A := r_A) c hc ≠ fuelReg)
    (h13 : c ≠ 13) (h14 : c ≠ 14) (h15 : c ≠ 15) (h20 : c ≠ 20) :
    flatCtrl (r_A := r_A) c hc ∉
      ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused, regCur,
        regTmp1, regTmp2, regTmp3] : List _) := by
  intro hm
  rcases List.mem_cons.1 hm with h | hm; · exact hF h
  rcases List.mem_cons.1 hm with h | hm; · exact flatCtrl_ne_flatCtrl hc (by decide) h13 h
  rcases List.mem_cons.1 hm with h | hm; · exact flatCtrl_ne_flatCtrl hc (by decide) h14 h
  rcases List.mem_cons.1 hm with h | hm; · exact flatCtrl_ne_flatCtrl hc (by decide) h15 h
  rcases List.mem_cons.1 hm with h | hm; · exact flatCtrl_ne_flatCtrl hc (by decide) h20 h
  exact flatCtrl_not_mem_sys_list hc (by simp [regOutPtr, regOutLen, regStage, regALen, regBank,
    regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3, sysReg]) hm

theorem fAAdv_not_mem_rqRegs {r_A : ℕ} (j : Fin r_A) {fcIdx : ℕ} (hfc : fcIdx < 32) :
    fAAdv j ∉
      ([flatCtrl fcIdx hfc, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused, regCur,
        regTmp1, regTmp2, regTmp3] : List _) := by
  intro hm
  rcases List.mem_cons.1 hm with h | hm; · exact (flatCtrl_ne_fAAdv fcIdx hfc j).symm h
  rcases List.mem_cons.1 hm with h | hm; · exact (flatCtrl_ne_fAAdv 13 (by decide) j).symm h
  rcases List.mem_cons.1 hm with h | hm; · exact (flatCtrl_ne_fAAdv 14 (by decide) j).symm h
  rcases List.mem_cons.1 hm with h | hm; · exact (flatCtrl_ne_fAAdv 15 (by decide) j).symm h
  rcases List.mem_cons.1 hm with h | hm; · exact (flatCtrl_ne_fAAdv 20 (by decide) j).symm h
  have hlt : (fAAdv j).val < 22 := by
    have hAll : ∀ x ∈ ([regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused,
        regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain (flatRShift + r_A)))), x.val < 22 := by
      simp [regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused, regCur,
        regTmp1, regTmp2, regTmp3, sysReg]
    exact hAll _ hm
  simp [fAAdv, RelocTight.fAShift, fA] at hlt; omega

/-! ## §3. Unified 5-Step `R₁` `MPrimGA` Query Dispatch (`flatR1MPrim_step`) -/

/-- Executes all 5 steps of an `R₁` `MPrimGA` query:
`flatR1GameQCode_exec_mprim` → `.const fcHybOwner 0` + `.jump primCallPC` +
`.const regHubCaller callerID` → `HE.exec_mprim` → `.branch (.eq fcHybOwner regZero) r1DispIdxPC`
→ `idxTableCode fcR1SavePh` → `dispPC`, returning the post-dispatch config with full bank-1 write,
outside-bank frame, `GlobalStateInv`, and register frame. -/
theorem flatR1MPrim_step {ιG1 ιOut : Type} {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A w slotWords r2PhVal maxTime abortPC dPC faultPC : ℕ}
    {r1QRouterPC r1PrimCallPC fuelZeroPC primCallPC hybRetPC r1DispIdxPC callerID dispPC : ℕ}
    {retTargets r1DispPCs : List ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCallerLt : callerID < retTargets.length)
    (hRetTarget : retTargets[callerID]'hCallerLt = primCallPC + 1 + 34)
    (hCallerFit : Fits w callerID)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hProgRouter : ProgAt p r1QRouterPC
      (flatR1GameQCode w slotWords r2PhVal r1QRouterPC r1PrimCallPC fuelZeroPC fuelReg))
    (hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC])
    (hpSetCaller : p[primCallPC]? = some (.const (regHubCaller hrChain) callerID))
    (hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC))
    (hpHybBr : p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC))
    (hPIdxR1 : ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC))
    (phIdx : Fin 3) (hR1DispLen : r1DispPCs.length = 3)
    (hR1DispAt : r1DispPCs[phIdx.val]'(by omega) = dispPC)
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    {c₀_len outR k cap0' : ℕ} {mem₀ : ℕ → ℕ}
    (c_q : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG_q : GlobalStateInv w c_q) (hpcQ : c_q.pc = r1QRouterPC)
    (hC0 : c_q.data.regs (capReg 0) = cap0') (hCap0Pos : 0 < cap0')
    (hPh1 : c_q.data.regs fcR1SavePh = phIdx.val)
    (hALQ : c_q.data.regs regALen = c₀_len)
    (hAPEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ 2 * bankSz w)
    (hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      false :: BitCodec.encode pq)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
      (unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl pq, rem))
    (hAOQ : c_q.data.regs regAOut = if outR < bankSz w then bankSz w + outR else bankSz w)
    (hRTQ : c_q.data.regs regRetIdx = k)
    (hMem1Q : ∀ u < bankSz w, c_q.data.mem (bankSz w + u) = mem₀ u)
    (hOutLt : outR < bankSz w)
    (hFitQ : Fits w (w + c₀_len)) (hBankQ : 1 + wordsFor w c₀_len ≤ bankSz w)
    (hPreTime : c_q.time + 76 + 2 * (callerID + 1) + 12 * wordsFor w c₀_len ≤ maxTime)
    (hAnsBounds : ∀ (a : (MPrimGA ℓ Pt).Range pq)
        (_ : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a),
      let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
      let ws := packBits w bits
      Fits w (w + bits.length) ∧ 1 + ws.length ≤ bankSz w ∧
      (∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w) ∧
      c_q.time + 76 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
        12 * wordsFor w c₀_len + 12 * ws.length ≤ maxTime) :
    ∃ nextD : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain (flatRShift + r_A)),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_q) =
        (HE.simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextD ans))) ∧
      ∀ ans,
        let c_d := nextD ans
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        GlobalStateInv w c_d ∧ c_d.pc = dispPC ∧
        c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = k ∧
        c_d.data.regs (capReg 0) = cap0' - 1 ∧ c_d.data.regs fcR1SavePh = phIdx.val ∧
        (∀ u < bankSz w, c_d.data.mem (bankSz w + u) = writeWords mem₀ outR ws u) ∧
        (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
          rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) ∧
        c_d.queries = c_q.queries + 1 ∧
        c_d.time ≤ c_q.time + 69 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w c₀_len + 12 * ws.length := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hHCNeSys : ∀ k hk, regHubCaller (r_A := flatRShift + r_A) hrChain ≠ sysReg k hk :=
    fun k hk => (sysReg_ne_fR k hk _).symm
  have hHCNeCap : ∀ cls : Fin 4, regHubCaller (r_A := flatRShift + r_A) hrChain ≠ capReg cls :=
    fun cls => (capReg_ne_fR cls _).symm
  have hHCNeFA : ∀ j, regHubCaller (r_A := flatRShift + r_A) hrChain ≠ fA j := fun j => fR_ne_fA _ j
  have hHubNotT1 : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 := fun rg hH hEq => by subst hEq; exact hH (by simp)
  have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
    have hL1 : 1 ≤ c_q.data.regs regALen := by
      have := unpackWords_length hw0 c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)
      rw [hUnpQCons] at this; simp at this; omega
    have hW1 : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
      cases hL : c_q.data.regs regALen with
      | zero => omega
      | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
    omega
  obtain ⟨c_r1p, eR1p, hG_r1p, hpc_r1p, hmem_r1p, hq_r1p, ht_r1p, hFr_r1p⟩ :=
    flatR1GameQCode_exec_mprim (spec := spec_out) (maxTime := maxTime) G_geom hProgRouter
      (BitCodec.encode pq) c_q hG_q hpcQ hUnpQCons hAPtrLt (by omega)
  let c_ow := RAMCfg.mk (r1PrimCallPC + 1) (c_r1p.data.set fcHybOwner 0) (c_r1p.time + 1) c_r1p.queries c_r1p.touched
  let c_jp := RAMCfg.mk primCallPC c_ow.data (c_ow.time + 1) c_ow.queries c_ow.touched
  let c_hc := RAMCfg.mk (primCallPC + 1) (c_jp.data.set (regHubCaller hrChain) callerID)
    (c_jp.time + 1) c_jp.queries c_jp.touched
  have eOw : ramExec (spec := spec_out) w p maxTime c_r1p = ramExec w p maxTime c_ow := by
    simpa [c_ow, hpc_r1p] using exec_const (spec := spec_out) c_r1p
      (by rw [hpc_r1p]; exact hProgR1Prim 0 (by simp)) hFit0 (by omega)
  have eJp : ramExec (spec := spec_out) w p maxTime c_ow = ramExec w p maxTime c_jp :=
    exec_jump c_ow (hProgR1Prim 1 (by simp)) (by dsimp [c_ow]; omega)
  have eHc : ramExec (spec := spec_out) w p maxTime c_jp = ramExec w p maxTime c_hc :=
    exec_const c_jp hpSetCaller hCallerFit (by dsimp [c_jp, c_ow]; omega)
  have hFrHc : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ regTmp1 → rg ≠ fcHybOwner → rg ≠ regHubCaller hrChain → c_hc.data.regs rg = c_q.data.regs rg :=
    fun rg hT1 hOw hHc => by
      simp only [c_hc, c_jp, c_ow, RAMData.set, Function.update_of_ne hHc, Function.update_of_ne hOw]
      exact hFr_r1p rg hT1
  have hOwEq : c_hc.data.regs fcHybOwner = 0 := by
    simp [c_hc, c_jp, c_ow, RAMData.set, fcHybOwner, flatCtrl, Function.update_of_ne (hHCNeFA _).symm]
  have hG_hc : GlobalStateInv w c_hc :=
    { hZero := (hFrHc regZero (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 0 (by decide)).symm (hHCNeSys 0 (by decide)).symm).trans hG_q.hZero
      hOne := (hFrHc regOne (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 1 (by decide)).symm (hHCNeSys 1 (by decide)).symm).trans hG_q.hOne
      hW := (hFrHc regW (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 2 (by decide)).symm (hHCNeSys 2 (by decide)).symm).trans hG_q.hW
      hMemFits := hG_r1p.hMemFits, hTouched := hG_r1p.hTouched
      hCapsFit := fun cls => by
        rw [hFrHc (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
          (capReg_ne_fA cls _) (hHCNeCap cls).symm]; exact hG_q.hCapsFit cls }
  have hCap0_hc : c_hc.data.regs (capReg 0) = cap0' :=
    (hFrHc (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))
      (capReg_ne_fA 0 _) (hHCNeCap 0).symm).trans hC0
  have hAO_hc : c_hc.data.regs regAOut = bankSz w + outR := by
    rw [hFrHc regAOut (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 12 (by decide)).symm
      (hHCNeSys 12 (by decide)).symm, hAOQ]; simp only [hOutLt, ↓reduceIte]
  have hAL_hc : c_hc.data.regs regALen = c₀_len :=
    (hFrHc regALen (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 11 (by decide)).symm
      (hHCNeSys 11 (by decide)).symm).trans hALQ
  have hAP_hc : c_hc.data.regs regAPtr = c_q.data.regs regAPtr :=
    hFrHc regAPtr (sysReg_ne (by decide)) (flatCtrl_ne_sys 1 (by decide) 10 (by decide)).symm
      (hHCNeSys 10 (by decide)).symm
  obtain ⟨nextC, hSimEq, hNextSpec⟩ := HE.exec_mprim (G_other := G₁) G_geom hMode
    hCallerLt hRetTarget H hPHyb pq rem c_hc hG_hc rfl (by simp [c_hc, RAMData.set])
    (by rw [hCap0_hc]; exact hCap0Pos) (by rw [hAP_hc, hAL_hc, ← hALQ]; omega)
    (by rw [hAL_hc]; exact hFitQ) (by rw [hAL_hc]; exact hBankQ)
    (by change BitCodec.decode (unpackWords w c_r1p.data.mem (c_hc.data.regs regAPtr) (c_hc.data.regs regALen)) = _
        rw [hmem_r1p, hAP_hc, hAL_hc, ← hALQ]; exact hDec)
    (fun a ha => by
      obtain ⟨hFA1, hBA1, hIcoOut, hTm⟩ := hAnsBounds a ha
      have hOutEnd := flatOutR_end_le_of_ico hOutLt hIcoOut
      refine ⟨hFA1, hBA1, by rw [hAO_hc]; omega, by rw [hAL_hc]; dsimp [c_hc, c_jp, c_ow]; omega⟩)
    (by rw [hAL_hc]; dsimp [c_hc, c_jp, c_ow]; omega)
  have hPost : ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
      ∃ c_d : RAMCfg (linkRegs rChain (flatRShift + r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        ramExec (spec := spec_out) w p maxTime (nextC ans) = ramExec w p maxTime c_d ∧
        GlobalStateInv w c_d ∧ c_d.pc = dispPC ∧
        c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = k ∧
        c_d.data.regs (capReg 0) = cap0' - 1 ∧ c_d.data.regs fcR1SavePh = phIdx.val ∧
        (∀ u < bankSz w, c_d.data.mem (bankSz w + u) = writeWords mem₀ outR ws u) ∧
        (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
          rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) ∧
        c_d.queries = c_q.queries + 1 ∧
        c_d.time ≤ c_q.time + 69 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w c₀_len + 12 * ws.length := fun ans => by
    obtain ⟨hG_n, hpc_n, hOL_n, _, _, hC0_n, hHub_n, hMemW_n, hMemF_n, hQ_n, hT_n⟩ := hNextSpec ans
    obtain ⟨_, _, hIcoOut, hTm⟩ := hAnsBounds ans.1 ans.2
    let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
    let ws := packBits w bits
    have hOw_n : (nextC ans).data.regs fcHybOwner = 0 :=
      (hHub_n fcHybOwner (isHubSavedReg_flatCtrl 0 1 (by decide))
        (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hOwEq
    let c_br := RAMCfg.mk r1DispIdxPC (nextC ans).data ((nextC ans).time + 1) (nextC ans).queries (nextC ans).touched
    have eBr : ramExec (spec := spec_out) w p maxTime (nextC ans) = ramExec w p maxTime c_br := by
      simpa [c_br, hpc_n] using exec_branch_eq_true (spec := spec_out) (nextC ans)
        (by rw [hpc_n]; exact hpHybBr) (by rw [hOw_n, hG_n.hZero])
        (by rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega)
    have hPh_n : (nextC ans).data.regs fcR1SavePh = phIdx.val :=
      (hHub_n fcR1SavePh (isHubSavedReg_flatCtrl 0 16 (by decide))
        (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans
        ((hFrHc fcR1SavePh (flatCtrl_ne_sys 16 (by decide) 16 (by decide))
          (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (hHCNeFA _).symm).trans hPh1)
    obtain ⟨c_d, eIdx, hpc_d, hFrIdx, hMem_d, hQ_d, hTc_d, ht_d⟩ :=
      idxTableCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
        (flatCtrl_ne_sys 16 (by decide) 16 (by decide)) 0 phIdx.val r1DispIdxPC faultPC r1DispPCs
        (by omega) hPIdxR1 c_br rfl (by dsimp [c_br]; simpa [fcR1SavePh] using hPh_n)
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; have := phIdx.isLt; omega)
        (by dsimp [c_br]; rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega)
    rw [hR1DispAt] at hpc_d
    have hOutEnd := flatOutR_end_le_of_ico hOutLt hIcoOut
    have hBW := flatMPrim_bankWrite_eq (w := w) (bankBase := bankSz w) (outR := outR)
      (mem' := c_d.data.mem) (mem_L := c_q.data.mem) (mem_R := mem₀) (ws := ws)
      (by unfold hubBuf1Addr; omega) hOutEnd hMem1Q
      (fun j hj => by rw [hMem_d]; dsimp [c_br]; have hW := hMemW_n j hj; rw [hAO_hc] at hW; exact hW)
      (fun a hH hOutA => by
        rw [hMem_d]; dsimp [c_br]; rw [hMemF_n a hH (by rw [hAO_hc]; exact hOutA)]
        dsimp [c_hc, c_jp, c_ow]; exact congrFun hmem_r1p a)
    have hGD : GlobalStateInv w c_d :=
      { hZero := (hFrIdx regZero (sysReg_ne (by decide))).trans hG_n.hZero
        hOne := (hFrIdx regOne (sysReg_ne (by decide))).trans hG_n.hOne
        hW := (hFrIdx regW (sysReg_ne (by decide))).trans hG_n.hW
        hMemFits := fun a => by rw [hMem_d]; exact hG_n.hMemFits a
        hTouched := fun a ha => by rw [hTc_d] at ha; exact hG_n.hTouched a ha
        hCapsFit := fun cls => by
          rw [hFrIdx (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
          exact hG_n.hCapsFit cls }
    have hFrD : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
        rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg := fun rg hH hSO hOw hHC => by
      rw [hFrIdx rg (hHubNotT1 rg hH)]; dsimp [c_br]
      exact (hHub_n rg hH hSO).trans (hFrHc rg (hHubNotT1 rg hH) hOw hHC)
    refine ⟨c_d, eBr.trans eIdx, hGD, hpc_d,
      (hFrIdx regOutLen (sysReg_ne (by decide))).trans hOL_n,
      (hFrD regRetIdx (isHubSavedReg_regRetIdx hrChain 0) (flatCtrl_ne_sys 0 (by decide) 13 (by decide)).symm
        (flatCtrl_ne_sys 1 (by decide) 13 (by decide)).symm (hHCNeSys 13 (by decide)).symm).trans hRTQ,
      (hFrIdx (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans
        (by dsimp [c_br]; rw [hC0_n, hCap0_hc]),
      (hFrIdx fcR1SavePh (flatCtrl_ne_sys 16 (by decide) 16 (by decide))).trans hPh_n,
      hBW.1, fun a hB hH => hBW.2 a (by rcases hB with h1 | h2 <;> [left; right] <;> omega) hH,
      hFrD,
      by rw [hQ_d]; dsimp [c_br]; rw [hQ_n]; dsimp [c_hc, c_jp, c_ow]; rw [hq_r1p],
      by dsimp [c_br] at ht_d; rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega⟩
  refine ⟨fun ans => Classical.choose (hPost ans), ?_, fun ans => (Classical.choose_spec (hPost ans)).2⟩
  rw [eR1p, eOw, eJp, eHc, hSimEq]
  exact bind_congr fun ans => congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut))
    (Classical.choose_spec (hPost ans)).1

/-! ## §4. Unified `R₁` Game-Return Bank-Write Step (`flatR1GameRet_bankStep`) -/

/-- Wraps `flatR1GameRetCode_exec` with `r1DispPCs` indexing, `hPairFull`, `Finset.Ico` end bound,
and Bank-1 `writeWords` / outside-Bank-1 memory frame. -/
theorem flatR1GameRet_bankStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC faultPC dispPC outR : ℕ}
    {r1DispPCs : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hR1DispLen : r1DispPCs.length = 3)
    (hProg : ProgAt p basePC (flatR1GameRetCode w slotWords basePC
      (r1DispPCs[0]'(by omega)) (r1DispPCs[1]'(by omega)) (r1DispPCs[2]'(by omega)) faultPC))
    (ph : Fin 3) (hR1DispAt : r1DispPCs[ph.val]'(by omega) = dispPC)
    {rawQBits respBits fullBits : List Bool} {k : ℕ} {mem₀ : ℕ → ℕ}
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hPairFull : fullBits = rawQBits ++ respBits)
    (hNonEmpty : 1 ≤ fullBits.length)
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hPh : c.data.regs fcR1SavePh = ph.val)
    (hSO : c.data.regs fcR1SaveOut = bankSz w + outR)
    (hSR : c.data.regs fcR1SaveRet = k)
    (hSL : c.data.regs fcR1SaveQLen = rawQBits.length)
    (hAL : c.data.regs regALen = respBits.length)
    (hRawQ : unpackWords w c.data.mem (flatSlot w slotWords 2) rawQBits.length = rawQBits)
    (hResp : unpackWords w c.data.mem (c.data.regs regAPtr) respBits.length = respBits)
    (hMem1 : ∀ u < bankSz w, c.data.mem (bankSz w + u) = mem₀ u)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w fullBits).length), x < bankSz w)
    (hQLenSlot : wordsFor w rawQBits.length ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w)
    (hFitTot : Fits w (rawQBits.length + respBits.length))
    (hTime : c.time + (21 * (rawQBits.length + respBits.length) + 18) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = dispPC ∧
      c'.data.regs regOutLen = fullBits.length ∧ c'.data.regs regRetIdx = k ∧
      (∀ u < bankSz w, c'.data.mem (bankSz w + u) = writeWords mem₀ outR (packBits w fullBits) u) ∧
      (∀ a, a < bankSz w ∨ 2 * bankSz w ≤ a → c'.data.mem a = c.data.mem a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (rawQBits.length + respBits.length) + 18) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLenFull : fullBits.length = rawQBits.length + respBits.length := by rw [hPairFull, List.length_append]
  have hWsPos : 1 ≤ (packBits w fullBits).length := by
    rw [packBits_length hw0]; cases hL : fullBits.length with
    | zero => omega
    | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
  have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hOutEndWs : outR + (packBits w fullBits).length ≤ bankSz w := flatOutR_end_le_of_ico hOutLt hIco
  have hOutEnd : bankSz w + outR + wordsFor w (rawQBits.length + respBits.length) ≤ 2 * bankSz w := by
    rw [packBits_length hw0, hLenFull] at hOutEndWs; omega
  rcases flatR1GameRetCode_exec (spec := spec) (maxTime := maxTime) G_geom hProg ph c hGInv hpc hPh
    (by rw [hSL]; exact hQLenSlot) hRespGe (by rw [hAL]; exact hRespEnd)
    (by rw [hSO, hSL, hAL]; exact hOutEnd) (by rw [hSL, hAL]; exact hFitTot)
    (by rw [hSL, hAL]; exact hTime)
    with ⟨c', eRet, hG', hpc', hOL', hRT', hmem', hq', ht', hFr'⟩
  have hDispAt3 : ([r1DispPCs[0]'(by omega), r1DispPCs[1]'(by omega),
      r1DispPCs[2]'(by omega)][ph.val]'(by simp [ph.isLt])) = dispPC := by
    rcases ph with ⟨v, hv⟩; have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> simpa using hR1DispAt
  rw [hDispAt3] at hpc'
  rw [hSL, hAL, hRawQ, hResp, ← hPairFull] at hOL' hmem'
  rw [hSO] at hmem'; rw [hSR] at hRT'; rw [hSL, hAL] at ht'
  refine ⟨c', eRet, hG', hpc', hOL', hRT', fun u hu => ?_, fun a ha => ?_, hq', ht', hFr'⟩
  · rw [hmem']
    by_cases hIn : outR ≤ u ∧ u < outR + (packBits w fullBits).length
    · have hEq : bankSz w + u = (bankSz w + outR) + (u - outR) := by omega
      have hU : u = outR + (u - outR) := by omega
      rw [hEq, writeWords_in _ (bankSz w + outR) _ (u - outR) (by omega)]
      conv_rhs => rw [hU]
      rw [writeWords_in mem₀ outR _ (u - outR) (by omega)]
    · rw [writeWords_out _ (bankSz w + outR) _ (bankSz w + u) (by omega), hMem1 u hu,
        writeWords_out mem₀ outR _ u (by omega)]
  · rw [hmem']
    exact writeWords_out _ (bankSz w + outR) _ a (by rcases ha with h1 | h2 <;> [left; right] <;> omega)

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
