/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import reg_ne_of_val / capReg_val / sysReg_val / fA_val / fR_val appear in public helper signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, flatCtrl, embFlatR1, embFlatR2, fAAdv, fc*, ramRunHaltsFlat appear in public helper signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, IsSavedAbove, IsSavedMemAbove, bankSz, rChain appear in public helper signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import idxTableCode, regHubCaller appear in public helper signatures
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Flat Session-Prologue Execution Helpers (`AutoFlatlinkSessExec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Factorizes the register-disjointness value lemmas, `GlobalStateInv` frame/bank constructors,
Bank-`1`/`2` `writeWords` answer-placement lemmas, bit-0 tag-router / abort / cap-decrement /
return-index-dispatch micro-gadgets, and `ramRunHaltsFlat` query-count monotonicity shared across
`FlatSessionPrologue{Model,Model2A,Model2B,Cli1B,Cli1C,Cli2B,Cli2C,Gadgets}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt packBits ramLoad unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (capReg capReg_ne_fA capReg_ne_fR
  capReg_ne_sys exec_bin exec_branch_eq_false exec_branch_eq_true exec_const exec_copy exec_jump
  exec_load fA fR fR_injective linkRegs regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_getElem unpackWords_length writeWords_in
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  IsSavedMemAbove bankSz hrChain isSavedAbove_ne_fA rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (upGQSlot)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (fAShift_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (embFlatR1 embFlatR2
  fAAdv fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P
  fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatRShift ramRunHaltsFlat
  ramRunHaltsFlat_mono)

/-! ## §1. Register Value Lemmas & Disjointness Helpers -/

theorem embFlatR1_val {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    (embFlatR1 (r_A := r_A) hr₁ i).val = 22 + rChain + i.val := by
  simp [embFlatR1, fA_val]

theorem embFlatR2_val {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    (embFlatR2 (r_A := r_A) hr₂ i).val = 22 + rChain + 256 + i.val := by
  simp [embFlatR2, fA_val]; omega

theorem flatCtrl_val {r_A : ℕ} (k : ℕ) (hk : k < 32) :
    (flatCtrl (r_A := r_A) k hk).val = 22 + rChain + 512 + k := by
  simp [flatCtrl, fA_val]; omega

theorem fAAdv_val {r_A : ℕ} (k : Fin r_A) :
    (fAAdv k).val = 22 + rChain + flatRShift + k.val := by
  simp [fAAdv, fAShift_val]

theorem regHubCaller_val {r_A : ℕ} :
    (regHubCaller (r_R := rChain) (r_A := flatRShift + r_A) hrChain).val = 22 := by
  simp [regHubCaller, fR_val]

local macro "fsp_val_tactic" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh,
      fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

theorem fsp_isSavedAbove0_ne_fA_or_sys {r_A : ℕ} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (h : IsSavedAbove 0 0 rg) :
    (∀ k : Fin (flatRShift + r_A), rg ≠ fA k) ∧
    (rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
     rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regSrcB ∧ rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧
     rg ≠ regTmp3 ∧ rg ≠ regHubCaller hrChain) := by
  refine ⟨fun k => isSavedAbove_ne_fA h k, ?_⟩
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, hi, rfl⟩
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [capReg_ne_sys, capReg_ne_fR, regHubCaller]
  · refine ⟨(sysReg_ne_fR 10 (by decide) i).symm, (sysReg_ne_fR 11 (by decide) i).symm,
      (sysReg_ne_fR 12 (by decide) i).symm, (sysReg_ne_fR 13 (by decide) i).symm,
      (sysReg_ne_fR 14 (by decide) i).symm, (sysReg_ne_fR 15 (by decide) i).symm,
      (sysReg_ne_fR 20 (by decide) i).symm, (sysReg_ne_fR 16 (by decide) i).symm,
      (sysReg_ne_fR 17 (by decide) i).symm, (sysReg_ne_fR 18 (by decide) i).symm, ?_⟩
    intro hEq; have := congrArg Fin.val (fR_injective hEq); dsimp [regHubCaller] at this
    rcases hi with ⟨h1, _⟩ | h1 <;> omega

theorem fsp_isSavedMemAbove0_not_lt4 {w slotWords a : ℕ}
    (h : IsSavedMemAbove w slotWords 0 a) : 4 * bankSz w ≤ a := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · omega
  · unfold slotBase at h1; omega
  · unfold slotBase at h1; omega

theorem fsp_isSavedMemAbove0_not_upGQ0 {w slotWords a : ℕ}
    (h : IsSavedMemAbove w slotWords 0 a) :
    a < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ a := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · left; unfold upGQSlot slotBase; omega
  · left; unfold upGQSlot slotBase; unfold slotBase at h2; omega
  · right; unfold upGQSlot slotBase; unfold slotBase at h1; omega

theorem fsp_notMem5_sys {r_A k : ℕ} (hk : k < 22)
    (h10 : k ≠ 10) (h11 : k ≠ 11) (h12 : k ≠ 12) (h13 : k ≠ 13) (h16 : k ≠ 16) :
    (sysReg k hk : Fin (linkRegs rChain (flatRShift + r_A))) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_cap {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain (flatRShift + r_A))) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_fA {r_A : ℕ} (j : Fin (flatRShift + r_A)) :
    (fA (r_R := rChain) j) ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_abv {r_A : ℕ} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hA : IsSavedAbove 0 0 rg) :
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
  obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hA
  simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1]

/-! ## §2. `GlobalStateInv`, Bit-0, Bank `writeWords` & Halting Helpers -/

theorem fsp_mkGInv_frame {r_A w : ℕ} {W : List (Fin (linkRegs rChain (flatRShift + r_A)))}
    {c c' : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hG : GlobalStateInv w c)
    (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, capReg cls ∉ W)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls⟩

theorem fsp_mkGInv_bank {r_A w bankBase : ℕ}
    {c : RAMCfg (linkRegs rChain (flatRShift + r_A))} {mem₀ : ℕ → ℕ}
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMF_out : ∀ a, (a < bankBase ∨ bankBase + bankSz w ≤ a) → c.data.mem a < 2 ^ w)
    (hMemBank : ∀ u < bankSz w, c.data.mem (bankBase + u) = mem₀ u)
    (hFitsBank : ∀ u, mem₀ u < 2 ^ w)
    (hTc : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, c.data.regs (capReg cls) < 2 ^ w) :
    GlobalStateInv w c :=
  ⟨hZ, hO, hW, fun a => by
    by_cases ha : bankBase ≤ a ∧ a < bankBase + bankSz w
    · have hEq : a = bankBase + (a - bankBase) := by omega
      rw [hEq, hMemBank (a - bankBase) (by omega)]; exact hFitsBank _
    · exact hMF_out a (by omega),
   hTc, hCF⟩

theorem fsp_bit0_of_unpack_cons {w addr len : ℕ} {mem : ℕ → ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w) (h : unpackWords w mem addr len = b :: tl) :
    mem addr % 2 = if b then 1 else 0 := by
  have hLen : len = tl.length + 1 := by
    have := unpackWords_length hw mem addr len; rw [h] at this; simp at this; omega
  have h0 := congrArg (fun l => l[0]?) h
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; omega),
    unpackWords_getElem hw mem addr len 0 (by omega)] at h0
  simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  cases b <;> simp at h0 ⊢ <;> omega

theorem fsp_unpackWords_zero_len {w addr : ℕ} {mem : ℕ → ℕ} (hw : 0 < w) :
    unpackWords w mem addr 0 = [] :=
  List.eq_nil_of_length_eq_zero (unpackWords_length hw mem addr 0)

theorem fsp_bank_outEnd_le {w bankBase outR n : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + n), x < bankSz w) :
    (if outR < bankSz w then bankBase + outR else bankBase) + n ≤ bankBase + bankSz w := by
  by_cases h0 : n = 0
  · rw [h0]; split_ifs <;> omega
  · have hPos : 0 < n := Nat.pos_of_ne_zero h0
    have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hLastLt : outR + n - 1 < bankSz w := hIco (outR + n - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    simp only [hOutLt, ↓reduceIte]; omega

theorem fsp_bank_outGe (w bankBase outR : ℕ) :
    bankBase ≤ (if outR < bankSz w then bankBase + outR else bankBase) := by
  split_ifs <;> omega

theorem fsp_bank_writeWords_mem {w bankBase outR dst : ℕ} {mem' mem₁ mem₀ : ℕ → ℕ} {ws : List ℕ}
    (hDst : dst = if outR < bankSz w then bankBase + outR else bankBase)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w)
    (hMemIn : ∀ j (hj : j < ws.length), mem' (dst + j) = ws[j]'hj)
    (hMemOut : ∀ u < bankSz w, (bankBase + u < dst ∨ dst + ws.length ≤ bankBase + u) →
      mem' (bankBase + u) = mem₁ (bankBase + u))
    (hOldBank : ∀ u < bankSz w, mem₁ (bankBase + u) = mem₀ u) :
    ∀ u < bankSz w, mem' (bankBase + u) = writeWords mem₀ outR ws u := fun u hu => by
  by_cases hIn : outR ≤ u ∧ u < outR + ws.length
  · have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hDstEq : dst = bankBase + outR := by rw [hDst]; simp [hOutLt]
    have hj : u - outR < ws.length := by omega
    have hAddr : bankBase + u = dst + (u - outR) := by omega
    rw [hAddr, hMemIn (u - outR) hj]
    have hWI := writeWords_in mem₀ outR ws (u - outR) hj
    simpa [show outR + (u - outR) = u by omega] using hWI.symm
  · rw [writeWords_out mem₀ outR ws u (by omega)]
    have hOut : bankBase + u < dst ∨ dst + ws.length ≤ bankBase + u := by
      rw [hDst]
      by_cases h0 : ws.length = 0
      · rw [h0]; split_ifs <;> omega
      · have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        simp only [hOutLt, ↓reduceIte]; omega
    exact (hMemOut u hu hOut).trans (hOldBank u hu)

theorem fsp_bank_writeWords_mem_eq {w bankBase outR dst : ℕ} {mem₁ mem₀ : ℕ → ℕ} {ws : List ℕ}
    (hDst : dst = if outR < bankSz w then bankBase + outR else bankBase)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w)
    (hOldBank : ∀ u < bankSz w, mem₁ (bankBase + u) = mem₀ u) :
    ∀ u < bankSz w, writeWords mem₁ dst ws (bankBase + u) = writeWords mem₀ outR ws u :=
  fsp_bank_writeWords_mem hDst hIco
    (fun j hj => writeWords_in mem₁ dst ws j hj)
    (fun u _ hOut => writeWords_out mem₁ dst ws (bankBase + u) hOut)
    hOldBank

theorem fsp_ramRunHaltsFlat_with_qG_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {tcOK : Finset ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r}
      {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop},
      ramRunHaltsFlat spec w p T Q Sp ansB tcOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p T Q Sp ansB tcOK
        (fun o sn t qP' qG' wP' => post o sn t qP' qG' wP' ∧ qG' ≤ qG + fuel) fuel qP qG wP c
  | 0, _, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, post, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' =>
            exact ramRunHaltsFlat_mono
              (fun _ _ _ _ _ _ h1 => ⟨h1.1, by have h2 := h1.2; split_ifs at h2 <;> omega⟩)
              (fsp_ramRunHaltsFlat_with_qG_le h)
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩⟩

/-! ## §3. Shared Micro-Gadget Execution Lemmas -/

/-- Execute the 3-instruction bit-0 tag router
`[.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) targetPC]`
for `b = false` (jumps to `targetPC`) or `b = true` (falls through to `routerPC + 3`). -/
theorem fsp_bit0Router_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime routerPC targetPC : ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hw1 : 1 ≤ w)
    (hp0 : p[routerPC]? = some (.load regTmp1 regAPtr))
    (hp1 : p[routerPC + 1]? = some (.bin .and regTmp1 regTmp1 regOne))
    (hp2 : p[routerPC + 2]? = some (.branch (.eq regTmp1 regZero) targetPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = routerPC) (b : Bool)
    (hBit0 : c.data.mem (c.data.regs regAPtr) % 2 = if b then 1 else 0)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w)
    (hT : c.time + 3 ≤ maxTime) :
    ∃ s3 : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s3 ∧
      GlobalStateInv w s3 ∧
      s3.pc = (if b then routerPC + 3 else targetPC) ∧
      s3.time = c.time + 3 ∧ s3.data.mem = c.data.mem ∧ s3.queries = c.queries ∧
      s3.touched = insert (c.data.regs regAPtr) c.touched ∧
      ∀ rg, rg ≠ regTmp1 → s3.data.regs rg = c.data.regs rg := by
  let s1 := RAMCfg.mk (routerPC + 1) (c.data.set regTmp1 (c.data.mem (c.data.regs regAPtr)))
    (c.time + 1) c.queries (insert (c.data.regs regAPtr) c.touched)
  let s2 := RAMCfg.mk (routerPC + 2) (s1.data.set regTmp1 (if b then 1 else 0))
    (s1.time + 1) s1.queries s1.touched
  let s3 := RAMCfg.mk (if b then routerPC + 3 else targetPC) s2.data
    (s2.time + 1) s2.queries s2.touched
  have hFitB : Fits w (if b then 1 else 0) := by
    unfold Fits; have := Nat.lt_two_pow_self (n := w); cases b <;> dsimp <;> omega
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_load (spec := spec) (maxTime := maxTime) c (by rw [hpc]; exact hp0) rfl rfl (by omega)
  have e1 : ramExec (spec := spec) w p maxTime s1 = ramExec w p maxTime s2 :=
    exec_bin s1 hp1
      (by simp [s1, RAMData.set, RAMBinOp.eval,
        Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regOne : Fin _) ≠ regTmp1),
        hG.hOne, Nat.and_one_is_mod, hBit0])
      hFitB (by dsimp [s1]; omega)
  have e2 : ramExec (spec := spec) w p maxTime s2 = ramExec w p maxTime s3 := by
    cases b with
    | false =>
        exact exec_branch_eq_true s2 hp2
          (by simp [s2, s1, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regZero : Fin _) ≠ regTmp1), hG.hZero])
          (by dsimp [s2, s1]; omega)
    | true =>
        exact exec_branch_eq_false s2 hp2
          (by simp [s2, s1, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regZero : Fin _) ≠ regTmp1), hG.hZero])
          (by dsimp [s2, s1]; omega)
  have hFr : ∀ rg, rg ≠ regTmp1 → s3.data.regs rg = c.data.regs rg :=
    fun rg hne => by simp [s3, s2, s1, RAMData.set, Function.update_of_ne hne]
  have hGs3 : GlobalStateInv w s3 := fsp_mkGInv_frame (W := [regTmp1]) hG
    (fun rg h => hFr rg (by simpa using h))
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun cls => reg_not_mem_of_val (by fsp_val_tactic))
    hG.hMemFits
    (fun a ha => (Finset.mem_insert.1 ha).elim (fun h => h ▸ hAPtrLt) (hG.hTouched a))
  exact ⟨s3, (e0.trans e1).trans e2, hGs3, rfl, rfl, rfl, rfl, rfl, hFr⟩

/-- Execute the 3-instruction abort sub-block
`[.const regAPtr addr, .const regALen 0, .jump hDonePC]`. -/
theorem fsp_abortSub_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortSubPC addr hDonePC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hProg : ProgAt p abortSubPC [.const regAPtr addr, .const regALen 0, .jump hDonePC])
    (hFitAddr : Fits w addr)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = abortSubPC) (hT : c.time + 3 ≤ maxTime) :
    ∃ c_done : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_done ∧
      GlobalStateInv w c_done ∧ c_done.pc = hDonePC ∧
      c_done.data.regs regAPtr = addr ∧ c_done.data.regs regALen = 0 ∧
      c_done.data.mem = c.data.mem ∧ c_done.queries = c.queries ∧
      c_done.touched = c.touched ∧ c_done.time = c.time + 3 ∧
      ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_done.data.regs rg = c.data.regs rg := by
  let s1 := RAMCfg.mk (abortSubPC + 1) (c.data.set regAPtr addr) (c.time + 1) c.queries c.touched
  let s2 := RAMCfg.mk (abortSubPC + 2) (s1.data.set regALen 0) (s1.time + 1) s1.queries s1.touched
  let s3 := RAMCfg.mk hDonePC s2.data (s2.time + 1) s2.queries s2.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa using hProg 0 (by simp)) hFitAddr (by omega)
  have e1 : ramExec (spec := spec) w p maxTime s1 = ramExec w p maxTime s2 :=
    exec_const s1 (hProg 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [s1]; omega)
  have e2 : ramExec (spec := spec) w p maxTime s2 = ramExec w p maxTime s3 :=
    exec_jump s2 (hProg 2 (by simp)) (by dsimp [s2, s1]; omega)
  have hFr : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → s3.data.regs rg = c.data.regs rg :=
    fun rg n1 n2 => by simp [s3, s2, s1, RAMData.set, Function.update_of_ne n2, Function.update_of_ne n1]
  have hGs3 : GlobalStateInv w s3 := fsp_mkGInv_frame (W := [regAPtr, regALen]) hG
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFr rg h.1 h.2)
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun cls => reg_not_mem_of_val (by fsp_val_tactic))
    hG.hMemFits hG.hTouched
  exact ⟨s3, (e0.trans e1).trans e2, hGs3, rfl,
    by simp [s3, s2, s1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regAPtr : Fin _) ≠ regALen)],
    by simp [s3, s2, RAMData.set], rfl, rfl, rfl, rfl, hFr⟩

/-- Execute `[.copy regRetIdx saveRet, .jump idxPC]` followed by `idxTableCode phReg regTmp1 0 dispPCs faultPC`. -/
theorem fsp_copyRetJumpIdx_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime copyPC idxPC faultPC phIdx k : ℕ}
    {saveRet phReg : Fin (linkRegs rChain (flatRShift + r_A))}
    {dispPCs : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hw64 : 64 ≤ w)
    (hPhNeT1 : phReg ≠ regTmp1) (hPhNeRet : phReg ≠ regRetIdx)
    (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (hpCopy : p[copyPC]? = some (.copy regRetIdx saveRet))
    (hpJmp : p[copyPC + 1]? = some (.jump idxPC))
    (hProgIdx : ProgAt p idxPC (idxTableCode phReg regTmp1 0 dispPCs faultPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hpc : c.pc = copyPC)
    (hSR : c.data.regs saveRet = k) (hPh : c.data.regs phReg = phIdx)
    (hT : c.time + (2 + 2 * (phIdx + 1)) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = dispPCs[phIdx]'hPhLt ∧
      c_d.data.regs regRetIdx = k ∧
      c_d.data.mem = c.data.mem ∧ c_d.queries = c.queries ∧ c_d.touched = c.touched ∧
      c_d.time ≤ c.time + (2 + 2 * (phIdx + 1)) ∧
      ∀ rg, rg ≠ regRetIdx → rg ≠ regTmp1 → c_d.data.regs rg = c.data.regs rg := by
  let c1 := RAMCfg.mk (copyPC + 1) (c.data.set regRetIdx k) (c.time + 1) c.queries c.touched
  let c2 := RAMCfg.mk idxPC c1.data (c1.time + 1) c1.queries c1.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c1 := by
    simpa [c1, hpc] using exec_copy (spec := spec) (maxTime := maxTime) c (by rw [hpc]; exact hpCopy) hSR (by omega)
  have e1 : ramExec (spec := spec) w p maxTime c1 = ramExec w p maxTime c2 :=
    exec_jump c1 hpJmp (by dsimp [c1]; omega)
  obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime) hPhNeT1 0 phIdx idxPC faultPC
      dispPCs hPhLt hProgIdx c2 rfl
      (by dsimp [c2, c1, RAMData.set]; rw [Function.update_of_ne hPhNeRet]; simpa using hPh)
      (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega)
      (by dsimp [c2, c1]; omega)
  exact ⟨c_d, (e0.trans e1).trans eIdx, hpcD,
    by rw [hFrD regRetIdx (reg_ne_of_val (by fsp_val_tactic))]; simp [c2, c1, RAMData.set],
    hmemD, hqD, htcD, by dsimp [c2, c1] at htD; omega,
    fun rg nRet nT1 => by rw [hFrD rg nT1]; simp [c2, c1, RAMData.set, Function.update_of_ne nRet]⟩

/-- Branch-if-zero arm of `[.branch (.eq capR regZero) abortPC, ...]`. -/
theorem fsp_capDec_zero_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime pc abortPC : ℕ} {capR : Fin (linkRegs rChain (flatRShift + r_A))}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hp0 : p[pc]? = some (.branch (.eq capR regZero) abortPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = pc) (hCap : c.data.regs capR = 0) (hT : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
      GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data = c.data ∧
      c_ab.queries = c.queries ∧ c_ab.touched = c.touched ∧ c_ab.time = c.time + 1 := by
  let c_ab := RAMCfg.mk abortPC c.data (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab := by
    simpa [c_ab] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hp0) (by rw [hCap, hG.hZero]) hT
  exact ⟨c_ab, e0, ⟨hG.hZero, hG.hOne, hG.hW, hG.hMemFits, hG.hTouched, hG.hCapsFit⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Decrement arm of `[.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne]`. -/
theorem fsp_capDec_succ_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime pc abortPC nextPC capV' : ℕ} {capR : Fin (linkRegs rChain (flatRShift + r_A))}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hCapNeZ : regZero ≠ capR) (hCapNeO : regOne ≠ capR) (hCapNeW : regW ≠ capR)
    (hCapNeCap : ∀ cls : Fin 4, capReg cls ≠ capR)
    (hp0 : p[pc]? = some (.branch (.eq capR regZero) abortPC))
    (hp1 : p[pc + 1]? = some (.bin .sub capR capR regOne))
    (hNext : pc + 2 = nextPC) (hFit : Fits w capV')
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = pc) (hCap : c.data.regs capR = capV' + 1) (hT : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = nextPC ∧ c'.data.regs capR = capV' ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 2 ∧ ∀ rg, rg ≠ capR → c'.data.regs rg = c.data.regs rg := by
  let c1 := RAMCfg.mk (pc + 1) c.data (c.time + 1) c.queries c.touched
  let c2 := RAMCfg.mk nextPC (c1.data.set capR capV') (c1.time + 1) c1.queries c1.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c1 := by
    simpa [c1, hpc] using exec_branch_eq_false (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hp0) (by rw [hCap, hG.hZero]; omega) (by omega)
  have e1 : ramExec (spec := spec) w p maxTime c1 = ramExec w p maxTime c2 := by
    simpa [c2, c1, hNext, Nat.add_assoc] using exec_bin (spec := spec) (maxTime := maxTime) c1 hp1
      (by simp [c1, RAMBinOp.eval, hCap, hG.hOne]) hFit (by dsimp [c1]; omega)
  have hFr : ∀ rg, rg ≠ capR → c2.data.regs rg = c.data.regs rg :=
    fun rg hne => by simp [c2, c1, RAMData.set, Function.update_of_ne hne]
  have hG2 : GlobalStateInv w c2 := fsp_mkGInv_frame (W := [capR]) hG
    (fun rg h => hFr rg (by simpa using h)) (by simpa using hCapNeZ) (by simpa using hCapNeO)
    (by simpa using hCapNeW) (fun cls => by simpa using hCapNeCap cls) hG.hMemFits hG.hTouched
  exact ⟨c2, e0.trans e1, hG2, rfl, by simp [c2, RAMData.set], rfl, rfl, rfl, rfl, hFr⟩

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
