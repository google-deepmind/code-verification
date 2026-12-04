/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, Step1Spec, Step2Spec, step1AdvSub, step2AdvSubShared, BankGeom, rChain appear in public signatures
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Tight Site-Aware Relocation Bit Bounds (`RelocTight`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Sharpens the description-bit accounting of `RelocCallUnit2.relocCallUnit2` and
`BankedChainStages.{step1MkCode,step2MkCodeG}` from the loose `10000 * p.length` /
`11500 * p.length` upper bounds to exact site-aware linear bounds:

1. **Parametric (`relocCallUnit2_instrSum_le_param`):**
   for any `immB`, `pcB` bounding `natFieldBits bankBase`, `natFieldBits bankSize`, and
   `natFieldBits t` for PCs/indices `< endPC`,
   `bits ≤ (p.map ramInstrBits).sum + max 136 (51 + pcB) * p.length`
   `  + (617 + 3 * immB + 8 * pcB) * qSites.length`
   `  + (233 + immB + 2 * pcB) * hSites.length + (114 + pcB)`.
2. **Universal `< immCapC` (`2 ^ 195`) specialization (`relocCallUnit2_instrSum_le_sites_immCapC`):**
   `bits ≤ ramProgramBits p + 443 * p.length + 4929 * qSites.length + 1409 * hSites.length + 506`,
   a `~22.5×` improvement over `10000 * p.length` on compiled DSL reductions (`qSites + hSites ≪ p.length`),
   plus a site-free worst-case corollary `ramProgramBits p + 5372 * p.length + 506`.
3. **Low-PC (`< 2 ^ 40`) specialization (`relocCallUnit2_instrSum_le_sites_lowPC`):**
   `bits ≤ ramProgramBits p + 136 * p.length + 2449 * qSites.length + 789 * hSites.length + 196`
   (`~73×` improvement over `10000 * p.length`).
4. **Tight `step1MkCode` / `step2MkCodeG` bit bounds & `AdvSubWhere` wrappers:**
   `step1MkCode_instrBits_tight`, `step2MkCodeG_instrBits_tight`, `advSubWhere_withTightBits`,
   and `step1AdvSubTight`, tightening `AdvSubWhere.instrBitsBound` without modifying `BankedChainStages`.
5. **Shifted-`fA` `compileAdvUnit` bound (`compileAdvUnit_instrSum_le_shifted`):**
   proves `≤ 512 * (p_A.map ramInstrBits).sum + 456` for any register shift `shift ≤ 512` inside
   `Fin (linkRegs rChain (shift + r_A))`, supporting bank-`0..3` flat prologues.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  TransducerWireSpec natFieldBits natToBits ramInstrBits ramProgramBits)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode fA fA_injective fR linkRegs
  natFieldBits_pos_two ramInstrBits_ge_six regALen regAOut regAPtr regOne regOutLen regRetIdx
  regSrcB regTmp1 regZero sysReg)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispLeaves advHaltSitesAux
  advQuerySitesAux compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit compileHaltStub
  compileHaltStubs compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  embStage extractBoolBitCode_progSmallC immCapC progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode
  passAInCode_progSmallC stageInCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_le_sum compileCallBodyAux2 compileCallBodyAux2_length compileCallInstr2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere PhaseQSpec
  StageInSmall Step1Spec loadBoolForStageCode_length loadBoolForStageCode_progSmallC
  loadEmptyAtStageBankCode_length loadEmptyAtStageBankCode_progSmallC
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progSmallC passAInCode_length
  passAInCodeLen preExitCode_length preExitCode_progSmallC relocCallUnit2_stage_length
  sBank stageInCode_length stageInCodeLen stagePhaseRouterCode_length
  stagePhaseRouterCode_progSmallC stageRawQBridgeAndRetCode_length
  stageRawQBridgeAndRetCode_progSmallC stageUnitLen2 step1AdvSub step1CodeLen step1MkCode
  step1PhaseDispPCs step1PhaseDispPCs_bounds step1PhaseDispPCs_length step1RawBridgeOff
  step2CodeLen step2MkCode step2MkCodeG step2PhaseDispPCs step2PhaseDispPCs_bounds
  step2PhaseDispPCs_length step2RawBridgeOff)

/-! ## §1. Parametric Site-Aware Bit Bound for `relocCallUnit2` -/

section RelocCallUnit2Tight

theorem natFieldBits_of_regSmall {r : ℕ} {rg : Fin r} (h : RegSmall rg = true) :
    natFieldBits rg.val ≤ 26 := by
  simp only [RegSmall, decide_eq_true_eq] at h
  exact le_trans (natFieldBits_le_of_lt_pow h) (by decide)

theorem advQuerySitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advQuerySitesAux pc₁ ys).length = (advQuerySitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have ih := advQuerySitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advQuerySitesAux, ih]

theorem advHaltSitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advHaltSitesAux pc₁ ys).length = (advHaltSitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have ih := advHaltSitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advHaltSitesAux, ih]

private theorem compileCallQStub_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase bankSize qCallPC off k : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hOff4 : natFieldBits (off + 4) ≤ pcB) (hOff8 : natFieldBits (off + 8) ≤ pcB)
    (hOff9 : natFieldBits (off + 9) ≤ pcB) (hK : natFieldBits k ≤ pcB)
    (hQC : natFieldBits qCallPC ≤ pcB)
    (site : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) :
    ((compileCallQStub (r_A := r_A) emb bankBase bankSize qCallPC off k site).map
        ramInstrBits).sum ≤ 470 + 3 * immB + 5 * pcB := by
  rcases site with ⟨_, ptr, len, outR, _⟩
  have hSys : ∀ (k : ℕ) (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 26 :=
    fun _ hk => natFieldBits_of_regSmall (regSmall_sys hk)
  have hAP := hSys 10 (by decide); have hAL := hSys 11 (by decide)
  have hAO := hSys 12 (by decide); have hRT := hSys 13 (by decide)
  have hT1 := hSys 16 (by decide); have hZ := hSys 0 (by decide)
  have hP := natFieldBits_of_regSmall (hReg ptr)
  have hL := natFieldBits_of_regSmall (hReg len)
  have hO := natFieldBits_of_regSmall (hReg outR)
  simp only [compileCallQStub, regAPtr, regALen, regAOut, regRetIdx, regTmp1, regZero,
    List.map, List.sum_cons, List.sum_nil, ramInstrBits]
  omega

theorem compileCallQStubsAux_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase bankSize qCallPC endPC : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hQC : natFieldBits qCallPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      off + 11 * sites.length ≤ endPC → k₀ + sites.length ≤ endPC →
      ((compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC off k₀ sites).map
          ramInstrBits).sum ≤ (470 + 3 * immB + 5 * pcB) * sites.length
  | _, _, [], _, _ => by simp [compileCallQStubsAux]
  | off, k₀, site :: rest, hOff, hK => by
      simp only [List.length_cons] at hOff hK
      have hHead := compileCallQStub_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC off k₀
        hBank hBankSz (hPC _ (by omega)) (hPC _ (by omega)) (hPC _ (by omega))
        (hPC _ (by omega)) hQC site
      have hTail := compileCallQStubsAux_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC
        endPC hBank hBankSz hQC hPC (off + 11) (k₀ + 1) rest (by omega) (by omega)
      simp only [compileCallQStubsAux, List.map_append, List.sum_append, List.length_cons,
        Nat.mul_succ]
      omega

private theorem compileCallHStub_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase exitPC off : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hOff4 : natFieldBits (off + 4) ≤ pcB)
    (hEx : natFieldBits exitPC ≤ pcB) (site : ℕ × Fin r₀ × Fin r₀) :
    ((compileCallHStub (r_A := r_A) emb bankBase exitPC off site).map ramInstrBits).sum ≤
      233 + immB + 2 * pcB := by
  rcases site with ⟨_, ptr, len⟩
  have hAP : natFieldBits (regAPtr (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hAL : natFieldBits (regALen (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hZ : natFieldBits (regZero (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hP := natFieldBits_of_regSmall (hReg ptr)
  have hL := natFieldBits_of_regSmall (hReg len)
  simp only [compileCallHStub, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
  omega

theorem compileCallHStubsAux_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase exitPC endPC : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hEx : natFieldBits exitPC ≤ pcB)
    (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      off + 5 * sites.length ≤ endPC →
      ((compileCallHStubsAux (r_A := r_A) emb bankBase exitPC off sites).map ramInstrBits).sum ≤
        (233 + immB + 2 * pcB) * sites.length
  | _, [], _ => by simp [compileCallHStubsAux]
  | off, site :: rest, hOff => by
      simp only [List.length_cons] at hOff
      have hHead := compileCallHStub_instrSum_le emb hReg immB pcB bankBase exitPC off
        hBank (hPC _ (by omega)) hEx site
      have hTail := compileCallHStubsAux_instrSum_le emb hReg immB pcB bankBase exitPC endPC
        hBank hEx hPC (off + 5) rest (by omega)
      simp only [compileCallHStubsAux, List.map_append, List.sum_append, List.length_cons,
        Nat.mul_succ]
      omega

private theorem binTreeAux_instrSum_nonempty_le {r : ℕ}
    (regRet regTmp regVal : Fin r)
    (hRet : RegSmall regRet = true) (hTmp : RegSmall regTmp = true) (hVal : RegSmall regVal = true)
    (pcB endPC : ℕ) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] → idxBase + leaves.length ≤ endPC →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ endPC →
      (∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum +
          (87 + 2 * pcB) ≤ (147 + 3 * pcB) * leaves.length
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hL => by
      obtain ⟨hOR, hRP⟩ := hL (outR, retPC) (List.mem_singleton_self _)
      dsimp only at hOR hRP
      have h1 := natFieldBits_of_regSmall hOR; have h2 := natFieldBits_of_regSmall hVal
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, List.length_singleton,
        Nat.mul_one, ramInstrBits]
      omega
  | 0, _, _, _ :: _ :: rest, _, _, _, _ => by
      have hT := natFieldBits_of_regSmall hTmp
      have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      have hMul : (147 + 3 * pcB) * 2 ≤ (147 + 3 * pcB) * (rest.length + 1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, List.length_cons, ramInstrBits]
      omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hEnd, hL => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hUnf : binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves =
          [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL := rfl
      have hLenUnf : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + codeR.length + codeL.length := by rw [hUnf]; simp [List.length_append]; omega
      have hCodeLPos : 1 ≤ codeL.length := by
        cases hCL : leaves.take m with
        | nil => exact absurd hCL hneL
        | cons x xs =>
            cases xs with
            | nil => rcases x with ⟨o, rp⟩; simp [codeL, hCL, binTreeAux]
            | cons y ys => cases fuel <;> simp [codeL, hCL, binTreeAux]
      have hEnd' : basePC + (2 + codeR.length + codeL.length) ≤ endPC := by rw [← hLenUnf]; exact hEnd
      have hIdx' : idxBase + leaves.length ≤ endPC := hIdx
      have hBR := binTreeAux_instrSum_nonempty_le regRet regTmp regVal hRet hTmp hVal pcB endPC hPC
        fuel (idxBase + m) (basePC + 2) (leaves.drop m) hneR (by rw [List.length_drop]; omega)
        (by change basePC + 2 + codeR.length ≤ endPC; omega)
        (fun l hl => hL l (List.mem_of_mem_drop hl))
      have hBL := binTreeAux_instrSum_nonempty_le regRet regTmp regVal hRet hTmp hVal pcB endPC hPC
        fuel idxBase leftPC (leaves.take m) hneL
        (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega)
        (by change leftPC + codeL.length ≤ endPC; dsimp only [leftPC]; omega)
        (fun l hl => hL l (List.mem_of_mem_take hl))
      rw [List.length_drop] at hBR
      rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at hBL
      have hRt := natFieldBits_of_regSmall hRet; have hTm := natFieldBits_of_regSmall hTmp
      have hMidB := hPC _ (show idxBase + m < endPC by omega)
      have hLeftB := hPC _ (show leftPC < endPC by dsimp only [leftPC]; omega)
      have hHead : (([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] :
          List (RAMInstr r)).map ramInstrBits).sum ≤ 87 + 2 * pcB := by
        simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      change ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).map
          ramInstrBits).sum + (87 + 2 * pcB) ≤ (147 + 3 * pcB) * leaves.length
      rw [hUnf]; simp only [List.map_append, List.sum_append]
      have hMulSplit : (147 + 3 * pcB) * (leaves.length - m) + (147 + 3 * pcB) * m =
          (147 + 3 * pcB) * leaves.length := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hm_lt)]
      change (codeR.map ramInstrBits).sum + (87 + 2 * pcB) ≤ (147 + 3 * pcB) * (leaves.length - m) at hBR
      change (codeL.map ramInstrBits).sum + (87 + 2 * pcB) ≤ (147 + 3 * pcB) * m at hBL
      omega

theorem binTreeAux_instrSum_le_param {r : ℕ}
    (regRet regTmp regVal : Fin r)
    (hRet : RegSmall regRet = true) (hTmp : RegSmall regTmp = true) (hVal : RegSmall regVal = true)
    (pcB endPC : ℕ) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB)
    (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ))
    (hIdx : idxBase + leaves.length ≤ endPC)
    (hEnd : basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ endPC)
    (hL : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB) :
    ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum ≤
      (147 + 3 * pcB) * leaves.length + 110 := by
  cases leaves with
  | nil =>
      have hT := natFieldBits_of_regSmall hTmp
      have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, List.length_nil,
        Nat.mul_zero, Nat.zero_add, ramInstrBits]
      omega
  | cons hd tl =>
      have h := binTreeAux_instrSum_nonempty_le regRet regTmp regVal hRet hTmp hVal pcB endPC hPC
        fuel idxBase basePC (hd :: tl) (List.cons_ne_nil _ _) hIdx hEnd hL
      omega

/-- **Parametric site-aware description-bit bound for `relocCallUnit2`:**
bounds every instruction of `compileCallBodyAux2`, `compileCallQStubsAux`, `compileCallHStubsAux`,
and `binTreeAux` separately in terms of `immB` (bound on `natFieldBits bankBase` / `bankSize`) and
`pcB` (bound on `natFieldBits t` for PCs and query-site indices `< endPC`). -/
theorem relocCallUnit2_instrSum_le_param {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC immB pcB endPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBankReg : RegSmall bankReg = true)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC
      exitPC faultPC p).length ≤ endPC)
    (hQC : natFieldBits qCallPC ≤ pcB) (hEx : natFieldBits exitPC ≤ pcB)
    (hFl : natFieldBits faultPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + max 136 (51 + pcB) * p.length +
        (617 + 3 * immB + 8 * pcB) * (advQuerySitesAux 0 p).length +
        (233 + immB + 2 * pcB) * (advHaltSitesAux 0 p).length + (114 + pcB) := by
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2 (r_A := r_A) emb basePC p qSites
  have hLenEq : (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC
      faultPC p).length =
      ((p.map callInstrLen2).sum + 1) + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase
          leaves).length := by
    simp [relocCallUnit2, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; omega
  rw [hLenEq] at hEnd
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hBk := natFieldBits_of_regSmall hBankReg
  have hRegB : ∀ i : Fin r₀, natFieldBits (fR (r_A := r_A) (emb i)).val ≤ 26 :=
    fun i => natFieldBits_of_regSmall (hReg i)
  have hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qStubsBase + 11 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 5 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + max 136 (51 + pcB) * xs.length + (4 + pcB) := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _
        simp only [compileCallBodyAux2, List.map, List.sum_cons, List.sum_nil, List.length_nil,
          Nat.mul_zero, ramInstrBits]
        omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeB : ∀ t, natFieldBits (if t < p.length then basePC + callOff2 p t else faultPC) ≤ pcB := by
          intro t; split_ifs with ht
          · have hco := callOff2_le_sum p t; exact hPC _ (by omega)
          · exact hFl
        have h6 := ramInstrBits_ge_six instr
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢ <;> omega)
          (by have := advHaltSitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢ <;> omega)
        have hIns : ((compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase
            faultPC p qOrd hOrd instr).map ramInstrBits).sum ≤
            ramInstrBits instr + max 136 (51 + pcB) := by
          cases instr with
          | const d _ => have := hRegB d; simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | copy d s | load d s | store d s | rand d s =>
              have := hRegB d; have := hRegB s
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | bin _ d j₁ j₂ =>
              have := hRegB d; have := hRegB j₁; have := hRegB j₂
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | jump t =>
              have := hSafeB t
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | branch cnd t =>
              have := hSafeB t
              cases cnd with
              | eq i j | lt i j =>
                  have := hRegB i; have := hRegB j
                  simp only [compileCallInstr2, mapCond, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | «macro» _ _ _ _ _ =>
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | query _ _ _ _ =>
              simp only [advQuerySitesAux, advQuerySitesAux_len_shift 1 0 rest, List.length_cons] at hQB
              have := hPC (qStubsBase + 11 * qOrd) (by omega)
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | halt _ _ =>
              simp only [advHaltSitesAux, advHaltSitesAux_len_shift 1 0 rest, List.length_cons] at hHB
              have := hPC (hStubsBase + 5 * hOrd) (by omega)
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
        simp only [compileCallBodyAux2, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases instr <;> (dsimp only [qOrd', hOrd'] at ih' ⊢; omega)
  have hB0 := hBody 0 0 p (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS := compileCallQStubsAux_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC endPC
    hBank hBankSz hQC hPC qStubsBase 0 qSites (by omega) (by omega)
  have hHS := compileCallHStubsAux_instrSum_le emb hReg immB pcB bankBase exitPC endPC
    hBank hEx hPC hStubsBase hSites (by omega)
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
  have hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB := by
    intro l hl
    dsimp only [leaves, callDispLeaves2] at hl
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨hReg outLen, hPC _ (by have := callOff2_le_sum p (pc + 1); dsimp only; omega)⟩
  have hBT := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (k := 13) (by decide)) (regSmall_sys (k := 16) (by decide))
    (regSmall_sys (k := 15) (by decide)) pcB endPC hPC (advDispFuel qSites.length) 0 dispBase
    leaves (by rw [hLeavesLen]; omega) (by omega) hLeavesOK
  rw [hLeavesLen] at hBT
  have hQAdd : (470 + 3 * immB + 5 * pcB) * qSites.length + (147 + 3 * pcB) * qSites.length =
      (617 + 3 * immB + 8 * pcB) * qSites.length := by rw [← Nat.add_mul]; congr 1; omega
  dsimp only [relocCallUnit2]; simp only [List.map_append, List.sum_append]
  dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hB0 hQS hHS hBT hQAdd
  omega

/-- Site-aware `< immCapC` (`2 ^ 195`) description-bit bound for a single `relocCallUnit2` phase. -/
@[expose] def relocPhaseBitsTight {r₀ : ℕ} (p : RAMProgram r₀) : ℕ :=
  ramProgramBits p + 443 * p.length +
    4929 * (advQuerySitesAux 0 p).length +
    1409 * (advHaltSitesAux 0 p).length + 506

/-- **Universal `< immCapC` site-aware `relocCallUnit2` bound:**
sharpens `RelocCallUnit2.relocCallUnit2_instrSum_le_len_immCapC` (`+ 10000 * len`) to
`+ 443 * len + 4929 * qSites + 1409 * hSites + 506`. -/
theorem relocCallUnit2_instrSum_le_sites_immCapC {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC
      exitPC faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p := by
  have hImm : ∀ v, v < immCapC → natFieldBits v ≤ 392 := fun v hv => by
    unfold immCapC at hv; exact le_trans (natFieldBits_le_of_lt_pow hv) (by decide)
  have h := relocCallUnit2_instrSum_le_param emb bankReg bankBase bankSize basePC qCallPC exitPC
    faultPC 392 392 immCapC p hReg hBankReg (hImm _ hBank) (hImm _ hBankSz) (Nat.le_of_lt hEnd)
    (hImm _ hQC) (hImm _ hEx) (hImm _ hFl) hImm
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by unfold ramProgramBits; omega
  dsimp only [relocPhaseBitsTight]
  have hMax : max 136 (51 + 392) = 443 := by decide
  rw [hMax] at h; omega

/-- Combined tight `< immCapC` relocation bit budget for a 1-stage `OracleRAMTransducer`. -/
@[expose] def relocTransducer1BitsTight (R : OracleRAMTransducer) : ℕ :=
  relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handleP + relocPhaseBitsTight R.finishP

/-- Combined tight `< immCapC` relocation bit budget for a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def relocTransducer2BitsTight (R : TwoStageRAMTransducer) : ℕ :=
  relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP +
    relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
    relocPhaseBitsTight R.chDoneP + relocPhaseBitsTight R.finishP

end RelocCallUnit2Tight

/-! ## §2. Tight `step1MkCode` / `step2MkCodeG` Bit Bounds & `AdvSubWhere` Combinators -/

section StageBitsTight

theorem instrBits_append_le {r : ℕ} {p₁ p₂ : RAMProgram r} {b₁ b₂ : ℕ}
    (h₁ : (p₁.map ramInstrBits).sum ≤ b₁) (h₂ : (p₂.map ramInstrBits).sum ≤ b₂) :
    ((p₁ ++ p₂).map ramInstrBits).sum ≤ b₁ + b₂ := by
  rw [List.map_append, List.sum_append]
  exact Nat.add_le_add h₁ h₂

set_option maxHeartbeats 800000 in
/-- Tight site-aware instruction-bit bound for `BankedChainStages.step1MkCode`, replacing
`11500 * len` with `relocTransducer1BitsTight R`. -/
theorem step1MkCode_instrBits_tight {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubEntry : subEntryOff ≤ subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 3 < immCapC)
    (hSubBits : ∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (hQFSmall : qFuel < immCapC)
    (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      subBitsBound + relocTransducer1BitsTight R +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000 := by
  have hj8 := j.isLt
  have hBankEnd : stageBank w j + bankSz w < immCapC := by
    have h12 := G_geom.bank_lt_immCap (k := 12) (by decide)
    unfold stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hBank : stageBank w j < immCapC := by omega
  have hBankSz : bankSz w < immCapC := by
    simpa using G_geom.bank_lt_immCap (k := 1) (by decide)
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have c3 : (3 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1  : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk  : RegSmall (sBank  (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit   (r_A := r_A) j) = true := regSmall_fR_chain _
  have hRegEmb : ∀ i : Fin R.r, RegSmall (fR (r_A := r_A) (embStage j hr₀ i)) = true :=
    fun i => regSmall_fR_chain _
  let entryOff := subCodeLen
  let initUnitOff := entryOff + 2 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let handleUnitOff := handleEntryOff + 41
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let childHaltOff := handleUnitOff + uHandle
  let fuelZeroOff := childHaltOff + 6
  let loadFinOff := fuelZeroOff + 1
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let initRouterOff := finUnitOff + uFin
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  dsimp only [step1CodeLen, step1RawBridgeOff] at hEnd
  have hSub := hSubBits basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC
    (by omega) (by omega) (by omega) hMid hFlt
  have hG1 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel,
             .const (sBank j) (stageBank w j) ])
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsBk, hQFSmall, hBank])
    (stageInCode_progSmallC (r_A := r_A) (depth := j.val) (bankBase := stageBank w j)
      (basePC := basePC + entryOff + 2) G_geom (by omega) inMode hBankEnd
      (by rw [stageInCode_length]; omega) (by cases inMode <;> exact hInSmall)))
  rw [List.length_append, stageInCode_length] at hG1
  simp only [List.length_cons, List.length_nil] at hG1
  have hUInit := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff)
    faultPC R.initP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) (by omega) hFlt
  have hG2 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (passAInCode_progSmallC (r_A := r_A) G_geom (d_sub := j.val) (by omega) paMode
      (basePC := basePC + passAOff) (by omega))
    (p₂ := [.jump (basePC + subEntryOff)])
    (by have hJ : basePC + subEntryOff < immCapC := by omega
        simp [ProgSmallC, InstrSmallC, hJ]))
  rw [List.length_append, passAInCode_length, List.length_singleton] at hG2
  have hG3 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sFuel1 (r_A := r_A) j) regZero) (basePC + fuelZeroOff),
             .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (by have hBr : basePC + fuelZeroOff < immCapC := by omega
        simp [ProgSmallC, InstrSmallC, rsF1, regSmall_sys, hBr])
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + handleEntryOff + 2) G_geom (by omega)))
  rw [List.length_append, loadGQWordsAtStageBankCode_length] at hG3
  have hUHandle := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + handleUnitOff) (basePC + handleRouterOff)
    (basePC + subQRetOff) faultPC R.handleP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) (by omega) hFlt
  have hG4 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (progSmallC_append
      (extractBoolBitCode_progSmallC (r_A := r_A) (sBit j) (basePC + childHaltOff) rsBit (by omega))
      (p₂ := [ .jump (basePC + loadFinOff), .const (sBit j) 0 ])
      (by have hJ : basePC + loadFinOff < immCapC := by omega
          simp [ProgSmallC, InstrSmallC, rsBit, c0, hJ]))
    (loadBoolForStageCode_progSmallC j G_geom))
  rw [List.length_append, List.length_append, loadBoolForStageCode_length] at hG4
  have hUFin := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + finUnitOff) (basePC + finRouterOff) hDonePC
    faultPC R.finishP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) hHD hFlt
  have hG5 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A) (progSmallC_append
    (progSmallC_append
      (stagePhaseRouterCode_progSmallC j 0 (subNumCallers + 0) midPrimPC (basePC + rawBridgeOff)
        c0 (by omega) hMid (by omega))
      (stagePhaseRouterCode_progSmallC j 1 (subNumCallers + 1) midPrimPC (basePC + rawBridgeOff)
        c1 (by omega) hMid (by omega)))
    (stagePhaseRouterCode_progSmallC j 2 (subNumCallers + 2) midPrimPC (basePC + rawBridgeOff)
      c2 (by omega) hMid (by omega)))
  simp only [List.length_append, stagePhaseRouterCode_length] at hG5
  have hbPhDisp : ∀ t ∈ step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC,
      t < immCapC := fun t ht => by
    have hLe := (step1PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
    dsimp only [step1CodeLen, step1RawBridgeOff] at hLe
    omega
  have hG6 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + rawBridgeOff) qUpPC
      (step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by rw [step1PhaseDispPCs_length]; omega) hQUp hFlt
      (by rw [step1PhaseDispPCs_length]; exact c3) hbPhDisp)
  rw [stageRawQBridgeAndRetCode_length, step1PhaseDispPCs_length] at hG6
  simp only [List.length_cons, List.length_nil] at hG3 hG4
  have hExtLen : (Computational.Proofs.WordRAM.Link.TransducerCompose.extractBoolBitCode
      (r_R := rChain) (r_A := r_A) (sBit j) (basePC + childHaltOff)).length = 5 :=
    Computational.Proofs.WordRAM.Link.TransducerCompose.extractBoolBitCode_length _ _
  rw [hExtLen] at hG4
  unfold step1MkCode; dsimp only
  refine le_trans (instrBits_append_le (instrBits_append_le (instrBits_append_le
    (instrBits_append_le (instrBits_append_le (instrBits_append_le (instrBits_append_le
      (instrBits_append_le (instrBits_append_le hSub hG1) hUInit) hG2) hG3) hUHandle) hG4) hUFin)
    hG5) hG6) ?_
  dsimp only [relocTransducer1BitsTight]
  clear hSub hG1 hUInit hG2 hG3 hUHandle hG4 hUFin hG5 hG6; omega

set_option maxHeartbeats 1200000 in
/-- Tight site-aware instruction-bit bound for `BankedChainStages.step2MkCodeG`, replacing
`11500 * len` with `relocTransducer2BitsTight R`. -/
theorem step2MkCodeG_instrBits_tight (sharedFuel : Bool) {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubEntry : subEntryOff ≤ subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 6 < immCapC)
    (hSubBits : ∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (hQF1Small : qFuel₁ < immCapC) (hQF2Small : qFuel₂ < immCapC)
    (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC).map
          ramInstrBits).sum ≤
      subBitsBound + relocTransducer2BitsTight R +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000 := by
  have hj8 := j.isLt
  have hBankEnd : stageBank w j + bankSz w < immCapC := by
    have h12 := G_geom.bank_lt_immCap (k := 12) (by decide)
    unfold stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hBank : stageBank w j < immCapC := by omega
  have hBankSz : bankSz w < immCapC := by
    simpa using G_geom.bank_lt_immCap (k := 1) (by decide)
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have c3 : (3 : ℕ) < immCapC := by unfold immCapC; decide
  have c4 : (4 : ℕ) < immCapC := by unfold immCapC; decide
  have c5 : (5 : ℕ) < immCapC := by unfold immCapC; decide
  have c6 : (6 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1  : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsF2  : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsMd  : RegSmall (sMode  (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk  : RegSmall (sBank  (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit   (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsPF  : RegSmall (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) = true := by
    cases sharedFuel <;> simp [rsF1, rsF2]
  have hRegEmb : ∀ i : Fin R.r, RegSmall (fR (r_A := r_A) (embStage j hr₀ i)) = true :=
    fun i => regSmall_fR_chain _
  let entryOff := subCodeLen
  let initUnitOff := entryOff + 4 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let preUnitOff := handleEntryOff + 42
  let uPre := stageUnitLen2 r_A j hr₀ R.handlePreP
  let preExitOff := preUnitOff + uPre
  let resEntryOff := preExitOff + 34
  let resUnitOff := resEntryOff + 3
  let uRes := stageUnitLen2 r_A j hr₀ R.resumeP
  let postEntryOff := resUnitOff + uRes
  let postUnitOff := postEntryOff + 41
  let uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  let childHaltOff := postUnitOff + uPost
  let fuelZeroPreOff := childHaltOff + 7
  let fuelZeroPostOff := childHaltOff + 9
  let loadCDOff := childHaltOff + 11
  let cdUnitOff := loadCDOff + 4
  let uCD := stageUnitLen2 r_A j hr₀ R.chDoneP
  let loadFinOff := cdUnitOff + uCD
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let initRouterOff := finUnitOff + uFin
  let preRouterOff := initRouterOff + 6
  let resRouterOff := preRouterOff + 6
  let postRouterOff := resRouterOff + 6
  let cdRouterOff := postRouterOff + 6
  let finRouterOff := cdRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  have hEnd' : basePC + rawBridgeOff + 164 + 10 < immCapC := by
    dsimp only [step2CodeLen, step2RawBridgeOff, rawBridgeOff, finRouterOff, cdRouterOff,
      postRouterOff, resRouterOff, preRouterOff, initRouterOff, uFin, finUnitOff, loadFinOff,
      uCD, cdUnitOff, loadCDOff, fuelZeroPostOff, fuelZeroPreOff, childHaltOff, uPost,
      postUnitOff, postEntryOff, uRes, resUnitOff, resEntryOff, preExitOff, uPre, preUnitOff,
      handleEntryOff, passAOff, uInit, initUnitOff, entryOff] at hEnd ⊢
    omega
  have bLt : ∀ x, x ≤ basePC + rawBridgeOff + 164 + 10 → x < immCapC :=
    fun x hx => lt_of_le_of_lt hx hEnd'
  have hbJ8 : j.val ≤ 8 := by omega
  have hbPhDisp : ∀ t ∈ step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC,
      t < immCapC := fun t ht =>
    lt_of_le_of_lt
      (step2PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
      (lt_trans (Nat.lt_add_of_pos_right (by decide)) hEnd)
  have hSub := hSubBits basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hMid hFlt
  have hG1 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel₁,
             .const (sFuel2 j) qFuel₂,
             .const (sMode j) 0,
             .const (sBank j) (stageBank w j) ])
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsF2, rsMd, rsBk, hQF1Small, hQF2Small, c0, hBank])
    (stageInCode_progSmallC (r_A := r_A) (depth := j.val) (bankBase := stageBank w j)
      (basePC := basePC + entryOff + 4) G_geom hbJ8 inMode hBankEnd
      (by rw [stageInCode_length]; exact bLt _ (by omega)) (by cases inMode <;> exact hInSmall)))
  rw [List.length_append, stageInCode_length] at hG1
  have hUInit := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff)
    faultPC R.initP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hbSubE   : basePC + subEntryOff < immCapC := bLt _ (by omega)
  have hbPE     : basePC + postEntryOff < immCapC := bLt _ (by omega)
  have hbFZP    : basePC + fuelZeroPreOff < immCapC := bLt _ (by omega)
  have hbFZ2    : basePC + fuelZeroPostOff < immCapC := bLt _ (by omega)
  have hbLF     : basePC + loadFinOff < immCapC := bLt _ (by omega)
  have hbLCD    : basePC + loadCDOff < immCapC := bLt _ (by omega)
  have hbPA30   : basePC + passAOff + 30 < immCapC := bLt _ (by omega)
  have hbLGQ1   : basePC + handleEntryOff + 3 + 41 < immCapC := bLt _ (by omega)
  have hbLGQ2   : basePC + postEntryOff + 2 + 41 < immCapC := bLt _ (by omega)
  have hbCH6    : basePC + childHaltOff + 6 < immCapC := bLt _ (by omega)
  have hG2 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (passAInCode_progSmallC (r_A := r_A) G_geom (d_sub := j.val) hbJ8 paMode
      (basePC := basePC + passAOff) hbPA30)
    (p₂ := [.jump (basePC + subEntryOff)])
    (by simp [ProgSmallC, InstrSmallC, hbSubE]))
  rw [List.length_append, passAInCode_length, List.length_singleton] at hG2
  have hG3 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sMode (r_A := r_A) j) regOne) (basePC + postEntryOff),
             .branch (.eq (sFuel1 j) regZero) (basePC + fuelZeroPreOff),
             .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (by simp [ProgSmallC, InstrSmallC, rsMd, rsF1, regSmall_sys, hbPE, hbFZP])
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + handleEntryOff + 3) G_geom hbLGQ1))
  rw [List.length_append, loadGQWordsAtStageBankCode_length] at hG3
  have hUPre := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + preUnitOff) (basePC + preRouterOff) (basePC + preExitOff)
    faultPC R.handlePreP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG4 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (preExitCode_progSmallC j (basePC + preExitOff) (basePC + subQRetOff) (basePC + resEntryOff)
      G_geom (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)))
  rw [preExitCode_length] at hG4
  have hG5 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [.const (sMode (r_A := r_A) j) 1])
    (by simp [ProgSmallC, InstrSmallC, rsMd, c1])
    (loadEmptyAtStageBankCode_progSmallC j G_geom))
  rw [List.length_append, loadEmptyAtStageBankCode_length] at hG5
  have hURes := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + resUnitOff) (basePC + resRouterOff) (basePC + subQRetOff)
    faultPC R.resumeP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG6 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) regZero)
               (basePC + fuelZeroPostOff),
             .bin .sub (if sharedFuel then sFuel1 j else sFuel2 j)
               (if sharedFuel then sFuel1 j else sFuel2 j) regOne ])
    (by simp [ProgSmallC, InstrSmallC, rsPF, regSmall_sys, hbFZ2])
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + postEntryOff + 2) G_geom hbLGQ2))
  rw [List.length_append, loadGQWordsAtStageBankCode_length] at hG6
  have hUPost := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + postUnitOff) (basePC + postRouterOff)
    (basePC + subQRetOff) faultPC R.handlePostP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG7 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (progSmallC_append
      (extractBoolBitCode_progSmallC (r_A := r_A) (sBit j) (basePC + childHaltOff) rsBit hbCH6)
      (p₂ := [ .branch (.eq (sMode j) regOne) (basePC + loadFinOff),
               .jump (basePC + loadCDOff),
               .const (sBit j) 0,
               .jump (basePC + loadCDOff),
               .const (sBit j) 0,
               .jump (basePC + loadFinOff) ])
      (by simp [ProgSmallC, InstrSmallC, rsMd, rsBit, regSmall_sys, c0, hbLF, hbLCD]))
    (loadBoolForStageCode_progSmallC j G_geom))
  rw [List.length_append, List.length_append, loadBoolForStageCode_length] at hG7
  have hUCD := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + cdUnitOff) (basePC + cdRouterOff) (basePC + loadFinOff)
    faultPC R.chDoneP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG8 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (loadBoolForStageCode_progSmallC j G_geom)
  rw [loadBoolForStageCode_length] at hG8
  have hUFin := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + finUnitOff) (basePC + finRouterOff) hDonePC
    faultPC R.finishP hRegEmb rsBk hBank hBankSz
    (by rw [relocCallUnit2_stage_length]; exact bLt _ (by omega))
    (bLt _ (by omega)) hHD hFlt
  have hG9 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A) (progSmallC_append
    (progSmallC_append
      (progSmallC_append
        (progSmallC_append
          (progSmallC_append
            (stagePhaseRouterCode_progSmallC j 0 (subNumCallers + 0) midPrimPC
              (basePC + rawBridgeOff) c0 (by omega) hMid (bLt _ (by omega)))
            (stagePhaseRouterCode_progSmallC j 1 (subNumCallers + 1) midPrimPC
              (basePC + rawBridgeOff) c1 (by omega) hMid (bLt _ (by omega))))
          (stagePhaseRouterCode_progSmallC j 2 (subNumCallers + 2) midPrimPC
            (basePC + rawBridgeOff) c2 (by omega) hMid (bLt _ (by omega))))
        (stagePhaseRouterCode_progSmallC j 3 (subNumCallers + 3) midPrimPC
          (basePC + rawBridgeOff) c3 (by omega) hMid (bLt _ (by omega))))
      (stagePhaseRouterCode_progSmallC j 4 (subNumCallers + 4) midPrimPC
        (basePC + rawBridgeOff) c4 (by omega) hMid (bLt _ (by omega))))
    (stagePhaseRouterCode_progSmallC j 5 (subNumCallers + 5) midPrimPC
      (basePC + rawBridgeOff) c5 (by omega) hMid (bLt _ (by omega))))
  simp only [List.length_append, stagePhaseRouterCode_length] at hG9
  have hG10 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + rawBridgeOff) qUpPC
      (step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by rw [step2PhaseDispPCs_length]; exact bLt _ (by omega))
      hQUp hFlt (by rw [step2PhaseDispPCs_length]; exact c6) hbPhDisp)
  rw [stageRawQBridgeAndRetCode_length, step2PhaseDispPCs_length] at hG10
  simp only [List.length_cons, List.length_nil] at hG1 hG3 hG5 hG6 hG7
  have hExtLen : (Computational.Proofs.WordRAM.Link.TransducerCompose.extractBoolBitCode
      (r_R := rChain) (r_A := r_A) (sBit j) (basePC + childHaltOff)).length = 5 :=
    Computational.Proofs.WordRAM.Link.TransducerCompose.extractBoolBitCode_length _ _
  rw [hExtLen] at hG7
  unfold step2MkCodeG; dsimp only
  refine le_trans (instrBits_append_le (instrBits_append_le (instrBits_append_le
    (instrBits_append_le (instrBits_append_le (instrBits_append_le (instrBits_append_le
      (instrBits_append_le (instrBits_append_le (instrBits_append_le (instrBits_append_le
        (instrBits_append_le (instrBits_append_le (instrBits_append_le (instrBits_append_le
          (instrBits_append_le hSub hG1) hUInit) hG2) hG3) hUPre) hG4) hG5) hURes) hG6)
      hUPost) hG7) hUCD) hG8) hUFin) hG9) hG10) ?_
  dsimp only [relocTransducer2BitsTight]
  clear hSub hG1 hUInit hG2 hG3 hUPre hG4 hG5 hURes hG6 hUPost hG7 hUCD hG8 hUFin hG9 hG10; omega

/-- Replace `AdvSubWhere.instrBitsBound` with any tighter certified bound, preserving every other
field (`comp`, `mkCode`, `exec`, `timeBudget`, `queryBudget`) definitionally. -/
@[expose] def advSubWhere_withTightBits {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ)
    (hNew : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + sub.codeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((sub.mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ newBound) :
    AdvSubWhere AE ansG n_G qPred aIn r_A w slotWords initP0 depth :=
  { sub with
    instrBitsBound := newBound
    hInstrBits := hNew }

/-- Tight-description-budget wrapper around `BankedChainStages.step1AdvSub`: identical machine code
and execution semantics, with `instrBitsBound` sharpened to `sub.instrBitsBound +
relocTransducer1BitsTight R + 500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000`. -/
@[expose] def step1AdvSubTight {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
    {Inv : ℕ → _root_.MainSecurity.RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen
      toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhere_withTightBits
    (step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step
      Q_fin S)
    (sub.instrBitsBound + relocTransducer1BitsTight R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step1MkCode_instrBits_tight j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits R hr₀
        inMode paMode qFuel S.hQFuelSmall S.hInSmall basePC qUpPC hDonePC midPrimPC faultPC hEnd
        hQUp hHD hMid hFlt)

end StageBitsTight

/-! ## §3. Shifted-`fA` `compileAdvUnit` Bit Bound (`shift ≤ 512`) -/

section ShiftedAdvUnitBits

/-- Embed an adversary register `k : Fin r_A` into `Fin (linkRegs r_R (shift + r_A))` at offset
`shift` inside the `fA` pool. -/
@[expose] def fAShift {r_R shift r_A : ℕ} (k : Fin r_A) : Fin (linkRegs r_R (shift + r_A)) :=
  fA ⟨shift + k.val, by omega⟩

theorem fAShift_injective {r_R shift r_A : ℕ} :
    Function.Injective (fAShift (r_R := r_R) (shift := shift) (r_A := r_A)) := by
  intro k₁ k₂ h
  have h1 := fA_injective h
  simp only [Fin.mk.injEq] at h1
  exact Fin.ext (by omega)

theorem fAShift_val {r_R shift r_A : ℕ} (k : Fin r_A) :
    (fAShift (r_R := r_R) (shift := shift) (r_A := r_A) k).val = 22 + r_R + shift + k.val := by
  simp [fAShift, fA]
  omega

private theorem natToBits_length_add_le (c k : ℕ) (hc : c < 2 ^ 12) :
    (natToBits (c + k)).length ≤ (natToBits k).length + 13 := by
  by_cases hk : k < 2 ^ 12
  · have hlt : c + k < 2 ^ 13 := by omega
    have hL : (natToBits (c + k)).length ≤ 13 := by
      have := natFieldBits_le_of_lt_pow hlt
      unfold natFieldBits at this
      omega
    omega
  · have hle : c + k ≤ 2 * k := by omega
    have hmono := natToBits_length_mono hle
    have h2 : (natToBits (2 * k)).length ≤ (natToBits k).length + 1 := by
      cases k with
      | zero => omega
      | succ m =>
          have hEq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          have hDiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          have hStep : (natToBits (2 * (m + 1))).length = (natToBits (m + 1)).length + 1 := by
            rw [hEq, natToBits]
            simp only [List.length_cons, hDiv]
          omega
    omega

theorem natFieldBits_add_le_small {c : ℕ} (hc : c < 2 ^ 12) (k : ℕ) :
    natFieldBits (c + k) ≤ natFieldBits k + 26 := by
  unfold natFieldBits
  have := natToBits_length_add_le c k hc
  omega

private theorem natFieldBits_fAShift_le {r_R shift r_A : ℕ} (hOff : 22 + r_R + shift < 2 ^ 12)
    (k : Fin r_A) :
    natFieldBits (fAShift (r_R := r_R) (shift := shift) (r_A := r_A) k).val ≤
      natFieldBits k.val + 26 := by
  rw [fAShift_val]
  exact natFieldBits_add_le_small hOff k.val

private theorem sysReg_lt_32 {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) :
    (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by
  simp [sysReg]; omega

private theorem binTreeAux_instrSum_shift {r : ℕ}
    (regRet regTmp regVal : Fin r)
    (hRet : regRet.val < 2 ^ 5) (hTmp : regTmp.val < 2 ^ 5) (hVal : regVal.val < 2 ^ 5) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] →
      idxBase + leaves.length < 2 ^ 198 →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length < 2 ^ 198 →
      (∀ l ∈ leaves, l.2 < 2 ^ 198) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + 841 ≤
        (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hL => by
      have hRetPC : retPC < 2 ^ 198 := hL (outR, retPC) (List.mem_singleton_self _)
      have hR := natFieldBits_le_of_lt_pow hRetPC
      have hV := natFieldBits_le_of_lt_pow hVal
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      omega
  | 0, _, _, _ :: _ :: rest, _, _, _, _ => by
      have hT := natFieldBits_le_of_lt_pow hTmp
      have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hEnd, hL => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hUnf : binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves =
          [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL := rfl
      have hLenUnf : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + codeR.length + codeL.length := by
        rw [hUnf]; simp [List.length_append]; omega
      have hEnd' : basePC + (2 + codeR.length + codeL.length) < 2 ^ 198 := by
        rw [← hLenUnf]; exact hEnd
      have hIdx' : idxBase + leaves.length < 2 ^ 198 := hIdx
      have hBR := binTreeAux_instrSum_shift regRet regTmp regVal hRet hTmp hVal fuel (idxBase + m)
        (basePC + 2) (leaves.drop m) hneR (by rw [List.length_drop]; omega)
        (by change basePC + 2 + codeR.length < 2 ^ 198; omega)
        (fun l hl => hL l (List.mem_of_mem_drop hl))
      have hBL := binTreeAux_instrSum_shift regRet regTmp regVal hRet hTmp hVal fuel idxBase leftPC
        (leaves.take m) hneL (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega)
        (by change leftPC + codeL.length < 2 ^ 198; dsimp only [leftPC]; omega)
        (fun l hl => hL l (List.mem_of_mem_take hl))
      have hMidB := natFieldBits_le_of_lt_pow (show idxBase + m < 2 ^ 198 by omega)
      have hLeftB := natFieldBits_le_of_lt_pow (show leftPC < 2 ^ 198 by
        dsimp only [leftPC]; omega)
      have hRt := natFieldBits_le_of_lt_pow hRet
      have hTm := natFieldBits_le_of_lt_pow hTmp
      have hHead : (([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] :
          List (RAMInstr r)).map ramInstrBits).sum ≤ 841 := by
        simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]
        omega
      have hSumSplit : (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum =
          ((leaves.take m).map (fun l => 1259 + natFieldBits l.1.val)).sum +
          ((leaves.drop m).map (fun l => 1259 + natFieldBits l.1.val)).sum := by
        conv_lhs => rw [← List.take_append_drop m leaves, List.map_append, List.sum_append]
      change ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).map
          ramInstrBits).sum + 841 ≤
        (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum
      rw [hUnf, hSumSplit]
      simp only [List.map_append, List.sum_append]
      change (codeR.map ramInstrBits).sum + 841 ≤
        ((leaves.drop m).map (fun l => 1259 + natFieldBits l.1.val)).sum at hBR
      change (codeL.map ramInstrBits).sum + 841 ≤
        ((leaves.take m).map (fun l => 1259 + natFieldBits l.1.val)).sum at hBL
      omega

/-- **Shifted-`fA` `compileAdvUnit` description-bit bound:**
for any `r_R` and `shift` with `22 + r_R + shift < 2 ^ 12` (covering `r_R = rChain = 2176` with
any `shift ≤ 1897`!), compiling an arbitrary `p_A : RAMProgram r_A` into `fAShift` preserves the
exact `512 * (p_A.map ramInstrBits).sum + 456` upper bound (no extra `r_A` dependence). -/
theorem compileAdvUnit_instrSum_le_shifted {r_R shift r_A : ℕ}
    (hOff : 22 + r_R + shift < 2 ^ 12)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEnd : advBasePC + (compileAdvUnit (fAShift (r_R := r_R) (shift := shift) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length < 2 ^ 198)
    (hQH : qHandlerPC < 2 ^ 198)
    (hHH : hHandlerPC < 2 ^ 198)
    (hFl : faultPC < 2 ^ 198) :
    ((compileAdvUnit (fAShift (r_R := r_R) (shift := shift) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + 456 := by
  let embA := fAShift (r_R := r_R) (shift := shift) (r_A := r_A)
  let qSites := advQuerySitesAux 0 p_A
  let hSites := advHaltSitesAux 0 p_A
  let qStubsBase := advBasePC + p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  let leaves := advDispLeaves embA advBasePC qSites
  have hLenEq : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      (p_A.length + 1) + 5 * qSites.length + 3 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [compileAdvUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves,
      compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
    omega
  rw [hLenEq] at hEnd
  have hFltB := natFieldBits_le_of_lt_pow hFl
  have hQHB := natFieldBits_le_of_lt_pow hQH
  have hHHB := natFieldBits_le_of_lt_pow hHH
  have hAP : natFieldBits (regAPtr (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 10 (by decide))
  have hAL : natFieldBits (regALen (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 11 (by decide))
  have hAO : natFieldBits (regAOut (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 12 (by decide))
  have hRT : natFieldBits (regRetIdx (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 13 (by decide))
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 16 (by decide))
  have hSB : natFieldBits (regSrcB (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 :=
    natFieldBits_le_of_lt_pow (sysReg_lt_32 20 (by decide))
  have hEmb : ∀ k : Fin r_A, natFieldBits (embA k).val ≤ natFieldBits k.val + 26 :=
    natFieldBits_fAShift_le (r_R := r_R) (shift := shift) (r_A := r_A) hOff
  -- 1. Body + per-site accounting
  have hBodyQ : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length qOrd hOrd xs).map
          ramInstrBits).sum +
        ((advQuerySitesAux 0 xs).map (fun s =>
          2551 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
            natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum +
        ((advHaltSitesAux 0 xs).map (fun s =>
          486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum ≤
        512 * (xs.map ramInstrBits).sum + 402 := by
    have hQMapShift : ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r_A)),
        ((advQuerySitesAux pc₁ ys).map (fun s =>
          2551 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
            natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum =
        ((advQuerySitesAux pc₂ ys).map (fun s =>
          2551 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
            natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum := by
      intro pc₁ pc₂ ys
      induction ys generalizing pc₁ pc₂ with
      | nil => rfl
      | cons y rest ih =>
          have hSub := ih (pc₁ + 1) (pc₂ + 1)
          cases y <;> simp [advQuerySitesAux, hSub]
    have hHMapShift : ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r_A)),
        ((advHaltSitesAux pc₁ ys).map (fun s =>
          486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum =
        ((advHaltSitesAux pc₂ ys).map (fun s =>
          486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum := by
      intro pc₁ pc₂ ys
      induction ys generalizing pc₁ pc₂ with
      | nil => rfl
      | cons y rest ih =>
          have hSub := ih (pc₁ + 1) (pc₂ + 1)
          cases y <;> simp [advHaltSitesAux, hSub]
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _
        simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons,
          List.sum_nil, ramInstrBits]
        omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeT : ∀ t, natFieldBits (if t < p_A.length then advBasePC + t else faultPC) ≤ 398 := by
          intro t
          split_ifs with ht
          · exact natFieldBits_le_of_lt_pow (show advBasePC + t < 2 ^ 198 by omega)
          · exact hFltB
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢ <;> omega)
          (by have := advHaltSitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢ <;> omega)
        cases instr with
        | const d _ =>
            have := hEmb d
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | copy d s | load d s | store d s | rand d s =>
            have := hEmb d; have := hEmb s
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | bin _ d j₁ j₂ =>
            have := hEmb d; have := hEmb j₁; have := hEmb j₂
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | jump t =>
            have := hSafeT t
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | branch cnd t =>
            have := hSafeT t
            cases cnd with
            | eq i j | lt i j =>
                have := hEmb i; have := hEmb j
                simp only [compileAdvBodyAux, mapCond, advQuerySitesAux, advHaltSitesAux,
                  hQMapShift 1 0 rest, hHMapShift 1 0 rest, List.map_cons, List.sum_cons,
                  ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | «macro» _ _ _ _ _ =>
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' ⊢; omega
        | query ptr len outR outLen =>
            simp only [advQuerySitesAux, advQuerySitesAux_len_shift 1 0 rest, List.length_cons] at hQB
            have := natFieldBits_le_of_lt_pow (show qStubsBase + 5 * qOrd < 2 ^ 198 by omega)
            have h6 := ramInstrBits_ge_six (RAMInstr.query ptr len outR outLen)
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' h6 ⊢; omega
        | halt ptr len =>
            simp only [advHaltSitesAux, advHaltSitesAux_len_shift 1 0 rest, List.length_cons] at hHB
            have := natFieldBits_le_of_lt_pow (show hStubsBase + 3 * hOrd < 2 ^ 198 by omega)
            have h6 := ramInstrBits_ge_six (RAMInstr.halt ptr len)
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, List.map_cons, List.sum_cons, ramInstrBits, qOrd', hOrd'] at ih' h6 ⊢; omega
  -- 2. Query stubs
  have hQStubs : ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      k₀ + sites.length < 2 ^ 198 →
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites).map
          ramInstrBits).sum ≤
        (sites.map (fun s =>
          946 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
            natFieldBits s.2.2.2.1.val)).sum := by
    intro k₀ sites
    induction sites generalizing k₀ with
    | nil => intro _; simp [compileQueryStubsAux]
    | cons site rest ih =>
        intro hK
        rcases site with ⟨_, ptr, len, outR, outLen⟩
        simp only [List.length_cons] at hK
        have hK0 := natFieldBits_le_of_lt_pow (show k₀ < 2 ^ 198 by omega)
        have hp1 := hEmb ptr; have hp2 := hEmb len; have hp3 := hEmb outR
        have ih' := ih (k₀ + 1) (by omega)
        simp only [compileQueryStubsAux, compileQueryStub, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, ramInstrBits] at ih' ⊢
        omega
  -- 3. Halt stubs
  have hHStubs : ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ((compileHaltStubs embA regAPtr regALen hHandlerPC sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum := by
    intro sites
    induction sites with
    | nil => simp [compileHaltStubs]
    | cons site rest ih =>
        rcases site with ⟨_, ptr, len⟩
        have hp1 := hEmb ptr; have hp2 := hEmb len
        simp only [compileHaltStubs, compileHaltStub, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, ramInstrBits] at ih ⊢
        omega
  -- 4. BinTree
  have hSitePCLt : ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)),
      ∀ s ∈ advQuerySitesAux pc₀ xs, s.1 < pc₀ + xs.length := by
    intro pc₀ xs
    induction xs generalizing pc₀ with
    | nil => intro s hs; simp [advQuerySitesAux] at hs
    | cons x rest ih =>
        intro s hs
        cases x with
        | query ptr len outR outLen =>
            simp only [advQuerySitesAux, List.mem_cons] at hs
            rcases hs with rfl | hs'
            · simp
            · have := ih (pc₀ + 1) s hs'; simp only [List.length_cons]; omega
        | _ =>
            simp only [advQuerySitesAux] at hs
            have := ih (pc₀ + 1) s hs; simp only [List.length_cons]; omega
  have hTree : ((binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 dispBase
        leaves).map ramInstrBits).sum ≤
      (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum + 54 := by
    by_cases hne : leaves = []
    · rw [hne]
      have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      omega
    · have hLeavesLt : ∀ l ∈ leaves, l.2 < 2 ^ 198 := by
        intro l hl
        simp only [leaves, advDispLeaves, List.mem_map] at hl
        obtain ⟨⟨pc, p1, p2, p3, p4⟩, hs, rfl⟩ := hl
        have hpc := hSitePCLt 0 p_A _ hs
        dsimp only at hpc ⊢
        omega
      have hBT := binTreeAux_instrSum_shift regRetIdx regTmp1 regSrcB
        (sysReg_lt_32 13 (by decide)) (sysReg_lt_32 16 (by decide)) (sysReg_lt_32 20 (by decide))
        (advDispFuel qSites.length) 0 dispBase leaves hne
        (by simp [leaves, advDispLeaves]; omega)
        (by omega) hLeavesLt
      have hMapLe : (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum ≤
          (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum := by
        dsimp only [leaves, advDispLeaves]
        rw [List.map_map]
        clear hBT hLeavesLt hne hBodyQ hQStubs hHStubs
        induction qSites with
        | nil => simp
        | cons s rest ih =>
            have hE : 1259 + natFieldBits (embA s.2.2.2.2).val ≤
                1285 + natFieldBits s.2.2.2.2.val := by
              have h0 := hEmb s.2.2.2.2
              omega
            simp only [List.map_cons, Function.comp_apply, List.sum_cons]
            exact Nat.add_le_add hE ih
      omega
  have hQComb : (qSites.map (fun s => 946 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
        natFieldBits s.2.2.2.1.val)).sum +
      (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum ≤
      (qSites.map (fun s => 2551 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
        natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum := by
    clear hBodyQ hQStubs hHStubs hTree
    induction qSites with
    | nil => simp
    | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons]
        omega
  have hB0 := hBodyQ 0 0 p_A (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS0 := hQStubs 0 qSites (by omega)
  have hHS0 := hHStubs hSites
  dsimp only [compileAdvUnit]
  simp only [List.map_append, List.sum_append]
  dsimp only [embA, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hB0 hQS0 hHS0 hTree hQComb
  omega

end ShiftedAdvUnitBits

end Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
