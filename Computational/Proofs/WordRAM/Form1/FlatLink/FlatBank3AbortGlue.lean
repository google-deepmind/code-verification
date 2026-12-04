/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import DetNonQuery and straight-line step engine appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3AParams, FB3AGeom, FB3ACapCls, kiSubCls appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps -- proof-setup: allow-public-import CapInv, cfgCapB, cfgQueryBudget_prog appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhGA, BhAnsWordWFSat, bhAnsBudgetTight, ramMPrimWordsAt, RAMPhaseMPrimWordsAt appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1

/-!
# Deterministic Glue, Halt-Probe Lifting, & Safety Certificates (`FlatBank3AbortGlue`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. Polymorphic `DetNonQuery` chains, halt-probe lifting (`detNonQuery_of_halt_probe`),
   `binTreeAux_detNonQuery`, `idxTableCode_detNonQuery`, and polymorphic `simulateQ_ramExec_*`
   step lemmas (avoiding `whnf` blowup on `BitCodec (MPrimGA + keyIndSpec)`).
2. `SafeFrom`, `queries_le_of_capInv`, `safeFrom_to_phase_certs`, `SixCaps` / `stepSixCaps` /
   `runRestrictedSixCaps`, `stepBhCounts`, `bhDfltWF`, and `shortAnsNonemptyAt_mprim_keyInd`.
3. `FB3ASysInv` and deterministic `DetNonQuery` execution theorems for every glue segment of
   `FB3AParams.prog` (`bootSeg`, `abortSeg`, `finalHaltSeg`, `mprimGuardQueryCode`,
   `kiCapHubCore`, `queryAddrPre`, `relocHaltCode`, `stagePhaseRouterCode`, `advHaltSeg`,
   `r1HaltSeg`, `advQSeg`, `advQRetSeg`, `r1GameQSeg`, `r1GameRetSeg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  ansBudgetSum decodeOrDefault evalOracleRAM packBits ramCanonQueriesWhere ramInstrPreCost ramLoad
  ramRunHaltsAt ramRunWithin ramStep ramStepWithin ramQueryPreOK restrictAnsAt specAnsAt
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse Setup
  keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  encode_option_none_len mprim_shortAnsAt shortAns_modelDrSigma_iff shortAnsAt_singleOracleSigma_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt ProgAt.split_append
  binTreeAux ramExec ramExec_det_halt ramExec_eq_none_of_le ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  StreamAppendRegs concatPackToACode concatPackToACode_exec exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fA fR fR_injective linkRegs packBits_length packBits_nil queryAddrPre
  ramDataFits_ramStepWithin ramLoadAtBankCode ramLoadAtBankCode_exec ramRunHaltsAt_of_supportAnsAt
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero relocHaltCode streamAppendCode
  streamAppendCode_exec supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_mono
  wordsFor_zero writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec idxTableCode loadBoolAtBankCode loadBoolAtBankCode_exec qRouter2Code
  regHubCaller wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftRight1PackCode
  wordShiftRight1PackCode_exec)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage hrChain rChain
  regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3ACapCls FB3AGeom FB3AParams
  bhQueryKind_mask_iff canon_ki_masks_ok decodeEncodeLenLe_keyIndQuery fb3aAbortSlot fb3aAdvQSlot
  fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp fbCapRecv
  fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbKindGuardCode fbMaxKiLen kiCapHubCore
  kiSubCls ki_mask_classify mprimGuardQueryCode)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (CapInv cfgCapB
  cfgQueryBudget_prog)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem applyConsts_getElem_of_nodup capDecFall_dnq capDecJump_dnq constInstrs
  constInstrs_dnq dnq_bin dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false
  dnq_branch_lt_true dnq_const dnq_copy dnq_jump dnq_load dnq_store fR_val instrNoMemOp instrNoStore
  instrStraightTag instrWrittenRegs reg_ne_of_val reg_not_mem_of_val reg_update_apply
  straightCfgRun straightCfgRun_append straightCfgRun_dnq straightCfgRun_dnq_branch_eq
  straightCfgRun_dnq_branch_lt straightCfgRun_dnq_jump straightCfgRun_mem straightCfgRun_pc
  straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time straightCfgRun_touched
  straightCfgStep straightRunOK straightStepOK sysReg_val writtenRegs)

/-! ## §1. Halt-Probe Lifting & Polymorphic `ramExec` Helpers -/

section DetNonQuerySection

/-- Trivial `PUnit` oracle spec for `detNonQuery_of_halt_probe` (zero crypto `BitCodec` blowup!). -/
private abbrev trivialSpec : OracleSpec PUnit := fun _ => PUnit

private theorem and_one_eq_of_testBit_zero {n : ℕ} {b : Bool} (h : n.testBit 0 = b) :
    n &&& 1 = if b then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero] at *
  cases b <;> simp at h ⊢ <;> omega

private instance : BitCodec PUnit where
  encode _ := []
  decode bs := some (PUnit.unit, bs)

private instance : BitCodec (Σ _ : PUnit, PUnit) where
  encode _ := []
  decode bs := some (⟨PUnit.unit, PUnit.unit⟩, bs)

/-- Deterministic non-`.query` non-`.halt` instruction staying within `[lo, hi]`. -/
@[expose] def IsBoundedDetInstr {r : ℕ} (lo hi : ℕ) : RAMInstr r → Prop
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => True
  | .jump t | .branch _ t => lo ≤ t ∧ t ≤ hi
  | .rand _ _ | .query _ _ _ _ | .macro _ _ _ _ _ | .halt _ _ => False

theorem isBoundedDetInstr_mono {r lo₁ hi₁ lo₂ hi₂ : ℕ} {ins : RAMInstr r}
    (hLo : lo₂ ≤ lo₁) (hHi : hi₁ ≤ hi₂) (h : IsBoundedDetInstr lo₁ hi₁ ins) :
    IsBoundedDetInstr lo₂ hi₂ ins := by
  cases ins <;> simp only [IsBoundedDetInstr] at h ⊢ <;> try exact h
  · omega
  · omega

theorem isBoundedDetInstr_forall_append {r lo hi : ℕ} {xs ys : RAMProgram r}
    (hx : ∀ i (h : i < xs.length), IsBoundedDetInstr lo hi xs[i])
    (hy : ∀ i (h : i < ys.length), IsBoundedDetInstr lo hi ys[i]) :
    ∀ i (h : i < (xs ++ ys).length), IsBoundedDetInstr lo hi (xs ++ ys)[i] := by
  intro i hi'
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · rw [List.getElem_append_right (by omega)]; exact hy (i - xs.length) (by simp at hi'; omega)

theorem isBoundedDetInstr_streamAppend {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r) (basePC : ℕ) :
    ∀ i (hi : i < (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx
        rTmp1 rTmp2 rTmp3 basePC).length),
      IsBoundedDetInstr basePC (basePC + 22)
        (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx
          rTmp1 rTmp2 rTmp3 basePC)[i] := by
  intro i hi
  have hi22 : i < 22 := by simpa [streamAppendCode] using hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp [streamAppendCode, IsBoundedDetInstr] <;> omega

theorem isBoundedDetInstr_ramLoadAtBank {r_R r_A : ℕ}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (ramLoadAtBankCode rSrcBase rSrcLen basePC).length),
      IsBoundedDetInstr basePC (basePC + 25) (ramLoadAtBankCode rSrcBase rSrcLen basePC)[i] := by
  unfold ramLoadAtBankCode
  refine isBoundedDetInstr_forall_append
    (fun i hi => by rcases i with _ | _ | _ | n <;> (simp [IsBoundedDetInstr] at hi ⊢; try omega))
    (fun i hi => isBoundedDetInstr_mono (by omega) (by omega)
      (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 3) i hi))

theorem isBoundedDetInstr_concatPackToA {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (concatPackToACode (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 45)
        (concatPackToACode (r_R := r_R) (r_A := r_A) basePC)[i] := by
  refine isBoundedDetInstr_forall_append
    (isBoundedDetInstr_forall_append
      (fun i hi => by rcases i with _ | n <;> simp [IsBoundedDetInstr] at hi ⊢)
      (fun i hi => isBoundedDetInstr_mono (by omega) (by omega)
        (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 1) i hi)))
    (fun i hi => isBoundedDetInstr_mono (by omega) (by omega)
      (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 23) i hi))

theorem isBoundedDetInstr_wordShiftRight1 {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 24)
        (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC)[i] := by
  intro i hi
  have hi24 : i < 24 := by simpa [wordShiftRight1PackCode] using hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    (simp [wordShiftRight1PackCode, IsBoundedDetInstr]; try omega)

theorem isBoundedDetInstr_wordShiftLeft1 {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 26)
        (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC)[i] := by
  intro i hi
  have hi26 : i < 26 := by simpa [wordShiftLeft1Code] using hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    (simp [wordShiftLeft1Code, IsBoundedDetInstr]; try omega)

theorem isBoundedDetInstr_extractBoolBit {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (extractBoolBitCode regBit basePC).length),
      IsBoundedDetInstr basePC (basePC + 5) (extractBoolBitCode regBit basePC)[i] := by
  intro i hi
  have hi5 : i < 5 := by simpa [extractBoolBitCode] using hi
  rcases i with _ | _ | _ | _ | _ | n <;> (simp [extractBoolBitCode, IsBoundedDetInstr]; try omega)

theorem isBoundedDetInstr_loadBoolAtBank {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (loadBoolAtBankCode regBit).length),
      IsBoundedDetInstr basePC (basePC + 3) (loadBoolAtBankCode regBit)[i] := by
  intro i hi
  have hi3 : i < 3 := by simpa [loadBoolAtBankCode] using hi
  rcases i with _ | _ | _ | n <;> (simp [loadBoolAtBankCode, IsBoundedDetInstr]; try omega)

/-- **Universal halt-probe conversion (`detNonQuery_of_halt_probe`)**:
lifts any existing `ramExec` segment theorem on `[basePC, basePC + seg.length)` into a full
polymorphic `DetNonQuery w p maxTime c c_ex` chain! -/
theorem detNonQuery_of_halt_probe {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (rZ : Fin r)
    (hw : 0 < w)
    (hProg : ProgAt p basePC seg)
    (hEndLe : basePC + seg.length ≤ p.length)
    (hDet : ∀ i (hi : i < seg.length), IsBoundedDetInstr basePC (basePC + seg.length) seg[i])
    {c c_ex : RAMCfg r}
    (hcPC : basePC ≤ c.pc ∧ c.pc ≤ basePC + seg.length)
    (hexPC : c_ex.pc = basePC + seg.length)
    (hexZ : c_ex.data.regs rZ = 0)
    (hexT : c_ex.time ≤ maxTime)
    (hProbeExec :
      let p_probe := p.take (basePC + seg.length) ++ [.halt rZ rZ]
      ramExec (spec := spec₀) w p_probe (maxTime + 1) c =
        ramExec (spec := spec₀) w p_probe (maxTime + 1) c_ex) :
    DetNonQuery w p maxTime c c_ex := by
  let L := seg.length
  let p_probe : RAMProgram r := p.take (basePC + L) ++ [.halt rZ rZ]
  let T' := maxTime + 1
  have hTakeLen : (p.take (basePC + L)).length = basePC + L := List.length_take_of_le hEndLe
  have hProbeLt : ∀ pc < basePC + L, p_probe[pc]? = p[pc]? := by
    intro pc hlt
    have hlt' : pc < (p.take (basePC + L)).length := by omega
    rw [List.getElem?_append_left hlt', List.getElem?_take_of_lt hlt]
  have hProbeHalt : p_probe[basePC + L]? = some (.halt rZ rZ) := by
    rw [List.getElem?_append_right (by omega)]
    simp [hTakeLen]
  let c_ex_h : RAMCfg r := ⟨basePC + L, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
  have hExHalt : ramExec (spec := spec₀) w p_probe T' c_ex = pure (some ([], c_ex_h)) := by
    have hpH : p_probe[c_ex.pc]? = some (.halt rZ rZ) := hexPC ▸ hProbeHalt
    have hpre : c_ex.time + ramInstrPreCost w RAMMacros.none (.halt rZ rZ) c_ex.data.regs ≤ T' := by
      simp [ramInstrPreCost, hexZ, wordsFor_zero]; omega
    have hFit0 : Fits w 0 := Nat.two_pow_pos w
    have hUnp0 : unpackWords w c_ex.data.mem 0 0 = [] := by simp [unpackWords]
    refine ramExec_det_halt hpH hpre ?_ (by dsimp [c_ex_h]; omega)
    unfold ramStep
    rw [hpH]
    simp [hexZ, wordsFor_zero, hFit0, hUnp0, hexPC, c_ex_h, L]
  have hGoalEq : ramExec (spec := spec₀) w p_probe T' c = pure (some ([], c_ex_h)) :=
    hProbeExec.trans hExHalt
  have hNotNoneOfPure : ∀ {α : Type} {v : α},
      (pure none : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → False := by
    intro α v h
    have hs := congrArg support h
    simp at hs
  have hSomeInjOfPure : ∀ {α : Type} {u v : α},
      (pure (some u) : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → u = v := by
    intro α u v h
    have hs := congrArg support h
    simpa using hs
  have hInd : ∀ (n : ℕ) (x : RAMCfg r), T' - x.time = n →
      basePC ≤ x.pc ∧ x.pc ≤ basePC + L →
      ramExec (spec := spec₀) w p_probe T' x = pure (some ([], c_ex_h)) →
      DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro x hn hxPC hxEx
        have hxLtT' : x.time < T' := by
          by_contra hGe
          have hNone := ramExec_eq_none_of_le (spec := spec₀) (w := w) (p := p_probe)
            (Nat.le_of_not_lt hGe)
          exact hNotNoneOfPure (hNone.symm.trans hxEx)
        by_cases hAtEnd : x.pc = basePC + L
        · rw [ramExec_step w p_probe T' x hxLtT'] at hxEx
          unfold ramStepWithin ramStep at hxEx
          rw [hAtEnd, hProbeHalt] at hxEx
          simp only [ramInstrPreCost] at hxEx
          by_cases h1 : x.time + (1 + wordsFor w (x.data.regs rZ)) ≤ T'
          · by_cases h2 : Fits w (x.data.regs rZ + wordsFor w (x.data.regs rZ))
            · by_cases h3 : x.time + 1 + wordsFor w (x.data.regs rZ) ≤ T'
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx
                obtain ⟨hOut, hCfg⟩ := Prod.mk.inj (hSomeInjOfPure hxEx)
                have hLen0 : x.data.regs rZ = 0 := by
                  have hl := unpackWords_length hw x.data.mem (x.data.regs rZ) (x.data.regs rZ)
                  rw [hOut] at hl; simpa using hl.symm
                simp only [hLen0, wordsFor_zero, Nat.add_zero, Finset.Ico_self, Finset.union_empty,
                  c_ex_h] at hCfg
                cases x; cases c_ex
                dsimp only at hAtEnd hexPC hCfg ⊢
                injection hCfg with _ hd ht hq htc
                have htEq : _ = _ := Nat.add_right_cancel ht
                subst hAtEnd; subst hd; subst htEq; subst hq; subst htc
                have hex0 : basePC + L = _ := hexPC.symm
                cases hex0
                exact ⟨.refl _, le_rfl⟩
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx
                exact False.elim (hNotNoneOfPure hxEx)
            · simp only [h1, h2, ↓reduceIte, pure_bind] at hxEx
              exact False.elim (hNotNoneOfPure hxEx)
          · simp only [h1, ↓reduceIte, pure_bind] at hxEx
            exact False.elim (hNotNoneOfPure hxEx)
        · have hxLt : x.pc < basePC + L := by omega
          have hiLt : x.pc - basePC < L := by omega
          have hpOrig : p[x.pc]? = some seg[x.pc - basePC] := by
            have h0 := hProg (x.pc - basePC) hiLt
            rwa [show basePC + (x.pc - basePC) = x.pc by omega] at h0
          have hpPr : p_probe[x.pc]? = some seg[x.pc - basePC] :=
            (hProbeLt x.pc hxLt).trans hpOrig
          have hDI := hDet (x.pc - basePC) hiLt
          have hNotFault : ramStepWithin (spec := spec₀) w RAMMacros.none T' p_probe x ≠
              pure .fault := by
            intro hFlt
            rw [ramExec_step w p_probe T' x hxLtT', hFlt, pure_bind] at hxEx
            exact hNotNoneOfPure hxEx
          have hTPr_of : ∀ ins, p_probe[x.pc]? = some ins →
              ramInstrPreCost w RAMMacros.none ins x.data.regs = 1 → x.time + 1 ≤ T' := by
            intro ins hpI hCost
            by_contra h1; apply hNotFault
            unfold ramStepWithin ramStep; simp [hpI, hCost, h1]
          have hFinish : ∀ (x₁ : RAMCfg r), x₁.time = x.time + 1 →
              (basePC ≤ x₁.pc ∧ x₁.pc ≤ basePC + L) →
              ramExec (spec := spec₀) w p_probe T' x = ramExec (spec := spec₀) w p_probe T' x₁ →
              (x.time + 1 ≤ maxTime → DetNonQuery w p maxTime x x₁) →
              DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time := by
            intro x₁ ht1 hpc1 hEx1 hMk
            obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by omega) x₁ rfl hpc1 (hEx1.symm.trans hxEx)
            exact ⟨(hMk (by omega)).trans hDNQ1, by omega⟩
          have hNext : ∀ (x₁ : RAMCfg r), x₁.pc = x.pc + 1 → x₁.time = x.time + 1 →
              ramExec (spec := spec₀) w p_probe T' x = ramExec (spec := spec₀) w p_probe T' x₁ →
              (x.time + 1 ≤ maxTime → DetNonQuery w p maxTime x x₁) →
              DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time :=
            fun x₁ hpc1 ht1 => hFinish x₁ ht1 (by omega)
          cases hIns : seg[x.pc - basePC] with
          | const d v =>
              rw [hIns] at hpOrig hpPr
              have hStepPr : Fits w v ∧ x.time + 1 ≤ T' := by
                by_contra hBad; apply hNotFault
                unfold ramStepWithin ramStep; rw [hpPr]; simp only [ramInstrPreCost]
                by_cases h1 : x.time + 1 ≤ T'
                · have h2 : ¬ Fits w v := fun hf => hBad ⟨hf, h1⟩; simp [h1, h2]
                · simp [h1]
              exact hNext _ rfl rfl (exec_const (spec := spec₀) x hpPr hStepPr.1 hStepPr.2)
                (dnq_const x hpOrig hStepPr.1)
          | copy d s =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl
                (exec_copy (spec := spec₀) (w := w) x hpPr rfl (hTPr_of _ hpPr rfl))
                (dnq_copy x hpOrig rfl)
          | bin op d i j =>
              rw [hIns] at hpOrig hpPr
              let v := op.eval (x.data.regs i) (x.data.regs j)
              have hStepPr : Fits w v ∧ x.time + 1 ≤ T' := by
                by_contra hBad; apply hNotFault
                unfold ramStepWithin ramStep; rw [hpPr]; simp only [ramInstrPreCost]
                by_cases h1 : x.time + 1 ≤ T'
                · have h2 : ¬ Fits w v := fun hf => hBad ⟨hf, h1⟩; simp [h1, h2, v]
                · simp [h1]
              exact hNext _ rfl rfl (exec_bin (spec := spec₀) x hpPr rfl hStepPr.1 hStepPr.2)
                (dnq_bin x hpOrig rfl hStepPr.1)
          | load d a =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl
                (exec_load (spec := spec₀) (w := w) x hpPr rfl rfl (hTPr_of _ hpPr rfl))
                (dnq_load x hpOrig rfl rfl)
          | store a s =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl
                (exec_store (spec := spec₀) (w := w) x hpPr rfl rfl (hTPr_of _ hpPr rfl))
                (dnq_store x hpOrig rfl rfl)
          | jump t =>
              rw [hIns] at hpOrig hpPr hDI
              exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                (exec_jump (spec := spec₀) (w := w) x hpPr (hTPr_of _ hpPr rfl))
                (dnq_jump x hpOrig)
          | branch cnd t =>
              rw [hIns] at hpOrig hpPr hDI
              have hTPr := hTPr_of _ hpPr rfl
              cases cnd with
              | eq i j =>
                  by_cases heq : x.data.regs i = x.data.regs j
                  · exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                      (exec_branch_eq_true (spec := spec₀) (w := w) x hpPr heq hTPr)
                      (dnq_branch_eq_true x hpOrig heq)
                  · exact hNext _ rfl rfl
                      (exec_branch_eq_false (spec := spec₀) (w := w) x hpPr heq hTPr)
                      (dnq_branch_eq_false x hpOrig heq)
              | lt i j =>
                  by_cases hlt : x.data.regs i < x.data.regs j
                  · exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                      (exec_branch_lt_true (spec := spec₀) (w := w) x hpPr hlt hTPr)
                      (dnq_branch_lt_true x hpOrig hlt)
                  · exact hNext _ rfl rfl
                      (exec_branch_lt_false (spec := spec₀) (w := w) x hpPr hlt hTPr)
                      (dnq_branch_lt_false x hpOrig hlt)
          | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
              rw [hIns] at hDI; exact False.elim hDI
  exact (hInd (T' - c.time) c rfl hcPC hGoalEq).1

/-- Helper: extract `ProgAt` on the halt-probe program `p.take (basePC + seg.length) ++ [.halt rZ rZ]`. -/
theorem progAt_probe {r basePC : ℕ} {p seg : RAMProgram r} {rZ : Fin r}
    (hProg : ProgAt p basePC seg) (hEndLe : basePC + seg.length ≤ p.length) :
    ProgAt (p.take (basePC + seg.length) ++ [.halt rZ rZ]) basePC seg := by
  intro i hi
  have hlt : basePC + i < (p.take (basePC + seg.length)).length := by
    rw [List.length_take_of_le hEndLe]; omega
  rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by omega)]
  exact hProg i hi

/-- Direct `binTreeAux` `DetNonQuery` execution (`≤ 2 * fuel + 2` steps). -/
theorem binTreeAux_detNonQuery {r w maxTime : ℕ} {p : RAMProgram r}
    (regRet regTmp regVal : Fin r) (hNe : regRet ≠ regTmp ∧ regVal ≠ regTmp) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) (k : ℕ) (hk : k < leaves.length),
      leaves.length ≤ 2 ^ fuel →
      Fits w (idxBase + leaves.length) →
      ProgAt p basePC (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves) →
      ∀ (c : RAMCfg r),
        c.pc = basePC →
        c.data.regs regRet = idxBase + k →
        c.time + (2 * fuel + 2) ≤ maxTime →
        ∃ c' : RAMCfg r,
          DetNonQuery w p maxTime c c' ∧
          c'.pc = (leaves[k]).2 ∧
          c'.data.mem = c.data.mem ∧
          c'.queries = c.queries ∧
          c'.touched = c.touched ∧
          c'.time ≤ c.time + (2 * fuel + 2) ∧
          c'.data.regs (leaves[k]).1 =
            (if (leaves[k]).1 = regTmp then c'.data.regs regTmp else c.data.regs regVal) ∧
          ∀ rg : Fin r, rg ≠ (leaves[k]).1 → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg
  | _, _, _, [], _, hk, _, _, _, _, _, _, _ => by simp at hk
  | _, _, basePC, [(outR, retPC)], k, hk, _, _, hProg, c, hpc, _, hTime => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      have hp0 : p[basePC]? = some (.copy outR regVal) := by
        simpa [binTreeAux] using hProg 0 (by simp [binTreeAux])
      have hp1 : p[basePC + 1]? = some (.jump retPC) := by
        simpa [binTreeAux] using hProg 1 (by simp [binTreeAux])
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set outR (c.data.regs regVal), c.time + 1, c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨retPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_copy c (by rw [hpc]; exact hp0) rfl (by omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ := dnq_jump c₁ hp1 (by dsimp [c₁]; omega)
      refine ⟨c₂, s0.trans s1, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega, ?_, fun rg h1 _ => ?_⟩
      · simp only [List.getElem_cons_zero, c₂, c₁, RAMData.set, Function.update_self]
        split_ifs with hEq
        · subst hEq; simp
        · rfl
      · simp only [List.getElem_cons_zero] at h1
        simp [c₂, c₁, RAMData.set, Function.update_of_ne h1]
  | 0, _, _, _ :: _ :: _, _, _, hPow, _, _, _, _, _, _ => by simp at hPow
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, k, hk, hPow, hFit, hProg, c, hpc, hRet, hTime => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_lt : m < leaves.length := by
        change (l₁ :: l₂ :: rest).length / 2 < (l₁ :: l₂ :: rest).length; simp; omega
      let rightLeaves := leaves.drop m
      let leftLeaves := leaves.take m
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) rightLeaves
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC leftLeaves
      have hSplit0 : ProgAt p basePC ([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL) := hProg
      obtain ⟨hPreR, hPL0⟩ := ProgAt.split_append hSplit0
      obtain ⟨hHdr, hPR0⟩ := ProgAt.split_append hPreR
      have hPR : ProgAt p (basePC + 2) codeR := hPR0
      have hPL : ProgAt p leftPC codeL := by
        have hEqL : basePC + (([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] : RAMProgram r) ++ codeR).length = leftPC := by
          dsimp [leftPC]; simp [Nat.add_comm, Nat.add_assoc]; omega
        exact hEqL ▸ hPL0
      have hp0 : p[basePC]? = some (.const regTmp (idxBase + m)) := hHdr 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.lt regRet regTmp) leftPC) := hHdr 1 (by simp)
      have hFitM : Fits w (idxBase + m) := by
        unfold Fits at hFit ⊢; change idxBase + leaves.length < 2 ^ w at hFit; omega
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp (idxBase + m), c.time + 1, c.queries, c.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitM (by omega)
      have hRet1 : c₁.data.regs regRet = idxBase + k := by
        simp [c₁, RAMData.set, Function.update_of_ne hNe.1, hRet]
      have hTmp1 : c₁.data.regs regTmp = idxBase + m := by simp [c₁, RAMData.set]
      have hPow2 : leaves.length ≤ 2 * 2 ^ fuel := by
        change leaves.length ≤ 2 ^ (fuel + 1) at hPow
        rw [Nat.pow_succ] at hPow; omega
      by_cases hk_lt : k < m
      · let c₂ : RAMCfg r := ⟨leftPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
        have s1 : DetNonQuery w p maxTime c₁ c₂ :=
          dnq_branch_lt_true c₁ hp1 (by rw [hRet1, hTmp1]; omega) (by dsimp [c₁]; omega)
        have hLLen : leftLeaves.length = m := List.length_take_of_le (Nat.le_of_lt hm_lt)
        have hkL : k < leftLeaves.length := hLLen ▸ hk_lt
        have hPowL : leftLeaves.length ≤ 2 ^ fuel := by rw [hLLen]; dsimp [m]; omega
        have hFitL : Fits w (idxBase + leftLeaves.length) := by
          unfold Fits at hFit ⊢; rw [hLLen]
          change idxBase + leaves.length < 2 ^ w at hFit; omega
        obtain ⟨c', sRec, hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_detNonQuery (maxTime := maxTime) regRet regTmp regVal hNe fuel idxBase leftPC
            leftLeaves k hkL hPowL hFitL hPL c₂ rfl hRet1 (by dsimp [c₂, c₁]; omega)
        have hElem : leftLeaves[k] = leaves[k] := List.getElem_take
        have hVal2 : c₂.data.regs regVal = c.data.regs regVal := by
          simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe.2]
        refine ⟨c', s0.trans (s1.trans sRec), hElem ▸ hpc', hmem', hq', htc',
          by dsimp [c₂, c₁] at ht'; omega, ?_, fun rg h1 h2 => ?_⟩
        · rw [← hElem, hout', hVal2]
        · rw [hrg' rg (hElem ▸ h1) h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]
      · let c₂ : RAMCfg r := ⟨basePC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
        have s1 : DetNonQuery w p maxTime c₁ c₂ :=
          dnq_branch_lt_false c₁ hp1 (by rw [hRet1, hTmp1]; omega) (by dsimp [c₁]; omega)
        have hRLen : rightLeaves.length = leaves.length - m := List.length_drop
        have hkR : k - m < rightLeaves.length := by rw [hRLen]; dsimp [leaves, m] at hk ⊢; omega
        have hPowR : rightLeaves.length ≤ 2 ^ fuel := by rw [hRLen]; dsimp [m]; omega
        have hFitR : Fits w ((idxBase + m) + rightLeaves.length) := by
          unfold Fits at hFit ⊢; rw [hRLen]
          change idxBase + leaves.length < 2 ^ w at hFit; omega
        obtain ⟨c', sRec, hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_detNonQuery (maxTime := maxTime) regRet regTmp regVal hNe fuel (idxBase + m)
            (basePC + 2) rightLeaves (k - m) hkR hPowR hFitR hPR c₂ rfl
            (by rw [hRet1]; omega) (by dsimp [c₂, c₁]; omega)
        have hElem : rightLeaves[k - m] = leaves[k] := by
          simp only [rightLeaves, List.getElem_drop, show m + (k - m) = k by omega]
        have hVal2 : c₂.data.regs regVal = c.data.regs regVal := by
          simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe.2]
        refine ⟨c', s0.trans (s1.trans sRec), hElem ▸ hpc', hmem', hq', htc',
          by dsimp [c₂, c₁] at ht'; omega, ?_, fun rg h1 h2 => ?_⟩
        · rw [← hElem, hout', hVal2]
        · rw [hrg' rg (hElem ▸ h1) h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]

/-- Direct `idxTableCode` `DetNonQuery` execution (`2 * (i + 1)` steps). -/
theorem idxTableCode_detNonQuery {r w maxTime : ℕ} {p : RAMProgram r}
    {regKey regTmp : Fin r} (hNe : regKey ≠ regTmp) :
    ∀ (startIdx i basePC faultPC : ℕ) (tgts : List ℕ) (hi : i < tgts.length),
      ProgAt p basePC (idxTableCode regKey regTmp startIdx tgts faultPC) →
      ∀ (c : RAMCfg r),
        c.pc = basePC →
        c.data.regs regKey = startIdx + i →
        Fits w (startIdx + i) →
        c.time + 2 * (i + 1) ≤ maxTime →
        ∃ c' : RAMCfg r,
          DetNonQuery w p maxTime c c' ∧
          c'.pc = tgts[i]'hi ∧
          (∀ rg : Fin r, rg ≠ regTmp → c'.data.regs rg = c.data.regs rg) ∧
          c'.data.mem = c.data.mem ∧
          c'.queries = c.queries ∧
          c'.touched = c.touched ∧
          c'.time = c.time + 2 * (i + 1)
  | _, _, _, _, [], hi, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | startIdx, 0, basePC, faultPC, tgtPC :: rest, _, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, _⟩ := ProgAt.split_append hProg
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp startIdx, c.time + 1, c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨tgtPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) (by simpa using hFit) (by omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ :=
        dnq_branch_eq_true c₁ hp1
          (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey]) (by dsimp [c₁]; omega)
      exact ⟨c₂, s0.trans s1, rfl,
        fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne],
        rfl, rfl, rfl, rfl⟩
  | startIdx, i + 1, basePC, faultPC, tgtPC :: rest, hi, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, hTail0⟩ := ProgAt.split_append hProg
      have hTail : ProgAt p (basePC + 2) (idxTableCode regKey regTmp (startIdx + 1) rest faultPC) :=
        hTail0
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      have hFitS : Fits w startIdx := by unfold Fits at hFit ⊢; omega
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp startIdx, c.time + 1, c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨basePC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitS (by omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ :=
        dnq_branch_eq_false c₁ hp1
          (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey]) (by dsimp [c₁]; omega)
      have hi' : i < rest.length := by simp at hi; omega
      obtain ⟨c', sRec, hpc', hrg', hmem', hq', htc', ht'⟩ :=
        idxTableCode_detNonQuery (w := w) (maxTime := maxTime) hNe (startIdx + 1) i (basePC + 2)
          faultPC rest hi' hTail c₂ rfl
          (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe, hKey]; omega)
          (by unfold Fits at hFit ⊢; omega) (by dsimp [c₂, c₁]; omega)
      exact ⟨c', s0.trans (s1.trans sRec), hpc',
        fun rg hne => (hrg' rg hne).trans (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]),
        hmem', hq', htc', by dsimp [c₂, c₁] at ht'; omega⟩

/-- Decode `Option (List Bool × RAMCfg r)` from `ramExec` into a `Bool` (defaulting to `false`). -/
@[expose] def decodeExecBool {r : ℕ} : Option (List Bool × RAMCfg r) → Bool
  | none => false
  | some (out, _) => decodeOrDefault false out

theorem simulateQ_ramExec_rand' {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} (c : RAMCfg r) {d s : Fin r} {u : ℕ}
    (hp : p[c.pc]? = some (.rand d s))
    (hs : c.data.regs s = u)
    (hT : c.time + 1 ≤ maxTime)
    (hFitU : u < 2 ^ w) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec ansB) (Fin (u + 1))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramExec (spec := spec) w p maxTime
              ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩) := by
  subst hs
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hT, ↓reduceIte, bind_assoc, simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  have hFv : Fits w v.val := by unfold Fits; have := v.isLt; omega
  simp [hFv, hT]

theorem simulateQ_ramExec_query' {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} (c : RAMCfg r) {ptr len outR outLen : Fin r}
    {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hPost : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansB q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ maxTime) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansB)
          { a : spec.Range q // ShortAnsAt spec ansB q a }) >>= fun ans =>
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits w bits
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramExec (spec := spec) w p maxTime
              { pc := c.pc + 1
                data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs outR) ws⟩
                time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                queries := c.queries + 1
                touched := c.touched ∪
                  Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }) := by
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
      OracleComp (unifSpec + specAnsAt spec ansB)
        { a : spec.Range q // ShortAnsAt spec ansB q a })) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
  obtain ⟨hF1, hF2, hT⟩ := hPost ans
  simp [hF1, hF2, hT]

theorem simulateQ_ramExec_eq_of_halts_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T₁ T₂ Q S_mem : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : T₁ ≤ T₂) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T₁ Q S_mem ansB memOK post fuel c →
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₁ c) =
        simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₂ c)
  | 0, _, hH => False.elim hH
  | fuel + 1, c, ⟨ht, _, _, _, _, hSt⟩ => by
      have hLt1 : c.time < T₁ := by
        by_contra hGe
        have hGe1 : T₁ ≤ c.time := Nat.le_of_not_lt hGe
        have hFlt : RAMStep.fault ∈ supportAnsAt (spec := spec) ansB
            (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
          unfold ramStepWithin
          rcases hp : p[c.pc]? with _ | instr
          · simp [supportAnsAt]
          · have hPrePos : 1 ≤ ramInstrPreCost w RAMMacros.none instr c.data.regs := by
              cases instr <;> (simp [ramInstrPreCost]; try omega)
            have hNotPre : ¬ (c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₁) := by
              omega
            simp [hNotPre, supportAnsAt]
        exact hSt .fault hFlt
      rw [ramExec_step w p T₁ c hLt1, ramExec_step w p T₂ c (by omega),
        simulateQ_bind, simulateQ_bind]
      have hStepEq :
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) =
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramStepWithin (spec := spec) w RAMMacros.none T₂ p c) := by
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | instr
        · simp
        · have hpre1 : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₁ := by
            by_contra hNot
            exact hSt .fault (by unfold ramStepWithin; simp [hp, hNot, supportAnsAt])
          have hpre2 : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₂ := by omega
          simp only [hpre1, hpre2, ↓reduceIte, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
          cases st with
          | fault => simp
          | next c' =>
              have hNoFlt : c'.time ≤ T₁ := by
                by_contra hGt
                have hF : RAMStep.fault ∈ supportAnsAt (spec := spec) ansB
                    (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
                  unfold ramStepWithin
                  simp only [hp, hpre1, ↓reduceIte, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨.next c', hst, by simp [hGt]⟩
                exact hSt .fault hF
              simp [hNoFlt, show c'.time ≤ T₂ by omega]
          | halt out c' =>
              have hNoFlt : c'.time ≤ T₁ := by
                by_contra hGt
                have hF : RAMStep.fault ∈ supportAnsAt (spec := spec) ansB
                    (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
                  unfold ramStepWithin
                  simp only [hp, hpre1, ↓reduceIte, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨.halt out c', hst, by simp [hGt]⟩
                exact hSt .fault hF
              simp [hNoFlt, show c'.time ≤ T₂ by omega]
      rw [hStepEq]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hst1 : st ∈ supportAnsAt (spec := spec) ansB
          (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
        unfold supportAnsAt; rwa [hStepEq]
      cases st with
      | fault => exact False.elim (hSt .fault hst1)
      | halt _ _ => rfl
      | next c' => exact simulateQ_ramExec_eq_of_halts_le hLe (hSt (.next c') hst1)

end DetNonQuerySection

/-! ## §2. `SafeFrom`, `queries_le_of_capInv`, `safeFrom_to_phase_certs`, `SixCaps`, & `stepBhCounts` -/

section SafeAndCaps

/-- Unified fuel-free safety certificate from configuration `c` of `P.prog`:
1. every `supportAnsAt ansB` run halts in `≤ maxTime`, `< 4 * bankSz P.w` touched, `out.length = 1`;
2. `ramCanonQueriesWhere` holds for ALL `fuel`;
3. `ramMPrimWordsAt` holds for ALL `fuel` with remaining word budget `W_rem`. -/
@[expose] def SafeFrom {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (maxTime W_rem : ℕ) (c : RAMCfg P.regs) : Prop :=
  let W := MPrimGA ℓ Pt + keyIndSpec S
  (∀ o ∈ supportAnsAt (spec := W) ansB (ramExec (spec := W) P.w P.prog maxTime c),
    ∃ out c_end, o = some (out, c_end) ∧
      c_end.time ≤ maxTime ∧
      (∀ a ∈ c_end.touched, a < 4 * bankSz P.w) ∧
      out.length = 1) ∧
  (∀ fuel, ramCanonQueriesWhere W P.w
    (fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
    P.prog maxTime ansB fuel c) ∧
  (∀ fuel, ramMPrimWordsAt W P.w P.prog maxTime ansB fuel W_rem c)

theorem SafeFrom.mono_words {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {maxTime W₁ W₂ : ℕ} {c : RAMCfg P.regs}
    (h : SafeFrom P ansB maxTime W₁ c) (hLe : W₁ ≤ W₂) :
    SafeFrom P ansB maxTime W₂ c := by
  refine ⟨h.1, h.2.1, fun fuel => ?_⟩
  have hM : ∀ (f : ℕ) {w1 w2 : ℕ} {x : RAMCfg P.regs}, w1 ≤ w2 →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime ansB f w1 x →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime ansB f w2 x := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _; trivial
    | succ f ih =>
        intro w1 w2 x hw hW1 st hst
        have hst1 := hW1 st hst
        cases st with
        | next x' =>
            rcases hp : P.prog[x.pc]? with _ | instr
            · simp only [hp] at hst1 ⊢; exact ih hw hst1
            · cases instr with
              | query ptr len o1 o2 =>
                  simp only [hp] at hst1 ⊢
                  split_ifs at hst1 ⊢
                  · exact ⟨by omega, ih (by omega) hst1.2⟩
                  · exact ih hw hst1
              | _ => simp only [hp] at hst1 ⊢; exact ih hw hst1
        | _ => trivial
  exact hM fuel hLe (h.2.2 fuel)

theorem SafeFrom.of_detNonQuery {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c c' : RAMCfg P.regs}
    (hDNQ : DetNonQuery P.w P.prog maxTime c c')
    (hSafe : SafeFrom P ansB maxTime W_rem c') :
    SafeFrom P ansB maxTime W_rem c := by
  induction hDNQ with
  | refl => exact hSafe
  | @step x x₁ _ hLtT hNoQ hSW _ ih =>
      have hNext := ih hSafe
      refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_⟩
      · rw [ramExec_step P.w P.prog maxTime x hLtT,
          hSW (spec := MPrimGA ℓ Pt + keyIndSpec S), pure_bind] at ho
        exact hNext.1 o ho
      · cases fuel with
        | zero => trivial
        | succ f =>
            refine ⟨?_, fun st hst => ?_⟩
            · rcases hp : P.prog[x.pc]? with _ | instr
              · trivial
              · cases instr with
                | query a b c' d => exact False.elim (hNoQ a b c' d hp)
                | _ => trivial
            · rw [hSW] at hst
              simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
              subst hst
              exact hNext.2.1 f
      · cases fuel with
        | zero => trivial
        | succ f =>
            intro st hst
            rw [hSW] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst
            rcases hp : P.prog[x.pc]? with _ | instr
            · exact hNext.2.2 f
            · cases instr with
              | query a b c' d => exact False.elim (hNoQ a b c' d hp)
              | _ => exact hNext.2.2 f

theorem SafeFrom.of_rand {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c : RAMCfg P.regs} {d s : Fin P.regs}
    (hp : P.prog[c.pc]? = some (.rand d s))
    (hT : c.time + 1 ≤ maxTime)
    (hFitS : Fits P.w (c.data.regs s))
    (hNext : ∀ v : Fin (c.data.regs s + 1),
      SafeFrom P ansB maxTime W_rem
        ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩) :
    SafeFrom P ansB maxTime W_rem c := by
  let W := MPrimGA ℓ Pt + keyIndSpec S
  have hStep : ∀ st, st ∈ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) P.w RAMMacros.none maxTime P.prog c) →
      ∃ v : Fin (c.data.regs s + 1),
        st = .next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ := by
    intro st hst
    unfold supportAnsAt ramStepWithin ramStep at hst
    simp only [hp, ramInstrPreCost, hT, ↓reduceIte, bind_assoc, simulateQ_bind,
      mem_support_bind_iff] at hst
    obtain ⟨v, _, hv⟩ := hst
    have hFv : Fits P.w v.val := by unfold Fits at hFitS ⊢; have := v.isLt; omega
    simp only [hFv, ↓reduceIte] at hv
    obtain ⟨_, hEq0, hfin⟩ := hv
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEq0
    subst hEq0
    simp only [hT, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin
    exact ⟨v, hfin⟩
  refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_⟩
  · unfold supportAnsAt at ho
    rw [simulateQ_ramExec_rand' P.w maxTime c hp rfl hT hFitS, mem_support_bind_iff] at ho
    obtain ⟨v, _, hv⟩ := ho
    exact (hNext v).1 o hv
  · cases fuel with
    | zero => trivial
    | succ f =>
        refine ⟨by simp [hp], fun st hst => ?_⟩
        obtain ⟨v, rfl⟩ := hStep st hst
        exact (hNext v).2.1 f
  · cases fuel with
    | zero => trivial
    | succ f =>
        intro st hst
        obtain ⟨v, rfl⟩ := hStep st hst
        simp only [hp]
        exact (hNext v).2.2 f

theorem SafeFrom.of_query {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c : RAMCfg P.regs} {ptr len outR outLen : Fin P.regs}
    {q : (MPrimGA ℓ Pt + keyIndSpec S).Domain} {rem : List Bool}
    (hp : P.prog[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor P.w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits P.w (c.data.regs ptr + wordsFor P.w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hqBuf : match unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len) with
      | false :: _ => True
      | _ => c.data.regs len ≤ P.n_ki + 1 ∧
          ∃ kq : KeyIndQuery S,
            unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len) =
              true :: BitCodec.encode kq)
    (hAns : ∀ ans : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ :
        Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let ws := packBits P.w bits
      let c' : RAMCfg P.regs :=
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length,
            writeWords c.data.mem (c.data.regs outR) ws⟩
          time := c.time + 1 + wordsFor P.w (c.data.regs len) + ws.length
          queries := c.queries + 1
          touched := c.touched ∪
            Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor P.w (c.data.regs len)) ∪
            Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
      Fits P.w bits.length ∧ Fits P.w (c.data.regs outR + ws.length) ∧ c'.time ≤ maxTime ∧
      (if (unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
        wordsFor P.w (c.data.regs len) + ws.length ≤ W_rem ∧
        SafeFrom P ansB maxTime (W_rem - (wordsFor P.w (c.data.regs len) + ws.length)) c'
      else
        SafeFrom P ansB maxTime W_rem c')) :
    SafeFrom P ansB maxTime W_rem c := by
  let W := MPrimGA ℓ Pt + keyIndSpec S
  have hStep : ∀ st, st ∈ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) P.w RAMMacros.none maxTime P.prog c) →
      ∃ ans : { a : W.Range q // ShortAnsAt W ansB q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits P.w bits
        st = .next
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length,
              writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor P.w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor P.w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) } := by
    intro st hst
    unfold supportAnsAt ramStepWithin ramStep at hst
    simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind] at hst
    change st ∈ support ((Subtype.val <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt W ansB) (.inr q) :
        OracleComp (unifSpec + specAnsAt W ansB) { a : W.Range q // ShortAnsAt W ansB q a })) >>= _) at hst
    rw [map_eq_bind_pure_comp, bind_assoc] at hst
    simp only [Function.comp_apply, pure_bind, mem_support_bind_iff] at hst
    obtain ⟨ans, _, ha⟩ := hst
    obtain ⟨hF1, hF2, hT', _⟩ := hAns ans
    dsimp only at hF1 hF2 hT'
    simp only [hF1, hF2, and_self, ↓reduceIte] at ha
    obtain ⟨_, hEq0, hfin⟩ := ha
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEq0
    subst hEq0
    simp only [hT', ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin
    exact ⟨ans, hfin⟩
  refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_⟩
  · unfold supportAnsAt at ho
    rw [simulateQ_ramExec_query' P.w maxTime c hp hpre hFitsIn hDec
        (fun ans => ⟨(hAns ans).1, (hAns ans).2.1, (hAns ans).2.2.1⟩),
      mem_support_bind_iff] at ho
    obtain ⟨ans, _, ha⟩ := ho
    have hS := (hAns ans).2.2.2
    split_ifs at hS
    · exact hS.2.1 o ha
    · exact hS.1 o ha
  · cases fuel with
    | zero => trivial
    | succ f =>
        refine ⟨?_, fun st hst => ?_⟩
        · simp only [hp]; intro _; exact hqBuf
        · obtain ⟨ans, rfl⟩ := hStep st hst
          have hS := (hAns ans).2.2.2
          split_ifs at hS
          · exact hS.2.2.1 f
          · exact hS.2.1 f
  · cases fuel with
    | zero => trivial
    | succ f =>
        intro st hst
        obtain ⟨ans, rfl⟩ := hStep st hst
        simp only [hp]
        have hS := (hAns ans).2.2.2
        split_ifs at hS ⊢
        · have hSub : c.time + 1 + wordsFor P.w (c.data.regs len) +
              (packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))).length -
              c.time - 1 =
            wordsFor P.w (c.data.regs len) +
              (packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))).length := by
            omega
          rw [hSub]
          exact ⟨hS.1, hS.2.2.2 f⟩
        · exact hS.2.2 f

private theorem ramStepWithin_mem_support_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hNeFlt : st ≠ .fault)
    (hMem : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ ins, p[c.pc]? = some ins ∧
      c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime ∧
      st ∈ support (ramStep (spec := spec) w RAMMacros.none p c) := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | ins
  · simp [hp] at hMem; exact absurd hMem hNeFlt
  · simp only [hp] at hMem
    split_ifs at hMem with hpre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st0, hst0, hfin⟩ := hMem
      cases st0 with
      | fault => simp at hfin; exact absurd hfin hNeFlt
      | next c' =>
          dsimp only at hfin; split_ifs at hfin
          · simp only [support_pure, Set.mem_singleton_iff] at hfin; subst hfin
            exact ⟨ins, rfl, hpre, hst0⟩
          · simp at hfin; exact absurd hfin hNeFlt
      | halt out c' =>
          dsimp only at hfin; split_ifs at hfin
          · simp only [support_pure, Set.mem_singleton_iff] at hfin; subst hfin
            exact ⟨ins, rfl, hpre, hst0⟩
          · simp at hfin; exact absurd hfin hNeFlt
    · simp at hMem; exact absurd hMem hNeFlt

/-- Polymorphic query-counter bound from two complementary `CfgQueryBudget` certificates:
avoids `whnf` on concrete `spec`! -/
theorem queries_le_of_cfgBudget_sum {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {Inv : RAMCfg r → Prop} {p₁ p₂ : spec.Domain → Bool} {B₁ B₂ : RAMCfg r → ℕ}
    (hB1 : CfgQueryBudget spec w p maxTime p₁ Inv B₁)
    (hB2 : CfgQueryBudget spec w p maxTime p₂ Inv B₂)
    (hPart : ∀ q : spec.Domain, p₁ q = true ∨ p₂ q = true)
    (hHaltEq : ∀ {c c' : RAMCfg r}, c'.pc = c.pc → c'.data = c.data →
      B₁ c' = B₁ c ∧ B₂ c' = B₂ c) :
    ∀ (fuel : ℕ) {c c_end : RAMCfg r} {out : List Bool},
      Inv c →
      some (out, c_end) ∈
        support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.queries + B₁ c_end + B₂ c_end ≤ c.queries + B₁ c + B₂ c := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [ramRunWithin] at h
  | succ fuel ih =>
      intro c c_end out hInv hMem
      simp only [ramRunWithin, mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hRest⟩ := hMem
      cases st with
      | fault => simp at hRest
      | halt out' c' =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hRest
          obtain ⟨_, rfl⟩ := hRest
          obtain ⟨ins, hp, _, hst0⟩ := ramStepWithin_mem_support_iff (by simp) hst
          have hHaltPres : c_end.pc = c.pc ∧ c_end.data = c.data ∧ c_end.queries = c.queries := by
            unfold ramStep at hst0
            rw [hp] at hst0
            cases ins with
            | halt ptr len =>
                dsimp only at hst0; split_ifs at hst0
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hst0
                  obtain ⟨_, rfl⟩ := hst0; exact ⟨rfl, rfl, rfl⟩
                · simp at hst0
            | const _ _ | bin _ _ _ _ => dsimp only at hst0; split_ifs at hst0 <;> simp at hst0
            | copy _ _ | load _ _ | store _ _ | jump _ => simp at hst0
            | branch cnd _ => cases cnd <;> (dsimp only at hst0; split_ifs at hst0 <;> simp at hst0)
            | rand _ _ =>
                dsimp only at hst0; rw [mem_support_bind_iff] at hst0; obtain ⟨_, _, h1⟩ := hst0
                split_ifs at h1 <;> simp at h1
            | query ptr len _ _ =>
                dsimp only at hst0; split_ifs at hst0
                · cases hD : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => rw [hD] at hst0; simp at hst0
                  | some qr =>
                      rw [hD, mem_support_bind_iff] at hst0; obtain ⟨_, _, h1⟩ := hst0
                      split_ifs at h1 <;> simp at h1
                · simp at hst0
            | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hst0
          have ⟨hEq1, hEq2⟩ := hHaltEq hHaltPres.1 hHaltPres.2.1
          omega
      | next c' =>
          have hInv' := hB1.inv_next hInv hst
          have hIH := ih hInv' hRest
          have hMono1 := hB1.budget_mono hInv hst
          have hMono2 := hB2.budget_mono hInv hst
          obtain ⟨ins, hp, hpre, hst0⟩ := ramStepWithin_mem_support_iff (by simp) hst
          unfold ramStep at hst0
          rw [hp] at hst0
          cases ins with
          | query ptr len outR outLen =>
              have hQStep : c'.queries = c.queries + 1 ∧
                  Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) ∧
                  ∃ q rem, BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) := by
                dsimp only at hst0; split_ifs at hst0 with hFA
                · cases hD : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp [hD] at hst0
                  | some qr =>
                      rw [hD, mem_support_bind_iff] at hst0
                      obtain ⟨_, _, h1⟩ := hst0
                      split_ifs at h1
                      · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at h1
                        subst h1; rcases qr with ⟨q0, rem0⟩; exact ⟨rfl, hFA, q0, rem0, rfl⟩
                      · simp at h1
                · simp at hst0
              obtain ⟨hQEq, hFA, q, rem, hDec⟩ := hQStep
              rcases hPart q with hp1 | hp2
              · have hDec1 := (hB1.query_dec hInv hp hpre hFA hDec hp1).2 hst
                omega
              · have hDec2 := (hB2.query_dec hInv hp hpre hFA hDec hp2).2 hst
                omega
          | const _ _ | bin _ _ _ _ =>
              have hQEq : c'.queries = c.queries := by
                dsimp only at hst0; split_ifs at hst0
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst0
                  subst hst0; rfl
                · simp at hst0
              omega
          | copy _ _ | load _ _ | store _ _ | jump _ =>
              have hQEq : c'.queries = c.queries := by
                simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst0
                subst hst0; rfl
              omega
          | branch cnd _ =>
              have hQEq : c'.queries = c.queries := by
                cases cnd <;>
                  (dsimp only at hst0; split_ifs at hst0 <;>
                    (simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst0;
                     subst hst0; rfl))
              omega
          | rand _ _ =>
              have hQEq : c'.queries = c.queries := by
                dsimp only at hst0; rw [mem_support_bind_iff] at hst0
                obtain ⟨_, _, h1⟩ := hst0
                split_ifs at h1
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at h1
                  subst h1; rfl
                · simp at h1
              omega
          | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hst0
          | halt _ _ => dsimp only at hst0; split_ifs at hst0 <;> simp at hst0

theorem queries_le_of_capInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) :
    let W := MPrimGA ℓ Pt + keyIndSpec S
    ∀ (fuel : ℕ) {c c_end : RAMCfg P.regs} {out : List Bool},
      CapInv P c →
      some (out, c_end) ∈
        support (ramRunWithin (spec := W) P.w RAMMacros.none P.prog maxTime fuel c) →
      c_end.queries + cfgCapB P .tot c_end + cfgCapB P .mp c_end ≤
        c.queries + cfgCapB P .tot c + cfgCapB P .mp c := by
  refine queries_le_of_cfgBudget_sum
    (cfgQueryBudget_prog (S := S) (ℓ := ℓ) (Pt := Pt) P hw11 maxTime .tot)
    (cfgQueryBudget_prog (S := S) (ℓ := ℓ) (Pt := Pt) P hw11 maxTime .mp)
    (fun q => by rcases q with mp | kq <;> simp [FlatBank3AbortCore.fb3aCapPred])
    (fun {c c'} hpc hd => by simp [cfgCapB, hpc, hd])

/-- Non-emptiness of `ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)` under any `ansK ≥ 2`. -/
theorem shortAnsNonemptyAt_mprim_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ansK : KeyIndQuery S → ℕ} (hAnsK : ∀ kq, 2 ≤ ansK kq) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  rintro (mp | kq)
  · obtain ⟨a, ha⟩ := OracleComp.support_nonempty
      ((primImpl MP.P + SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam) mp)
    exact ⟨a, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp a).2
      (hMp mp a ha)⟩
  · refine ⟨.noneResp, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ)
      ansK kq .noneResp).2 ?_⟩
    rw [shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    exact h2 ▸ hAnsK kq

/-- Fixed short well-formed dummy answer on `BhGA S ℓ` (`≤ 2` encoded bits, satisfying `BhAnsWordWFSat`). -/
@[expose] def bhDfltWF (S : Setup) (ℓ : ℕ) : (gq : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range gq
  | .inl (.inl _) => KeyIndResponse.noneResp
  | .inl (.inr _) => none
  | .inr ⟨_, .inl (.inl (.inl (.inl _)))⟩ => none
  | .inr ⟨_, .inl (.inl (.inl (.inr _)))⟩ => none
  | .inr ⟨_, .inl (.inl (.inr _))⟩ => none
  | .inr ⟨_, .inl (.inr _)⟩ => none
  | .inr ⟨_, .inr _⟩ => none

theorem bhDfltWF_short_and_wf {S : Setup} {ℓ w : ℕ}
    {ansB : (BhGA S ℓ).Domain → ℕ} (hAns2 : ∀ gq, 2 ≤ ansB gq)
    (gq : (BhGA S ℓ).Domain) :
    ShortAnsAt (BhGA S ℓ) ansB gq (bhDfltWF S ℓ gq) ∧
    BhAnsWordWFSat w S ℓ gq (bhDfltWF S ℓ gq) := by
  let N := ansB gq
  have hN : 2 ≤ N := hAns2 gq
  have hSub : ShortAnsAt (BhGA S ℓ) (fun _ => N) gq (bhDfltWF S ℓ gq) →
      ShortAnsAt (BhGA S ℓ) ansB gq (bhDfltWF S ℓ gq) := id
  have hSumBh : (fun _ : (BhGA S ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (fun _ => N) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (x | x) | x <;> rfl
  have hSumSm : (fun _ : (CryptoVerification.E2E.Abstract.SessGA ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => N) (fun _ => N)) (fun _ => N)) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rcases gq with (kq | ctl) | ⟨i, (((sq1 | sq2) | sq3) | sq4) | sq5⟩
  · refine ⟨hSub ?_, trivial⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    dsimp [bhDfltWF]; omega
  · refine ⟨hSub ?_, fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  all_goals
    refine ⟨hSub ?_, by first | trivial | (intro _ _ _ h; cases h) | (intro _ h; cases h)⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm]
    simp only [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff,
      bhDfltWF, encode_option_none_len]
    omega

/-- Convert `SafeFrom` at `ramLoad ... ()` into all 3 `RAMPhase*` certificates for
`KeyIndMPrimRAMWithinWords` / `KeyIndMPrimRAMWithin`! -/
theorem safeFrom_to_phase_certs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ansK : KeyIndQuery S → ℕ} (hAns2 : ∀ kq, 2 ≤ ansK kq)
    {maxTime Q W_mp : ℕ} (hw11 : 11 ≤ P.w)
    (hQ : P.q_tot_cap + P.c_R1_cap + P.c_R2_cap ≤ Q)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hSafe : SafeFrom (Pt := Pt) P (ansBudgetSum (mprimAnsBudget ℓ) ansK) maxTime W_mp c₀) :
    let W := MPrimGA ℓ Pt + keyIndSpec S
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    RAMPhaseHaltsStepAt W P.w P.prog maxTime Q (4 * bankSz P.w) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W P.w
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      P.prog maxTime ansB (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W P.w P.prog maxTime W_mp ansB
      (RAMSnapshot.empty P.regs) (BitCodec.encode ()) := by
  intro W ansB
  have hc0Eq : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀
    exact ⟨rfl, rfl, rfl⟩
  have hCapInv₀ : CapInv P c₀ := by
    have h0 : c₀.pc < 19 := by rw [hc0Eq.1]; decide
    unfold CapInv; simp only [h0, ↓reduceIte]; rw [hc0Eq.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; omega)
  have hHalts : ramRunHaltsAt W P.w P.prog maxTime Q (4 * bankSz P.w) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      maxTime c₀ := by
    refine Computational.Proofs.WordRAM.Link.TransducerLink1.np_ramRunHaltsAt_iff.2
      (ramRunHaltsAt_of_supportAnsAt W
        (shortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr hAns2)
        (memOK := fun touched => ∀ a ∈ touched, a < 4 * bankSz P.w)
        (fun hs hm a ha => hm a (hs ha))
        fun o ho => ?_)
    have hoEx : o ∈ supportAnsAt (spec := W) ansB (ramExec (spec := W) P.w P.prog maxTime c₀) := by
      unfold ramExec; rwa [hc0Eq.2.1, Nat.sub_zero]
    obtain ⟨out, c_end, rfl, htEnd, hMemEnd, hOutLen1⟩ := hSafe.1 _ hoEx
    have hQLe := queries_le_of_capInv (S := S) (ℓ := ℓ) (Pt := Pt) P hw11 maxTime maxTime
      hCapInv₀ (supportAnsAt_subset_support ansB _ ho)
    have hCfg0 : cfgCapB P .tot c₀ = P.q_tot_cap ∧
        cfgCapB P .mp c₀ = P.c_R1_cap + P.c_R2_cap := by
      have h0 : c₀.pc < 19 := by rw [hc0Eq.1]; decide
      simp [cfgCapB, h0, FlatBank3AbortCaps.capInit]
    have hCardLe : c_end.touched.card ≤ 4 * bankSz P.w := by
      have hSub : c_end.touched ⊆ Finset.range (4 * bankSz P.w) :=
        fun a ha => Finset.mem_range.2 (hMemEnd a ha)
      simpa using Finset.card_le_card hSub
    have hDecOut : ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) := by
      rcases out with _ | ⟨b, _ | _⟩
      · simp at hOutLen1
      · exact ⟨b, [], rfl⟩
      · simp at hOutLen1
    exact ⟨out, c_end, rfl, htEnd, by omega, hCardLe, hDecOut, hMemEnd⟩
  refine ⟨⟨c₀, hLoad₀, hHalts⟩, fun c' hL' => ?_, fun c' hL' => ?_⟩
  · rw [hLoad₀] at hL'; injection hL' with hEq; subst hEq; exact hSafe.2.1 maxTime
  · rw [hLoad₀] at hL'; injection hL' with hEq; subst hEq; exact hSafe.2.2 maxTime

/-- 6-tuple of `R₂` in-RAM query caps `(c_r2_mp, q_ro, q_send, q_recv, q_on, q_tot)`. -/
abbrev SixCaps := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Pure transition of `SixCaps` matching `relocR2QueryCode` + `kiCapHubCore` 1-for-1. -/
@[expose] def stepSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) (caps : SixCaps) : (MPrimGA ℓ Pt + keyIndSpec S).Domain → Option SixCaps
  | .inl _ =>
      if caps.1 = 0 then none
      else some (caps.1 - 1, caps.2)
  | .inr kq =>
      let (c_mp, q_ro, q_send, q_recv, q_on, q_tot) := caps
      if n_ki < (BitCodec.encode kq).length then none
      else if q_tot = 0 then none
      else if kiSubCls kq = 2 then
        if q_ro = 0 then none
        else some (c_mp, q_ro - 1, q_send, q_recv, q_on, q_tot - 1)
      else
        if q_on = 0 then none
        else if kiSubCls kq = 0 then
          if q_send = 0 then none
          else some (c_mp, q_ro, q_send - 1, q_recv, q_on - 1, q_tot - 1)
        else if kiSubCls kq = 1 then
          if q_recv = 0 then none
          else some (c_mp, q_ro, q_send, q_recv - 1, q_on - 1, q_tot - 1)
        else
          some (c_mp, q_ro, q_send, q_recv, q_on - 1, q_tot - 1)

/-- Short-circuiting runner over `unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB`. -/
@[expose] def runRestrictedSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (mx : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α) :
    SixCaps → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (Option (α × SixCaps)) :=
  OracleComp.construct
    (C := fun _ => SixCaps →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (Option (α × SixCaps)))
    (fun x caps => pure (some (x, caps)))
    (fun t _ rec caps =>
      match t with
      | .inl u =>
          (OracleSpec.query
            (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (.inl u) :
            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (Fin (u + 1))) >>= fun v => rec v caps
      | .inr q =>
          match stepSixCaps n_ki caps q with
          | none => pure none
          | some caps' =>
              (OracleSpec.query
                (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (.inr q) :
                OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                  { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
                    ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= fun a => rec a caps')
    mx

@[simp] theorem runRestrictedSixCaps_pure {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (x : α) (caps : SixCaps) :
    runRestrictedSixCaps n_ki (pure x :
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α) caps =
      pure (some (x, caps)) := rfl

theorem runRestrictedSixCaps_query_inl {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (u : ℕ)
    (k : Fin (u + 1) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki
      ((OracleSpec.query
          (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl u) :
          OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (Fin (u + 1))) >>= k) caps =
      ((OracleSpec.query
          (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl u) :
          OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (Fin (u + 1))) >>= fun v =>
        runRestrictedSixCaps n_ki (k v) caps) := rfl

theorem runRestrictedSixCaps_query_inr {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain)
    (k : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki
      ((OracleSpec.query
          (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr q) :
          OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
              ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= k) caps =
      match stepSixCaps n_ki caps q with
      | none => pure none
      | some caps' =>
          (OracleSpec.query
              (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (.inr q) :
              OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
                  ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= fun a =>
            runRestrictedSixCaps n_ki (k a) caps' := rfl

theorem runRestrictedSixCaps_bind {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α β : Type}
    (mx : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (f : α → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) β)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki (mx >>= f) caps =
      (runRestrictedSixCaps n_ki mx caps >>= fun o =>
        match o with
        | none => pure none
        | some (x, caps') => runRestrictedSixCaps n_ki (f x) caps') := by
  induction mx using OracleComp.inductionOn generalizing caps with
  | pure x => simp
  | query_bind t k ih =>
      rcases t with u | q
      · rw [bind_assoc, runRestrictedSixCaps_query_inl, runRestrictedSixCaps_query_inl, bind_assoc]
        exact congrArg _ (funext fun v => ih v caps)
      · rw [bind_assoc, runRestrictedSixCaps_query_inr, runRestrictedSixCaps_query_inr]
        cases stepSixCaps n_ki caps q with
        | none => simp
        | some caps' =>
            rw [bind_assoc]
            exact congrArg _ (funext fun a => ih a caps')

theorem runRestrictedSixCaps_map {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α β : Type}
    (g : α → β)
    (mx : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki (g <$> mx) caps =
      Option.map (fun p => (g p.1, p.2)) <$> runRestrictedSixCaps n_ki mx caps := by
  rw [map_eq_bind_pure_comp, runRestrictedSixCaps_bind, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
  cases o <;> simp

/-- Pure transition of `BhGA` remaining counts `(fuel_bh, c0, c1)` matching `fbKindGuardCode` 1-for-1. -/
@[expose] def stepBhCounts {S : Setup} {ℓ : ℕ}
    (fuel_bh c0 c1 : ℕ) (gq : (BhGA S ℓ).Domain) : Option (ℕ × ℕ × ℕ) :=
  if fuel_bh = 0 then none
  else if bhQueryKind gq = 1 then
    if c1 = 0 then none else some (fuel_bh - 1, c0, c1 - 1)
  else
    if c0 = 0 then none else some (fuel_bh - 1, c0 - 1, c1)

theorem stepBhCounts_some_iff {S : Setup} {ℓ : ℕ}
    {fuel_bh c0 c1 fuel' c0' c1' : ℕ} {gq : (BhGA S ℓ).Domain}
    (h : stepBhCounts fuel_bh c0 c1 gq = some (fuel', c0', c1')) :
    fuel_bh = fuel' + 1 ∧
    (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
    c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
    c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
  unfold stepBhCounts at h
  by_cases hf : fuel_bh = 0
  · simp [hf] at h
  · by_cases hk : bhQueryKind gq = 1
    · by_cases hc1 : c1 = 0
      · simp [hf, hk, hc1] at h
      · simp only [hf, hk, hc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by omega, by simp [hk]; omega, by simp [hk], by simp [hk]⟩
    · by_cases hc0 : c0 = 0
      · simp [hf, hk, hc0] at h
      · simp only [hf, hk, hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by omega, by simp [hk]; omega, by simp [hk], by simp [hk]⟩

end SafeAndCaps

/-! ## §3. `FB3ASysInv` & Deterministic Glue Segment Lemmas for `FB3AParams` -/

section GlueSegments

/-- Global invariant registers preserved across ALL phases (`A`, `R₁`, `R₂`) and ALL glue segments. -/
@[expose] def FB3ASysInv (P : FB3AParams) (d : RAMData P.regs) : Prop :=
  d.regs regZero = 0 ∧
  d.regs regOne = 1 ∧
  d.regs regW = P.w ∧
  d.regs regBankSz = bankSz P.w ∧
  d.regs (sBank fb3aJ0) = bankSz P.w ∧
  d.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)

theorem FB3ASysInv.set_of_not_sys {P : FB3AParams} {d : RAMData P.regs}
    (h : FB3ASysInv P d) (rg : Fin P.regs) (v : ℕ)
    (hZ : (regZero : Fin P.regs) ≠ rg) (h1 : (regOne : Fin P.regs) ≠ rg)
    (hW : (regW : Fin P.regs) ≠ rg) (hBS : (regBankSz : Fin P.regs) ≠ rg)
    (hSB : (sBank fb3aJ0 : Fin P.regs) ≠ rg) (hM : (fbMaxKiLen : Fin P.regs) ≠ rg) :
    FB3ASysInv P (d.set rg v) :=
  ⟨(Function.update_of_ne hZ _ _).trans h.1,
   (Function.update_of_ne h1 _ _).trans h.2.1,
   (Function.update_of_ne hW _ _).trans h.2.2.1,
   (Function.update_of_ne hBS _ _).trans h.2.2.2.1,
   (Function.update_of_ne hSB _ _).trans h.2.2.2.2.1,
   (Function.update_of_ne hM _ _).trans h.2.2.2.2.2⟩

theorem FB3ASysInv.of_eq {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁)
    (hZ : d₂.regs regZero = d₁.regs regZero) (h1 : d₂.regs regOne = d₁.regs regOne)
    (hW : d₂.regs regW = d₁.regs regW) (hBS : d₂.regs regBankSz = d₁.regs regBankSz)
    (hSB : d₂.regs (sBank fb3aJ0) = d₁.regs (sBank fb3aJ0))
    (hM : d₂.regs fbMaxKiLen = d₁.regs fbMaxKiLen) :
    FB3ASysInv P d₂ :=
  ⟨hZ.trans h.1, h1.trans h.2.1, hW.trans h.2.2.1, hBS.trans h.2.2.2.1,
   hSB.trans h.2.2.2.2.1, hM.trans h.2.2.2.2.2⟩

private def fb3aSysRegs {r_A : ℕ} : List (Fin (linkRegs rChain r_A)) :=
  [regZero, regOne, regW, regBankSz, sBank fb3aJ0, fbMaxKiLen]

private theorem FB3ASysInv.of_frame {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁) {ws : List (Fin P.regs)}
    (hFr : ∀ rg : Fin P.regs, rg ∉ ws → d₂.regs rg = d₁.regs rg)
    (hDisj : ∀ v ∈ (fb3aSysRegs (r_A := P.r_A)).map Fin.val, v ∉ ws.map Fin.val) :
    FB3ASysInv P d₂ := by
  have go : ∀ rg ∈ fb3aSysRegs (r_A := P.r_A), d₂.regs rg = d₁.regs rg := fun rg hrg =>
    hFr rg (reg_not_mem_of_val (hDisj rg.val (List.mem_map.2 ⟨rg, hrg, rfl⟩)))
  exact h.of_eq (go _ (by simp [fb3aSysRegs])) (go _ (by simp [fb3aSysRegs]))
    (go _ (by simp [fb3aSysRegs])) (go _ (by simp [fb3aSysRegs]))
    (go _ (by simp [fb3aSysRegs])) (go _ (by simp [fb3aSysRegs]))

private theorem FB3ASysInv.set_of_val {P : FB3AParams} {d : RAMData P.regs}
    (h : FB3ASysInv P d) (rg : Fin P.regs) (v : ℕ)
    (hOk : ∀ u ∈ (fb3aSysRegs (r_A := P.r_A)).map Fin.val, u ≠ rg.val) :
    FB3ASysInv P (d.set rg v) :=
  h.of_frame (ws := [rg]) (fun r hr => by
    simp only [List.mem_singleton] at hr; simp [RAMData.set, Function.update_of_ne hr])
    (fun u hu => by simp only [List.map_cons, List.map_nil, List.mem_singleton]; exact hOk u hu)

local macro "fb3a_reg_val" : tactic =>
  `(tactic| (
    simp only [fb3aSysRegs, List.map_cons, List.map_nil, writtenRegs, instrWrittenRegs,
      List.append_nil, List.cons_append, List.nil_append,
      regZero, regOne, regW, regBank, regBankSz, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regStage, regPaused,
      sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, regHubCaller,
      regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, sysReg, fR, Fin.val_mk]
    decide))

private theorem sBank0_val {r_A : ℕ} : (sBank (r_A := r_A) fb3aJ0).val = 46 := rfl
private theorem sFuel10_val {r_A : ℕ} : (sFuel1 (r_A := r_A) fb3aJ0).val = 38 := rfl
private theorem sSaveOut0_val {r_A : ℕ} : (sSaveOut (r_A := r_A) fb3aJ0).val = 41 := rfl
private theorem sSaveRet0_val {r_A : ℕ} : (sSaveRet (r_A := r_A) fb3aJ0).val = 42 := rfl
private theorem sSavePh0_val {r_A : ℕ} : (sSavePh (r_A := r_A) fb3aJ0).val = 43 := rfl
private theorem sSaveQLen0_val {r_A : ℕ} : (sSaveQLen (r_A := r_A) fb3aJ0).val = 44 := rfl
private theorem regHubCaller_val {r_A : ℕ} : (regHubCaller (r_A := r_A) hrChain).val = 22 := rfl
private theorem regAdvSaveOut_val {r_A : ℕ} : (regAdvSaveOut (r_A := r_A)).val = 25 := rfl
private theorem regAdvSaveRet_val {r_A : ℕ} : (regAdvSaveRet (r_A := r_A)).val = 26 := rfl
private theorem regAdvSaveQLen_val {r_A : ℕ} : (regAdvSaveQLen (r_A := r_A)).val = 27 := rfl
private theorem fbMaxKiLen_val {r_A : ℕ} : (fbMaxKiLen (r_A := r_A)).val = 62 := rfl
private theorem fbCapR1Mp_val {r_A : ℕ} : (fbCapR1Mp (r_A := r_A)).val = 63 := rfl
private theorem fbCapR2Mp_val {r_A : ℕ} : (fbCapR2Mp (r_A := r_A)).val = 64 := rfl
private theorem fbCapRo_val {r_A : ℕ} : (fbCapRo (r_A := r_A)).val = 65 := rfl
private theorem fbCapSend_val {r_A : ℕ} : (fbCapSend (r_A := r_A)).val = 66 := rfl
private theorem fbCapRecv_val {r_A : ℕ} : (fbCapRecv (r_A := r_A)).val = 67 := rfl
private theorem fbCapOn_val {r_A : ℕ} : (fbCapOn (r_A := r_A)).val = 68 := rfl
private theorem fbCapTot_val {r_A : ℕ} : (fbCapTot (r_A := r_A)).val = 69 := rfl
private theorem fbBhTot_val {r_A : ℕ} : (fbBhTot (r_A := r_A)).val = 70 := rfl
private theorem fbKindCnt0_val {r_A : ℕ} : (fbKindCnt0 (r_A := r_A)).val = 71 := rfl
private theorem fbKindCnt1_val {r_A : ℕ} : (fbKindCnt1 (r_A := r_A)).val = 72 := rfl

local macro "fb3a_eval_regs" : tactic =>
  `(tactic| simp only [List.cons_append, List.nil_append, straightCfgRun, straightCfgStep,
    RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, fR_val, sBank0_val, sFuel10_val,
    sSaveOut0_val, sSaveRet0_val, sSaveQLen0_val, sSavePh0_val, regHubCaller_val,
    regAdvSaveOut_val, regAdvSaveRet_val, regAdvSaveQLen_val, fbMaxKiLen_val, fbCapR1Mp_val,
    fbCapR2Mp_val, fbCapRo_val, fbCapSend_val, fbCapRecv_val, fbCapOn_val, fbCapTot_val,
    fbBhTot_val, fbKindCnt0_val, fbKindCnt1_val, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])

/-- Bundled `straightCfgRun` execution summary for straight-line non-storing segments. -/
private theorem straightSeg_noStore {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (c s : RAMCfg r)
    (n : ℕ) (hProg : ProgAt p basePC seg) (hpc : c.pc = basePC) (hTime : c.time + n ≤ maxTime)
    (hOK : straightRunOK w seg c)
    (hStr : seg.all instrStraightTag = true)
    (hNoSt : seg.all instrNoStore = true)
    (hs : s = straightCfgRun seg c := by rfl)
    (hLen : seg.length = n := by rfl) :
    DetNonQuery w p maxTime c s ∧
    s.pc = basePC + n ∧ s.time = c.time + n ∧
    s.data.mem = c.data.mem ∧ s.queries = c.queries ∧
    (∀ rg : Fin r, rg ∉ writtenRegs seg → s.data.regs rg = c.data.regs rg) := by
  subst hs; subst hLen
  exact ⟨straightCfgRun_dnq seg c hProg hpc hTime hOK,
    by rw [straightCfgRun_pc seg c hStr, hpc],
    straightCfgRun_time seg c hStr,
    straightCfgRun_mem seg c hNoSt,
    straightCfgRun_queries seg c,
    fun rg h => straightCfgRun_reg_frame seg c rg h⟩

/-- Bundled `straightCfgRun` execution summary for pure register-only straight-line segments. -/
private theorem straightSeg_pure {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (c s : RAMCfg r)
    (n : ℕ) (hProg : ProgAt p basePC seg) (hpc : c.pc = basePC) (hTime : c.time + n ≤ maxTime)
    (hOK : straightRunOK w seg c)
    (hStr : seg.all instrStraightTag = true)
    (hNoM : seg.all instrNoMemOp = true)
    (hs : s = straightCfgRun seg c := by rfl)
    (hLen : seg.length = n := by rfl) :
    DetNonQuery w p maxTime c s ∧
    s.pc = basePC + n ∧ s.time = c.time + n ∧
    s.data.mem = c.data.mem ∧ s.queries = c.queries ∧ s.touched = c.touched ∧
    (∀ rg : Fin r, rg ∉ writtenRegs seg → s.data.regs rg = c.data.regs rg) := by
  subst hs; subst hLen
  exact ⟨straightCfgRun_dnq seg c hProg hpc hTime hOK,
    by rw [straightCfgRun_pc seg c hStr, hpc],
    straightCfgRun_time seg c hStr,
    straightCfgRun_mem seg c (List.all_eq_true.2 fun i hi => by
      have h := List.all_eq_true.1 hNoM i hi; cases i <;> simp_all [instrNoMemOp, instrNoStore]),
    straightCfgRun_queries seg c,
    straightCfgRun_touched seg c hNoM,
    fun rg h => straightCfgRun_reg_frame seg c rg h⟩

/-- Shared 1-bit `.halt rPtr regOne` safety + `ramExec` lemma (`abortSeg` and `finalHaltSeg`). -/
private theorem SafeFrom.of_halt1 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {maxTime W_rem : ℕ} (c : RAMCfg P.regs) (rPtr : Fin P.regs) (b : Bool)
    (hp : P.prog[c.pc]? = some (.halt rPtr regOne))
    (h1 : c.data.regs regOne = 1)
    (hPtrLt : c.data.regs rPtr < 4 * bankSz P.w)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs rPtr) 1 = [b])
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz P.w)
    (hTime : c.time + 2 ≤ maxTime) :
    let W := MPrimGA ℓ Pt + keyIndSpec S
    SafeFrom P ansB maxTime W_rem c ∧
    ∃ c_end : RAMCfg P.regs,
      ramExec (spec := W) P.w P.prog maxTime c = pure (some ([b], c_end)) := by
  intro W
  have hwLo := G.hw_lo; have hPow := G.pow_eq
  have hw1 : wordsFor P.w 1 = 1 := by
    simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact Nat.div_self (by omega)
  have hFitH : Fits P.w (c.data.regs rPtr + 1) := by unfold Fits; omega
  let c_end : RAMCfg P.regs :=
    ⟨c.pc, c.data, c.time + 1 + 1, c.queries, c.touched ∪ Finset.Ico (c.data.regs rPtr) (c.data.regs rPtr + 1)⟩
  have hSW : ∀ {ι' : Type} {sp : OracleSpec ι'} [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)],
      ramStepWithin (spec := sp) P.w RAMMacros.none maxTime P.prog c = pure (.halt [b] c_end) := by
    intro ι' sp _ _
    have hpre : c.time + ramInstrPreCost P.w RAMMacros.none (.halt rPtr regOne) c.data.regs ≤ maxTime := by
      simp only [ramInstrPreCost, h1, hw1]; omega
    unfold ramStepWithin ramStep; rw [hp]
    simp only [hpre, h1, hw1, hFitH, hUnp, show c.time + 1 + 1 ≤ maxTime by omega, ↓reduceIte, pure_bind, c_end]
  have hEx : ramExec (spec := W) P.w P.prog maxTime c = pure (some ([b], c_end)) := by
    rw [ramExec_step P.w P.prog maxTime c (by omega), hSW (sp := W), pure_bind]
  refine ⟨⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_⟩, c_end, hEx⟩
  · rw [hEx] at ho; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    refine ⟨[b], c_end, ho, by dsimp [c_end]; omega, fun a ha => ?_, rfl⟩
    simp only [c_end, Finset.mem_union, Finset.mem_Ico] at ha
    rcases ha with ha0 | ⟨_, ha1⟩; exact hTouched a ha0; omega
  · cases fuel with
    | zero => trivial
    | succ _ => exact ⟨by rw [hp]; trivial, fun st hst => by
        rw [hSW] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial⟩
  · cases fuel with
    | zero => trivial
    | succ _ => intro st hst; rw [hSW] at hst
                simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial

/-- `abortSeg` (`PC 19..21`) halts cleanly in `4` time units outputting `[false]`. -/
theorem abortSeg_safe_and_exec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {maxTime W_rem : ℕ} (c : RAMCfg P.regs)
    (hpc : c.pc = P.abortPC)
    (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz P.w)
    (hTime : c.time + 4 ≤ maxTime) :
    let W := MPrimGA ℓ Pt + keyIndSpec S
    SafeFrom P ansB maxTime W_rem c ∧
    ∃ c_end : RAMCfg P.regs,
      ramExec (spec := W) P.w P.prog maxTime c = pure (some ([false], c_end)) := by
  have hPow := G.pow_eq; have hSlotFit := G.hSlot_fit; have hSlotLo := G.hSlot_lo; have hwLo := G.hw_lo
  have hAbLt4 : fb3aAbortSlot P.w P.slotWords < 4 * bankSz P.w := by unfold fb3aAbortSlot fb3aSlot; omega
  obtain ⟨_, hAbP, _⟩ := P.prog_segments
  let c₁ : RAMCfg P.regs := ⟨P.abortPC + 1, c.data.set regAPtr (fb3aAbortSlot P.w P.slotWords), c.time + 1, c.queries, c.touched⟩
  have s0 : DetNonQuery P.w P.prog maxTime c c₁ := by
    simpa [c₁, hpc] using dnq_const c (by rw [hpc]; simpa [FB3AParams.abortSeg, FB3AParams.abortPC] using hAbP 0 (by simp))
      (by unfold Fits; omega) (by omega)
  let c₂ : RAMCfg P.regs :=
    ⟨P.abortPC + 2, ⟨c₁.data.regs, Function.update c₁.data.mem (fb3aAbortSlot P.w P.slotWords) 0⟩,
      c₁.time + 1, c₁.queries, insert (fb3aAbortSlot P.w P.slotWords) c₁.touched⟩
  have s1 : DetNonQuery P.w P.prog maxTime c₁ c₂ :=
    dnq_store c₁ (by simpa [FB3AParams.abortSeg, FB3AParams.abortPC] using hAbP 1 (by simp))
      (by dsimp [c₁]; fb3a_eval_regs) (by dsimp [c₁]; fb3a_eval_regs; exact hZ) (by dsimp [c₁]; omega)
  have hUnp : unpackWords P.w c₂.data.mem (c₂.data.regs regAPtr) 1 = [false] := by
    have hAP : c₂.data.regs regAPtr = fb3aAbortSlot P.w P.slotWords := by dsimp [c₂, c₁]; fb3a_eval_regs
    rw [hAP]
    apply List.ext_getElem (by rw [unpackWords_length (by omega)]; rfl)
    intro i hi1 _; have hi0 : i = 0 := by rw [unpackWords_length (by omega)] at hi1; omega
    subst hi0; rw [unpackWords_getElem (by omega) _ _ 1 0 (by omega)]; simp [c₂]
  obtain ⟨hSafe2, c_end, hEx2⟩ := SafeFrom.of_halt1 P G ansB (maxTime := maxTime) (W_rem := W_rem) c₂ regAPtr false
    (by simpa [c₂, FB3AParams.abortSeg, FB3AParams.abortPC] using hAbP 2 (by simp))
    (by dsimp [c₂, c₁]; fb3a_eval_regs; exact h1)
    (by dsimp [c₂, c₁]; fb3a_eval_regs; exact hAbLt4) hUnp
    (fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h0; exact hAbLt4; exact hTouched a h0)
    (by dsimp [c₂, c₁]; omega)
  exact ⟨SafeFrom.of_detNonQuery (s0.trans s1) hSafe2, c_end, (s0.trans s1).ramExec_eq.trans hEx2⟩

/-- `finalHaltSeg` (`finalHaltPC..+1`) halts cleanly in `≤ 5` time units outputting `[b_res]` with
`decodeOrDefault false [b_res] = decodeOrDefault false outBits`. -/
theorem finalHaltSeg_safe_and_exec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {maxTime W_rem : ℕ} (c : RAMCfg P.regs) (outBits : List Bool)
    (hpc : c.pc = P.finalHaltPC)
    (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1)
    (hOutEq : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = outBits)
    (hOutLt : c.data.regs regOutPtr < 4 * bankSz P.w)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz P.w)
    (hTime : c.time + 5 ≤ maxTime) :
    let W := MPrimGA ℓ Pt + keyIndSpec S
    SafeFrom P ansB maxTime W_rem c ∧
    ∃ (b_res : Bool) (c_end : RAMCfg P.regs),
      ramExec (spec := W) P.w P.prog maxTime c = pure (some ([b_res], c_end)) ∧
      decodeOrDefault false [b_res] = decodeOrDefault false outBits := by
  have hwLo := G.hw_lo
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  have hp0 : P.prog[P.finalHaltPC]? = some (.branch (.eq regOutLen regZero) P.abortPC) := by
    simpa [FB3AParams.finalHaltSeg] using hFinP 0 (by simp)
  have hLenEq : outBits.length = c.data.regs regOutLen := by rw [← hOutEq, unpackWords_length (by omega)]
  rcases outBits with _ | ⟨b0, rem⟩
  · let c₁ : RAMCfg P.regs := ⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩
    have s0 : DetNonQuery P.w P.prog maxTime c c₁ := by
      simpa [c₁, hpc] using dnq_branch_eq_true c (by rw [hpc]; exact hp0) (by rw [show c.data.regs regOutLen = 0 by simpa using hLenEq.symm, hZ]) (by omega)
    obtain ⟨hSafeAb, c_end, hExAb⟩ := abortSeg_safe_and_exec P G ansB c₁ rfl hZ h1 hTouched (by dsimp [c₁]; omega)
    exact ⟨SafeFrom.of_detNonQuery s0 hSafeAb, false, c_end, s0.ramExec_eq.trans hExAb, rfl⟩
  · let c₁ : RAMCfg P.regs := ⟨P.finalHaltPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
    have s0 : DetNonQuery P.w P.prog maxTime c c₁ := by
      simpa [c₁, hpc] using dnq_branch_eq_false c (by rw [hpc]; exact hp0) (by rw [hZ]; simp at hLenEq; omega) (by omega)
    have hUnp1 : unpackWords P.w c.data.mem (c.data.regs regOutPtr) 1 = [b0] := by
      apply List.ext_getElem (by rw [unpackWords_length (by omega)]; rfl)
      intro i hi1 _; have hi0 : i = 0 := by rw [unpackWords_length (by omega)] at hi1; omega
      subst hi0
      have h0 := unpackWords_getElem (w := P.w) (by omega) c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) 0 (by simp at hLenEq; omega)
      rw [unpackWords_getElem (by omega) _ _ 1 0 (by omega), ← h0]; simp [hOutEq]
    obtain ⟨hSafe1, c_end, hEx1⟩ := SafeFrom.of_halt1 P G ansB (maxTime := maxTime) (W_rem := W_rem) c₁ regOutPtr b0
      (by simpa [c₁, FB3AParams.finalHaltSeg] using hFinP 1 (by simp)) h1 hOutLt hUnp1 hTouched (by dsimp [c₁]; omega)
    exact ⟨SafeFrom.of_detNonQuery s0 hSafe1, b0, c_end, s0.ramExec_eq.trans hEx1, rfl⟩

/-- 19-step deterministic execution of `bootSeg` (`PC 0..18 → r2InitPC`), using bulk
`constInstrs_dnq` + `applyConsts_getElem_of_nodup` (`0` nested `RAMData.set` blowup). -/
theorem bootSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c₀ : RAMCfg P.regs)
    (hLoad : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hTime : 19 ≤ maxTime) :
    ∃ c_boot : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c₀ c_boot ∧
      c_boot.pc = P.r2InitPC ∧
      c_boot.time = 19 ∧
      c_boot.queries = 0 ∧
      c_boot.touched = {0} ∧
      c_boot.data.mem = (fun _ => 0) ∧
      FB3ASysInv P c_boot.data ∧
      RAMDataFits P.w c_boot.data ∧
      c_boot.data.regs regBank = 2 * bankSz P.w ∧
      c_boot.data.regs (sFuel1 fb3aJ0) = min P.qFuel1 (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapR1Mp = min P.c_R1_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapR2Mp = min P.c_R2_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapRo = min P.q_ro_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapSend = min P.q_send_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapRecv = min P.q_recv_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapOn = min P.q_on_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbCapTot = min P.q_tot_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbBhTot = min P.qTot_bh_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbKindCnt0 = min P.cnt0_cap (2 ^ P.w - 1) ∧
      c_boot.data.regs fbKindCnt1 = min P.cnt1_cap (2 ^ P.w - 1) ∧
      (∀ i : Fin P.R₂.r, c_boot.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = 0) ∧
      (∀ i : Fin P.R₁.r, c_boot.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = 0) ∧
      (∀ j : Fin P.r_A, c_boot.data.regs (fA j) = 0) := by
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hUnitEnc : (BitCodec.encode ()).length = 0 ∧ packBits P.w (BitCodec.encode ()) = [] :=
    ⟨rfl, by simp [BitCodec.encode, packBits_nil]⟩
  unfold ramLoad at hLoad
  rw [hUnitEnc.1, hUnitEnc.2] at hLoad
  dsimp only [List.length_nil, Nat.zero_add] at hLoad
  split_ifs at hLoad with hF0
  injection hLoad with hc0_eq
  have hc0_pc : c₀.pc = 0 := by rw [← hc0_eq]
  have hc0_t : c₀.time = 0 := by rw [← hc0_eq]
  have hc0_q : c₀.queries = 0 := by rw [← hc0_eq]
  have hc0_regs : c₀.data.regs = (fun _ => 0) := by rw [← hc0_eq]; rfl
  have hc0_mem : c₀.data.mem = (fun _ => 0) := by
    rw [← hc0_eq]; funext a; dsimp only [writeWords]
    split_ifs with ha
    · have ha0 : a = 0 := by simp at ha; omega
      subst ha0; rfl
    · rfl
  have hc0_tc : c₀.touched = {0} := by
    rw [← hc0_eq]; dsimp only [RAMSnapshot.empty]; ext x; simp
  have hFits0 : RAMDataFits P.w c₀.data :=
    ⟨fun _ => by rw [hc0_regs]; exact Nat.two_pow_pos P.w,
     fun _ => by rw [hc0_mem]; exact Nat.two_pow_pos P.w⟩
  let m := 2 ^ P.w - 1
  let pairs : List (Fin P.regs × ℕ) :=
    [(regZero, 0), (regOne, 1), (regW, P.w), (regBank, 2 * bankSz P.w),
     (regBankSz, bankSz P.w), (sBank fb3aJ0, bankSz P.w), (sFuel1 fb3aJ0, min P.qFuel1 m),
     (fbMaxKiLen, min (P.n_ki + 1) m), (fbCapR1Mp, min P.c_R1_cap m),
     (fbCapR2Mp, min P.c_R2_cap m), (fbCapRo, min P.q_ro_cap m),
     (fbCapSend, min P.q_send_cap m), (fbCapRecv, min P.q_recv_cap m),
     (fbCapOn, min P.q_on_cap m), (fbCapTot, min P.q_tot_cap m),
     (fbBhTot, min P.qTot_bh_cap m), (fbKindCnt0, min P.cnt0_cap m),
     (fbKindCnt1, min P.cnt1_cap m)]
  obtain ⟨hBootP, _⟩ := P.prog_segments
  have hBootEq : P.bootSeg = constInstrs pairs ++ [.jump P.r2InitPC] := rfl
  rw [hBootEq] at hBootP
  obtain ⟨hConstP, hJmpP⟩ := ProgAt.split_append hBootP
  have h2pow : P.w < 2 ^ P.w := @Nat.lt_two_pow_self P.w
  have hFitsP : ∀ kv ∈ pairs, Fits P.w kv.2 := by
    intro kv hkv
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Fits; omega)
  have dConst := constInstrs_dnq (maxTime := maxTime) pairs c₀ hConstP hc0_pc hFitsP
    (by simp [pairs, hc0_t]; omega)
  let c18 : RAMCfg P.regs :=
    ⟨0 + pairs.length, ⟨applyConsts c₀.data.regs pairs, c₀.data.mem⟩,
      c₀.time + pairs.length, c₀.queries, c₀.touched⟩
  let c19 : RAMCfg P.regs := ⟨P.r2InitPC, c18.data, c18.time + 1, c18.queries, c18.touched⟩
  have dJmp : DetNonQuery P.w P.prog maxTime c18 c19 :=
    dnq_jump c18 (by simpa [c18, pairs, constInstrs] using hJmpP 0 (by simp))
      (by simp [c18, pairs, hc0_t]; omega)
  have dAll : DetNonQuery P.w P.prog maxTime c₀ c19 := dConst.trans dJmp
  have hNodup : (pairs.map Prod.fst).Nodup :=
    List.Nodup.of_map Fin.val (by simp only [pairs, List.map_map, Function.comp_def]; fb3a_reg_val)
  have hAt := fun (i : ℕ) (hi : i < pairs.length) =>
    applyConsts_getElem_of_nodup c₀.data.regs pairs i hi hNodup
  have hPLen : pairs.length = 18 := rfl
  have hKeepZero : ∀ (rg : Fin P.regs), 73 ≤ rg.val → c19.data.regs rg = 0 := fun rg hge => by
    change applyConsts c₀.data.regs pairs rg = 0
    rw [applyConsts_eq_of_not_mem _ _ rg, hc0_regs]
    intro kv hkv heq
    have hlt : kv.1.val < 73 := by
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> fb3a_reg_val
    have := congrArg Fin.val heq; omega
  exact ⟨c19, dAll, rfl, by simp [c19, c18, pairs, hc0_t], by simp [c19, c18, hc0_q],
    by simp [c19, c18, hc0_tc], by simp [c19, c18, hc0_mem],
    ⟨by simpa [c19, c18, pairs] using hAt 0 (by omega),
     by simpa [c19, c18, pairs] using hAt 1 (by omega),
     by simpa [c19, c18, pairs] using hAt 2 (by omega),
     by simpa [c19, c18, pairs] using hAt 4 (by omega),
     by simpa [c19, c18, pairs] using hAt 5 (by omega),
     by simpa [c19, c18, pairs] using hAt 7 (by omega)⟩,
    dAll.preserves_ramDataFits hFits0,
    by simpa [c19, c18, pairs] using hAt 3 (by omega),
    by simpa [c19, c18, pairs] using hAt 6 (by omega),
    by simpa [c19, c18, pairs] using hAt 8 (by omega),
    by simpa [c19, c18, pairs] using hAt 9 (by omega),
    by simpa [c19, c18, pairs] using hAt 10 (by omega),
    by simpa [c19, c18, pairs] using hAt 11 (by omega),
    by simpa [c19, c18, pairs] using hAt 12 (by omega),
    by simpa [c19, c18, pairs] using hAt 13 (by omega),
    by simpa [c19, c18, pairs] using hAt 14 (by omega),
    by simpa [c19, c18, pairs] using hAt 15 (by omega),
    by simpa [c19, c18, pairs] using hAt 16 (by omega),
    by simpa [c19, c18, pairs] using hAt 17 (by omega),
    fun i => hKeepZero _ (by simp [fR, embStage]; omega),
    fun i => hKeepZero _ (by simp [fR, embStage]; omega),
    fun j => hKeepZero _ (by simp [fA, rChain]; omega)⟩

/-- General `DetNonQuery` execution of any 7-instruction `mprimGuardQueryCode` block
(covers BOTH `r1MPrimHubSeg` and `relocR2QueryCode` inline MPrim fast path!). -/
theorem mprimGuard_det (P : FB3AParams) {maxTime dPC elsePC : ℕ}
    {rPtr rLen rOut rOutLen capR : Fin P.regs}
    (hNeZ : (regZero : Fin P.regs) ≠ regCur ∧ (regZero : Fin P.regs) ≠ regTmp3 ∧
            (regZero : Fin P.regs) ≠ capR)
    (hNe1 : (regOne : Fin P.regs) ≠ regCur ∧ (regOne : Fin P.regs) ≠ regTmp3 ∧
            (regOne : Fin P.regs) ≠ capR)
    (hCapNe : capR ≠ regCur ∧ capR ≠ regTmp3)
    (hProg : ProgAt P.prog dPC (mprimGuardQueryCode rPtr rLen rOut rOutLen capR P.abortPC elsePC))
    (c : RAMCfg P.regs)
    (hw1 : 1 ≤ P.w)
    (hpc : c.pc = dPC)
    (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1)
    (hFits : RAMDataFits P.w c.data)
    (hTime : c.time + 6 ≤ maxTime) :
    let bs := unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen)
    match bs with
    | [] =>
        ∃ c_ab : RAMCfg P.regs,
          DetNonQuery P.w P.prog maxTime c c_ab ∧
          c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
          c_ab.time = c.time + 1
    | true :: _ =>
        ∃ c_el : RAMCfg P.regs,
          DetNonQuery P.w P.prog maxTime c c_el ∧
          c_el.pc = elsePC ∧ c_el.data.mem = c.data.mem ∧ c_el.queries = c.queries ∧
          c_el.touched = insert (c.data.regs rPtr) c.touched ∧ c_el.time = c.time + 4 ∧
          ∀ rg : Fin P.regs, rg ≠ regCur → rg ≠ regTmp3 → c_el.data.regs rg = c.data.regs rg
    | false :: _ =>
        if c.data.regs capR = 0 then
          ∃ c_ab : RAMCfg P.regs,
            DetNonQuery P.w P.prog maxTime c c_ab ∧
            c_ab.pc = P.abortPC ∧ c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
            c_ab.touched = insert (c.data.regs rPtr) c.touched ∧ c_ab.time = c.time + 5 ∧
            ∀ rg : Fin P.regs, rg ≠ regCur → rg ≠ regTmp3 → c_ab.data.regs rg = c.data.regs rg
        else
          ∃ c_q : RAMCfg P.regs,
            DetNonQuery P.w P.prog maxTime c c_q ∧
            c_q.pc = dPC + 6 ∧ c_q.data.mem = c.data.mem ∧ c_q.queries = c.queries ∧
            c_q.touched = insert (c.data.regs rPtr) c.touched ∧ c_q.time = c.time + 6 ∧
            c_q.data.regs capR = c.data.regs capR - 1 ∧
            ∀ rg : Fin P.regs, rg ≠ regCur → rg ≠ regTmp3 → rg ≠ capR →
              c_q.data.regs rg = c.data.regs rg := by
  let pre3 : RAMProgram P.regs :=
    [.branch (.eq rLen regZero) P.abortPC, .load regCur rPtr, .bin .and regTmp3 regCur regOne]
  let cap2 : RAMProgram P.regs :=
    [.branch (.eq capR regZero) P.abortPC, .bin .sub capR capR regOne]
  have hProgEq : mprimGuardQueryCode rPtr rLen rOut rOutLen capR P.abortPC elsePC =
      (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) ++ cap2 ++ [.query rPtr rLen rOut rOutLen] := rfl
  rw [hProgEq] at hProg
  obtain ⟨hP1, _⟩ := ProgAt.split_append hProg
  obtain ⟨hPre4, hCap2⟩ := ProgAt.split_append hP1
  have hLenBs : (unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen)).length =
      c.data.regs rLen := unpackWords_length (by omega) _ _ _
  cases hBs : unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen) with
  | nil =>
      have hLen0 : c.data.regs rLen = 0 := by rw [← hLenBs, hBs]; rfl
      exact ⟨_, dnq_branch_eq_true c (by rw [hpc]; simpa [pre3] using hPre4 0 (by simp [pre3]))
        (by rw [hLen0, hZ]) (by omega), rfl, rfl, rfl, rfl⟩
  | cons b tl =>
      have hLenPos : c.data.regs rLen ≠ 0 := by rw [← hLenBs, hBs]; simp
      have hBit0 : (c.data.mem (c.data.regs rPtr)).testBit 0 = b := by
        have h0 := unpackWords_getElem (w := P.w) (by omega) c.data.mem
          (c.data.regs rPtr) (c.data.regs rLen) 0 (by omega)
        simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hBs, List.getElem_cons_zero] at h0
        exact h0.symm
      have hAnd1 : c.data.mem (c.data.regs rPtr) &&& 1 = if b then 1 else 0 :=
        and_one_eq_of_testBit_zero hBit0
      have hFitAnd : Fits P.w (c.data.mem (c.data.regs rPtr) &&& 1) := by
        unfold Fits; have : c.data.mem (c.data.regs rPtr) &&& 1 ≤ 1 := Nat.and_le_right
        have : 2 ^ 1 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by decide) hw1; omega
      have hOK3 : straightRunOK P.w pre3 c := by
        simp only [pre3, straightRunOK, straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne hNe1.1, hZ, h1]
        exact ⟨hLenPos, trivial, hFitAnd, trivial⟩
      have hT3Eq : (straightCfgRun pre3 c).data.regs regTmp3 = if b then 1 else 0 := by
        simp only [pre3, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_self, Function.update_of_ne hNe1.1, h1, hAnd1]
      have h1_3 : (straightCfgRun pre3 c).data.regs regOne = 1 :=
        (straightCfgRun_reg_frame pre3 c regOne (by
          simp [pre3, writtenRegs, instrWrittenRegs, hNe1.1, hNe1.2.1])).trans h1
      cases b with
      | true =>
          have dEl := straightCfgRun_dnq_branch_eq (maxTime := maxTime) pre3 regTmp3 regOne c
            hPre4 hpc (by simp [pre3]; omega) hOK3 (by rw [hT3Eq, h1_3]; rfl)
          exact ⟨_, dEl, rfl, straightCfgRun_mem pre3 c (by simp [pre3, instrNoStore]),
            straightCfgRun_queries pre3 c, by simp [pre3, straightCfgRun, straightCfgStep],
            by rw [straightCfgRun_time pre3 c (by simp [pre3, instrStraightTag])]; simp [pre3],
            fun rg hC hT3 => straightCfgRun_reg_frame pre3 c rg (by
              simp [pre3, writtenRegs, instrWrittenRegs, hC, hT3])⟩
      | false =>
          have hOK4 : straightRunOK P.w (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) c := by
            simp only [pre3, List.cons_append, List.nil_append, straightRunOK, straightStepOK,
              straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne hNe1.1, Function.update_of_ne hNe1.2.1, hZ, h1, hAnd1]
            exact ⟨hLenPos, trivial, Nat.two_pow_pos P.w, by decide, trivial⟩
          let c₄ := straightCfgRun (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) c
          have d4 := straightCfgRun_dnq (w := P.w) (maxTime := maxTime) _ c hPre4 hpc (by simp [pre3]; omega) hOK4
          have hFr4 : ∀ rg : Fin P.regs, rg ≠ regCur → rg ≠ regTmp3 → c₄.data.regs rg = c.data.regs rg :=
            fun rg hC hT3 => straightCfgRun_reg_frame _ c rg (by
              simp [pre3, writtenRegs, instrWrittenRegs, hC, hT3])
          have hpc4 : c₄.pc = dPC + 4 := by
            rw [straightCfgRun_pc _ c (by simp [pre3, instrStraightTag]), hpc]; simp [pre3]
          have ht4 : c₄.time = c.time + 4 := by
            rw [straightCfgRun_time _ c (by simp [pre3, instrStraightTag])]; simp [pre3]
          have hCap4 : c₄.data.regs capR = c.data.regs capR := hFr4 capR hCapNe.1 hCapNe.2
          have hCap := capDecFall_dnq (w := P.w) (maxTime := maxTime) capR regZero regOne c₄
            (by simpa [pre3] using hCap2) hpc4 (by rw [hFr4 regZero hNeZ.1 hNeZ.2.1, hZ])
            (by rw [hFr4 regOne hNe1.1 hNe1.2.1, h1])
            (by rw [hCap4]; unfold Fits; have := hFits.1 capR; omega) (by omega)
          rw [hCap4] at hCap
          dsimp only; split_ifs with hCap0
          · simp only [hCap0, ↓reduceIte] at hCap
            exact ⟨_, d4.trans hCap, rfl, straightCfgRun_mem _ c (by simp [pre3, instrNoStore]),
              straightCfgRun_queries _ c, by simp [c₄, pre3, straightCfgRun, straightCfgStep],
              by dsimp only; rw [ht4], hFr4⟩
          · simp only [hCap0, ↓reduceIte] at hCap
            exact ⟨_, d4.trans hCap, rfl, straightCfgRun_mem _ c (by simp [pre3, instrNoStore]),
              straightCfgRun_queries _ c, by simp [c₄, pre3, straightCfgRun, straightCfgStep],
              by dsimp only; rw [ht4], by simp [RAMData.set],
              fun rg hC hT3 hCap => by simp [RAMData.set, Function.update_of_ne hCap, hFr4 rg hC hT3]⟩

/-- Execution of `kiCapHubCore` (`PC 36..72`) on a decoded `KeyIndQuery` `true :: BitCodec.encode kq`:
matches `stepSixCaps P.n_ki caps (.inr kq)` 1-for-1 in `≤ 30` steps! -/
theorem kiCapHubCore_det {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) {maxTime : ℕ} (c : RAMCfg P.regs) (caps : SixCaps)
    (kq : KeyIndQuery S) {rem : List Bool}
    (hw12 : 12 ≤ P.w)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hpc : c.pc = P.kiCapHubPC)
    (hSys : FB3ASysInv P c.data)
    (hFits : RAMDataFits P.w c.data)
    (hCapsEq : c.data.regs fbCapR2Mp = caps.1 ∧ c.data.regs fbCapRo = caps.2.1 ∧
      c.data.regs fbCapSend = caps.2.2.1 ∧ c.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c.data.regs fbCapTot = caps.2.2.2.2.2)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inr kq, rem))
    (hUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq)
    (hTime : c.time + 30 ≤ maxTime) :
    match stepSixCaps (ℓ := ℓ) (Pt := Pt) P.n_ki caps (.inr kq) with
    | none =>
        ∃ c_ab : RAMCfg P.regs,
          DetNonQuery P.w P.prog maxTime c c_ab ∧
          c_ab.pc = P.abortPC ∧
          FB3ASysInv P c_ab.data ∧
          c_ab.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
          c_ab.time ≤ c.time + 30
    | some caps' =>
        ∃ c_q : RAMCfg P.regs,
          DetNonQuery P.w P.prog maxTime c c_q ∧
          c_q.pc = P.kiCapHubPC + 36 ∧
          c_q.data.mem = c.data.mem ∧
          c_q.queries = c.queries ∧
          c_q.touched = insert (c.data.regs regAPtr) c.touched ∧
          FB3ASysInv P c_q.data ∧
          RAMDataFits P.w c_q.data ∧
          c_q.data.regs fbCapR2Mp = caps'.1 ∧
          c_q.data.regs fbCapRo = caps'.2.1 ∧
          c_q.data.regs fbCapSend = caps'.2.2.1 ∧
          c_q.data.regs fbCapRecv = caps'.2.2.2.1 ∧
          c_q.data.regs fbCapOn = caps'.2.2.2.2.1 ∧
          c_q.data.regs fbCapTot = caps'.2.2.2.2.2 ∧
          c_q.time ≤ c.time + 30 ∧
          c.data.regs regALen ≤ P.n_ki + 1 ∧
          ∀ rg : Fin P.regs,
            rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn,
              fbCapTot] : List _) →
            c_q.data.regs rg = c.data.regs rg := by
  obtain ⟨_, _, _, hKiSeg, _⟩ := P.prog_segments
  obtain ⟨hCore, _⟩ := ProgAt.split_append hKiSeg
  let hPC := P.kiCapHubPC
  let seg0_3 : RAMProgram P.regs :=
    [.branch (.eq regALen regZero) P.abortPC, .load regCur regAPtr,
     .bin .and regTmp3 regCur regOne, .branch (.eq regTmp3 regZero) P.abortPC]
  let seg4_11 : RAMProgram P.regs :=
    [.branch (.lt fbMaxKiLen regALen) P.abortPC, .const regTmp3 682,
     .bin .and regSrcB regCur regTmp3, .branch (.eq regSrcB regTmp3) P.abortPC,
     .const regTmp3 426, .bin .and regSrcB regCur regTmp3,
     .const regTmp3 170, .branch (.eq regSrcB regTmp3) P.abortPC]
  let seg12_13 : RAMProgram P.regs :=
    [.branch (.eq fbCapTot regZero) P.abortPC, .bin .sub fbCapTot fbCapTot regOne]
  let seg14_16 : RAMProgram P.regs :=
    [.const regTmp3 2047, .bin .and regSrcB regCur regTmp3, .const regTmp3 431]
  let seg18_19 : RAMProgram P.regs :=
    [.branch (.eq fbCapOn regZero) P.abortPC, .bin .sub fbCapOn fbCapOn regOne]
  let seg20_22 : RAMProgram P.regs :=
    [.const regTmp3 507, .bin .and regSrcB regCur regTmp3, .const regTmp3 107]
  let seg27_29 : RAMProgram P.regs :=
    [.branch (.eq fbCapSend regZero) P.abortPC, .bin .sub fbCapSend fbCapSend regOne, .jump (hPC + 36)]
  let seg30_32 : RAMProgram P.regs :=
    [.branch (.eq fbCapRecv regZero) P.abortPC, .bin .sub fbCapRecv fbCapRecv regOne, .jump (hPC + 36)]
  let seg33_35 : RAMProgram P.regs :=
    [.branch (.eq fbCapRo regZero) P.abortPC, .bin .sub fbCapRo fbCapRo regOne, .jump (hPC + 36)]
  have hCoreEq : kiCapHubCore P.abortPC hPC =
      seg0_3 ++ (seg4_11 ++ (seg12_13 ++ (seg14_16 ++ ([.branch (.eq regSrcB regTmp3) (hPC + 33)] ++
      (seg18_19 ++ (seg20_22 ++ ([.branch (.eq regSrcB regTmp3) (hPC + 27)] ++
      ([.const regTmp3 123, .branch (.eq regSrcB regTmp3) (hPC + 30), .jump (hPC + 36)] ++
      (seg27_29 ++ (seg30_32 ++ (seg33_35 ++ [.query regAPtr regALen regAOut regOutLen]))))))))))) := rfl
  rw [hCoreEq] at hCore
  obtain ⟨hP0_3, hR1⟩ := ProgAt.split_append hCore
  obtain ⟨hP4_11, hR2⟩ := ProgAt.split_append hR1
  obtain ⟨hP12_13, hR3⟩ := ProgAt.split_append hR2
  obtain ⟨hP14_16, hR4⟩ := ProgAt.split_append hR3
  obtain ⟨hP17, hR5⟩ := ProgAt.split_append hR4
  obtain ⟨hP18_19, hR6⟩ := ProgAt.split_append hR5
  obtain ⟨hP20_22, hR7⟩ := ProgAt.split_append hR6
  obtain ⟨hP23, hR8⟩ := ProgAt.split_append hR7
  obtain ⟨hP24_26, hR9⟩ := ProgAt.split_append hR8
  obtain ⟨hP27_29, hR10⟩ := ProgAt.split_append hR9
  obtain ⟨hP30_32, hR11⟩ := ProgAt.split_append hR10
  obtain ⟨hP33_35, _⟩ := ProgAt.split_append hR11
  have h2pow12 : 2 ^ 12 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by decide) hw12
  have hFitC : ∀ v < 4096, Fits P.w v := fun v hv => by unfold Fits; omega
  have hFitAnd : ∀ a b, b < 4096 → Fits P.w (a &&& b) := fun a b hb =>
    hFitC _ (Nat.lt_of_le_of_lt Nat.and_le_right hb)
  have hLenEq : c.data.regs regALen = (BitCodec.encode kq).length + 1 := by
    have h := unpackWords_length (w := P.w) (by omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h; simp at h; omega
  let w0 := c.data.mem (c.data.regs regAPtr)
  have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 1 := by
    have h0 := unpackWords_getElem (w := P.w) (by omega) c.data.mem
      (c.data.regs regAPtr) (c.data.regs regALen) 0 (by omega)
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hUnp, List.getElem_cons_zero] at h0
    exact and_one_eq_of_testBit_zero h0.symm
  -- Steps 0..3
  have hOK03 : straightRunOK P.w seg0_3 c := by
    simp only [seg0_3, straightRunOK, straightStepOK]; fb3a_eval_regs
    rw [hSys.1, hSys.2.1, hBit0]
    exact ⟨by omega, trivial, hFitC 1 (by decide), by decide, trivial⟩
  let s4 := straightCfgRun seg0_3 c
  obtain ⟨d04, hpc4, ht4, hm4, hq4, hS4Fr⟩ := straightSeg_noStore (maxTime := maxTime) c s4 4 hP0_3 hpc
    (by omega) hOK03 (by simp [seg0_3, instrStraightTag]) (by simp [seg0_3, instrNoStore])
  have htc4 : s4.touched = insert (c.data.regs regAPtr) c.touched := by simp [s4, seg0_3, straightCfgRun, straightCfgStep]
  have hS4Cur : s4.data.regs regCur = w0 := by dsimp only [s4, seg0_3]; fb3a_eval_regs; rfl
  have hSys4 : FB3ASysInv P s4.data := hSys.of_frame hS4Fr (by simp only [seg0_3]; fb3a_reg_val)
  have hMinNki : min (P.n_ki + 1) (2 ^ P.w - 1) = P.n_ki + 1 := Nat.min_eq_left (by omega)
  by_cases hGt : P.n_ki < (BitCodec.encode kq).length
  · simp only [stepSixCaps, hGt, ↓reduceIte]
    have d4 : DetNonQuery P.w P.prog maxTime s4 ⟨P.abortPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩ :=
      dnq_branch_lt_true s4 (by rw [hpc4]; simpa [seg0_3, seg4_11] using hP4_11 0 (by simp [seg4_11]))
        (by rw [hSys4.2.2.2.2.2, hMinNki, hS4Fr regALen (reg_not_mem_of_val (by simp only [seg0_3]; fb3a_reg_val)), hLenEq]; omega)
        (by omega)
    exact ⟨_, d04.trans d4, rfl, hSys4, by rw [htc4], by dsimp only; rw [ht4]; omega⟩
  · -- Steps 4..11 (canonical tag masks guaranteed to pass for `kq`)
    obtain ⟨hNe682, hNe426⟩ := canon_ki_masks_ok (S := S) (w := P.w) (by omega) kq hUnp
    obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify (α := (MPrimGA ℓ Pt).Domain) (by omega)
      hDec hNe682 hNe426
    have hOK411 : straightRunOK P.w seg4_11 s4 := by
      simp only [seg4_11, straightRunOK, straightStepOK]; fb3a_eval_regs
      rw [hS4Cur, hSys4.2.2.2.2.2, hMinNki, hS4Fr regALen (reg_not_mem_of_val (by simp only [seg0_3]; fb3a_reg_val)), hLenEq]
      exact ⟨by omega, hFitC 682 (by decide), hFitAnd _ _ (by decide), hNe682,
        hFitC 426 (by decide), hFitAnd _ _ (by decide), hFitC 170 (by decide), hNe426, trivial⟩
    let s12 := straightCfgRun seg4_11 s4
    obtain ⟨d4_12, hpc12, ht12, hm12', hq12', htc12', hS12Fr'⟩ := straightSeg_pure (maxTime := maxTime) s4 s12 8
      (by simpa [seg0_3] using hP4_11) hpc4 (by omega) hOK411
      (by simp [seg4_11, instrStraightTag]) (by simp [seg4_11, instrNoMemOp])
    have d012 := d04.trans d4_12
    have hm12 : s12.data.mem = c.data.mem := hm12'.trans hm4
    have hq12 : s12.queries = c.queries := hq12'.trans hq4
    have htc12 : s12.touched = insert (c.data.regs regAPtr) c.touched := htc12'.trans htc4
    have hS12Fr : ∀ rg : Fin P.regs, rg ∉ ([regCur, regTmp3, regSrcB] : List _) → s12.data.regs rg = c.data.regs rg :=
      fun rg h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        exact (hS12Fr' rg (by simp [seg4_11, writtenRegs, instrWrittenRegs, h])).trans
          (hS4Fr rg (by simp [seg0_3, writtenRegs, instrWrittenRegs, h]))
    have hS12Cur : s12.data.regs regCur = w0 :=
      (hS12Fr' regCur (reg_not_mem_of_val (by simp only [seg4_11]; fb3a_reg_val))).trans hS4Cur
    have hSys12 : FB3ASysInv P s12.data := hSys.of_frame hS12Fr (by fb3a_reg_val)
    rcases caps with ⟨c_mp, q_ro, q_send, q_recv, q_on, q_tot⟩
    dsimp only at hCapsEq
    -- Steps 12..13: `fbCapTot` cap check + decrement
    have hTot12 : s12.data.regs fbCapTot = q_tot :=
      (hS12Fr fbCapTot (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.2.2
    have hCapTot := capDecFall_dnq (w := P.w) (maxTime := maxTime) fbCapTot regZero regOne s12
      (by simpa [seg0_3, seg4_11, Nat.add_assoc] using hP12_13) (by rw [hpc12]) hSys12.1 hSys12.2.1
      (by rw [hTot12]; unfold Fits; have := hFits.1 fbCapTot; rw [hCapsEq.2.2.2.2.2] at this; omega) (by omega)
    rw [hTot12] at hCapTot
    by_cases hTot0 : q_tot = 0
    · simp only [stepSixCaps, hGt, hTot0, ↓reduceIte] at hCapTot ⊢
      exact ⟨_, d012.trans hCapTot, rfl, hSys12, by rw [htc12], by dsimp only; omega⟩
    · simp only [hTot0, ↓reduceIte] at hCapTot
      let s14 : RAMCfg P.regs := ⟨hPC + 14, s12.data.set fbCapTot (q_tot - 1), s12.time + 2, s12.queries, s12.touched⟩
      have hOK1416 : straightRunOK P.w seg14_16 s14 := by
        simp only [seg14_16, straightRunOK, straightStepOK]; fb3a_eval_regs
        exact ⟨hFitC 2047 (by decide), hFitAnd _ _ (by decide), hFitC 431 (by decide), trivial⟩
      let s17 := straightCfgRun seg14_16 s14
      obtain ⟨d14_17, hpc17, ht17, hm17', hq17', htc17', hS17Fr'⟩ := straightSeg_pure (maxTime := maxTime) s14 s17 3
        (by simpa [seg0_3, seg4_11, seg12_13, Nat.add_assoc] using hP14_16) rfl
        (by dsimp [s14]; omega) hOK1416
        (by simp [seg14_16, instrStraightTag]) (by simp [seg14_16, instrNoMemOp])
      have d017 : DetNonQuery P.w P.prog maxTime c s17 :=
        d012.trans ((show DetNonQuery P.w P.prog maxTime s12 s14 by simpa [s14, Nat.add_assoc] using hCapTot).trans d14_17)
      have hm17 : s17.data.mem = c.data.mem := hm17'.trans hm12
      have hq17 : s17.queries = c.queries := hq17'.trans hq12
      have htc17 : s17.touched = insert (c.data.regs regAPtr) c.touched := htc17'.trans htc12
      have ht17' : s17.time = c.time + 17 := by dsimp only [s14] at ht17; omega
      have hS17Fr : ∀ rg : Fin P.regs, rg ∉ ([regCur, regTmp3, regSrcB, fbCapTot] : List _) →
          s17.data.regs rg = c.data.regs rg := fun rg h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        refine (hS17Fr' rg (by simp [seg14_16, writtenRegs, instrWrittenRegs, h])).trans ?_
        simp only [s14, RAMData.set, Function.update_of_ne h.2.2.2]; exact hS12Fr rg (by simp [h])
      have hS17Tot : s17.data.regs fbCapTot = q_tot - 1 := by dsimp only [s17, s14, seg14_16]; fb3a_eval_regs
      have hS17Cur : s17.data.regs regCur = w0 := by dsimp only [s17, s14, seg14_16]; fb3a_eval_regs; exact hS12Cur
      have hS17Mask : s17.data.regs regSrcB = w0 &&& 2047 ∧ s17.data.regs regTmp3 = 431 := by
        constructor <;> (dsimp only [s17, s14, seg14_16]; fb3a_eval_regs; try rw [hS12Cur])
      have hSys17 : FB3ASysInv P s17.data := hSys.of_frame hS17Fr (by fb3a_reg_val)
      -- Helper for the 3 identical leaf cap-check+dec+jump blocks (`RO`, `Send`, `Recv`)
      have mkLeaf : ∀ (sLeaf : RAMCfg P.regs) (leafOff : ℕ) (capR : Fin P.regs) (capV : ℕ)
          (cRo cSend cRecv cOn : ℕ),
          DetNonQuery P.w P.prog maxTime c sLeaf →
          ProgAt P.prog (hPC + leafOff) [.branch (.eq capR regZero) P.abortPC, .bin .sub capR capR regOne, .jump (hPC + 36)] →
          sLeaf.pc = hPC + leafOff → sLeaf.data.mem = c.data.mem → sLeaf.queries = c.queries →
          sLeaf.touched = insert (c.data.regs regAPtr) c.touched → sLeaf.time + 3 ≤ c.time + 30 →
          FB3ASysInv P sLeaf.data →
          sLeaf.data.regs capR = capV → capV < 2 ^ P.w →
          (∀ u ∈ (fb3aSysRegs (r_A := P.r_A)).map Fin.val, u ≠ capR.val) →
          capR ∈ ([fbCapRo, fbCapSend, fbCapRecv] : List _) →
          (∀ rg : Fin P.regs, rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
            sLeaf.data.regs rg = c.data.regs rg) →
          (sLeaf.data.set capR (capV - 1)).regs fbCapRo = cRo →
          (sLeaf.data.set capR (capV - 1)).regs fbCapSend = cSend →
          (sLeaf.data.set capR (capV - 1)).regs fbCapRecv = cRecv →
          (sLeaf.data.set capR (capV - 1)).regs fbCapOn = cOn →
          (sLeaf.data.set capR (capV - 1)).regs fbCapTot = q_tot - 1 →
          if capV = 0 then
            ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
              c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧
              c_ab.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧ c_ab.time ≤ c.time + 30
          else
            ∃ c_q : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_q ∧
              c_q.pc = hPC + 36 ∧ c_q.data.mem = c.data.mem ∧ c_q.queries = c.queries ∧
              c_q.touched = insert (c.data.regs regAPtr) c.touched ∧ FB3ASysInv P c_q.data ∧
              RAMDataFits P.w c_q.data ∧
              c_q.data.regs fbCapR2Mp = c_mp ∧ c_q.data.regs fbCapRo = cRo ∧
              c_q.data.regs fbCapSend = cSend ∧ c_q.data.regs fbCapRecv = cRecv ∧
              c_q.data.regs fbCapOn = cOn ∧ c_q.data.regs fbCapTot = q_tot - 1 ∧
              c_q.time ≤ c.time + 30 ∧ c.data.regs regALen ≤ P.n_ki + 1 ∧
              ∀ rg : Fin P.regs,
                rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
                c_q.data.regs rg = c.data.regs rg := by
        intro sLeaf leafOff capR capV cRo cSend cRecv cOn dTo hPL hpcL hmL hqL htcL htL hSysL
          hCapEq hCapFit hNotSys hCapMem hFrL hRo' hSend' hRecv' hOn' hTot'
        have dL := capDecJump_dnq (w := P.w) (maxTime := maxTime) capR regZero regOne sLeaf hPL hpcL
          hSysL.1 hSysL.2.1 (by rw [hCapEq]; unfold Fits; omega) (by omega)
        rw [hCapEq] at dL
        split_ifs with h0
        · simp only [h0, ↓reduceIte] at dL
          exact ⟨_, dTo.trans dL, rfl, hSysL, by rw [htcL], by dsimp only; omega⟩
        · simp only [h0, ↓reduceIte] at dL
          have dAll := dTo.trans dL
          have hFr' : ∀ rg : Fin P.regs,
              rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
              (sLeaf.data.set capR (capV - 1)).regs rg = c.data.regs rg := fun rg hrg => by
            have hne : rg ≠ capR := fun heq => by
              subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hCapMem hrg
              rcases hCapMem with rfl | rfl | rfl <;> simp at hrg
            simp [RAMData.set, Function.update_of_ne hne, hFrL rg hrg]
          exact ⟨_, dAll, rfl, hmL, hqL, htcL, hSysL.set_of_val capR _ hNotSys,
            dAll.preserves_ramDataFits hFits,
            (hFr' fbCapR2Mp (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.1,
            hRo', hSend', hRecv', hOn', hTot', by dsimp only; omega, by omega, hFr'⟩
      by_cases hRo : kiSubCls kq = 2
      · simp only [stepSixCaps, hGt, hTot0, hRo, ↓reduceIte]
        have d17 : DetNonQuery P.w P.prog maxTime s17 ⟨hPC + 33, s17.data, s17.time + 1, s17.queries, s17.touched⟩ :=
          dnq_branch_eq_true s17 (by rw [hpc17]; simpa [seg0_3, seg4_11, seg12_13, seg14_16, Nat.add_assoc] using hP17 0 (by simp))
            (by rw [hS17Mask.1, hS17Mask.2, hRoIff.2 hRo]) (by omega)
        have hRes := mkLeaf ⟨hPC + 33, s17.data, s17.time + 1, s17.queries, s17.touched⟩ 33 fbCapRo q_ro
          (q_ro - 1) q_send q_recv q_on (d017.trans d17)
          (by simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, seg27_29, seg30_32, Nat.add_assoc] using hP33_35)
          rfl hm17 hq17 htc17 (by dsimp only; omega) hSys17
          ((hS17Fr fbCapRo (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.1)
          (by have := hFits.1 fbCapRo; rw [hCapsEq.2.1] at this; exact this)
          (by fb3a_reg_val) (by simp)
          (fun rg hrg => hS17Fr rg (by simp at hrg ⊢; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.2.2⟩))
          (by fb3a_eval_regs)
          (by fb3a_eval_regs; exact (hS17Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.1)
          (by fb3a_eval_regs; exact (hS17Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.1)
          (by fb3a_eval_regs; exact (hS17Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.2.1)
          (by fb3a_eval_regs; exact hS17Tot)
        split_ifs at hRes ⊢ <;> exact hRes
      · -- Online path (`kiSubCls kq ≠ 2`)
        have d17 : DetNonQuery P.w P.prog maxTime s17 ⟨hPC + 18, s17.data, s17.time + 1, s17.queries, s17.touched⟩ := by
          have hpc18 : s17.pc + 1 = hPC + 18 := by dsimp only [s14] at hpc17; omega
          rw [← hpc18]
          exact dnq_branch_eq_false (maxTime := maxTime) s17
            (by rw [hpc17]; simpa [seg0_3, seg4_11, seg12_13, seg14_16, Nat.add_assoc] using hP17 0 (by simp))
            (by rw [hS17Mask.1, hS17Mask.2]; exact fun h => hRo (hRoIff.1 h)) (by omega)
        let s18 : RAMCfg P.regs := ⟨hPC + 18, s17.data, s17.time + 1, s17.queries, s17.touched⟩
        have hOn18 : s18.data.regs fbCapOn = q_on :=
          (hS17Fr fbCapOn (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.2.1
        have hCapOn := capDecFall_dnq (w := P.w) (maxTime := maxTime) fbCapOn regZero regOne s18
          (by simpa [seg0_3, seg4_11, seg12_13, seg14_16, Nat.add_assoc] using hP18_19) rfl hSys17.1 hSys17.2.1
          (by rw [hOn18]; unfold Fits; have := hFits.1 fbCapOn; rw [hCapsEq.2.2.2.2.1] at this; omega) (by dsimp [s18]; omega)
        rw [hOn18] at hCapOn
        by_cases hOn0 : q_on = 0
        · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, ↓reduceIte] at hCapOn ⊢
          exact ⟨_, d017.trans (d17.trans hCapOn), rfl, hSys17, by rw [htc17], by dsimp only [s18]; omega⟩
        · simp only [hOn0, ↓reduceIte] at hCapOn
          let s20 : RAMCfg P.regs := ⟨hPC + 20, s18.data.set fbCapOn (q_on - 1), s18.time + 2, s18.queries, s18.touched⟩
          have hOK2022 : straightRunOK P.w seg20_22 s20 := by
            simp only [seg20_22, straightRunOK, straightStepOK]; fb3a_eval_regs
            exact ⟨hFitC 507 (by decide), hFitAnd _ _ (by decide), hFitC 107 (by decide), trivial⟩
          let s23 := straightCfgRun seg20_22 s20
          obtain ⟨d20_23, hpc23, ht23, hm23', hq23', htc23', hS23Fr'⟩ := straightSeg_pure (maxTime := maxTime) s20 s23 3
            (by simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, Nat.add_assoc] using hP20_22)
            rfl (by dsimp [s20, s18]; omega) hOK2022
            (by simp [seg20_22, instrStraightTag]) (by simp [seg20_22, instrNoMemOp])
          have d023 : DetNonQuery P.w P.prog maxTime c s23 :=
            d017.trans (d17.trans ((show DetNonQuery P.w P.prog maxTime s18 s20 by simpa [s20, Nat.add_assoc] using hCapOn).trans d20_23))
          have hm23 : s23.data.mem = c.data.mem := hm23'.trans hm17
          have hq23 : s23.queries = c.queries := hq23'.trans hq17
          have htc23 : s23.touched = insert (c.data.regs regAPtr) c.touched := htc23'.trans htc17
          have ht23' : s23.time = c.time + 23 := by dsimp only [s20, s18] at ht23; omega
          have hS23Fr : ∀ rg : Fin P.regs, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
              s23.data.regs rg = c.data.regs rg := fun rg h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
            refine (hS23Fr' rg (by simp [seg20_22, writtenRegs, instrWrittenRegs, h])).trans ?_
            simp only [s20, s18, RAMData.set, Function.update_of_ne h.2.2.2.1]; exact hS17Fr rg (by simp [h])
          have hS23On : s23.data.regs fbCapOn = q_on - 1 := by dsimp only [s23, s20, seg20_22]; fb3a_eval_regs
          have hS23Tot : s23.data.regs fbCapTot = q_tot - 1 := by dsimp only [s23, s20, s18, seg20_22]; fb3a_eval_regs; exact hS17Tot
          have hS23Mask : s23.data.regs regSrcB = w0 &&& 507 ∧ s23.data.regs regTmp3 = 107 := by
            constructor <;> (dsimp only [s23, s20, s18, seg20_22]; fb3a_eval_regs; try rw [hS17Cur])
          have hSys23 : FB3ASysInv P s23.data := hSys.of_frame hS23Fr (by fb3a_reg_val)
          by_cases hSend : kiSubCls kq = 0
          · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, ↓reduceIte]
            simp only [hSend, ↓reduceIte]
            have d23 : DetNonQuery P.w P.prog maxTime s23 ⟨hPC + 27, s23.data, s23.time + 1, s23.queries, s23.touched⟩ :=
              dnq_branch_eq_true s23 (by rw [hpc23]; simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP23 0 (by simp))
                (by rw [hS23Mask.1, hS23Mask.2, hSendIff.2 hSend]) (by omega)
            have hRes := mkLeaf ⟨hPC + 27, s23.data, s23.time + 1, s23.queries, s23.touched⟩ 27 fbCapSend q_send
              q_ro (q_send - 1) q_recv (q_on - 1) (d023.trans d23)
              (by simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP27_29)
              rfl hm23 hq23 htc23 (by dsimp only; omega) hSys23
              ((hS23Fr fbCapSend (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.1)
              (by have := hFits.1 fbCapSend; rw [hCapsEq.2.2.1] at this; exact this)
              (by fb3a_reg_val) (by simp)
              (fun rg hrg => hS23Fr rg (by simp at hrg ⊢; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩))
              (by fb3a_eval_regs; exact (hS23Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.1)
              (by fb3a_eval_regs)
              (by fb3a_eval_regs; exact (hS23Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.1)
              (by fb3a_eval_regs; exact hS23On) (by fb3a_eval_regs; exact hS23Tot)
            split_ifs at hRes ⊢ <;> exact hRes
          · have d23 : DetNonQuery P.w P.prog maxTime s23 ⟨hPC + 24, s23.data, s23.time + 1, s23.queries, s23.touched⟩ := by
              have hpc24 : s23.pc + 1 = hPC + 24 := by dsimp only [s20] at hpc23; omega
              rw [← hpc24]
              exact dnq_branch_eq_false (maxTime := maxTime) s23
                (by rw [hpc23]; simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP23 0 (by simp))
                (by rw [hS23Mask.1, hS23Mask.2]; exact fun h => hSend (hSendIff.1 h)) (by omega)
            let s24 : RAMCfg P.regs := ⟨hPC + 24, s23.data, s23.time + 1, s23.queries, s23.touched⟩
            let s25 : RAMCfg P.regs := ⟨hPC + 25, s24.data.set regTmp3 123, s24.time + 1, s24.queries, s24.touched⟩
            have d24 : DetNonQuery P.w P.prog maxTime s24 s25 :=
              dnq_const s24 (by simpa [s24, seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP24_26 0 (by simp))
                (hFitC 123 (by decide)) (by dsimp [s24]; omega)
            have d025 := d023.trans (d23.trans d24)
            have hS25Fr : ∀ rg : Fin P.regs, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
                s25.data.regs rg = c.data.regs rg := fun rg h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
              simp [s25, s24, RAMData.set, Function.update_of_ne h.2.1, hS23Fr rg (by simp [h])]
            have hSys25 : FB3ASysInv P s25.data := hSys.of_frame hS25Fr (by fb3a_reg_val)
            have hS25On : s25.data.regs fbCapOn = q_on - 1 := by dsimp only [s25, s24]; fb3a_eval_regs; exact hS23On
            have hS25Tot : s25.data.regs fbCapTot = q_tot - 1 := by dsimp only [s25, s24]; fb3a_eval_regs; exact hS23Tot
            have hS25Mask : s25.data.regs regSrcB = w0 &&& 507 ∧ s25.data.regs regTmp3 = 123 := by
              constructor <;> (dsimp only [s25, s24]; fb3a_eval_regs; try exact hS23Mask.1)
            by_cases hRecv : kiSubCls kq = 1
            · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, hSend, ↓reduceIte]
              simp only [hRecv, ↓reduceIte]
              have d25 : DetNonQuery P.w P.prog maxTime s25 ⟨hPC + 30, s25.data, s25.time + 1, s25.queries, s25.touched⟩ :=
                dnq_branch_eq_true s25 (by simpa [s25, seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP24_26 1 (by simp))
                  (by rw [hS25Mask.1, hS25Mask.2, hRecvIff.2 hRecv]) (by dsimp [s25, s24]; omega)
              have hRes := mkLeaf ⟨hPC + 30, s25.data, s25.time + 1, s25.queries, s25.touched⟩ 30 fbCapRecv q_recv
                q_ro q_send (q_recv - 1) (q_on - 1) (d025.trans d25)
                (by simpa [seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, seg27_29, Nat.add_assoc] using hP30_32)
                rfl hm23 hq23 htc23 (by dsimp [s25, s24]; omega) hSys25
                ((hS25Fr fbCapRecv (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.1)
                (by have := hFits.1 fbCapRecv; rw [hCapsEq.2.2.2.1] at this; exact this)
                (by fb3a_reg_val) (by simp)
                (fun rg hrg => hS25Fr rg (by simp at hrg ⊢; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩))
                (by fb3a_eval_regs; exact (hS25Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.1)
                (by fb3a_eval_regs; exact (hS25Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.1)
                (by fb3a_eval_regs)
                (by fb3a_eval_regs; exact hS25On) (by fb3a_eval_regs; exact hS25Tot)
              split_ifs at hRes ⊢ <;> exact hRes
            · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, hSend, hRecv, ↓reduceIte]
              let s26 : RAMCfg P.regs := ⟨hPC + 26, s25.data, s25.time + 1, s25.queries, s25.touched⟩
              let s36 : RAMCfg P.regs := ⟨hPC + 36, s26.data, s26.time + 1, s26.queries, s26.touched⟩
              have d25 : DetNonQuery P.w P.prog maxTime s25 s26 :=
                dnq_branch_eq_false s25 (by simpa [s25, seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP24_26 1 (by simp))
                  (by rw [hS25Mask.1, hS25Mask.2]; exact fun h => hRecv (hRecvIff.1 h)) (by dsimp [s25, s24]; omega)
              have d26 : DetNonQuery P.w P.prog maxTime s26 s36 :=
                dnq_jump s26 (by simpa [s26, seg0_3, seg4_11, seg12_13, seg14_16, seg18_19, seg20_22, Nat.add_assoc] using hP24_26 2 (by simp))
                  (by dsimp [s26, s25, s24]; omega)
              have dAll := d025.trans (d25.trans d26)
              exact ⟨s36, dAll, rfl, hm23, hq23, htc23, hSys25, dAll.preserves_ramDataFits hFits,
                (hS25Fr fbCapR2Mp (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.1,
                (hS25Fr fbCapRo (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.1,
                (hS25Fr fbCapSend (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.1,
                (hS25Fr fbCapRecv (reg_not_mem_of_val (by fb3a_reg_val))).trans hCapsEq.2.2.2.1,
                hS25On, hS25Tot, by dsimp [s36, s26, s25, s24]; omega, by omega,
                fun rg hrg => hS25Fr rg (by simp at hrg ⊢; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩)⟩

/-- Shared 3-instruction Bank-2 pointer relocation (`[.copy dst regBank, .branch (.eq lenR regZero) (curPC + 3), .bin .add dst ptrR regBank]`). -/
private theorem relocBankPtr_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime curPC : ℕ}
    (dst : Fin P.regs) {ptr len : Fin P.R₂.r}
    (hDstNeZ : (regZero : Fin P.regs) ≠ dst) (hDstNeB : (regBank : Fin P.regs) ≠ dst)
    (hDstNeR : ∀ u : Fin P.R₂.r, fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ u) ≠ dst)
    (hProg : ProgAt P.prog curPC
      [.copy dst regBank, .branch (.eq (fR (embStage fb3aJ1 P.hr₂ len)) regZero) (curPC + 3),
       .bin .add dst (fR (embStage fb3aJ1 P.hr₂ ptr)) regBank])
    (c : RAMCfg P.regs) (hpc : c.pc = curPC) (htime : c.time + 3 ≤ maxTime)
    (hSys : FB3ASysInv P c.data) (hBank : c.data.regs regBank = 2 * bankSz P.w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) < bankSz P.w) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = curPC + 3 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 3 ∧
      c'.data.regs dst =
        (if c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = 0 then 2 * bankSz P.w
         else c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) + 2 * bankSz P.w) ∧
      ∀ rg : Fin P.regs, rg ≠ dst → c'.data.regs rg = c.data.regs rg := by
  have hPow := G.pow_eq
  let c₁ : RAMCfg P.regs := ⟨curPC + 1, c.data.set dst (2 * bankSz P.w), c.time + 1, c.queries, c.touched⟩
  have s0 : DetNonQuery P.w P.prog maxTime c c₁ := by
    simpa [c₁, hpc] using dnq_copy c (by rw [hpc]; exact hProg 0 (by simp)) hBank (by omega)
  by_cases hlen0 : c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = 0
  · have s1 := dnq_branch_eq_true (w := P.w) (maxTime := maxTime) c₁ (hProg 1 (by simp))
      (by simp [c₁, RAMData.set, Function.update_of_ne (hDstNeR len), Function.update_of_ne hDstNeZ, hlen0, hSys.1])
      (by dsimp [c₁]; omega)
    exact ⟨_, s0.trans s1, rfl, rfl, rfl, rfl, by dsimp [c₁]; omega,
      by simp [c₁, RAMData.set, hlen0], fun rg hne => by simp [c₁, RAMData.set, Function.update_of_ne hne]⟩
  · have hPtrLt := hPtr (by omega)
    let c₂ : RAMCfg P.regs := ⟨curPC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
    have s1 : DetNonQuery P.w P.prog maxTime c₁ c₂ :=
      dnq_branch_eq_false c₁ (hProg 1 (by simp))
        (by simp [c₁, RAMData.set, Function.update_of_ne (hDstNeR len), Function.update_of_ne hDstNeZ, hlen0, hSys.1])
        (by dsimp [c₁]; omega)
    have s2 := dnq_bin (w := P.w) (maxTime := maxTime) (v := c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) + 2 * bankSz P.w) c₂ (hProg 2 (by simp))
      (by simp [c₂, c₁, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hDstNeR ptr),
        Function.update_of_ne hDstNeB, hBank])
      (by unfold Fits; omega) (by dsimp [c₂, c₁]; omega)
    exact ⟨_, s0.trans (s1.trans s2), rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega,
      by simp [RAMData.set, hlen0], fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]⟩

/-- Direct `DetNonQuery` execution of `queryAddrPre` (`≤ 6` steps) for Bank-2 `R₂`. -/
theorem queryAddrPre_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime curPC : ℕ}
    {ptr len outR : Fin P.R₂.r}
    (hProg : ProgAt P.prog curPC
      (queryAddrPre (fR (embStage fb3aJ1 P.hr₂ ptr)) (fR (embStage fb3aJ1 P.hr₂ len))
        (fR (embStage fb3aJ1 P.hr₂ outR)) curPC))
    (c : RAMCfg P.regs) (hpc : c.pc = curPC) (htime : c.time + 6 ≤ maxTime)
    (hSys : FB3ASysInv P c.data)
    (hBank : c.data.regs regBank = 2 * bankSz P.w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) < bankSz P.w) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = curPC + 7 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 6 ∧
      c'.data.regs regTmp1 =
        (if c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = 0 then 2 * bankSz P.w
         else c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) + 2 * bankSz P.w) ∧
      c'.data.regs regTmp2 =
        (if c.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) < bankSz P.w then
          c.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) + 2 * bankSz P.w
         else 2 * bankSz P.w) ∧
      ∀ rg : Fin P.regs, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have hPow := G.pow_eq
  have hSplit : queryAddrPre (fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ ptr))
      (fR (embStage fb3aJ1 P.hr₂ len)) (fR (embStage fb3aJ1 P.hr₂ outR)) curPC =
      [.copy regTmp1 regBank, .branch (.eq (fR (embStage fb3aJ1 P.hr₂ len)) regZero) (curPC + 3),
       .bin .add regTmp1 (fR (embStage fb3aJ1 P.hr₂ ptr)) regBank] ++
      [.copy regTmp2 regBank, .branch (.lt (fR (embStage fb3aJ1 P.hr₂ outR)) regBankSz) (curPC + 6),
       .jump (curPC + 7), .bin .add regTmp2 (fR (embStage fb3aJ1 P.hr₂ outR)) regBank] := rfl
  rw [hSplit] at hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hProg
  have hT1NeR : ∀ u : Fin P.R₂.r, fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ u) ≠ regTmp1 :=
    fun u => (sysReg_ne_fR 16 (by decide) _).symm
  have hT2NeR : ∀ u : Fin P.R₂.r, fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ u) ≠ regTmp2 :=
    fun u => (sysReg_ne_fR 17 (by decide) _).symm
  obtain ⟨c_mid, sMid, hpcM, hmemM, hqM, htcM, htM, hT1M, hFrM⟩ :=
    relocBankPtr_det (maxTime := maxTime) P G regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide)) hT1NeR
      hP1 c hpc (by omega) hSys hBank hPtr
  let c₄ : RAMCfg P.regs := ⟨curPC + 4, c_mid.data.set regTmp2 (2 * bankSz P.w), c_mid.time + 1, c_mid.queries, c_mid.touched⟩
  have s3 : DetNonQuery P.w P.prog maxTime c_mid c₄ := by
    have h := dnq_copy (w := P.w) (maxTime := maxTime) (v := 2 * bankSz P.w) c_mid
      (by rw [hpcM]; simpa using hP2 0 (by simp)) ((hFrM regBank (sysReg_ne (by decide))).trans hBank) (by omega)
    simpa [c₄, hpcM, show curPC + 3 + 1 = curPC + 4 by omega] using h
  have hOut4 : c₄.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) = c.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) := by
    simp [c₄, RAMData.set, Function.update_of_ne (hT2NeR outR), hFrM _ (hT1NeR outR)]
  have hBS4 : c₄.data.regs regBankSz = bankSz P.w := by
    simp [c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regBankSz : Fin P.regs) ≠ regTmp2),
      hFrM regBankSz (sysReg_ne (by decide)), hSys.2.2.2.1]
  by_cases houtLt : c.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) < bankSz P.w
  · let c₅ : RAMCfg P.regs := ⟨curPC + 6, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
    have s4 : DetNonQuery P.w P.prog maxTime c₄ c₅ :=
      dnq_branch_lt_true c₄ (by simpa [c₄, Nat.add_assoc] using hP2 1 (by simp)) (by rw [hOut4, hBS4]; exact houtLt) (by dsimp [c₄]; omega)
    have s6 := dnq_bin (w := P.w) (maxTime := maxTime) (v := c.data.regs (fR (embStage fb3aJ1 P.hr₂ outR)) + 2 * bankSz P.w) c₅ (by simpa [c₅, Nat.add_assoc] using hP2 3 (by simp))
      (by simp [c₅, c₄, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hT2NeR outR),
        Function.update_of_ne (sysReg_ne (by decide) : (regBank : Fin P.regs) ≠ regTmp2),
        hFrM _ (hT1NeR outR), hFrM regBank (sysReg_ne (by decide)), hBank])
      (by unfold Fits; omega) (by dsimp [c₅, c₄]; omega)
    exact ⟨_, sMid.trans (s3.trans (s4.trans s6)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; omega,
      by simp [c₅, c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regTmp1 : Fin P.regs) ≠ regTmp2), hT1M],
      by simp [RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩
  · let c₅ : RAMCfg P.regs := ⟨curPC + 5, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
    have s4 : DetNonQuery P.w P.prog maxTime c₄ c₅ :=
      dnq_branch_lt_false c₄ (by simpa [c₄, Nat.add_assoc] using hP2 1 (by simp)) (by rw [hOut4, hBS4]; exact houtLt) (by dsimp [c₄]; omega)
    have s5 := dnq_jump (w := P.w) (maxTime := maxTime) c₅ (by simpa [c₅, Nat.add_assoc] using hP2 2 (by simp)) (by dsimp [c₅, c₄]; omega)
    exact ⟨_, sMid.trans (s3.trans (s4.trans s5)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; omega,
      by simp [c₅, c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regTmp1 : Fin P.regs) ≠ regTmp2), hT1M],
      by simp [c₅, c₄, RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

/-- Direct `DetNonQuery` execution of `relocHaltCode` (`≤ 5` steps) for Bank-2 `R₂`. -/
theorem relocHaltCode_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime exitPC curPC : ℕ}
    {ptr len : Fin P.R₂.r}
    (hProg : ProgAt P.prog curPC
      (relocHaltCode (r_R := rChain) (r_A := P.r_A)
        (embStage fb3aJ1 P.hr₂ ptr) (embStage fb3aJ1 P.hr₂ len) exitPC curPC))
    (c : RAMCfg P.regs) (hpc : c.pc = curPC) (htime : c.time + 5 ≤ maxTime)
    (hSys : FB3ASysInv P c.data)
    (hBank : c.data.regs regBank = 2 * bankSz P.w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) < bankSz P.w) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 5 ∧
      c'.data.regs regOutPtr =
        (if c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = 0 then 2 * bankSz P.w
         else c.data.regs (fR (embStage fb3aJ1 P.hr₂ ptr)) + 2 * bankSz P.w) ∧
      c'.data.regs regOutLen = c.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) ∧
      ∀ rg : Fin P.regs, rg ≠ regOutPtr → rg ≠ regOutLen → c'.data.regs rg = c.data.regs rg := by
  have hSplit : relocHaltCode (r_R := rChain) (r_A := P.r_A)
      (embStage fb3aJ1 P.hr₂ ptr) (embStage fb3aJ1 P.hr₂ len) exitPC curPC =
      [.copy regOutPtr regBank, .branch (.eq (fR (embStage fb3aJ1 P.hr₂ len)) regZero) (curPC + 3),
       .bin .add regOutPtr (fR (embStage fb3aJ1 P.hr₂ ptr)) regBank] ++
      [.copy regOutLen (fR (embStage fb3aJ1 P.hr₂ len)), .jump exitPC] := rfl
  rw [hSplit] at hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hProg
  have hOPNeR : ∀ u : Fin P.R₂.r, fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ u) ≠ regOutPtr :=
    fun u => (sysReg_ne_fR 14 (by decide) _).symm
  obtain ⟨c_mid, sMid, hpcM, hmemM, hqM, htcM, htM, hOPM, hFrM⟩ :=
    relocBankPtr_det (maxTime := maxTime) P G regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) hOPNeR
      hP1 c hpc (by omega) hSys hBank hPtr
  have dTail := straightCfgRun_dnq_jump (w := P.w) (maxTime := maxTime)
    [.copy regOutLen (fR (embStage fb3aJ1 P.hr₂ len))] c_mid
    (by simpa using hP2) hpcM (by simp; omega) (by simp [straightRunOK, straightStepOK])
  exact ⟨_, sMid.trans dTail, rfl, hmemM, hqM, htcM, by dsimp [straightCfgRun, straightCfgStep]; omega,
    by simp [straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : (regOutPtr : Fin P.regs) ≠ regOutLen), hOPM],
    by simp [straightCfgRun, straightCfgStep, RAMData.set, hFrM _ (hOPNeR len)],
    fun rg h1 h2 => by simp [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

/-- Direct 6-step `DetNonQuery` execution of `stagePhaseRouterCode` inside `r1QSeg`
(phase `phIdx ∈ {0, 1, 2}`: `false :: _` → `r1MPrimHubPC`, `true :: _` → `r1GameQPC`). -/
theorem stagePhaseRouter_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (phIdx : ℕ) (hPh : phIdx < 3)
    (c : RAMCfg P.regs)
    (hpc : c.pc = P.r1QPC + 6 * phIdx)
    (hSys : FB3ASysInv P c.data)
    {hd : Bool} {tl : List Bool}
    (hBs : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = hd :: tl)
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = (if hd then P.r1GameQPC else P.r1MPrimHubPC) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs regAPtr) c.touched ∧
      c'.time ≤ c.time + 6 ∧
      c'.data.regs (sSavePh fb3aJ0) = phIdx ∧
      c'.data.regs (regHubCaller hrChain) = phIdx ∧
      ∀ rg : Fin P.regs, rg ≠ sSavePh fb3aJ0 → rg ≠ regHubCaller hrChain → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg := by
  have hwLo := G.hw_lo
  have h2pow : 4 ≤ 2 ^ P.w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hwLo)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hR1QP, _⟩ := P.prog_segments
  unfold FB3AParams.r1QSeg at hR1QP
  obtain ⟨hQ01, hQ2⟩ := ProgAt.split_append hR1QP
  obtain ⟨hQ0, hQ1⟩ := ProgAt.split_append hQ01
  have hSeg : ProgAt P.prog (P.r1QPC + 6 * phIdx)
      (stagePhaseRouterCode fb3aJ0 phIdx phIdx P.r1MPrimHubPC P.r1GameQPC) := by
    rcases phIdx with _ | _ | _ | n
    · simpa using hQ0
    · simpa using hQ1
    · simpa [Nat.add_assoc] using hQ2
    · omega
  let pre4 : RAMProgram P.regs :=
    [.const (sSavePh fb3aJ0) phIdx, .const (regHubCaller hrChain) phIdx,
     .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  have hSegEq : stagePhaseRouterCode fb3aJ0 phIdx phIdx P.r1MPrimHubPC P.r1GameQPC =
      (pre4 ++ [.branch (.eq regTmp1 regZero) P.r1MPrimHubPC]) ++ [.jump P.r1GameQPC] := rfl
  rw [hSegEq] at hSeg
  obtain ⟨hPre5, hJmp⟩ := ProgAt.split_append hSeg
  have hLenPos : 0 < c.data.regs regALen := by
    have h := unpackWords_length (w := P.w) (by omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hBs] at h; simp at h; omega
  have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = if hd then 1 else 0 := by
    have h0 := unpackWords_getElem (w := P.w) (by omega) c.data.mem
      (c.data.regs regAPtr) (c.data.regs regALen) 0 hLenPos
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hBs, List.getElem_cons_zero] at h0
    exact and_one_eq_of_testBit_zero h0.symm
  have hOK4 : straightRunOK P.w pre4 c := by
    simp only [pre4, straightRunOK, straightStepOK]; fb3a_eval_regs; rw [hSys.2.1, hBit0]
    exact ⟨by unfold Fits; omega, by unfold Fits; omega, trivial, by split_ifs <;> (unfold Fits; omega), trivial⟩
  let c₄ := straightCfgRun pre4 c
  have hT1_4 : c₄.data.regs regTmp1 = if hd then 1 else 0 := by
    dsimp only [c₄, pre4]; fb3a_eval_regs; rw [hSys.2.1, hBit0]
  have hFr4 : ∀ rg : Fin P.regs, rg ≠ sSavePh fb3aJ0 → rg ≠ regHubCaller hrChain → rg ≠ regTmp1 →
      c₄.data.regs rg = c.data.regs rg := fun rg h1 h2 h3 =>
    straightCfgRun_reg_frame pre4 c rg (by simp [pre4, writtenRegs, instrWrittenRegs, h1, h2, h3])
  have hZ4 : c₄.data.regs regZero = 0 := by dsimp only [c₄, pre4]; fb3a_eval_regs; exact hSys.1
  have hPh4 : c₄.data.regs (sSavePh fb3aJ0) = phIdx := by dsimp only [c₄, pre4]; fb3a_eval_regs
  have hHC4 : c₄.data.regs (regHubCaller hrChain) = phIdx := by dsimp only [c₄, pre4]; fb3a_eval_regs
  have hTc4 : c₄.touched = insert (c.data.regs regAPtr) c.touched := by
    dsimp only [c₄, pre4]; fb3a_eval_regs
  cases hd with
  | false =>
      have dAll := straightCfgRun_dnq_branch_eq (w := P.w) (maxTime := maxTime) pre4 regTmp1 regZero c hPre5 hpc
        (by simp [pre4]; omega) hOK4 (by rw [hT1_4, hZ4]; rfl)
      exact ⟨_, dAll, rfl, straightCfgRun_mem pre4 c (by simp [pre4, instrNoStore]),
        straightCfgRun_queries pre4 c, hTc4,
        by rw [straightCfgRun_time pre4 c (by simp [pre4, instrStraightTag])]; simp [pre4],
        hPh4, hHC4, hFr4⟩
  | true =>
      have hOK5 : straightRunOK P.w (pre4 ++ [.branch (.eq regTmp1 regZero) P.r1MPrimHubPC]) c := by
        have hStep : straightStepOK P.w (.branch (.eq regTmp1 regZero) P.r1MPrimHubPC) c₄ := by
          simp only [straightStepOK, hT1_4, hZ4]; decide
        dsimp only [c₄, pre4, straightCfgRun] at hStep
        exact ⟨hOK4.1, hOK4.2.1, hOK4.2.2.1, hOK4.2.2.2.1, hStep, trivial⟩
      have dAll := straightCfgRun_dnq_jump (w := P.w) (maxTime := maxTime)
        (pre4 ++ [.branch (.eq regTmp1 regZero) P.r1MPrimHubPC]) c hSeg hpc
        (by simp [pre4]; omega) hOK5
      exact ⟨_, dAll, rfl,
        by rw [straightCfgRun_append]; exact straightCfgRun_mem pre4 c (by simp [pre4, instrNoStore]),
        by rw [straightCfgRun_append]; exact straightCfgRun_queries pre4 c,
        by rw [straightCfgRun_append]; exact hTc4,
        by rw [straightCfgRun_time _ c (by simp [pre4, instrStraightTag])]; simp [pre4],
        by rw [straightCfgRun_append]; exact hPh4,
        by rw [straightCfgRun_append]; exact hHC4,
        fun rg h1 h2 h3 => by rw [straightCfgRun_append]; exact hFr4 rg h1 h2 h3⟩

/-- Shared 10-instruction halt-bridge helper (`advHaltSeg` and `r1HaltSeg`):
`extractBoolBitCode regBit ++ [.const regBank bankBase] ++ loadBoolAtBankCode regBit ++ [.jump targetPC]`. -/
theorem haltBridge_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {r₀ maxTime basePC bankBase targetPC : ℕ}
    (regBit : Fin P.regs)
    (hBitFR : ∃ j : Fin rChain, regBit = fR j)
    (hProg : ProgAt P.prog basePC
      (extractBoolBitCode regBit basePC ++ [.const regBank bankBase] ++
        loadBoolAtBankCode regBit ++ [.jump targetPC]))
    (hEndLe : basePC + 10 ≤ P.prog.length)
    (hBankTop : bankBase + bankSz P.w ≤ 3 * bankSz P.w)
    (snap : RAMSnapshot r₀) (c : RAMCfg P.regs)
    (hpc : c.pc = basePC)
    (hSys : FB3ASysInv P c.data)
    (hMemSnap : ∀ u < bankSz P.w, c.data.mem (bankBase + u) = snap.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let bs := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    let b := decodeOrDefault false bs
    ∃ (c₀ : RAMCfg r₀) (c' : RAMCfg P.regs),
      ramLoad P.w snap [b] = some c₀ ∧
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = targetPC ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      (∀ u < bankSz P.w, c'.data.mem (bankBase + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < bankBase ∨ bankBase + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      (∀ addr, c.data.mem addr < 2 ^ P.w → c'.data.mem addr < 2 ^ P.w) ∧
      c'.data.regs regBank = bankBase ∧
      (∀ rg : Fin P.regs, rg ≠ regBit → rg ≠ regBank → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪ {bankBase, bankBase + 1} ∧
      c'.time ≤ c.time + 10 := by
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  obtain ⟨jBit, rfl⟩ := hBitFR
  obtain ⟨hPreJ, hJmp⟩ := ProgAt.split_append hProg
  obtain ⟨hPreL, hLd⟩ := ProgAt.split_append hPreJ
  obtain ⟨hExt, hCB⟩ := ProgAt.split_append hPreL
  have hLd' : ProgAt P.prog (basePC + 6) (loadBoolAtBankCode (fR jBit)) := by
    simpa [Nat.add_assoc] using hLd
  have hCB' : P.prog[basePC + 5]? = some (.const regBank bankBase) := by
    simpa using hCB 0 (by simp)
  have hJmp' : P.prog[basePC + 9]? = some (.jump targetPC) := by
    simpa [Nat.add_assoc] using hJmp 0 (by simp)
  -- Step 1: `extractBoolBitCode` via `detNonQuery_of_halt_probe`
  have hEndExt : basePC + (extractBoolBitCode (r_A := P.r_A) (fR jBit) basePC).length ≤ P.prog.length := by
    simp; omega
  obtain ⟨c₁, hEx1, hpc1, hBit1, hFr1, hmem1, hq1, _, htc1, ht1⟩ :=
    extractBoolBitCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
      (by omega) (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _)
      (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      (progAt_probe hExt hEndExt) c hpc hSys.1 hSys.2.1 (by omega)
  have hZ1 : c₁.data.regs regZero = 0 := (hFr1 regZero (sysReg_ne_fR 0 (by decide) _)).trans hSys.1
  have d1 := detNonQuery_of_halt_probe regZero (by omega) hExt hEndExt
    (isBoundedDetInstr_extractBoolBit _ _) ⟨by omega, by simp; omega⟩ (by simpa using hpc1) hZ1
    (by omega) hEx1
  -- Step 2: `.const regBank bankBase`
  have hFitBB : Fits P.w bankBase := by unfold Fits; omega
  let c₂ : RAMCfg P.regs := ⟨basePC + 6, c₁.data.set regBank bankBase, c₁.time + 1, c₁.queries, c₁.touched⟩
  have d2 : DetNonQuery P.w P.prog maxTime c₁ c₂ := by
    simpa [c₂, hpc1] using dnq_const c₁ (by rw [hpc1]; exact hCB') hFitBB (by omega)
  -- Step 3: `loadBoolAtBankCode` via `detNonQuery_of_halt_probe`
  have hEndLd : (basePC + 6) + (loadBoolAtBankCode (r_A := P.r_A) (fR jBit)).length ≤ P.prog.length := by
    simp; omega
  have h1_2 : c₂.data.regs regOne = 1 := by
    simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regOne : Fin P.regs) ≠ regBank),
      hFr1 regOne (sysReg_ne_fR 1 (by decide) _), hSys.2.1]
  have hBit2 : c₂.data.regs (fR jBit) =
      if decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) then 1 else 0 := by
    simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne_fR 3 (by decide) _).symm, hBit1]
  obtain ⟨c₀, c₃, hLoad0, hEx3, hpc3, hc0pc, hc0t, hc0q, hc0r, hMem3, hOut3, hFits3, hFr3, hq3, htc3, ht3⟩ :=
    loadBoolAtBankCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
      (bankBase := bankBase) (bankSize := bankSz P.w) (basePC := basePC + 6) (by omega)
      (sysReg_ne_fR 16 (by decide) _).symm (by omega) (by omega) (progAt_probe hLd' hEndLd)
      snap (decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)))
      c₂ rfl h1_2 (by simp [c₂, RAMData.set]) hBit2 (fun u hu => by simp [c₂, RAMData.set, hmem1, hMemSnap u hu])
      (by dsimp [c₂]; omega)
  have hZ3 : c₃.data.regs regZero = 0 :=
    (hFr3 regZero (sysReg_ne (by decide))).trans
      (by simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regZero : Fin P.regs) ≠ regBank), hZ1])
  have d3 := detNonQuery_of_halt_probe regZero (by omega) hLd' hEndLd
    (isBoundedDetInstr_loadBoolAtBank _ _) ⟨le_rfl, Nat.le_add_right _ _⟩ (by simpa using hpc3) hZ3
    (by dsimp [c₂] at ht3; omega) hEx3
  -- Step 4: `.jump targetPC`
  let c₄ : RAMCfg P.regs := ⟨targetPC, c₃.data, c₃.time + 1, c₃.queries, c₃.touched⟩
  have d4 : DetNonQuery P.w P.prog maxTime c₃ c₄ :=
    dnq_jump c₃ (by rw [hpc3]; exact hJmp') (by dsimp [c₂] at ht3; omega)
  refine ⟨c₀, c₄, hLoad0, d1.trans (d2.trans (d3.trans d4)), rfl, hc0pc, hc0t, hc0q, hc0r,
    hMem3, fun addr ha => (hOut3 addr ha).trans (by simp [c₂, RAMData.set, hmem1]),
    fun addr ha => hFits3 addr (by simp [c₂, RAMData.set, hmem1]; exact ha),
    (hFr3 regBank (sysReg_ne (by decide))).trans (by simp [c₂, RAMData.set]),
    fun rg h1 h2 h3 => (hFr3 rg h3).trans (by simp [c₂, RAMData.set, Function.update_of_ne h2, hFr1 rg h1]),
    hq3.trans hq1, ?_, by dsimp [c₄, c₂] at ht3 ⊢; omega⟩
  intro x hx
  have hx' := htc3 hx
  simp only [c₂, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
  rcases hx' with hx1 | ⟨hxLo, hxHi⟩
  · have h1 := htc1 hx1
    simp only [Finset.mem_insert] at h1
    exact Or.inl h1
  · right; omega

/-- `advHaltSeg` (`A → R₁.finishP`, `≤ 10` steps). -/
theorem advHaltSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap1 : RAMSnapshot P.R₁.r) (c : RAMCfg P.regs)
    (hpc : c.pc = P.advHaltPC)
    (hSys : FB3ASysInv P c.data)
    (hMem1 : ∀ u < bankSz P.w, c.data.mem (bankSz P.w + u) = snap1.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg P.R₁.r) (c' : RAMCfg P.regs),
      ramLoad P.w snap1 [b] = some c₀ ∧
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = P.r1FinPC ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap1.data.regs ∧
      (∀ u < bankSz P.w, c'.data.mem (bankSz P.w + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < bankSz P.w ∨ bankSz P.w + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      (∀ addr, c.data.mem addr < 2 ^ P.w → c'.data.mem addr < 2 ^ P.w) ∧
      (∀ rg : Fin P.regs, rg ≠ sBit fb3aJ0 → rg ≠ regBank → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪ {bankSz P.w, bankSz P.w + 1} ∧
      c'.time ≤ c.time + 10 := by
  have hPC := P.pcEqs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAHP, _⟩ := P.prog_segments
  have hEnd : P.advHaltPC + 10 ≤ P.prog.length := by rw [P.prog_length_eq]; omega
  obtain ⟨c₀, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14, h15⟩ :=
    haltBridge_det P G (sBit fb3aJ0) ⟨_, rfl⟩ hAHP hEnd (by omega) snap1 c hpc hSys hMem1 hTime
  exact ⟨c₀, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15⟩

/-- `r1HaltSeg` (`R₁.finishP → R₂.finishP`, `≤ 10` steps, sets `regBank = 2 * bankSz P.w`). -/
theorem r1HaltSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap2 : RAMSnapshot P.R₂.r) (c : RAMCfg P.regs)
    (hpc : c.pc = P.r1HaltPC)
    (hSys : FB3ASysInv P c.data)
    (hMem2 : ∀ u < bankSz P.w, c.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg P.R₂.r) (c' : RAMCfg P.regs),
      ramLoad P.w snap2 [b] = some c₀ ∧
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = P.r2FinPC ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap2.data.regs ∧
      (∀ u < bankSz P.w, c'.data.mem (2 * bankSz P.w + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < 2 * bankSz P.w ∨ 2 * bankSz P.w + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      (∀ addr, c.data.mem addr < 2 ^ P.w → c'.data.mem addr < 2 ^ P.w) ∧
      c'.data.regs regBank = 2 * bankSz P.w ∧
      (∀ rg : Fin P.regs, rg ≠ sBit fb3aJ1 → rg ≠ regBank → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪ {2 * bankSz P.w, 2 * bankSz P.w + 1} ∧
      c'.time ≤ c.time + 10 := by
  have hPC := P.pcEqs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR1HP, _⟩ := P.prog_segments
  have hEnd : P.r1HaltPC + 10 ≤ P.prog.length := by rw [P.prog_length_eq]; omega
  exact haltBridge_det P G (sBit fb3aJ1) ⟨_, rfl⟩ hR1HP hEnd (by omega) snap2 c hpc hSys hMem2 hTime

/-- `advQSeg` (`A → R₁.handleP`, `56` instructions): aborts on `sFuel1 = 0` (`1` step) or stages
`A`'s query into `fb3aAdvQSlot` and `ramLoad`s Bank 1 (`≤ 42 * len + 16` steps). -/
theorem advQSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap1 : RAMSnapshot P.R₁.r) (c : RAMCfg P.regs)
    (hpc : c.pc = P.advQPC)
    (hSys : FB3ASysInv P c.data)
    (hFits : RAMDataFits P.w c.data)
    (hSrcBank : c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ bankSz P.w)
    (hSlotW : wordsFor P.w (c.data.regs regALen) + 1 ≤ P.slotWords)
    (hMem1 : ∀ u < bankSz P.w, c.data.mem (bankSz P.w + u) = snap1.data.mem u)
    (hTime : c.time + (42 * c.data.regs regALen + 16) ≤ maxTime) :
    let qBits := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    if c.data.regs (sFuel1 fb3aJ0) = 0 then
      ∃ c_ab : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
        c_ab.time = c.time + 1
    else
      ∃ (c₁_load : RAMCfg P.R₁.r) (c' : RAMCfg P.regs),
        ramLoad P.w snap1 qBits = some c₁_load ∧
        DetNonQuery P.w P.prog maxTime c c' ∧
        c'.pc = P.r1HandlePC ∧
        c₁_load.pc = 0 ∧ c₁_load.time = 0 ∧ c₁_load.queries = 0 ∧
        c₁_load.data.regs = snap1.data.regs ∧
        FB3ASysInv P c'.data ∧
        RAMDataFits P.w c'.data ∧
        c'.data.regs (sFuel1 fb3aJ0) = c.data.regs (sFuel1 fb3aJ0) - 1 ∧
        c'.data.regs regAdvSaveOut = c.data.regs regAOut ∧
        c'.data.regs regAdvSaveRet = c.data.regs regRetIdx ∧
        c'.data.regs regAdvSaveQLen = c.data.regs regALen ∧
        unpackWords P.w c'.data.mem (fb3aAdvQSlot P.w P.slotWords) (c.data.regs regALen) = qBits ∧
        (∀ u < bankSz P.w, c'.data.mem (bankSz P.w + u) = c₁_load.data.mem u) ∧
        (∀ addr < bankSz P.w, c'.data.mem addr = c.data.mem addr) ∧
        (∀ u < bankSz P.w, c'.data.mem (2 * bankSz P.w + u) = c.data.mem (2 * bankSz P.w + u)) ∧
        (∀ rg : Fin P.regs,
          rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr,
            regOutLen, regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg) ∧
        c'.queries = c.queries ∧
        (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c'.time ≤ c.time + (42 * c.data.regs regALen + 16) := by
  have hPC := P.pcEqs
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hSlotFit := G.hSlot_fit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hAdvQP, _⟩ := P.prog_segments
  unfold FB3AParams.advQSeg at hAdvQP
  obtain ⟨hP1, hJmp⟩ := ProgAt.split_append hAdvQP
  obtain ⟨hP2, hLoadP⟩ := ProgAt.split_append hP1
  obtain ⟨hP3, hBankP⟩ := ProgAt.split_append hP2
  obtain ⟨hHdrP, hStrP⟩ := ProgAt.split_append hP3
  let hdrCap : RAMProgram P.regs :=
    [.branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC, .bin .sub (sFuel1 fb3aJ0) (sFuel1 fb3aJ0) regOne]
  let hdr5 : RAMProgram P.regs :=
    [.copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
     .const regOutPtr (fb3aAdvQSlot P.w P.slotWords), .const regSrcB 0]
  have hHdrEq : ([RAMInstr.branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC,
      .bin .sub (sFuel1 fb3aJ0) (sFuel1 fb3aJ0) regOne,
      .copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
      .const regOutPtr (fb3aAdvQSlot P.w P.slotWords), .const regSrcB 0] : RAMProgram P.regs) =
      hdrCap ++ hdr5 := rfl
  rw [hHdrEq] at hHdrP
  obtain ⟨hCapP, hHdr5P⟩ := ProgAt.split_append hHdrP
  have hCap := capDecFall_dnq (w := P.w) (maxTime := maxTime) (sFuel1 fb3aJ0) regZero regOne c hCapP hpc
    hSys.1 hSys.2.1 (by unfold Fits; have := hFits.1 (sFuel1 fb3aJ0); omega) (by omega)
  split_ifs with hF0
  · simp only [hF0, ↓reduceIte] at hCap
    exact ⟨_, hCap, rfl, rfl, rfl, rfl⟩
  · simp only [hF0, ↓reduceIte] at hCap
    let s2 : RAMCfg P.regs := ⟨P.advQPC + 2, c.data.set (sFuel1 fb3aJ0) (c.data.regs (sFuel1 fb3aJ0) - 1),
      c.time + 2, c.queries, c.touched⟩
    have hFitSlot0 : Fits P.w (fb3aAdvQSlot P.w P.slotWords) := by unfold fb3aAdvQSlot fb3aSlot Fits; omega
    have hOK5 : straightRunOK P.w hdr5 s2 :=
      ⟨trivial, trivial, trivial, hFitSlot0, Nat.two_pow_pos P.w, trivial⟩
    let s7 := straightCfgRun hdr5 s2
    obtain ⟨d5, hpc7, ht7, hm7, hq7, htc7, hS7Fr'⟩ := straightSeg_pure (maxTime := maxTime) s2 s7 5
      (by simpa [hdrCap] using hHdr5P) rfl (by dsimp [s2]; omega) hOK5
      (by simp [hdr5, instrStraightTag]) (by simp [hdr5, instrNoMemOp])
    dsimp only [s2, RAMData.set] at hpc7 ht7 hm7 hq7 htc7
    have dHdr := hCap.trans d5
    have hS7Fr : ∀ rg : Fin P.regs,
        rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regSrcB] : List _) →
        s7.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      refine (hS7Fr' rg (by simp [hdr5, writtenRegs, instrWrittenRegs, hrg])).trans ?_
      simp [s2, RAMData.set, Function.update_of_ne hrg.1]
    have hS7Sys : FB3ASysInv P s7.data := hSys.of_frame hS7Fr (by fb3a_reg_val)
    have hS7AP : s7.data.regs regAPtr = c.data.regs regAPtr := hS7Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
    have hS7AL : s7.data.regs regALen = c.data.regs regALen := hS7Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
    have hS7Fuel : s7.data.regs (sFuel1 fb3aJ0) = c.data.regs (sFuel1 fb3aJ0) - 1 := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    have hS7AO : s7.data.regs regAdvSaveOut = c.data.regs regAOut := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    have hS7Ret : s7.data.regs regAdvSaveRet = c.data.regs regRetIdx := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    have hS7QL : s7.data.regs regAdvSaveQLen = c.data.regs regALen := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    have hS7OP : s7.data.regs regOutPtr = fb3aAdvQSlot P.w P.slotWords := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    have hS7SB : s7.data.regs regSrcB = 0 := by dsimp only [s7, s2, hdr5]; fb3a_eval_regs
    -- Step 2: `streamAppendCode`
    have hStrP' : ProgAt P.prog (P.advQPC + 7) (streamAppendCode regAPtr regALen regOutPtr regSrcB
        regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (P.advQPC + 7)) := by simpa using hStrP
    have hEndStr : (P.advQPC + 7) + (streamAppendCode (r := P.regs) regAPtr regALen regOutPtr regSrcB
        regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (P.advQPC + 7)).length ≤ P.prog.length := by
      rw [P.prog_length_eq]; simp [streamAppendCode]; omega
    have hSAR : StreamAppendRegs (r := P.regs) regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 := by
      refine ⟨by simp [sysReg, Fin.ext_iff], fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg, Fin.ext_iff]
    have hMemS7 : s7.data.mem = writeWords c.data.mem (s7.data.regs regOutPtr) (packBits P.w []) := by
      rw [hm7, packBits_nil]; funext x; simp [writeWords]
    obtain ⟨c_s, hExS, hpcS, _, hmemS, hqS, htcS, htS, hFrS⟩ :=
      streamAppendCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
        (by omega) hSAR (progAt_probe hStrP' hEndStr) c.data.mem [] s7 hpc7
        hS7Sys.1 hS7Sys.2.1 hS7Sys.2.2.1 hS7SB hMemS7
        (Or.inl (by rw [hS7AP, hS7AL, hS7OP]; unfold fb3aAdvQSlot fb3aSlot; omega))
        (by rw [hS7AL]; exact hFits.1 regALen) (by rw [hS7AP, hS7AL]; unfold Fits; omega)
        (by rw [hS7AL, List.length_nil, Nat.zero_add]; exact hFits.1 regALen)
        (by rw [hS7OP, hS7AL, List.length_nil, Nat.zero_add]; unfold fb3aAdvQSlot fb3aSlot Fits; omega)
        (by rw [hS7AL, ht7]; omega)
    have hZS : c_s.data.regs regZero = 0 := (hFrS regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7Sys.1
    have dStr := detNonQuery_of_halt_probe regZero (by omega) hStrP' hEndStr
      (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ _) ⟨by omega, by simp [streamAppendCode]; omega⟩
      (by simpa [streamAppendCode] using hpcS) hZS (by rw [hS7AL, ht7] at htS; omega) hExS
    -- Step 3: `.const regBank (bankSz P.w)`
    have hBankP' : P.prog[P.advQPC + 29]? = some (.const regBank (bankSz P.w)) := by
      simpa [Nat.add_assoc] using hBankP 0 (by simp)
    let c_b : RAMCfg P.regs := ⟨P.advQPC + 30, c_s.data.set regBank (bankSz P.w), c_s.time + 1, c_s.queries, c_s.touched⟩
    have dBank : DetNonQuery P.w P.prog maxTime c_s c_b := by
      simpa [c_b, hpcS] using dnq_const (w := P.w) (maxTime := maxTime) c_s
        (by rw [hpcS]; exact hBankP') (by unfold Fits; omega) (by rw [hS7AL, ht7] at htS; omega)
    -- Step 4: `ramLoadAtBankCode`
    have hLoadP' : ProgAt P.prog (P.advQPC + 30) (ramLoadAtBankCode regOutPtr regAdvSaveQLen (P.advQPC + 30)) := by
      simpa [Nat.add_assoc] using hLoadP
    have hEndLd : (P.advQPC + 30) + (ramLoadAtBankCode (r_R := rChain) (r_A := P.r_A)
        regOutPtr regAdvSaveQLen (P.advQPC + 30)).length ≤ P.prog.length := by
      rw [P.prog_length_eq]; simp; omega
    have hCbOP : c_b.data.regs regOutPtr = fb3aAdvQSlot P.w P.slotWords := by
      simp [c_b, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regOutPtr : Fin P.regs) ≠ regBank),
        hFrS regOutPtr (reg_not_mem_of_val (by fb3a_reg_val)), hS7OP]
    have hCbQL : c_b.data.regs regAdvSaveQLen = c.data.regs regALen := by
      simp [c_b, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regAdvSaveQLen : Fin P.regs) ≠ regBank),
        hFrS regAdvSaveQLen (reg_not_mem_of_val (by fb3a_reg_val)), hS7QL]
    have hCbSys : FB3ASysInv P c_b.data :=
      (hS7Sys.of_frame hFrS (by fb3a_reg_val)).set_of_val regBank _ (by fb3a_reg_val)
    have hSrcNM : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List (Fin P.regs)),
        regOutPtr ≠ x ∧ regAdvSaveQLen ≠ x := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨reg_ne_of_val (by fb3a_reg_val), reg_ne_of_val (by fb3a_reg_val)⟩
    obtain ⟨c_l, hExL, hpcL, hmemL, hqL, htcL, htL, hFrL⟩ :=
      ramLoadAtBankCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
        regOutPtr regAdvSaveQLen (P.advQPC + 30) (by omega) hSrcNM (progAt_probe hLoadP' hEndLd)
        c_b rfl hCbSys.1 hCbSys.2.1 hCbSys.2.2.1
        (Or.inr (by rw [hCbOP, hCbQL]; simp [c_b, RAMData.set, fb3aAdvQSlot, fb3aSlot]; omega))
        (by rw [hCbQL]; exact hFits.1 regALen)
        (by rw [hCbOP, hCbQL]; unfold fb3aAdvQSlot fb3aSlot Fits; omega)
        (by rw [hCbQL]; simp [c_b, RAMData.set]; unfold Fits; omega)
        (by rw [hCbQL]; rw [hS7AL, ht7] at htS; dsimp [c_b]; omega)
    have hZL : c_l.data.regs regZero = 0 := (hFrL regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hCbSys.1
    have dLd := detNonQuery_of_halt_probe regZero (by omega) hLoadP' hEndLd
      (isBoundedDetInstr_ramLoadAtBank _ _ _) ⟨le_rfl, Nat.le_add_right _ _⟩ (by simpa using hpcL) hZL
      (by rw [hCbQL] at htL; rw [hS7AL, ht7] at htS; dsimp [c_b] at htL; omega) hExL
    -- Step 5: `.jump P.r1HandlePC`
    let c_end : RAMCfg P.regs := ⟨P.r1HandlePC, c_l.data, c_l.time + 1, c_l.queries, c_l.touched⟩
    have dJmp : DetNonQuery P.w P.prog maxTime c_l c_end :=
      dnq_jump c_l (by rw [hpcL]; simpa [Nat.add_assoc] using hJmp 0 (by simp))
        (by rw [hCbQL] at htL; rw [hS7AL, ht7] at htS; dsimp [c_b] at htL; omega)
    have dAll := dHdr.trans (dStr.trans (dBank.trans (dLd.trans dJmp)))
    let qBits := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    have hQLen : qBits.length = c.data.regs regALen := unpackWords_length (by omega) _ _ _
    have hUnpS : unpackWords P.w c_s.data.mem (fb3aAdvQSlot P.w P.slotWords) (c.data.regs regALen) = qBits := by
      have hMemS' : c_s.data.mem = writeWords c.data.mem (fb3aAdvQSlot P.w P.slotWords) (packBits P.w qBits) := by
        rw [hmemS, hS7OP, hS7AP, hS7AL]; rfl
      rw [hMemS', ← hQLen]
      exact unpackWords_writeWords_packBits (w := P.w) (by omega) c.data.mem (fb3aAdvQSlot P.w P.slotWords) qBits
    have hUnpB : unpackWords P.w c_b.data.mem (c_b.data.regs regOutPtr) (c_b.data.regs regAdvSaveQLen) = qBits := by
      rw [hCbOP, hCbQL]; exact hUnpS
    have hLoad1 : ramLoad P.w snap1 qBits =
        some ⟨0, ⟨snap1.data.regs, writeWords snap1.data.mem 0 (qBits.length :: packBits P.w qBits)⟩,
          0, 0, snap1.touched ∪ Finset.range ((packBits P.w qBits).length + 1)⟩ := by
      unfold ramLoad
      have hF : Fits P.w qBits.length ∧ Fits P.w ((packBits P.w qBits).length + 1) := by
        rw [hQLen, packBits_length (by omega), hQLen]; unfold Fits; exact ⟨hFits.1 regALen, by omega⟩
      simp only [hF.1, hF.2, and_self, ↓reduceIte]
    have hMemL' : c_l.data.mem = writeWords c_s.data.mem (bankSz P.w) (qBits.length :: packBits P.w qBits) := by
      rw [hmemL, hUnpB]; simp [c_b, RAMData.set]
    have hPres7 : ∀ rg : Fin P.regs,
        rg ∉ ([regSrcB, regOutLen, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_end.data.regs rg = s7.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      refine (hFrL rg (by simp [hrg])).trans ?_
      simp [c_b, RAMData.set, Function.update_of_ne hrg.2.2.1, hFrS rg (by simp [hrg])]
    refine ⟨_, c_end, hLoad1, dAll, rfl, rfl, rfl, rfl, rfl,
      hCbSys.of_frame hFrL (by fb3a_reg_val), dAll.preserves_ramDataFits hFits,
      (hPres7 _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7Fuel,
      (hPres7 _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7AO,
      (hPres7 _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7Ret,
      (hPres7 _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7QL,
      ?_, ?_, ?_, ?_,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hPres7 rg (by simp [hrg])).trans (hS7Fr rg (by simp [hrg])),
      hqL.trans (hqS.trans hq7), ?_, ?_⟩
    · dsimp [c_end]; rw [hMemL']
      refine (unpackWords_congr (mem₁ := _) (mem₂ := c_s.data.mem) P.w (fb3aAdvQSlot P.w P.slotWords)
        (c.data.regs regALen) fun j hj => ?_).trans hUnpS
      apply writeWords_out; right
      rw [List.length_cons, packBits_length (by omega), hQLen]; unfold fb3aAdvQSlot fb3aSlot; omega
    · intro u hu; dsimp [c_end]; rw [hMemL']
      have hMemS1 : ∀ v < bankSz P.w, c_s.data.mem (bankSz P.w + v) = snap1.data.mem v := fun v hv => by
        rw [hmemS, hS7OP, writeWords_out _ _ _ _ (Or.inl (by unfold fb3aAdvQSlot fb3aSlot; omega))]
        exact hMem1 v hv
      have hRange : ∀ x ∈ Finset.Ico 0 (0 + (qBits.length :: packBits P.w qBits).length), x < bankSz P.w := by
        intro x hx; rw [Finset.mem_Ico, Nat.zero_add, List.length_cons, packBits_length (by omega), hQLen] at hx; omega
      simpa [show 0 < bankSz P.w by omega] using (writeWords_bank_eq (outR := 0) hMemS1 hRange).1 u hu
    · intro addr ha; dsimp [c_end]
      rw [hMemL', writeWords_out _ _ _ _ (Or.inl ha), hmemS, hS7OP,
        writeWords_out _ _ _ _ (Or.inl (by unfold fb3aAdvQSlot fb3aSlot; omega))]
    · intro u hu; dsimp [c_end]
      rw [hMemL', writeWords_out _ _ _ _ (Or.inr (by rw [List.length_cons, packBits_length (by omega), hQLen]; omega)),
        hmemS, hS7OP, writeWords_out _ _ _ _ (Or.inl (by unfold fb3aAdvQSlot fb3aSlot; omega))]
    · intro a ha
      have ha1 := htcL ha; rw [hCbOP, hCbQL] at ha1
      simp only [c_b, RAMData.set, Function.update_self, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha1
      rcases ha1 with ((rfl | haS) | ⟨_, ha2⟩) | ⟨_, ha3⟩
      · exact Or.inr (by omega)
      · have haS' := htcS haS; rw [hS7AP, hS7AL, hS7OP, htc7] at haS'
        simp only [List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at haS'
        rcases haS' with (ha0 | ⟨_, h1⟩) | ⟨_, h2⟩
        · exact Or.inl ha0
        · exact Or.inr (by omega)
        · exact Or.inr (by unfold fb3aAdvQSlot fb3aSlot at h2; omega)
      · exact Or.inr (by unfold fb3aAdvQSlot fb3aSlot at ha2; omega)
      · exact Or.inr (by omega)
    · rw [hCbQL] at htL; rw [hS7AL, ht7] at htS; dsimp [c_end, c_b] at htL ⊢; omega

/-- `advQRetSeg` (`R₁.handleP → A`, `54` instructions): aborts on `outLen > nAns0` (`2` steps) or
concatenates `qBits ++ outBits` into `regAdvSaveOut` in Bank 0 and jumps to `advDispPC`
(`≤ 21 * (qLen + outLen) + 14` steps). -/
theorem advQRetSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c : RAMCfg P.regs) (qBits : List Bool)
    (hpc : c.pc = P.advQRetPC)
    (hSys : FB3ASysInv P c.data)
    (hFits : RAMDataFits P.w c.data)
    (hQBits : unpackWords P.w c.data.mem (fb3aAdvQSlot P.w P.slotWords) (c.data.regs regAdvSaveQLen) = qBits)
    (hOutBank : bankSz P.w ≤ c.data.regs regAPtr ∧
      c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ 2 * bankSz P.w)
    (hDstBank : c.data.regs regAdvSaveOut +
      wordsFor P.w (c.data.regs regAdvSaveQLen + c.data.regs regALen) ≤ bankSz P.w)
    (hSlotW : wordsFor P.w (c.data.regs regAdvSaveQLen) ≤ P.slotWords)
    (hFitTot : Fits P.w (c.data.regs regAdvSaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs regAdvSaveQLen + c.data.regs regALen) + 14) ≤ maxTime) :
    let outBits := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    if min P.nAns0 (2 ^ P.w - 1) < c.data.regs regALen then
      ∃ c_ab : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧
        c_ab.time = c.time + 2
    else
      ∃ c' : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c' ∧
        c'.pc = P.advDispPC ∧
        FB3ASysInv P c'.data ∧
        RAMDataFits P.w c'.data ∧
        c'.data.regs regRetIdx = c.data.regs regAdvSaveRet ∧
        c'.data.regs regSrcB = (qBits ++ outBits).length ∧
        c'.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut) (packBits P.w (qBits ++ outBits)) ∧
        (∀ rg : Fin P.regs,
          rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
            regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg) ∧
        c'.queries = c.queries ∧
        (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c'.time ≤ c.time + (21 * (c.data.regs regAdvSaveQLen + c.data.regs regALen) + 14) := by
  have hPC := P.pcEqs
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hSlotFit := G.hSlot_fit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hRetP, _⟩ := P.prog_segments
  unfold FB3AParams.advQRetSeg at hRetP
  obtain ⟨hP1, hTail⟩ := ProgAt.split_append hRetP
  obtain ⟨hHdrP, hCatP⟩ := ProgAt.split_append hP1
  have hFitMin : Fits P.w (min P.nAns0 (2 ^ P.w - 1)) := by unfold Fits; have := Nat.two_pow_pos P.w; omega
  let s1 : RAMCfg P.regs := ⟨P.advQRetPC + 1, c.data.set regTmp1 (min P.nAns0 (2 ^ P.w - 1)), c.time + 1, c.queries, c.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by
    simpa [s1, hpc] using dnq_const c (by rw [hpc]; simpa using hHdrP 0 (by simp)) hFitMin (by omega)
  have hSys1 : FB3ASysInv P s1.data := hSys.set_of_val regTmp1 _ (by fb3a_reg_val)
  have hAL1 : s1.data.regs regALen = c.data.regs regALen := by
    simp [s1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regALen : Fin P.regs) ≠ regTmp1)]
  split_ifs with hGt
  · have d1 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s1 (by simpa using hHdrP 1 (by simp))
      (by rw [hAL1]; simpa [s1, RAMData.set] using hGt) (by dsimp [s1]; omega)
    exact ⟨_, d0.trans d1, rfl, hSys1, rfl, rfl⟩
  · let hdr6 : RAMProgram P.regs :=
      [.branch (.lt regTmp1 regALen) P.abortPC, .copy regOutPtr regAPtr, .copy regOutLen regALen,
       .const regStage (fb3aAdvQSlot P.w P.slotWords), .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut]
    have hHdrEq : ([RAMInstr.const regTmp1 (min P.nAns0 (2 ^ P.w - 1)),
        .branch (.lt regTmp1 regALen) P.abortPC, .copy regOutPtr regAPtr, .copy regOutLen regALen,
        .const regStage (fb3aAdvQSlot P.w P.slotWords), .copy regALen regAdvSaveQLen,
        .copy regAOut regAdvSaveOut] : RAMProgram P.regs) =
        [.const regTmp1 (min P.nAns0 (2 ^ P.w - 1))] ++ hdr6 := rfl
    rw [hHdrEq] at hHdrP
    obtain ⟨_, hHdr6P⟩ := ProgAt.split_append hHdrP
    have hFitSlot : Fits P.w (fb3aAdvQSlot P.w P.slotWords) := by unfold fb3aAdvQSlot fb3aSlot Fits; omega
    have hOK6 : straightRunOK P.w hdr6 s1 := by
      simp only [hdr6, straightRunOK, straightStepOK, hAL1]
      exact ⟨by simpa [s1, RAMData.set] using hGt, trivial, trivial, hFitSlot, trivial, trivial, trivial⟩
    let s7 := straightCfgRun hdr6 s1
    obtain ⟨d6, hpc7, ht7, hm7, hq7, htc7, hS7Fr'⟩ := straightSeg_pure (maxTime := maxTime) s1 s7 6
      (by simpa using hHdr6P) rfl (by dsimp [s1]; omega) hOK6
      (by simp [hdr6, instrStraightTag]) (by simp [hdr6, instrNoMemOp])
    dsimp only [s1, RAMData.set] at hpc7 ht7 hm7 hq7 htc7
    have dHdr := d0.trans d6
    have hS7Fr : ∀ rg : Fin P.regs,
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regTmp1] : List _) →
        s7.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      refine (hS7Fr' rg (by simp [hdr6, writtenRegs, instrWrittenRegs, hrg])).trans ?_
      simp [s1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2]
    have hS7Sys : FB3ASysInv P s7.data := hSys.of_frame hS7Fr (by fb3a_reg_val)
    have hS7St : s7.data.regs regStage = fb3aAdvQSlot P.w P.slotWords := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7AL : s7.data.regs regALen = c.data.regs regAdvSaveQLen := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7AO : s7.data.regs regAOut = c.data.regs regAdvSaveOut := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7OP : s7.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7OL : s7.data.regs regOutLen = c.data.regs regALen := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hCatP' : ProgAt P.prog (P.advQRetPC + 7) (concatPackToACode (P.advQRetPC + 7)) := by simpa using hCatP
    have hEndCat : (P.advQRetPC + 7) + (concatPackToACode (r_R := rChain) (r_A := P.r_A) (P.advQRetPC + 7)).length ≤ P.prog.length := by
      rw [P.prog_length_eq]; simp; omega
    obtain ⟨c_c, hExC, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩ :=
      concatPackToACode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
        (by omega) (progAt_probe hCatP' hEndCat) s7 hpc7 hS7Sys.1 hS7Sys.2.1 hS7Sys.2.2.1
        (Or.inr (by rw [hS7St, hS7AL, hS7AO]; unfold fb3aAdvQSlot fb3aSlot
                    have := wordsFor_mono P.w (show c.data.regs regAdvSaveQLen ≤ c.data.regs regAdvSaveQLen + c.data.regs regALen by omega); omega))
        (Or.inr (by rw [hS7OP, hS7AO, hS7AL, hS7OL]; omega))
        (by rw [hS7AL]; exact hFits.1 regAdvSaveQLen)
        (by rw [hS7St, hS7AL]; unfold fb3aAdvQSlot fb3aSlot Fits; omega)
        (by rw [hS7OL]; exact hFits.1 regALen) (by rw [hS7OP, hS7OL]; unfold Fits; omega)
        (by rw [hS7AL, hS7OL]; exact hFitTot) (by rw [hS7AO, hS7AL, hS7OL]; unfold Fits; omega)
        (by rw [hS7AL, hS7OL, ht7]; omega)
    have hZC : c_c.data.regs regZero = 0 := (hFrC regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hS7Sys.1
    have dCat := detNonQuery_of_halt_probe regZero (by omega) hCatP' hEndCat
      (isBoundedDetInstr_concatPackToA _) ⟨by omega, by simp; omega⟩ (by simpa using hpcC) hZC
      (by rw [hS7AL, hS7OL, ht7] at htC; omega) hExC
    have hRetVal : c_c.data.regs regAdvSaveRet = c.data.regs regAdvSaveRet :=
      (hFrC _ (reg_not_mem_of_val (by fb3a_reg_val))).trans (hS7Fr _ (reg_not_mem_of_val (by fb3a_reg_val)))
    have dTail := straightCfgRun_dnq_jump (w := P.w) (maxTime := maxTime) [.copy regRetIdx regAdvSaveRet] c_c
      (by simpa [Nat.add_assoc] using hTail) (by rw [hpcC]; omega)
      (by rw [hS7AL, hS7OL, ht7] at htC; simp; omega) (by simp [straightRunOK, straightStepOK])
    have dAll := dHdr.trans (dCat.trans dTail)
    have hQUnp : unpackWords P.w s7.data.mem (s7.data.regs regStage) (s7.data.regs regALen) = qBits := by
      rw [hm7, hS7St, hS7AL]; exact hQBits
    have hOUnp : unpackWords P.w s7.data.mem (s7.data.regs regOutPtr) (s7.data.regs regOutLen) =
        unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
      rw [hm7, hS7OP, hS7OL]
    refine ⟨_, dAll, rfl,
      (hS7Sys.of_frame hFrC (by fb3a_reg_val)).set_of_val regRetIdx _ (by fb3a_reg_val),
      dAll.preserves_ramDataFits hFits,
      by simp [straightCfgRun, straightCfgStep, RAMData.set, hRetVal],
      by simp [straightCfgRun, straightCfgStep, RAMData.set,
        Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regSrcB : Fin P.regs) ≠ regRetIdx), hSBc, hQUnp, hOUnp],
      by dsimp only [straightCfgRun, straightCfgStep, RAMData.set]; rw [hmemC, hQUnp, hOUnp, hm7, hS7AO],
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.1]
        exact (hFrC rg (by simp [hrg])).trans (hS7Fr rg (by simp [hrg])),
      hqC.trans hq7, ?_, by rw [hS7AL, hS7OL, ht7] at htC; dsimp [straightCfgRun, straightCfgStep]; omega⟩
    · intro a ha
      have ha1 := htcC ha; rw [hS7St, hS7AL, hS7OP, hS7OL, hS7AO, htc7] at ha1
      simp only [Finset.mem_union, Finset.mem_Ico] at ha1
      rcases ha1 with ((ha0 | ⟨_, h1⟩) | ⟨_, h2⟩) | ⟨_, h3⟩
      · exact Or.inl ha0
      · exact Or.inr (by unfold fb3aAdvQSlot fb3aSlot at h1; omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)

/-- `r1GameQSeg` (`R₁ → R₂.handleP`, `71` instructions): strips leading `true` tag bit into
`fb3aR1QSlot`, guards `len ≤ nIO` + `fbKindGuardCode` (`stepBhCounts`), and `ramLoad`s Bank 2
(`≤ 22 * len + 40` steps). -/
theorem r1GameQSeg_det {S : Setup} {ℓ : ℕ}
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap2 : RAMSnapshot P.R₂.r) (c : RAMCfg P.regs) (gq : (BhGA S ℓ).Domain)
    (hpc : c.pc = P.r1GameQPC)
    (hSys : FB3ASysInv P c.data)
    (hFits : RAMDataFits P.w c.data)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode gq)
    (hSrcBank : bankSz P.w ≤ c.data.regs regAPtr ∧
      c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ 2 * bankSz P.w)
    (hSlotW : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords)
    (hMem2 : ∀ u < bankSz P.w, c.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hTime : c.time + (22 * (BitCodec.encode gq).length + 40) ≤ maxTime) :
    if min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length then
      ∃ c_ab : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧
        (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c_ab.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40)
    else
      match stepBhCounts (c.data.regs fbBhTot) (c.data.regs fbKindCnt0) (c.data.regs fbKindCnt1) gq with
      | none =>
          ∃ c_ab : RAMCfg P.regs,
            DetNonQuery P.w P.prog maxTime c c_ab ∧
            c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧
            (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
            c_ab.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40)
      | some (fuel', c0', c1') =>
          ∃ (c₂_load : RAMCfg P.R₂.r) (c' : RAMCfg P.regs),
            ramLoad P.w snap2 (BitCodec.encode gq) = some c₂_load ∧
            DetNonQuery P.w P.prog maxTime c c' ∧
            c'.pc = P.r2HandlePC ∧
            c₂_load.pc = 0 ∧ c₂_load.time = 0 ∧ c₂_load.queries = 0 ∧
            c₂_load.data.regs = snap2.data.regs ∧
            FB3ASysInv P c'.data ∧
            RAMDataFits P.w c'.data ∧
            c'.data.regs regBank = 2 * bankSz P.w ∧
            c'.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut ∧
            c'.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx ∧
            c'.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length ∧
            c'.data.regs fbBhTot = fuel' ∧
            c'.data.regs fbKindCnt0 = c0' ∧
            c'.data.regs fbKindCnt1 = c1' ∧
            unpackWords P.w c'.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length =
              BitCodec.encode gq ∧
            (∀ u < bankSz P.w, c'.data.mem (2 * bankSz P.w + u) = c₂_load.data.mem u) ∧
            (∀ addr < 2 * bankSz P.w, c'.data.mem addr = c.data.mem addr) ∧
            (∀ u < P.slotWords, c'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
              c.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
            (∀ rg : Fin P.regs,
              rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0,
                fbKindCnt1, regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank,
                regCur, regTmp1, regTmp2, regTmp3] : List _) →
              c'.data.regs rg = c.data.regs rg) ∧
            c'.queries = c.queries ∧
            (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
            c'.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40) := by
  have hPC := P.pcEqs
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hSlotFit := G.hSlot_fit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGQP, _⟩ := P.prog_segments
  unfold FB3AParams.r1GameQSeg at hGQP
  obtain ⟨hP1, hJmp⟩ := ProgAt.split_append hGQP
  obtain ⟨hP2, hLoadP⟩ := ProgAt.split_append hP1
  obtain ⟨hP3, hBankP⟩ := ProgAt.split_append hP2
  obtain ⟨hP4, hKgP⟩ := ProgAt.split_append hP3
  obtain ⟨hP5, hLenP⟩ := ProgAt.split_append hP4
  obtain ⟨hHdrP, hShrP⟩ := ProgAt.split_append hP5
  have hRawLen : c.data.regs regALen = (BitCodec.encode gq).length + 1 := by
    have h := unpackWords_length (w := P.w) (by omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h; simp at h; omega
  have hDivLe : 11 * ((c.data.regs regALen - 1) / P.w) ≤ (BitCodec.encode gq).length := by
    rw [hRawLen, Nat.add_sub_cancel]
    have h1 : (BitCodec.encode gq).length / P.w * P.w ≤ (BitCodec.encode gq).length := Nat.div_mul_le_self _ _
    have h2 : 11 * ((BitCodec.encode gq).length / P.w) ≤ (BitCodec.encode gq).length / P.w * P.w := by
      calc 11 * ((BitCodec.encode gq).length / P.w) = ((BitCodec.encode gq).length / P.w) * 11 := Nat.mul_comm _ _
        _ ≤ ((BitCodec.encode gq).length / P.w) * P.w := Nat.mul_le_mul_left _ (by omega)
    omega
  -- Step 1: 5 header setup instructions (`r1GameQPC .. +4`)
  let hdr5 : RAMProgram P.regs :=
    [.copy (sSaveOut fb3aJ0) regAOut, .copy (sSaveRet fb3aJ0) regRetIdx,
     .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (fb3aR1QSlot P.w P.slotWords)]
  have hFitSlot1 : Fits P.w (fb3aR1QSlot P.w P.slotWords) := by unfold fb3aR1QSlot fb3aSlot Fits; omega
  have hOK5 : straightRunOK P.w hdr5 c := by simp [hdr5, straightRunOK, straightStepOK, hFitSlot1]
  let s5 := straightCfgRun hdr5 c
  obtain ⟨dHdr, hpc5, ht5, hm5, hq5, htc5, hS5Fr'⟩ := straightSeg_pure (maxTime := maxTime) c s5 5 hHdrP hpc
    (by omega) hOK5 (by simp [instrStraightTag]) (by simp [instrNoMemOp])
  have hS5Fr : ∀ rg : Fin P.regs,
      rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, regOutPtr, regOutLen, regStage] : List _) →
      s5.data.regs rg = c.data.regs rg := fun rg hrg => hS5Fr' rg (by simp [writtenRegs, instrWrittenRegs, hrg])
  have hS5Sys : FB3ASysInv P s5.data := hSys.of_frame hS5Fr (by fb3a_reg_val)
  have hS5SO : s5.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5SR : s5.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5OL : s5.data.regs regOutLen = c.data.regs regALen := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5St : s5.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by dsimp only [s5, hdr5]; fb3a_eval_regs
  -- Step 2: `wordShiftRight1PackCode` (`r1GameQPC + 5 .. + 28`)
  have hShrP' : ProgAt P.prog (P.r1GameQPC + 5) (wordShiftRight1PackCode (P.r1GameQPC + 5)) := by simpa using hShrP
  have hEndShr : (P.r1GameQPC + 5) + (wordShiftRight1PackCode (r_R := rChain) (r_A := P.r_A) (P.r1GameQPC + 5)).length ≤ P.prog.length := by
    rw [P.prog_length_eq]; simp; omega
  obtain ⟨c_s, hExS, hpcS, _hStS, hSBS, hMemS, hqS, htcS, htS, hFrS⟩ :=
    wordShiftRight1PackCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
      (by omega) (progAt_probe hShrP' hEndShr) s5 hpc5 hS5Sys.1 hS5Sys.2.1 hS5Sys.2.2.1
      (by rw [hS5OL, hRawLen]; omega) (by rw [hS5OL]; exact hFits.1 regALen) (fun j _ => by rw [hm5]; exact hFits.2 _)
      (Or.inl (by rw [hS5OP, hS5OL, hS5St]; unfold fb3aR1QSlot fb3aSlot; omega))
      (by rw [hS5OP, hS5OL]; unfold Fits; omega)
      (by rw [hS5St, hS5OL, hRawLen]; simp only [Nat.add_sub_cancel]; unfold fb3aR1QSlot fb3aSlot Fits; omega)
      (by rw [hS5OL, ht5]; omega)
  have hZS : c_s.data.regs regZero = 0 := (hFrS regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hS5Sys.1
  have dShr := detNonQuery_of_halt_probe regZero (by omega) hShrP' hEndShr
    (isBoundedDetInstr_wordShiftRight1 _) ⟨by omega, by simp; omega⟩ (by simpa using hpcS) hZS
    (by rw [hS5OL, ht5] at htS; omega) hExS
  have dToS := dHdr.trans dShr
  have hSysS : FB3ASysInv P c_s.data := hS5Sys.of_frame hFrS (by fb3a_reg_val)
  have hUnp5 : unpackWords P.w s5.data.mem (s5.data.regs regOutPtr) (s5.data.regs regOutLen) =
      true :: BitCodec.encode gq := by rw [hm5, hS5OP, hS5OL]; exact hUnp
  have hMemS' : c_s.data.mem = writeWords c.data.mem (fb3aR1QSlot P.w P.slotWords) (packBits P.w (BitCodec.encode gq)) := by
    rw [hMemS, hUnp5, hm5, hS5St]; rfl
  have hMemOutS : ∀ addr, (addr < fb3aR1QSlot P.w P.slotWords ∨
      fb3aR1QSlot P.w P.slotWords + wordsFor P.w (BitCodec.encode gq).length ≤ addr) →
      c_s.data.mem addr = c.data.mem addr := fun addr ha => by
    rw [hMemS']; apply writeWords_out; rw [packBits_length (by omega)]; exact ha
  have hUnpS' : unpackWords P.w c_s.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length =
      BitCodec.encode gq := by
    rw [hMemS']; exact unpackWords_writeWords_packBits (by omega) c.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq)
  have hSBSEq : c_s.data.regs regSrcB = (BitCodec.encode gq).length := by rw [hSBS, hS5OL, hRawLen]; omega
  have hTcS : ∀ a ∈ c_s.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w := fun a ha => by
    have ha1 := htcS ha; rw [hS5OP, hS5OL, hS5St, htc5] at ha1
    simp only [Finset.mem_union, Finset.mem_Ico] at ha1
    rcases ha1 with (ha0 | ⟨_, h1⟩) | ⟨_, h2⟩
    · exact Or.inl ha0
    · exact Or.inr (by omega)
    · exact Or.inr (by rw [hRawLen, Nat.add_sub_cancel] at h2; unfold fb3aR1QSlot fb3aSlot at h2; omega)
  -- Step 3: 3 length-guard instructions (`r1GameQPC + 29 .. + 31`)
  let lenPre : RAMProgram P.regs := [.copy (sSaveQLen fb3aJ0) regSrcB, .const regTmp1 (min P.nIO (2 ^ P.w - 1))]
  have hLenEq : ([RAMInstr.copy (sSaveQLen fb3aJ0) regSrcB, .const regTmp1 (min P.nIO (2 ^ P.w - 1)),
      .branch (.lt regTmp1 regSrcB) P.abortPC] : RAMProgram P.regs) =
      lenPre ++ [.branch (.lt regTmp1 regSrcB) P.abortPC] := rfl
  rw [hLenEq] at hLenP
  have hFitNIO : Fits P.w (min P.nIO (2 ^ P.w - 1)) := by unfold Fits; have := Nat.two_pow_pos P.w; omega
  have hOKLen : straightRunOK P.w lenPre c_s := by simp [lenPre, straightRunOK, straightStepOK, hFitNIO]
  let l2 := straightCfgRun lenPre c_s
  have hL2SB : l2.data.regs regSrcB = (BitCodec.encode gq).length :=
    (straightCfgRun_reg_frame lenPre c_s regSrcB (reg_not_mem_of_val (by simp only [lenPre]; fb3a_reg_val))).trans hSBSEq
  have hL2T1 : l2.data.regs regTmp1 = min P.nIO (2 ^ P.w - 1) := by simp [l2, lenPre, straightCfgRun, straightCfgStep, RAMData.set]
  have hSysL2 : FB3ASysInv P l2.data := hSysS.of_frame (fun rg h => straightCfgRun_reg_frame lenPre c_s rg h) (by simp only [lenPre]; fb3a_reg_val)
  have htcL2 : l2.touched = c_s.touched := straightCfgRun_touched lenPre c_s (by simp [lenPre, instrNoMemOp])
  have htL2 : l2.time = c_s.time + 2 := by rw [straightCfgRun_time lenPre c_s (by simp [lenPre, instrStraightTag])]; rfl
  split_ifs with hGtIO
  · have dAb := straightCfgRun_dnq_branch_lt (w := P.w) (maxTime := maxTime) lenPre regTmp1 regSrcB c_s
      (by simpa [Nat.add_assoc] using hLenP) (by rw [hpcS]; omega) (by rw [hS5OL, ht5] at htS; simp [lenPre]; omega)
      hOKLen (by rw [hL2T1, hL2SB]; exact hGtIO)
    exact ⟨_, dToS.trans dAb, rfl, hSysL2, by simpa [l2, htcL2] using hTcS,
      by rw [hS5OL, ht5] at htS; change l2.time + 1 ≤ _; rw [htL2]; omega⟩
  · -- Step 4: `fbKindGuardCode` (`r1GameQPC + 32 .. + 43`)
    let kgPC := P.r1GameQPC + 32
    have hOKLen3 : straightRunOK P.w (lenPre ++ [.branch (.lt regTmp1 regSrcB) P.abortPC]) c_s := by
      simp only [lenPre, List.cons_append, List.nil_append, straightRunOK, straightStepOK, straightCfgStep]
      exact ⟨trivial, hFitNIO, by simpa [l2, lenPre, straightCfgRun, straightCfgStep] using (show ¬ l2.data.regs regTmp1 < l2.data.regs regSrcB by rw [hL2T1, hL2SB]; exact hGtIO), trivial⟩
    let l3 := straightCfgRun (lenPre ++ [.branch (.lt regTmp1 regSrcB) P.abortPC]) c_s
    obtain ⟨dL3, hpcL3', htL3', hmL3, hqL3', htcL3, hL3Fr'⟩ :=
      straightSeg_pure (maxTime := maxTime) (basePC := P.r1GameQPC + 29) c_s l3 3
        (by simpa [Nat.add_assoc] using hLenP) (by rw [hpcS])
        (by rw [hS5OL, ht5] at htS; omega) hOKLen3
        (by simp [lenPre, instrStraightTag]) (by simp [lenPre, instrNoMemOp])
    have dToL3 := dToS.trans dL3
    have hpcL3 : l3.pc = kgPC := hpcL3'
    have htL3 : l3.time = c_s.time + 3 := htL3'
    have hqL3 : l3.queries = c.queries := hqL3'.trans (hqS.trans hq5)
    have hL3Fr : ∀ rg : Fin P.regs,
        rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, regOutPtr, regOutLen,
          regStage, regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        l3.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hL3Fr' rg (by simp [lenPre, writtenRegs, instrWrittenRegs, hrg])).trans
        ((hFrS rg (by simp [hrg])).trans (hS5Fr rg (by simp [hrg])))
    have hSysL3 : FB3ASysInv P l3.data := hSys.of_frame hL3Fr (by fb3a_reg_val)
    have hSt3 : l3.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by
      dsimp only [l3, lenPre]; fb3a_eval_regs; exact (hFrS _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS5St
    have hQL3 : l3.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length := by
      dsimp only [l3, lenPre]; fb3a_eval_regs; exact hSBSEq
    have hSO3 : l3.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut := by
      dsimp only [l3, lenPre]; fb3a_eval_regs; exact (hFrS _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS5SO
    have hSR3 : l3.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx := by
      dsimp only [l3, lenPre]; fb3a_eval_regs; exact (hFrS _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hS5SR
    have hBhTot3 : l3.data.regs fbBhTot = c.data.regs fbBhTot := hL3Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
    have hCnt0_3 : l3.data.regs fbKindCnt0 = c.data.regs fbKindCnt0 := hL3Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
    have hCnt1_3 : l3.data.regs fbKindCnt1 = c.data.regs fbKindCnt1 := hL3Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
    -- Split `fbKindGuardCode` into cap-check(fbBhTot) + mask4 + br + cap-check(cnt0) + cap-check(cnt1)
    let kgTot : RAMProgram P.regs := [.branch (.eq fbBhTot regZero) P.abortPC, .bin .sub fbBhTot fbBhTot regOne]
    let kgMask : RAMProgram P.regs :=
      [.load regCur regStage, .const regTmp3 4095, .bin .and regTmp1 regCur regTmp3, .const regTmp3 860]
    let kgC0 : RAMProgram P.regs := [.branch (.eq fbKindCnt0 regZero) P.abortPC, .bin .sub fbKindCnt0 fbKindCnt0 regOne, .jump (kgPC + 12)]
    let kgC1 : RAMProgram P.regs := [.branch (.eq fbKindCnt1 regZero) P.abortPC, .bin .sub fbKindCnt1 fbKindCnt1 regOne]
    have hKgP' : ProgAt P.prog kgPC
        (kgTot ++ (kgMask ++ ([.branch (.eq regTmp1 regTmp3) (kgPC + 10)] ++ (kgC0 ++ kgC1)))) := by
      simpa [kgPC, kgTot, kgMask, kgC0, kgC1, fbKindGuardCode, Nat.add_assoc] using hKgP
    obtain ⟨hKgTot, hKgR1⟩ := ProgAt.split_append hKgP'
    obtain ⟨hKgMask, hKgR2⟩ := ProgAt.split_append hKgR1
    obtain ⟨hKgBr, hKgR3⟩ := ProgAt.split_append hKgR2
    obtain ⟨hKgC0, hKgC1⟩ := ProgAt.split_append hKgR3
    have hCapTot := capDecFall_dnq (w := P.w) (maxTime := maxTime) fbBhTot regZero regOne l3 hKgTot hpcL3
      hSysL3.1 hSysL3.2.1 (by rw [hBhTot3]; unfold Fits; have := hFits.1 fbBhTot; omega)
      (by rw [hS5OL, ht5] at htS; omega)
    rw [hBhTot3] at hCapTot
    by_cases hFuel0 : c.data.regs fbBhTot = 0
    · simp only [stepBhCounts, hFuel0, ↓reduceIte] at hCapTot ⊢
      exact ⟨_, dToL3.trans hCapTot, rfl, hSysL3, by rw [htcL3]; exact hTcS, by rw [hS5OL, ht5] at htS; dsimp only; omega⟩
    · simp only [hFuel0, ↓reduceIte] at hCapTot
      let g2 : RAMCfg P.regs := ⟨kgPC + 2, l3.data.set fbBhTot (c.data.regs fbBhTot - 1), l3.time + 2, l3.queries, l3.touched⟩
      have hFit4095 : Fits P.w 4095 := by
        unfold Fits; calc 4095 < 2 ^ 12 := by decide
          _ ≤ 2 ^ P.w := Nat.pow_le_pow_right (by decide) (by omega)
      have hFit860 : Fits P.w 860 := by unfold Fits at hFit4095 ⊢; omega
      let w0 := c_s.data.mem (fb3aR1QSlot P.w P.slotWords)
      have hStG2 : g2.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by dsimp only [g2]; fb3a_eval_regs; exact hSt3
      have hOKMask : straightRunOK P.w kgMask g2 := by
        simp only [kgMask, straightRunOK, straightStepOK]; fb3a_eval_regs
        exact ⟨trivial, hFit4095, by unfold Fits at hFit4095 ⊢; have := Nat.and_le_right (n := g2.data.mem (g2.data.regs regStage)) (m := 4095); omega, hFit860, trivial⟩
      let g6 := straightCfgRun kgMask g2
      obtain ⟨dMask, hpcG6, htG6', hmG6', hqG6', hG6Fr'⟩ := straightSeg_noStore (maxTime := maxTime) g2 g6 4
        (by simpa [kgTot] using hKgMask) rfl (by rw [hS5OL, ht5] at htS; dsimp [g2]; omega) hOKMask
        (by simp [kgMask, instrStraightTag]) (by simp [kgMask, instrNoStore])
      have dPre6 : DetNonQuery P.w P.prog maxTime l3 g6 := hCapTot.trans dMask
      have htG6 : g6.time = c_s.time + 9 := by dsimp only [g2] at htG6'; omega
      have hmG6 : g6.data.mem = c_s.data.mem := hmG6'.trans hmL3
      have hqG6 : g6.queries = c.queries := hqG6'.trans hqL3
      have hG6Tc : ∀ a ∈ g6.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w := fun a ha => by
        simp only [g6, kgMask, straightCfgRun, straightCfgStep, Finset.mem_insert] at ha
        rw [hStG2, show g2.touched = c_s.touched from htcL3] at ha
        rcases ha with rfl | ha'; exact Or.inr (by unfold fb3aR1QSlot fb3aSlot; omega); exact hTcS a ha'
      have hG6Fr : ∀ rg : Fin P.regs,
          rg ∉ ([fbBhTot, regCur, regTmp1, regTmp3] : List _) → g6.data.regs rg = l3.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        refine (hG6Fr' rg (by simp [kgMask, writtenRegs, instrWrittenRegs, hrg])).trans ?_
        simp [g2, RAMData.set, Function.update_of_ne hrg.1]
      have hG6Tot : g6.data.regs fbBhTot = c.data.regs fbBhTot - 1 := by dsimp only [g6, g2, kgMask]; fb3a_eval_regs
      have hG6Mask : g6.data.regs regTmp1 = w0 &&& 4095 ∧ g6.data.regs regTmp3 = 860 := by
        constructor <;> (dsimp only [g6, kgMask]; fb3a_eval_regs; try rw [hStG2, show g2.data.mem = c_s.data.mem from hmL3])
      have hSysG6 : FB3ASysInv P g6.data := hSysL3.of_frame hG6Fr (by fb3a_reg_val)
      have hMaskIff : w0 &&& 4095 = 860 ↔ bhQueryKind gq = 1 := bhQueryKind_mask_iff (by omega) gq hUnpS'
      -- Shared continuation from `kgPC + 12` (`r1GameQPC + 44`)
      have hFinish : ∀ (c_k : RAMCfg P.regs) (c0' c1' : ℕ),
          DetNonQuery P.w P.prog maxTime g6 c_k →
          c_k.pc = kgPC + 12 → c_k.data.mem = c_s.data.mem → c_k.queries = c.queries →
          c_k.touched = g6.touched → c_k.time ≤ g6.time + 4 →
          c_k.data.regs fbKindCnt0 = c0' → c_k.data.regs fbKindCnt1 = c1' →
          (∀ rg : Fin P.regs, rg ≠ fbKindCnt0 → rg ≠ fbKindCnt1 → c_k.data.regs rg = g6.data.regs rg) →
          ∃ (c₂_load : RAMCfg P.R₂.r) (c' : RAMCfg P.regs),
            ramLoad P.w snap2 (BitCodec.encode gq) = some c₂_load ∧
            DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.r2HandlePC ∧
            c₂_load.pc = 0 ∧ c₂_load.time = 0 ∧ c₂_load.queries = 0 ∧
            c₂_load.data.regs = snap2.data.regs ∧
            FB3ASysInv P c'.data ∧ RAMDataFits P.w c'.data ∧
            c'.data.regs regBank = 2 * bankSz P.w ∧
            c'.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut ∧
            c'.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx ∧
            c'.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length ∧
            c'.data.regs fbBhTot = c.data.regs fbBhTot - 1 ∧
            c'.data.regs fbKindCnt0 = c0' ∧ c'.data.regs fbKindCnt1 = c1' ∧
            unpackWords P.w c'.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length =
              BitCodec.encode gq ∧
            (∀ u < bankSz P.w, c'.data.mem (2 * bankSz P.w + u) = c₂_load.data.mem u) ∧
            (∀ addr < 2 * bankSz P.w, c'.data.mem addr = c.data.mem addr) ∧
            (∀ u < P.slotWords, c'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
              c.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
            (∀ rg : Fin P.regs,
              rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0,
                fbKindCnt1, regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank,
                regCur, regTmp1, regTmp2, regTmp3] : List _) →
              c'.data.regs rg = c.data.regs rg) ∧
            c'.queries = c.queries ∧
            (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
            c'.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40) := by
        intro c_k c0' c1' dKg hpcK hmemK hqK htcK htK hc0K hc1K hFrK
        have dToK := dToL3.trans (dPre6.trans dKg)
        let c_b : RAMCfg P.regs := ⟨P.r1GameQPC + 45, c_k.data.set regBank (2 * bankSz P.w),
          c_k.time + 1, c_k.queries, c_k.touched⟩
        have dBank : DetNonQuery P.w P.prog maxTime c_k c_b := by
          simpa [c_b, hpcK, kgPC] using dnq_const (w := P.w) (maxTime := maxTime) c_k
            (by rw [hpcK]; simpa [kgPC, Nat.add_assoc] using hBankP 0 (by simp))
            (by unfold Fits; omega) (by rw [hS5OL, ht5] at htS; omega)
        have hLoadP' : ProgAt P.prog (P.r1GameQPC + 45)
            (ramLoadAtBankCode regStage (sSaveQLen fb3aJ0) (P.r1GameQPC + 45)) := by simpa [Nat.add_assoc] using hLoadP
        have hEndLd : (P.r1GameQPC + 45) + (ramLoadAtBankCode (r_R := rChain) (r_A := P.r_A)
            regStage (sSaveQLen fb3aJ0) (P.r1GameQPC + 45)).length ≤ P.prog.length := by rw [P.prog_length_eq]; simp; omega
        have hSysB : FB3ASysInv P c_b.data :=
          (hSysG6.of_frame (ws := [fbKindCnt0, fbKindCnt1]) (fun rg h => by simp at h; exact hFrK rg h.1 h.2)
            (by fb3a_reg_val)).set_of_val regBank _ (by fb3a_reg_val)
        have hStB : c_b.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by
          simp [c_b, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regStage : Fin P.regs) ≠ regBank),
            hFrK regStage (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val)),
            hG6Fr regStage (reg_not_mem_of_val (by fb3a_reg_val)), hSt3]
        have hQLB : c_b.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length := by
          simp [c_b, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (sSaveQLen fb3aJ0 : Fin P.regs) ≠ regBank),
            hFrK (sSaveQLen fb3aJ0) (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val)),
            hG6Fr (sSaveQLen fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val)), hQL3]
        have hSrcNM : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List (Fin P.regs)),
            regStage ≠ x ∧ sSaveQLen fb3aJ0 ≠ x := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨reg_ne_of_val (by fb3a_reg_val), reg_ne_of_val (by fb3a_reg_val)⟩
        obtain ⟨c_l, hExL, hpcL, hmemL, hqL, htcL, htL, hFrL⟩ :=
          ramLoadAtBankCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
            regStage (sSaveQLen fb3aJ0) (P.r1GameQPC + 45) (by omega) hSrcNM
            (progAt_probe hLoadP' hEndLd) c_b rfl hSysB.1 hSysB.2.1 hSysB.2.2.1
            (Or.inr (by rw [hStB, hQLB]; simp [c_b, RAMData.set, fb3aR1QSlot, fb3aSlot]; omega))
            (by rw [hQLB]; unfold Fits; have := hFits.1 regALen; omega)
            (by rw [hStB, hQLB]; unfold fb3aR1QSlot fb3aSlot Fits; omega)
            (by rw [hQLB]; simp [c_b, RAMData.set]; unfold Fits; omega)
            (by rw [hQLB]; rw [hS5OL, ht5] at htS; dsimp [c_b]; omega)
        have hZL : c_l.data.regs regZero = 0 := (hFrL regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hSysB.1
        have dLd := detNonQuery_of_halt_probe regZero (by omega) hLoadP' hEndLd
          (isBoundedDetInstr_ramLoadAtBank _ _ _) ⟨le_rfl, Nat.le_add_right _ _⟩ (by simpa using hpcL) hZL
          (by rw [hQLB] at htL; rw [hS5OL, ht5] at htS; dsimp [c_b] at htL; omega) hExL
        let c_end : RAMCfg P.regs := ⟨P.r2HandlePC, c_l.data, c_l.time + 1, c_l.queries, c_l.touched⟩
        have dJmp : DetNonQuery P.w P.prog maxTime c_l c_end :=
          dnq_jump c_l (by rw [hpcL]; simpa [Nat.add_assoc] using hJmp 0 (by simp))
            (by rw [hQLB] at htL; rw [hS5OL, ht5] at htS; dsimp [c_b] at htL; omega)
        have dAll := dToK.trans (dBank.trans (dLd.trans dJmp))
        have hUnpB : unpackWords P.w c_b.data.mem (c_b.data.regs regStage) (c_b.data.regs (sSaveQLen fb3aJ0)) =
            BitCodec.encode gq := by rw [hStB, hQLB]; change unpackWords P.w c_k.data.mem _ _ = _; rw [hmemK]; exact hUnpS'
        have hMemL' : c_l.data.mem =
            writeWords c_s.data.mem (2 * bankSz P.w) ((BitCodec.encode gq).length :: packBits P.w (BitCodec.encode gq)) := by
          rw [hmemL, hUnpB]; dsimp [c_b, RAMData.set]; rw [hmemK]; simp
        have hLoad2 : ramLoad P.w snap2 (BitCodec.encode gq) =
            some ⟨0, ⟨snap2.data.regs, writeWords snap2.data.mem 0 ((BitCodec.encode gq).length :: packBits P.w (BitCodec.encode gq))⟩,
              0, 0, snap2.touched ∪ Finset.range ((packBits P.w (BitCodec.encode gq)).length + 1)⟩ := by
          unfold ramLoad
          have hF : Fits P.w (BitCodec.encode gq).length ∧ Fits P.w ((packBits P.w (BitCodec.encode gq)).length + 1) := by
            rw [packBits_length (by omega)]; unfold Fits; have := hFits.1 regALen; exact ⟨by omega, by omega⟩
          simp only [hF.1, hF.2, and_self, ↓reduceIte]
        have hPresK : ∀ rg : Fin P.regs,
            rg ∉ ([regSrcB, regOutLen, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
            c_end.data.regs rg = c_k.data.regs rg := fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          refine (hFrL rg (by simp [hrg])).trans ?_
          simp [c_b, RAMData.set, Function.update_of_ne hrg.2.2.1]
        refine ⟨_, c_end, hLoad2, dAll, rfl, rfl, rfl, rfl, rfl,
          hSysB.of_frame hFrL (by fb3a_reg_val), dAll.preserves_ramDataFits hFits,
          (hFrL regBank (reg_not_mem_of_val (by fb3a_reg_val))).trans (by simp [c_b, RAMData.set]),
          (hPresK (sSaveOut fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hFrK (sSaveOut fb3aJ0) (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val))).trans ((hG6Fr (sSaveOut fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val))).trans hSO3)),
          (hPresK (sSaveRet fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hFrK (sSaveRet fb3aJ0) (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val))).trans ((hG6Fr (sSaveRet fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val))).trans hSR3)),
          (hFrL (sSaveQLen fb3aJ0) (reg_not_mem_of_val (by fb3a_reg_val))).trans hQLB,
          (hPresK fbBhTot (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hFrK fbBhTot (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val))).trans hG6Tot),
          (hPresK fbKindCnt0 (reg_not_mem_of_val (by fb3a_reg_val))).trans hc0K,
          (hPresK fbKindCnt1 (reg_not_mem_of_val (by fb3a_reg_val))).trans hc1K,
          ?_, ?_, ?_, ?_, ?_, hqL.trans hqK, ?_, ?_⟩
        · dsimp [c_end]; rw [hMemL']
          refine (unpackWords_congr (mem₁ := _) (mem₂ := c_s.data.mem) P.w (fb3aR1QSlot P.w P.slotWords)
            (BitCodec.encode gq).length fun j hj => ?_).trans hUnpS'
          apply writeWords_out; right; rw [List.length_cons, packBits_length (by omega)]; unfold fb3aR1QSlot fb3aSlot; omega
        · intro u hu; dsimp [c_end]; rw [hMemL']
          have hMemS2 : ∀ v < bankSz P.w, c_s.data.mem (2 * bankSz P.w + v) = snap2.data.mem v := fun v hv =>
            (hMemOutS _ (Or.inl (by unfold fb3aR1QSlot fb3aSlot; omega))).trans (hMem2 v hv)
          have hRange : ∀ x ∈ Finset.Ico 0 (0 + ((BitCodec.encode gq).length :: packBits P.w (BitCodec.encode gq)).length), x < bankSz P.w := by
            intro x hx; rw [Finset.mem_Ico, Nat.zero_add, List.length_cons, packBits_length (by omega)] at hx; omega
          simpa [show 0 < bankSz P.w by omega] using (writeWords_bank_eq (outR := 0) hMemS2 hRange).1 u hu
        · intro addr ha; dsimp [c_end]
          rw [hMemL', writeWords_out _ _ _ _ (Or.inl ha)]
          exact hMemOutS addr (Or.inl (by unfold fb3aR1QSlot fb3aSlot; omega))
        · intro u hu; dsimp [c_end]
          rw [hMemL', writeWords_out _ _ _ _ (Or.inr (by rw [List.length_cons, packBits_length (by omega)]; unfold fb3aAdvQSlot fb3aSlot; omega))]
          exact hMemOutS _ (Or.inl (by unfold fb3aAdvQSlot fb3aR1QSlot fb3aSlot; omega))
        · intro rg hrg
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hPresK rg (by simp [hrg])).trans ((hFrK rg hrg.2.2.2.2.1 hrg.2.2.2.2.2.1).trans
            ((hG6Fr rg (by simp [hrg])).trans (hL3Fr rg (by simp [hrg]))))
        · intro a ha
          have ha1 := htcL ha; rw [hStB, hQLB, htcK] at ha1
          simp only [c_b, RAMData.set, Function.update_self, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha1
          rcases ha1 with ((rfl | haG) | ⟨_, ha2⟩) | ⟨_, ha3⟩
          · exact Or.inr (by omega)
          · exact hG6Tc a haG
          · exact Or.inr (by unfold fb3aR1QSlot fb3aSlot at ha2; omega)
          · exact Or.inr (by omega)
        · rw [hQLB] at htL; rw [hS5OL, ht5] at htS; dsimp [c_end, c_b] at htL ⊢; omega
      -- Dispatch on `bhQueryKind gq = 1` vs `≠ 1`
      by_cases hk1 : bhQueryKind gq = 1
      · let g10 : RAMCfg P.regs := ⟨kgPC + 10, g6.data, g6.time + 1, g6.queries, g6.touched⟩
        have dk6 : DetNonQuery P.w P.prog maxTime g6 g10 :=
          dnq_branch_eq_true g6 (by rw [hpcG6]; simpa [kgTot, kgMask, Nat.add_assoc] using hKgBr 0 (by simp))
            (by rw [hG6Mask.1, hG6Mask.2, hMaskIff.2 hk1]) (by rw [hS5OL, ht5] at htS; omega)
        have hC1_10 : g10.data.regs fbKindCnt1 = c.data.regs fbKindCnt1 :=
          (hG6Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCnt1_3
        have hCap1 := capDecFall_dnq (w := P.w) (maxTime := maxTime) fbKindCnt1 regZero regOne g10
          (by simpa [kgTot, kgMask, kgC0, Nat.add_assoc] using hKgC1) rfl hSysG6.1 hSysG6.2.1
          (by rw [hC1_10]; unfold Fits; have := hFits.1 fbKindCnt1; omega) (by rw [hS5OL, ht5] at htS; dsimp [g10]; omega)
        rw [hC1_10] at hCap1
        by_cases hc1_0 : c.data.regs fbKindCnt1 = 0
        · simp only [stepBhCounts, hFuel0, hk1, hc1_0, ↓reduceIte] at hCap1 ⊢
          exact ⟨_, dToL3.trans (dPre6.trans (dk6.trans hCap1)), rfl, hSysG6, hG6Tc, by rw [hS5OL, ht5] at htS; dsimp [g10]; omega⟩
        · simp only [stepBhCounts, hFuel0, hk1, hc1_0, ↓reduceIte] at hCap1 ⊢
          exact hFinish _ (c.data.regs fbKindCnt0) (c.data.regs fbKindCnt1 - 1)
            (dk6.trans hCap1) rfl hmG6 hqG6 rfl (by dsimp [g10]; omega)
            (by simp [g10, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (fbKindCnt0 : Fin P.regs) ≠ fbKindCnt1),
              hG6Fr fbKindCnt0 (reg_not_mem_of_val (by fb3a_reg_val)), hCnt0_3])
            (by simp [RAMData.set])
            (fun rg _ h1 => by simp [g10, RAMData.set, Function.update_of_ne h1])
      · let g7 : RAMCfg P.regs := ⟨kgPC + 7, g6.data, g6.time + 1, g6.queries, g6.touched⟩
        have dk6 : DetNonQuery P.w P.prog maxTime g6 g7 := by
          have hpcG7 : g6.pc + 1 = kgPC + 7 := by dsimp only [g2] at hpcG6; omega
          have hEqG : g7 = ⟨g6.pc + 1, g6.data, g6.time + 1, g6.queries, g6.touched⟩ := by simp [g7, hpcG7]
          rw [hEqG]
          exact dnq_branch_eq_false (w := P.w) (maxTime := maxTime) g6
            (by rw [hpcG6]; simpa [kgTot, kgMask, Nat.add_assoc] using hKgBr 0 (by simp))
            (by rw [hG6Mask.1, hG6Mask.2]; exact fun h => hk1 (hMaskIff.1 h)) (by rw [hS5OL, ht5] at htS; omega)
        have hC0_7 : g7.data.regs fbKindCnt0 = c.data.regs fbKindCnt0 :=
          (hG6Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hCnt0_3
        have hCap0 := capDecJump_dnq (w := P.w) (maxTime := maxTime) fbKindCnt0 regZero regOne g7
          (by simpa [kgTot, kgMask, kgC0, Nat.add_assoc] using hKgC0) rfl hSysG6.1 hSysG6.2.1
          (by rw [hC0_7]; unfold Fits; have := hFits.1 fbKindCnt0; omega) (by rw [hS5OL, ht5] at htS; dsimp [g7]; omega)
        rw [hC0_7] at hCap0
        by_cases hc0_0 : c.data.regs fbKindCnt0 = 0
        · simp only [stepBhCounts, hFuel0, hk1, hc0_0, ↓reduceIte] at hCap0 ⊢
          exact ⟨_, dToL3.trans (dPre6.trans (dk6.trans hCap0)), rfl, hSysG6, hG6Tc, by rw [hS5OL, ht5] at htS; dsimp [g7]; omega⟩
        · simp only [stepBhCounts, hFuel0, hk1, hc0_0, ↓reduceIte] at hCap0 ⊢
          exact hFinish _ (c.data.regs fbKindCnt0 - 1) (c.data.regs fbKindCnt1)
            (dk6.trans hCap0) rfl hmG6 hqG6 rfl (by dsimp [g7]; omega)
            (by simp [RAMData.set])
            (by simp [g7, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (fbKindCnt1 : Fin P.regs) ≠ fbKindCnt0),
              hG6Fr fbKindCnt1 (reg_not_mem_of_val (by fb3a_reg_val)), hCnt1_3])
            (fun rg h0 _ => by simp [g7, RAMData.set, Function.update_of_ne h0])

/-- `r1GameRetSeg` (`R₂.handleP → R₁`, `90` instructions): Catch-C early-abort on `outBits = []`
(`1` step) or `outLen > nAns1` (`3` steps), else concatenates `true :: (qBits ++ outBits)` into
`sSaveOut fb3aJ0` (Bank 1) and dispatches to `r1InitDisp`/`r1HandleDisp`/`r1FinDisp`
(`≤ 22 * (qLen + outLen) + 39` steps)! -/
theorem r1GameRetSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c : RAMCfg P.regs) (qBits : List Bool) (phIdx : ℕ) (hPh : phIdx < 3)
    (hpc : c.pc = P.r1GameRetPC)
    (hSys : FB3ASysInv P c.data)
    (hFits : RAMDataFits P.w c.data)
    (hPhReg : c.data.regs (sSavePh fb3aJ0) = phIdx)
    (hQBits : unpackWords P.w c.data.mem (fb3aR1QSlot P.w P.slotWords) (c.data.regs (sSaveQLen fb3aJ0)) = qBits)
    (hOutBank : 2 * bankSz P.w ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ 3 * bankSz P.w)
    (hDstBank : bankSz P.w ≤ c.data.regs (sSaveOut fb3aJ0) ∧
      c.data.regs (sSaveOut fb3aJ0) +
        wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1) ≤ 2 * bankSz P.w)
    (hSlotW1 : wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0)) ≤ P.slotWords)
    (hSlotW2 : wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) ≤ P.slotWords)
    (hFitTot1 : Fits P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1))
    (hTime : c.time + (22 * (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) + 39) ≤ maxTime) :
    let outBits := unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
    if c.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c.data.regs regOutLen then
      ∃ c_ab : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧
        c_ab.time ≤ c.time + 3
    else
      ∃ c' : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime c c' ∧
        c'.pc = ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) ∧
        FB3ASysInv P c'.data ∧
        RAMDataFits P.w c'.data ∧
        c'.data.regs regRetIdx = c.data.regs (sSaveRet fb3aJ0) ∧
        c'.data.regs regOutLen = (true :: (qBits ++ outBits)).length ∧
        (∀ addr, (addr < fb3aR1AnsSlot P.w P.slotWords ∨
            fb3aR1AnsSlot P.w P.slotWords + P.slotWords ≤ addr) →
          c'.data.mem addr = writeWords c.data.mem (c.data.regs (sSaveOut fb3aJ0))
            (packBits P.w (true :: (qBits ++ outBits))) addr) ∧
        (∀ rg : Fin P.regs,
          rg ∉ ([regStage, regALen, regAOut, regOutPtr, regOutLen, regPaused, regRetIdx, regSrcB,
            regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg) ∧
        c'.queries = c.queries ∧
        (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c'.time ≤ c.time + (22 * (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) + 39) := by
  have hPC := P.pcEqs
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hSlotFit := G.hSlot_fit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGRetP, _⟩ := P.prog_segments
  unfold FB3AParams.r1GameRetSeg at hGRetP
  obtain ⟨hP1, hIdxP⟩ := ProgAt.split_append hGRetP
  obtain ⟨hP2, hRestP⟩ := ProgAt.split_append hP1
  obtain ⟨hP3, hShlP⟩ := ProgAt.split_append hP2
  obtain ⟨hP4, hMidP⟩ := ProgAt.split_append hP3
  obtain ⟨hHdrP, hCatP⟩ := ProgAt.split_append hP4
  by_cases hOL0 : c.data.regs regOutLen = 0
  · simp only [hOL0, true_or, ↓reduceIte]
    exact ⟨_, dnq_branch_eq_true c (by rw [hpc]; simpa using hHdrP 0 (by simp)) (by rw [hOL0, hSys.1]) (by omega),
      rfl, hSys, rfl, by dsimp; omega⟩
  · have hFitMin : Fits P.w (min P.nAns1 (2 ^ P.w - 1)) := by unfold Fits; have := Nat.two_pow_pos P.w; omega
    let hdrPre2 : RAMProgram P.regs :=
      [.branch (.eq regOutLen regZero) P.abortPC, .const regTmp1 (min P.nAns1 (2 ^ P.w - 1))]
    let hdrPost4 : RAMProgram P.regs :=
      [.branch (.lt regTmp1 regOutLen) P.abortPC, .const regStage (fb3aR1QSlot P.w P.slotWords),
       .copy regALen (sSaveQLen fb3aJ0), .const regAOut (fb3aR1AnsSlot P.w P.slotWords)]
    have hHdrEq : ([RAMInstr.branch (.eq regOutLen regZero) P.abortPC,
        .const regTmp1 (min P.nAns1 (2 ^ P.w - 1)), .branch (.lt regTmp1 regOutLen) P.abortPC,
        .const regStage (fb3aR1QSlot P.w P.slotWords), .copy regALen (sSaveQLen fb3aJ0),
        .const regAOut (fb3aR1AnsSlot P.w P.slotWords)] : RAMProgram P.regs) =
        hdrPre2 ++ hdrPost4 := rfl
    rw [hHdrEq] at hHdrP
    obtain ⟨hP01, hP25⟩ := ProgAt.split_append hHdrP
    have hOK2 : straightRunOK P.w hdrPre2 c := by
      simp [hdrPre2, straightRunOK, straightStepOK, hSys.1, hOL0, hFitMin]
    let s2 := straightCfgRun hdrPre2 c
    obtain ⟨d01, hpc2, ht2, hm2, hq2, htc2, hS2Fr⟩ := straightSeg_pure (maxTime := maxTime) c s2 2 hP01 hpc
      (by omega) hOK2 (by simp [hdrPre2, instrStraightTag]) (by simp [hdrPre2, instrNoMemOp])
    have hSys2 : FB3ASysInv P s2.data := hSys.of_frame hS2Fr (by simp only [hdrPre2]; fb3a_reg_val)
    have hOL2 : s2.data.regs regOutLen = c.data.regs regOutLen := by dsimp only [s2, hdrPre2]; fb3a_eval_regs
    have hT1_2 : s2.data.regs regTmp1 = min P.nAns1 (2 ^ P.w - 1) := by dsimp only [s2, hdrPre2]; fb3a_eval_regs
    by_cases hGt : min P.nAns1 (2 ^ P.w - 1) < c.data.regs regOutLen
    · simp only [hOL0, hGt, false_or, ↓reduceIte]
      have d2 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s2
        (by rw [hpc2]; simpa [hdrPre2, hdrPost4] using hP25 0 (by simp [hdrPost4]))
        (by rw [hT1_2, hOL2]; exact hGt) (by omega)
      exact ⟨_, d01.trans d2, rfl, hSys2, htc2, by dsimp; omega⟩
    · simp only [hOL0, hGt, or_self, ↓reduceIte]
      have hFitS1 : Fits P.w (fb3aR1QSlot P.w P.slotWords) := by unfold fb3aR1QSlot fb3aSlot Fits; omega
      have hFitS2 : Fits P.w (fb3aR1AnsSlot P.w P.slotWords) := by unfold fb3aR1AnsSlot fb3aSlot Fits; omega
      have hOK4 : straightRunOK P.w hdrPost4 s2 := by
        simp only [hdrPost4, straightRunOK, straightStepOK, hT1_2, hOL2]
        exact ⟨hGt, hFitS1, trivial, hFitS2, trivial⟩
      let s6 := straightCfgRun hdrPost4 s2
      obtain ⟨d25, hpc6', ht6', hm6', hq6', htc6', hS6Fr'⟩ := straightSeg_pure (maxTime := maxTime) s2 s6 4
        (by simpa [hdrPre2] using hP25) hpc2 (by omega) hOK4
        (by simp [hdrPost4, instrStraightTag]) (by simp [hdrPost4, instrNoMemOp])
      have dHdr := d01.trans d25
      have hpc6 : s6.pc = P.r1GameRetPC + 6 := hpc6'
      have ht6 : s6.time = c.time + 6 := by omega
      have hm6 : s6.data.mem = c.data.mem := hm6'.trans hm2
      have hq6 : s6.queries = c.queries := hq6'.trans hq2
      have htc6 : s6.touched = c.touched := htc6'.trans htc2
      have hS6Fr : ∀ rg : Fin P.regs,
          rg ∉ ([regStage, regALen, regAOut, regTmp1] : List _) → s6.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hS6Fr' rg (by simp [hdrPost4, writtenRegs, instrWrittenRegs, hrg])).trans
          (hS2Fr rg (by simp [hdrPre2, writtenRegs, instrWrittenRegs, hrg]))
      have hS6Sys : FB3ASysInv P s6.data := hSys.of_frame hS6Fr (by fb3a_reg_val)
      have hS6St : s6.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by dsimp only [s6, hdrPost4]; fb3a_eval_regs
      have hS6AL : s6.data.regs regALen = c.data.regs (sSaveQLen fb3aJ0) := by dsimp only [s6, s2, hdrPost4, hdrPre2]; fb3a_eval_regs
      have hS6AO : s6.data.regs regAOut = fb3aR1AnsSlot P.w P.slotWords := by dsimp only [s6, hdrPost4]; fb3a_eval_regs
      have hS6OP : s6.data.regs regOutPtr = c.data.regs regOutPtr := hS6Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
      have hS6OL : s6.data.regs regOutLen = c.data.regs regOutLen := hS6Fr _ (reg_not_mem_of_val (by fb3a_reg_val))
      -- Step 2: `concatPackToACode` (`r1GameRetPC + 6 .. + 50`)
      have hCatP' : ProgAt P.prog (P.r1GameRetPC + 6) (concatPackToACode (P.r1GameRetPC + 6)) := by simpa using hCatP
      have hEndCat : (P.r1GameRetPC + 6) + (concatPackToACode (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 6)).length ≤ P.prog.length := by
        rw [P.prog_length_eq]; simp; omega
      have hTotDiv : 11 * ((c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w) ≤
          c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        have h1 := Nat.div_mul_le_self (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) P.w
        have h2 : 11 * ((c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w) ≤
            (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w * P.w := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨c_c, hExC, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩ :=
        concatPackToACode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
          (by omega) (progAt_probe hCatP' hEndCat) s6 hpc6 hS6Sys.1 hS6Sys.2.1 hS6Sys.2.2.1
          (Or.inl (by rw [hS6St, hS6AL, hS6AO]; unfold fb3aR1QSlot fb3aR1AnsSlot fb3aSlot; omega))
          (Or.inl (by rw [hS6OP, hS6OL, hS6AO]; unfold fb3aR1AnsSlot fb3aSlot; omega))
          (by rw [hS6AL]; exact hFits.1 (sSaveQLen fb3aJ0))
          (by rw [hS6St, hS6AL]; unfold fb3aR1QSlot fb3aSlot Fits; omega)
          (by rw [hS6OL]; exact hFits.1 regOutLen) (by rw [hS6OP, hS6OL]; unfold Fits; omega)
          (by rw [hS6AL, hS6OL]; unfold Fits at hFitTot1 ⊢; omega)
          (by rw [hS6AO, hS6AL, hS6OL]; unfold fb3aR1AnsSlot fb3aSlot Fits; omega)
          (by rw [hS6AL, hS6OL, ht6]; omega)
      have hZC : c_c.data.regs regZero = 0 := (hFrC regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hS6Sys.1
      have dCat := detNonQuery_of_halt_probe regZero (by omega) hCatP' hEndCat
        (isBoundedDetInstr_concatPackToA _) ⟨by omega, by simp; omega⟩ (by simpa using hpcC) hZC
        (by rw [hS6AL, hS6OL, ht6] at htC; omega) hExC
      have dToC := dHdr.trans dCat
      have hFitsC := dToC.preserves_ramDataFits hFits
      have hSysC : FB3ASysInv P c_c.data := hS6Sys.of_frame hFrC (by fb3a_reg_val)
      let outBits := unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
      have hQUnp : unpackWords P.w s6.data.mem (s6.data.regs regStage) (s6.data.regs regALen) = qBits := by
        rw [hm6, hS6St, hS6AL]; exact hQBits
      have hOUnp : unpackWords P.w s6.data.mem (s6.data.regs regOutPtr) (s6.data.regs regOutLen) = outBits := by
        rw [hm6, hS6OP, hS6OL]
      have hCatLen : (qBits ++ outBits).length = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        rw [List.length_append, ← hQBits, unpackWords_length (by omega), unpackWords_length (by omega)]
      have hSBcEq : c_c.data.regs regSrcB = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        rw [hSBc, hQUnp, hOUnp, hCatLen]
      -- Step 3: 4 setup instrs (`r1GameRetPC + 51 .. + 54`)
      let mid4 : RAMProgram P.regs :=
        [.const regOutPtr (fb3aR1AnsSlot P.w P.slotWords), .copy regOutLen regSrcB,
         .copy regStage (sSaveOut fb3aJ0), .const regPaused 1]
      have hFit1 : Fits P.w 1 := by
        unfold Fits; have : 2 ≤ 2 ^ P.w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hwLo); omega
      have hOKMid : straightRunOK P.w mid4 c_c := by simp [mid4, straightRunOK, straightStepOK, hFitS2, hFit1]
      let m4 := straightCfgRun mid4 c_c
      obtain ⟨dMid, hpcM4', htM4', hmM4, hqM4', htcM4, hM4Fr'⟩ :=
        straightSeg_pure (maxTime := maxTime) (basePC := P.r1GameRetPC + 51) c_c m4 4
          (by simpa [Nat.add_assoc] using hMidP) (by rw [hpcC])
          (by rw [hS6AL, hS6OL, ht6] at htC; omega) hOKMid
          (by simp [mid4, instrStraightTag]) (by simp [mid4, instrNoMemOp])
      have hpcM4 : m4.pc = P.r1GameRetPC + 55 := hpcM4'
      have htM4 : m4.time = c_c.time + 4 := htM4'
      have hqM4 : m4.queries = c.queries := hqM4'.trans (hqC.trans hq6)
      have hM4Fr : ∀ rg : Fin P.regs,
          rg ∉ ([regOutPtr, regOutLen, regStage, regPaused] : List _) → m4.data.regs rg = c_c.data.regs rg := fun rg hrg =>
        hM4Fr' rg (by simp [mid4, writtenRegs, instrWrittenRegs, hrg])
      have hSysM4 : FB3ASysInv P m4.data := hSysC.of_frame hM4Fr (by fb3a_reg_val)
      have hSO_c : c_c.data.regs (sSaveOut fb3aJ0) = c.data.regs (sSaveOut fb3aJ0) :=
        (hFrC _ (reg_not_mem_of_val (by fb3a_reg_val))).trans (hS6Fr _ (reg_not_mem_of_val (by fb3a_reg_val)))
      have hM4OP : m4.data.regs regOutPtr = fb3aR1AnsSlot P.w P.slotWords := by dsimp only [m4, mid4]; fb3a_eval_regs
      have hM4OL : m4.data.regs regOutLen = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        dsimp only [m4, mid4]; fb3a_eval_regs; exact hSBcEq
      have hM4St : m4.data.regs regStage = c.data.regs (sSaveOut fb3aJ0) := by
        dsimp only [m4, mid4]; fb3a_eval_regs; exact hSO_c
      have hM4Pa : m4.data.regs regPaused = if true then 1 else 0 := by dsimp only [m4, mid4]; fb3a_eval_regs
      -- Step 4: `wordShiftLeft1Code` (`r1GameRetPC + 55 .. + 80`)
      have hShlP' : ProgAt P.prog (P.r1GameRetPC + 55) (wordShiftLeft1Code (P.r1GameRetPC + 55)) := by simpa [Nat.add_assoc] using hShlP
      have hEndShl : (P.r1GameRetPC + 55) + (wordShiftLeft1Code (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 55)).length ≤ P.prog.length := by
        rw [P.prog_length_eq]; simp; omega
      have hDivWords : (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w + 1 ≤
          wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1) := by
        unfold wordsFor
        have hWne : P.w ≠ 0 := by omega
        simp only [hWne, ↓reduceIte]
        rw [show (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w + 1 =
            ((c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) + P.w) / P.w from (Nat.add_div_right _ (by omega)).symm]
        exact Nat.div_le_div_right (by omega)
      obtain ⟨c_sh, hExSh, hpcSh, _, hSBsh, hMemSh, hqSh, htcSh, htSh, hFrSh⟩ :=
        wordShiftLeft1Code_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
          (by omega) (progAt_probe hShlP' hEndShl) true m4 hpcM4 hSysM4.1 hSysM4.2.1 hSysM4.2.2.1
          hM4Pa (by rw [hM4OL]; exact hFitTot1) (fun j _ => by rw [hmM4]; exact hFitsC.2 _)
          (Or.inr (by rw [hM4St, hM4OP, hM4OL]; unfold fb3aR1AnsSlot fb3aSlot; omega))
          (by rw [hM4OP, hM4OL]; unfold fb3aR1AnsSlot fb3aSlot Fits; omega)
          (by rw [hM4St, hM4OL]; unfold Fits; omega)
          (by rw [hM4OL, htM4]; rw [hS6AL, hS6OL, ht6] at htC; omega)
      have hZSh : c_sh.data.regs regZero = 0 := (hFrSh regZero (reg_not_mem_of_val (by fb3a_reg_val))).trans hSysM4.1
      have dShl := detNonQuery_of_halt_probe regZero (by omega) hShlP' hEndShl
        (isBoundedDetInstr_wordShiftLeft1 _) ⟨by omega, by simp; omega⟩ (by simpa using hpcSh) hZSh
        (by rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; omega) hExSh
      -- Step 5: 2 restore instrs + `idxTableCode`
      let rest2 : RAMProgram P.regs := [.copy regOutLen regSrcB, .copy regRetIdx (sSaveRet fb3aJ0)]
      have hOKR2 : straightRunOK P.w rest2 c_sh := by simp [rest2, straightRunOK, straightStepOK]
      let r2 := straightCfgRun rest2 c_sh
      have dR2 := straightCfgRun_dnq (w := P.w) (maxTime := maxTime) rest2 c_sh
        (by simpa [Nat.add_assoc] using hRestP) (by rw [hpcSh]; omega)
        (by rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; simp [rest2]; omega) hOKR2
      have hpcR2 : r2.pc = P.r1GameRetPC + 83 := by rw [straightCfgRun_pc rest2 c_sh (by simp [rest2, instrStraightTag]), hpcSh]; simp [rest2]
      have htR2 : r2.time = c_sh.time + 2 := by rw [straightCfgRun_time rest2 c_sh (by simp [rest2, instrStraightTag])]; rfl
      have hmR2 : r2.data.mem = c_sh.data.mem := straightCfgRun_mem rest2 c_sh (by simp [rest2, instrNoStore])
      have hqR2 : r2.queries = c.queries := (straightCfgRun_queries rest2 c_sh).trans (hqSh.trans hqM4)
      have htcR2 : r2.touched = c_sh.touched := straightCfgRun_touched rest2 c_sh (by simp [rest2, instrNoMemOp])
      have hR2Fr : ∀ rg : Fin P.regs, rg ≠ regOutLen → rg ≠ regRetIdx → r2.data.regs rg = c_sh.data.regs rg :=
        fun rg h1 h2 => straightCfgRun_reg_frame rest2 c_sh rg (by simp [rest2, writtenRegs, instrWrittenRegs, h1, h2])
      have hSR_sh : c_sh.data.regs (sSaveRet fb3aJ0) = c.data.regs (sSaveRet fb3aJ0) :=
        (hFrSh _ (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hM4Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans
          ((hFrC _ (reg_not_mem_of_val (by fb3a_reg_val))).trans (hS6Fr _ (reg_not_mem_of_val (by fb3a_reg_val)))))
      have hPh_sh : c_sh.data.regs (sSavePh fb3aJ0) = phIdx :=
        (hFrSh _ (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hM4Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans
          ((hFrC _ (reg_not_mem_of_val (by fb3a_reg_val))).trans ((hS6Fr _ (reg_not_mem_of_val (by fb3a_reg_val))).trans hPhReg)))
      have hSBshEq : c_sh.data.regs regSrcB = (true :: (qBits ++ outBits)).length := by
        rw [hSBsh, hM4OL, ← hCatLen]; simp
      have hIdxP' : ProgAt P.prog (P.r1GameRetPC + 83)
          (idxTableCode (sSavePh fb3aJ0) regTmp1 0 [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC) := by
        simpa [Nat.add_assoc] using hIdxP
      obtain ⟨c_end, dIdx, hpcEnd, hFrIdx, hmemEnd, hqEnd, htcEnd, htEnd⟩ :=
        idxTableCode_detNonQuery (w := P.w) (maxTime := maxTime)
          (reg_ne_of_val (by fb3a_reg_val) : (sSavePh fb3aJ0 : Fin P.regs) ≠ regTmp1)
          0 phIdx (P.r1GameRetPC + 83) P.abortPC [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] hPh hIdxP' r2 hpcR2
          (by rw [hR2Fr _ (reg_ne_of_val (by fb3a_reg_val)) (reg_ne_of_val (by fb3a_reg_val)), Nat.zero_add]; exact hPh_sh)
          (by unfold Fits; have : 4 ≤ 2 ^ P.w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hwLo); omega)
          (by rw [htR2]; rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; omega)
      have dAll := dToC.trans (dMid.trans (dShl.trans (dR2.trans dIdx)))
      have hUnpM4 : unpackWords P.w m4.data.mem (m4.data.regs regOutPtr) (m4.data.regs regOutLen) = qBits ++ outBits := by
        rw [hmM4, hM4OP, hM4OL, hmemC, hS6AO, hQUnp, hOUnp, ← hCatLen]
        exact unpackWords_writeWords_packBits (by omega) s6.data.mem (fb3aR1AnsSlot P.w P.slotWords) _
      have hSysR2 : FB3ASysInv P r2.data :=
        (hSysM4.of_frame hFrSh (by fb3a_reg_val)).of_frame (ws := [regOutLen, regRetIdx])
          (fun rg h => by simp at h; exact hR2Fr rg h.1 h.2) (by fb3a_reg_val)
      refine ⟨c_end, dAll, hpcEnd,
        hSysR2.of_frame (ws := [regTmp1]) (fun rg h => by simp at h; exact hFrIdx rg h) (by fb3a_reg_val),
        dAll.preserves_ramDataFits hFits,
        (hFrIdx regRetIdx (reg_ne_of_val (by fb3a_reg_val))).trans (by
          simp [r2, rest2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (sSaveRet fb3aJ0 : Fin P.regs) ≠ regOutLen), hSR_sh]),
        (hFrIdx regOutLen (reg_ne_of_val (by fb3a_reg_val))).trans (by
          simp only [r2, rest2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by fb3a_reg_val) : (regOutLen : Fin P.regs) ≠ regRetIdx),
            Function.update_self]
          exact hSBshEq),
        ?_, ?_, hqEnd.trans hqR2, ?_, ?_⟩
      · intro addr hOut2
        rw [hmemEnd, hmR2, hMemSh, hM4St, hUnpM4]
        unfold writeWords; split_ifs with hIn
        · rfl
        · rw [hmM4, hmemC, hS6AO, hQUnp, hOUnp, hm6]
          apply writeWords_out; rw [packBits_length (by omega), hCatLen]
          rcases hOut2 with hL | hR
          · exact Or.inl hL
          · exact Or.inr (by omega)
      · intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrIdx rg hrg.2.2.2.2.2.2.2.2.2.1).trans ((hR2Fr rg hrg.2.2.2.2.1 hrg.2.2.2.2.2.2.1).trans
          ((hFrSh rg (by simp [hrg])).trans ((hM4Fr rg (by simp [hrg])).trans
            ((hFrC rg (by simp [hrg])).trans (hS6Fr rg (by simp [hrg]))))))
      · intro a ha
        rw [htcEnd, htcR2] at ha
        have ha1 := htcSh ha; rw [hM4OP, hM4OL, hM4St, htcM4] at ha1
        simp only [Finset.mem_union, Finset.mem_Ico] at ha1
        rcases ha1 with (haC | ⟨_, h1⟩) | ⟨_, h2⟩
        · have haC' := htcC haC; rw [hS6St, hS6AL, hS6OP, hS6OL, hS6AO, htc6] at haC'
          simp only [Finset.mem_union, Finset.mem_Ico] at haC'
          rcases haC' with ((ha0 | ⟨_, hA⟩) | ⟨_, hB⟩) | ⟨_, hC⟩
          · exact Or.inl ha0
          · exact Or.inr (by unfold fb3aR1QSlot fb3aSlot at hA; omega)
          · exact Or.inr (by omega)
          · exact Or.inr (by unfold fb3aR1AnsSlot fb3aSlot at hC; omega)
        · exact Or.inr (by unfold fb3aR1AnsSlot fb3aSlot at h1; omega)
        · exact Or.inr (by omega)
      · rw [htEnd, htR2]; rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; omega

end GlueSegments

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue

