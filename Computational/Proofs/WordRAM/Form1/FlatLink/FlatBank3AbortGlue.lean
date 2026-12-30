/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import DetNonQuery and straight-line step engine appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3AParams, FB3AGeom, FB3ACapCls, kiSubCls appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps -- proof-setup: allow-public-import Bank3CapLayout, Bank3CapLayoutValid, CapInv, cfgCapB, cfgQueryBudget_prog appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit -- proof-setup: allow-public-import AllQ appears in public CapsFiveOK signature
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhGA, BhAnsWordWFSat, NoMPrimHkdfFree, isSharedRoNoHkdfSafeMPrimQuery, bhAnsBudgetTight, ramMPrimWordsAt, RAMPhaseMPrimWordsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import ramMPrimCountAt appears in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PmOmega
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import ProofLib.Arm64.Solvers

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

open Computational.Proofs.MainSecurity.BitCodecProofs (
  lawfulBitCodec_bitVec lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option
  lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_vector
)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (
  encode_nat_len_eq encode_option_none_len mprim_shortAnsAt shortAnsAt_singleOracleSigma_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff shortAns_modelDrSigma_iff
)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_query_bind_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  BhAnsWordWFSat NoMPrimHkdfFree RAMPhaseMPrimWordsAt bhAnsBudgetTight
  isSharedRoNoHkdfSafeMPrimQuery noMPrimHkdfFree_pure noMPrimHkdfFree_query_bind_iff ramMPrimWordsAt
)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (
  aflAllQ_liftM_prob_mem aflAllQ_restrictAnsAt aflIsQueryBoundP_liftM_prob_mem aflIsQueryBoundP_min
  aflIsQueryBoundP_mono_pred aflIsQueryBoundP_restrictAnsAt_inr aflMap_liftM_probComp
  aflSimulateQ_restrictAnsAt_liftM_probComp
)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (
  DetNonQuery applyConsts applyConsts_eq_of_not_mem applyConsts_getElem_of_nodup capDecFall_dnq
  capDecJump_dnq constInstrs constInstrs_dnq dnq_bin dnq_branch_eq_false dnq_branch_eq_true
  dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy dnq_jump dnq_load dnq_store fR_val
  instrNoMemOp instrNoStore instrStraightTag instrWrittenRegs reg_ne_of_val reg_not_mem_of_val
  reg_update_apply straightCfgRun straightCfgRun_append straightCfgRun_dnq
  straightCfgRun_dnq_branch_eq straightCfgRun_dnq_branch_lt straightCfgRun_dnq_jump
  straightCfgRun_mem straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame
  straightCfgRun_time straightCfgRun_touched straightCfgStep straightRunOK straightStepOK sysReg_val
  writtenRegs
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (
  Bank3CapLayout Bank3CapLayoutValid CapInv cfgCapB cfgQueryBudget_prog fb3aCapLayout
  fb3aCapLayoutValid
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (
  FB3ACapCls FB3AGeom FB3AParams bhQueryKind_mask_iff canon_ki_masks_ok
  decodeEncodeLenLe_keyIndQuery fb3aAbortSlot fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot
  fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0
  fbKindCnt1 fbKindGuardCode fbMaxKiLen kiCapHubCore kiSubCls ki_mask_classify mprimGuardQueryCode
)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open Computational.Proofs.WordRAM.Link.BankedChainExec (
  bankSz embStage hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut
  sSavePh sSaveQLen sSaveRet
)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (
  RAMDataFits ShortAnsNonemptyAt StreamAppendRegs concatPackToACode concatPackToACode_exec exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fR fR_injective linkRegs packBits_length packBits_nil
  queryAddrPre ramDataFits_ramStepWithin ramLoadAtBankCode ramLoadAtBankCode_exec
  ramRunHaltsAt_of_supportAnsAt regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero relocHaltCode
  streamAppendCode streamAppendCode_exec supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_mono wordsFor_zero
  writeWords_bank_eq writeWords_out
)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (
  CfgQueryBudget ProgAt ProgAt.split_append binTreeAux liftPred ramExec ramExec_det_halt
  ramExec_eq_none_of_le ramExec_step ramRunWithin_eq_ramExec
)
open Computational.Proofs.WordRAM.Link.TransducerCompose (
  extractBoolBitCode extractBoolBitCode_exec idxTableCode loadBoolAtBankCode loadBoolAtBankCode_exec
  qRouter2Code regHubCaller wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftRight1PackCode
  wordShiftRight1PackCode_exec
)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open CryptoVerification.E2E (BHDRCtlQuery bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open OracleComp (IsQueryBoundP isQueryBoundP_query_bind_iff)
open _root_.CryptoGames.CBC (Plain)
open _root_.MainSecurity (
  AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin
  restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords
)
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse QueryBounded QueryBudget
  SessionId Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery
  isKeyIndSendQuery keyIndSpec primImpl
)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CProg " rA:arg => RAMProgram (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))
local notation:max "EncPair " S:arg q:arg a:arg =>
  BitCodec.encode (⟨q, a⟩ : Sigma (OracleSpec.Range S))

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Halt-Probe Lifting & Polymorphic `ramExec` Helpers -/

section DetNonQuerySection

/-- Trivial `PUnit` oracle spec for `detNonQuery_of_halt_probe` (zero crypto `BitCodec` blowup!). -/
private abbrev trivialSpec : OracleSpec PUnit := fun _ => PUnit

private theorem and_one_eq_of_testBit_zero {n : ℕ} {b : Bool} (h : n.testBit 0 = b) :
    n &&& 1 = if b then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero] at *
  cases b <;> simp at h ⊢ <;> pm_omega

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
  cases ins <;> simp only [IsBoundedDetInstr] at h ⊢ <;> pm_omega

theorem isBoundedDetInstr_forall_append {r lo hi : ℕ} {xs ys : RAMProgram r}
    (hx : ∀ i (h : i < xs.length), IsBoundedDetInstr lo hi xs[i])
    (hy : ∀ i (h : i < ys.length), IsBoundedDetInstr lo hi ys[i]) :
    ∀ i (h : i < (xs ++ ys).length), IsBoundedDetInstr lo hi (xs ++ ys)[i] := by
  intro i hi'
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · rw [List.getElem_append_right (by pm_omega)]; exact hy (i - xs.length) (by simp at hi'; pm_omega)

private theorem isBoundedDetInstr_of_forall {r lo hi : ℕ} {xs : RAMProgram r}
    (h : ∀ ins ∈ xs, IsBoundedDetInstr lo hi ins) :
    ∀ i (hi' : i < xs.length), IsBoundedDetInstr lo hi xs[i] :=
  fun i hi' => h xs[i] (List.getElem_mem hi')

theorem isBoundedDetInstr_streamAppend {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r) (basePC : ℕ) :
    ∀ i (hi : i < (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx
        rTmp1 rTmp2 rTmp3 basePC).length),
      IsBoundedDetInstr basePC (basePC + 22)
        (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx
          rTmp1 rTmp2 rTmp3 basePC)[i] :=
  isBoundedDetInstr_of_forall fun _ h => by
    simp only [streamAppendCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsBoundedDetInstr] <;> pm_omega

theorem isBoundedDetInstr_ramLoadAtBank {r_R r_A : ℕ}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (ramLoadAtBankCode rSrcBase rSrcLen basePC).length),
      IsBoundedDetInstr basePC (basePC + 25) (ramLoadAtBankCode rSrcBase rSrcLen basePC)[i] := by
  unfold ramLoadAtBankCode
  refine isBoundedDetInstr_forall_append (isBoundedDetInstr_of_forall fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> trivial)
    (fun i hi => isBoundedDetInstr_mono (by pm_omega) (by pm_omega)
      (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 3) i hi))

theorem isBoundedDetInstr_concatPackToA {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (concatPackToACode (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 45)
        (concatPackToACode (r_R := r_R) (r_A := r_A) basePC)[i] :=
  isBoundedDetInstr_forall_append (isBoundedDetInstr_forall_append
      (isBoundedDetInstr_of_forall fun _ h => by simp at h; subst h; trivial)
      (fun i hi => isBoundedDetInstr_mono (by pm_omega) (by pm_omega)
        (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 1) i hi)))
    (fun i hi => isBoundedDetInstr_mono (by pm_omega) (by pm_omega)
      (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ (basePC + 23) i hi))

theorem isBoundedDetInstr_wordShiftRight1 {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 24)
        (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC)[i] :=
  isBoundedDetInstr_of_forall fun _ h => by
    simp only [wordShiftRight1PackCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (by simp [IsBoundedDetInstr])

theorem isBoundedDetInstr_wordShiftLeft1 {r_R r_A : ℕ} (basePC : ℕ) :
    ∀ i (hi : i < (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC).length),
      IsBoundedDetInstr basePC (basePC + 26)
        (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC)[i] :=
  isBoundedDetInstr_of_forall fun _ h => by
    simp only [wordShiftLeft1Code, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (by simp [IsBoundedDetInstr])

theorem isBoundedDetInstr_extractBoolBit {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (extractBoolBitCode regBit basePC).length),
      IsBoundedDetInstr basePC (basePC + 5) (extractBoolBitCode regBit basePC)[i] :=
  isBoundedDetInstr_of_forall fun _ h => by
    simp only [extractBoolBitCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact (by simp [IsBoundedDetInstr])

theorem isBoundedDetInstr_loadBoolAtBank {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    ∀ i (hi : i < (loadBoolAtBankCode regBit).length),
      IsBoundedDetInstr basePC (basePC + 3) (loadBoolAtBankCode regBit)[i] :=
  isBoundedDetInstr_of_forall fun _ h => by
    simp only [loadBoolAtBankCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial

/-- **Universal halt-probe conversion (`detNonQuery_of_halt_probe`)**:
lifts any existing `ramExec` segment theorem on `[basePC, basePC + seg.length)` into a full
polymorphic `DetNonQuery w p maxTime c c_ex` chain! -/
theorem detNonQuery_of_halt_probe {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [BitCodec spec₀.Domain] [BitPair spec₀]
    {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (rZ : Fin r) (hw : 0 < w)
    (hProg : ProgAt p basePC seg) (hEndLe : basePC + seg.length ≤ p.length)
    (hDet : ∀ i (hi : i < seg.length), IsBoundedDetInstr basePC (basePC + seg.length) seg[i])
    {c c_ex : RAMCfg r} (hcPC : basePC ≤ c.pc ∧ c.pc ≤ basePC + seg.length)
    (hexPC : c_ex.pc = basePC + seg.length) (hexZ : c_ex.data.regs rZ = 0)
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
    have hlt' : pc < (p.take (basePC + L)).length := by pm_omega
    rw [List.getElem?_append_left hlt', List.getElem?_take_of_lt hlt]
  have hProbeHalt : p_probe[basePC + L]? = some (.halt rZ rZ) := by
    rw [List.getElem?_append_right (by pm_omega)]
    simp [hTakeLen]
  let c_ex_h : RAMCfg r := ⟨basePC + L, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
  have hExHalt : ramExec (spec := spec₀) w p_probe T' c_ex = pure (some ([], c_ex_h)) := by
    have hpH : p_probe[c_ex.pc]? = some (.halt rZ rZ) := hexPC ▸ hProbeHalt
    have hpre : c_ex.time + ramInstrPreCost w RAMMacros.none (.halt rZ rZ) c_ex.data.regs ≤ T' := by
      simp [ramInstrPreCost, hexZ, wordsFor_zero]; pm_omega
    have hFit0 : Fits w 0 := Nat.two_pow_pos w
    have hUnp0 : unpackWords w c_ex.data.mem 0 0 = [] := by simp [unpackWords]
    refine ramExec_det_halt hpH hpre ?_ (by dsimp [c_ex_h]; pm_omega)
    unfold ramStep
    rw [hpH]
    simp [hexZ, wordsFor_zero, hFit0, hUnp0, hexPC, c_ex_h, L]
  have hGoalEq : ramExec (spec := spec₀) w p_probe T' c = pure (some ([], c_ex_h)) :=
    hProbeExec.trans hExHalt
  have hNotNoneOfPure : ∀ {α : Type} {v : α},
      (pure none : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → False :=
    fun h => by have hs := congrArg support h; simp at hs
  have hSomeInjOfPure : ∀ {α : Type} {u v : α},
      (pure (some u) : OracleComp (unifSpec + spec₀) (Option α)) = pure (some v) → u = v :=
    fun h => by have hs := congrArg support h; simpa using hs
  have hInd : ∀ (n : ℕ) (x : RAMCfg r), T' - x.time = n → basePC ≤ x.pc ∧ x.pc ≤ basePC + L →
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
          rw [hAtEnd, hProbeHalt] at hxEx; simp only [ramInstrPreCost] at hxEx
          by_cases h1 : x.time + (1 + wordsFor w (x.data.regs rZ)) ≤ T'
          · by_cases h2 : Fits w (x.data.regs rZ + wordsFor w (x.data.regs rZ))
            · by_cases h3 : x.time + 1 + wordsFor w (x.data.regs rZ) ≤ T'
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx
                obtain ⟨hOut, hCfg⟩ := Prod.mk.inj (hSomeInjOfPure hxEx)
                have hLen0 : x.data.regs rZ = 0 := by
                  have hl := unpackWords_length hw x.data.mem (x.data.regs rZ) (x.data.regs rZ)
                  rw [hOut] at hl; simpa using hl.symm
                simp only [hLen0, wordsFor_zero, Nat.add_zero, Finset.Ico_self, Finset.union_empty, c_ex_h] at hCfg
                cases x; cases c_ex; dsimp only at hAtEnd hexPC hCfg ⊢
                injection hCfg with _ hd ht hq htc
                have htEq := Nat.add_right_cancel ht
                subst hAtEnd hd htEq hq htc; cases hexPC.symm; exact ⟨.refl _, le_rfl⟩
              · simp only [h1, h2, h3, ↓reduceIte, pure_bind] at hxEx; exact False.elim (hNotNoneOfPure hxEx)
            · simp only [h1, h2, ↓reduceIte, pure_bind] at hxEx; exact False.elim (hNotNoneOfPure hxEx)
          · simp only [h1, ↓reduceIte, pure_bind] at hxEx; exact False.elim (hNotNoneOfPure hxEx)
        · have hxLt : x.pc < basePC + L := by pm_omega
          have hiLt : x.pc - basePC < L := by pm_omega
          have hpOrig : p[x.pc]? = some seg[x.pc - basePC] := by
            simpa [show basePC + (x.pc - basePC) = x.pc by pm_omega] using hProg (x.pc - basePC) hiLt
          have hpPr : p_probe[x.pc]? = some seg[x.pc - basePC] := (hProbeLt x.pc hxLt).trans hpOrig
          have hDI := hDet (x.pc - basePC) hiLt
          have hNotFault : ramStepWithin (spec := spec₀) w RAMMacros.none T' p_probe x ≠ pure .fault := fun hFlt => by
            rw [ramExec_step w p_probe T' x hxLtT', hFlt, pure_bind] at hxEx
            exact hNotNoneOfPure hxEx
          have hTPr_of : ∀ ins, p_probe[x.pc]? = some ins →
              ramInstrPreCost w RAMMacros.none ins x.data.regs = 1 → x.time + 1 ≤ T' := fun ins hpI hCost => by
            by_contra h1; apply hNotFault; unfold ramStepWithin ramStep; simp [hpI, hCost, h1]
          have hFinish : ∀ (x₁ : RAMCfg r), x₁.time = x.time + 1 →
              (basePC ≤ x₁.pc ∧ x₁.pc ≤ basePC + L) →
              ramExec (spec := spec₀) w p_probe T' x = ramExec (spec := spec₀) w p_probe T' x₁ →
              (x.time + 1 ≤ maxTime → DetNonQuery w p maxTime x x₁) →
              DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time := fun x₁ ht1 hpc1 hEx1 hMk => by
            obtain ⟨hDNQ1, hT1⟩ := ih (T' - x₁.time) (by pm_omega) x₁ rfl hpc1 (hEx1.symm.trans hxEx)
            exact ⟨(hMk (by pm_omega)).trans hDNQ1, by pm_omega⟩
          have hNext : ∀ (x₁ : RAMCfg r), x₁.pc = x.pc + 1 → x₁.time = x.time + 1 →
              ramExec (spec := spec₀) w p_probe T' x = ramExec (spec := spec₀) w p_probe T' x₁ →
              (x.time + 1 ≤ maxTime → DetNonQuery w p maxTime x x₁) →
              DetNonQuery w p maxTime x c_ex ∧ x.time ≤ c_ex.time :=
            fun x₁ hpc1 ht1 => hFinish x₁ ht1 (by pm_omega)
          cases hIns : seg[x.pc - basePC] with
          | const d v =>
              rw [hIns] at hpOrig hpPr; have hTPr := hTPr_of _ hpPr rfl
              have hFv : Fits w v := by
                by_contra hf; apply hNotFault; unfold ramStepWithin ramStep; rw [hpPr]; simp [ramInstrPreCost, hTPr, hf]
              exact hNext _ rfl rfl (exec_const (spec := spec₀) x hpPr hFv hTPr) (dnq_const x hpOrig hFv)
          | copy d s =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl (exec_copy (spec := spec₀) (w := w) x hpPr rfl (hTPr_of _ hpPr rfl))
                (dnq_copy x hpOrig rfl)
          | bin op d i j =>
              rw [hIns] at hpOrig hpPr; have hTPr := hTPr_of _ hpPr rfl
              have hFv : Fits w (op.eval (x.data.regs i) (x.data.regs j)) := by
                by_contra hf; apply hNotFault; unfold ramStepWithin ramStep; rw [hpPr]; simp [ramInstrPreCost, hTPr, hf]
              exact hNext _ rfl rfl (exec_bin (spec := spec₀) x hpPr rfl hFv hTPr) (dnq_bin x hpOrig rfl hFv)
          | load d a =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl (exec_load (spec := spec₀) (w := w) x hpPr rfl rfl (hTPr_of _ hpPr rfl))
                (dnq_load x hpOrig rfl rfl)
          | store a s =>
              rw [hIns] at hpOrig hpPr
              exact hNext _ rfl rfl (exec_store (spec := spec₀) (w := w) x hpPr rfl rfl (hTPr_of _ hpPr rfl))
                (dnq_store x hpOrig rfl rfl)
          | jump t =>
              rw [hIns] at hpOrig hpPr hDI
              exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                (exec_jump (spec := spec₀) (w := w) x hpPr (hTPr_of _ hpPr rfl)) (dnq_jump x hpOrig)
          | branch cnd t =>
              rw [hIns] at hpOrig hpPr hDI; have hTPr := hTPr_of _ hpPr rfl
              cases cnd with
              | eq i j =>
                  by_cases h : x.data.regs i = x.data.regs j
                  · exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                      (exec_branch_eq_true (spec := spec₀) (w := w) x hpPr h hTPr) (dnq_branch_eq_true x hpOrig h)
                  · exact hNext _ rfl rfl
                      (exec_branch_eq_false (spec := spec₀) (w := w) x hpPr h hTPr) (dnq_branch_eq_false x hpOrig h)
              | lt i j =>
                  by_cases h : x.data.regs i < x.data.regs j
                  · exact hFinish _ rfl (by simpa [IsBoundedDetInstr] using hDI)
                      (exec_branch_lt_true (spec := spec₀) (w := w) x hpPr h hTPr) (dnq_branch_lt_true x hpOrig h)
                  · exact hNext _ rfl rfl
                      (exec_branch_lt_false (spec := spec₀) (w := w) x hpPr h hTPr) (dnq_branch_lt_false x hpOrig h)
          | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
              rw [hIns] at hDI; exact False.elim hDI
  exact (hInd (T' - c.time) c rfl hcPC hGoalEq).1

/-- Helper: extract `ProgAt` on the halt-probe program `p.take (basePC + seg.length) ++ [.halt rZ rZ]`. -/
theorem progAt_probe {r basePC : ℕ} {p seg : RAMProgram r} {rZ : Fin r}
    (hProg : ProgAt p basePC seg) (hEndLe : basePC + seg.length ≤ p.length) :
    ProgAt (p.take (basePC + seg.length) ++ [.halt rZ rZ]) basePC seg := by
  intro i hi
  have hlt : basePC + i < (p.take (basePC + seg.length)).length := by
    rw [List.length_take_of_le hEndLe]; pm_omega
  rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by pm_omega)]
  exact hProg i hi

/-- `DetNonQuery` wrapper for `streamAppendCode` starting from an empty destination prefix `[]`,
combining `streamAppendCode_exec` + `progAt_probe` + `detNonQuery_of_halt_probe`. -/
theorem streamAppendCode_dnq {w maxTime basePC r_A : ℕ} {prog : CProg r_A} (dstPtrR : CReg r_A)
    (hDstNM : dstPtrR ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _)) (hw1 : 1 ≤ w)
    (hProg : ProgAt prog basePC
      (streamAppendCode regAPtr regALen dstPtrR regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 basePC))
    (hEnd : basePC + (streamAppendCode (r := linkRegs rChain r_A) regAPtr regALen dstPtrR regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 basePC).length ≤ prog.length)
    (s : CCfg r_A) (hpc : s.pc = basePC)
    (hZ : s.data.regs regZero = 0) (h1 : s.data.regs regOne = 1) (hW : s.data.regs regW = w)
    (hSB : s.data.regs regSrcB = 0)
    (hDisj : s.data.regs regAPtr + wordsFor w (s.data.regs regALen) ≤ s.data.regs dstPtrR ∨
      s.data.regs dstPtrR + wordsFor w (s.data.regs regALen) ≤ s.data.regs regAPtr)
    (hFitLen : Fits w (s.data.regs regALen))
    (hFitSrc : Fits w (s.data.regs regAPtr + wordsFor w (s.data.regs regALen)))
    (hFitDst : Fits w (s.data.regs dstPtrR + wordsFor w (s.data.regs regALen)))
    (hTime : s.time + (21 * s.data.regs regALen + 2) ≤ maxTime) :
    let qBits := unpackWords w s.data.mem (s.data.regs regAPtr) (s.data.regs regALen)
    ∃ c_s : CCfg r_A, DetNonQuery w prog maxTime s c_s ∧ c_s.pc = basePC + 22 ∧
      c_s.data.mem = writeWords s.data.mem (s.data.regs dstPtrR) (packBits w qBits) ∧
      c_s.queries = s.queries ∧ c_s.touched ⊆ s.touched ∪
        Finset.Ico (s.data.regs regAPtr) (s.data.regs regAPtr + wordsFor w (s.data.regs regALen)) ∪
        Finset.Ico (s.data.regs dstPtrR) (s.data.regs dstPtrR + wordsFor w (s.data.regs regALen)) ∧
      c_s.time ≤ s.time + (21 * s.data.regs regALen + 2) ∧
      ∀ rg : CReg r_A, rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_s.data.regs rg = s.data.regs rg := by
  have hSAR : StreamAppendRegs (r := linkRegs rChain r_A) regAPtr regALen dstPtrR regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
    refine ⟨by simp [sysReg, Fin.ext_iff], fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [sysReg, Fin.ext_iff]
    · simp [sysReg, Fin.ext_iff]
    · exact hDstNM
    · simp [sysReg, Fin.ext_iff]
    · simp [sysReg, Fin.ext_iff]
    · simp [sysReg, Fin.ext_iff]
  have hMem0 : s.data.mem = writeWords s.data.mem (s.data.regs dstPtrR) (packBits w []) := by
    rw [packBits_nil]; funext x; simp [writeWords]
  obtain ⟨c_s, hExS, hpcS, _, hmemS, hqS, htcS, htS, hFrS⟩ :=
    streamAppendCode_exec (spec := trivialSpec) (w := w) (maxTime := maxTime + 1)
      hw1 hSAR (progAt_probe hProg hEnd) s.data.mem [] s hpc hZ h1 hW hSB hMem0
      (by simpa [List.length_nil] using hDisj) hFitLen hFitSrc
      (by simpa [List.length_nil] using hFitLen) (by simpa [List.length_nil] using hFitDst)
      (by pm_omega)
  have hZS : c_s.data.regs regZero = 0 :=
    (hFrS regZero (by simp [sysReg, Fin.ext_iff])).trans hZ
  have dStr := detNonQuery_of_halt_probe regZero hw1 hProg hEnd
    (isBoundedDetInstr_streamAppend _ _ _ _ _ _ _ _ _ _ _ _) ⟨by pm_omega, by simp [streamAppendCode]; pm_omega⟩
    (by simpa [streamAppendCode] using hpcS) hZS (by pm_omega) hExS
  exact ⟨c_s, dStr, hpcS, by simpa [List.nil_append] using hmemS, hqS,
    by simpa [List.length_nil] using htcS, htS, hFrS⟩

/-- `DetNonQuery` wrapper for `ramLoadAtBankCode` + `ramLoad` witness + bank memory transfer. -/
theorem ramLoadAtBankCode_dnq {w r_A r₀ maxTime basePC bankBase : ℕ} {prog : CProg r_A}
    (srcPtrR srcLenR : CReg r_A) (hw1 : 1 ≤ w)
    (hSrcNM : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List (CReg r_A)),
      srcPtrR ≠ x ∧ srcLenR ≠ x)
    (hProg : ProgAt prog basePC (ramLoadAtBankCode srcPtrR srcLenR basePC))
    (hEnd : basePC + (ramLoadAtBankCode (r_R := rChain) (r_A := r_A) srcPtrR srcLenR basePC).length ≤ prog.length)
    (snap : RAMSnapshot r₀) (s : CCfg r_A) (qBits : List Bool)
    (hpc : s.pc = basePC)
    (hZ : s.data.regs regZero = 0) (h1 : s.data.regs regOne = 1) (hW : s.data.regs regW = w)
    (hBk : s.data.regs regBank = bankBase)
    (hUnp : unpackWords w s.data.mem (s.data.regs srcPtrR) (s.data.regs srcLenR) = qBits)
    (hDisj : s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR) ≤ bankBase ∨
      bankBase + (wordsFor w (s.data.regs srcLenR) + 1) ≤ s.data.regs srcPtrR)
    (hFitLen : Fits w (s.data.regs srcLenR))
    (hFitSrc : Fits w (s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR)))
    (hFitDst : Fits w (bankBase + (wordsFor w (s.data.regs srcLenR) + 1)))
    (hFitW1 : Fits w (wordsFor w (s.data.regs srcLenR) + 1))
    (hBkWords : wordsFor w (s.data.regs srcLenR) + 1 ≤ bankSz w)
    (hMemSnap : ∀ u < bankSz w, s.data.mem (bankBase + u) = snap.data.mem u)
    (hTime : s.time + (21 * s.data.regs srcLenR + 5) ≤ maxTime) :
    ∃ (c_load : RAMCfg r₀) (c_l : CCfg r_A), ramLoad w snap qBits = some c_load ∧
      DetNonQuery w prog maxTime s c_l ∧ c_l.pc = basePC + 25 ∧
      c_load.pc = 0 ∧ c_load.time = 0 ∧ c_load.queries = 0 ∧ c_load.data.regs = snap.data.regs ∧
      c_l.data.mem = writeWords s.data.mem bankBase (qBits.length :: packBits w qBits) ∧
      (∀ u < bankSz w, c_l.data.mem (bankBase + u) = c_load.data.mem u) ∧
      c_l.queries = s.queries ∧ c_l.touched ⊆ insert bankBase s.touched ∪
        Finset.Ico (s.data.regs srcPtrR) (s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR)) ∪
        Finset.Ico (bankBase + 1) (bankBase + 1 + wordsFor w (s.data.regs srcLenR)) ∧
      c_l.time ≤ s.time + (21 * s.data.regs srcLenR + 5) ∧
      ∀ rg : CReg r_A, rg ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_l.data.regs rg = s.data.regs rg := by
  have hQLen : qBits.length = s.data.regs srcLenR := by
    rw [← hUnp]; exact unpackWords_length hw1 _ _ _
  obtain ⟨c_l, hExL, hpcL, hmemL, hqL, htcL, htL, hFrL⟩ :=
    ramLoadAtBankCode_exec (spec := trivialSpec) (w := w) (maxTime := maxTime + 1)
      srcPtrR srcLenR basePC hw1 hSrcNM (progAt_probe hProg hEnd)
      s hpc hZ h1 hW (by rw [hBk]; rcases hDisj with h | h <;> [exact Or.inl h; exact Or.inr (by pm_omega)])
      hFitLen hFitSrc (by rw [hBk]; unfold Fits at hFitDst ⊢; pm_omega) (by pm_omega)
  have hZL : c_l.data.regs regZero = 0 :=
    (hFrL regZero (by simp [sysReg, Fin.ext_iff])).trans hZ
  have dLd := detNonQuery_of_halt_probe regZero hw1 hProg hEnd
    (isBoundedDetInstr_ramLoadAtBank _ _ _) ⟨by pm_omega, by simp; pm_omega⟩
    (by simpa using hpcL) hZL (by pm_omega) hExL
  have hLoad : ramLoad w snap qBits =
      some ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (qBits.length :: packBits w qBits)⟩,
        0, 0, snap.touched ∪ Finset.range ((packBits w qBits).length + 1)⟩ := by
    unfold ramLoad
    have hF : Fits w qBits.length ∧ Fits w ((packBits w qBits).length + 1) := by
      rw [hQLen, packBits_length hw1, hQLen]; exact ⟨hFitLen, hFitW1⟩
    simp only [hF.1, hF.2, and_self, ↓reduceIte]
  have hMemL' : c_l.data.mem = writeWords s.data.mem bankBase (qBits.length :: packBits w qBits) := by
    rw [hmemL, hUnp, hBk]
  refine ⟨_, c_l, hLoad, dLd, hpcL, rfl, rfl, rfl, rfl, hMemL', ?_, hqL, hBk ▸ htcL, htL, hFrL⟩
  intro u hu; rw [hMemL']
  have hRange : ∀ x ∈ Finset.Ico 0 (0 + (qBits.length :: packBits w qBits).length), x < bankSz w := by
    intro x hx; rw [Finset.mem_Ico, Nat.zero_add, List.length_cons, packBits_length hw1, hQLen] at hx; pm_omega
  have hBkPos : 0 < bankSz w := by pm_omega
  simpa [hBkPos] using (writeWords_bank_eq (outR := 0) hMemSnap hRange).1 u hu

/-- `DetNonQuery` wrapper for `concatPackToACode`. -/
theorem concatPackToACode_dnq {w maxTime basePC r_A : ℕ} {prog : CProg r_A} (hw1 : 1 ≤ w)
    (hProg : ProgAt prog basePC (concatPackToACode basePC))
    (hEnd : basePC + (concatPackToACode (r_R := rChain) (r_A := r_A) basePC).length ≤ prog.length)
    (s : CCfg r_A) (hpc : s.pc = basePC)
    (hZ : s.data.regs regZero = 0) (h1 : s.data.regs regOne = 1) (hW : s.data.regs regW = w)
    (hDisj1 : s.data.regs regStage + wordsFor w (s.data.regs regALen) ≤ s.data.regs regAOut ∨
      s.data.regs regAOut + wordsFor w (s.data.regs regALen) ≤ s.data.regs regStage)
    (hDisj2 : s.data.regs regOutPtr + wordsFor w (s.data.regs regOutLen) ≤ s.data.regs regAOut ∨
      s.data.regs regAOut + wordsFor w (s.data.regs regALen + s.data.regs regOutLen) ≤ s.data.regs regOutPtr)
    (hFitL1 : Fits w (s.data.regs regALen))
    (hFitS1 : Fits w (s.data.regs regStage + wordsFor w (s.data.regs regALen)))
    (hFitL2 : Fits w (s.data.regs regOutLen))
    (hFitS2 : Fits w (s.data.regs regOutPtr + wordsFor w (s.data.regs regOutLen)))
    (hFitTot : Fits w (s.data.regs regALen + s.data.regs regOutLen))
    (hFitDst : Fits w (s.data.regs regAOut + wordsFor w (s.data.regs regALen + s.data.regs regOutLen)))
    (hTime : s.time + (21 * (s.data.regs regALen + s.data.regs regOutLen) + 5) ≤ maxTime) :
    let qBits := unpackWords w s.data.mem (s.data.regs regStage) (s.data.regs regALen)
    let outBits := unpackWords w s.data.mem (s.data.regs regOutPtr) (s.data.regs regOutLen)
    ∃ c_c : CCfg r_A, DetNonQuery w prog maxTime s c_c ∧ c_c.pc = basePC + 45 ∧
      c_c.data.regs regSrcB = (qBits ++ outBits).length ∧
      c_c.data.mem = writeWords s.data.mem (s.data.regs regAOut) (packBits w (qBits ++ outBits)) ∧
      c_c.queries = s.queries ∧ c_c.touched ⊆ s.touched ∪
        Finset.Ico (s.data.regs regStage) (s.data.regs regStage + wordsFor w (s.data.regs regALen)) ∪
        Finset.Ico (s.data.regs regOutPtr) (s.data.regs regOutPtr + wordsFor w (s.data.regs regOutLen)) ∪
        Finset.Ico (s.data.regs regAOut) (s.data.regs regAOut + wordsFor w (s.data.regs regALen + s.data.regs regOutLen)) ∧
      c_c.time ≤ s.time + (21 * (s.data.regs regALen + s.data.regs regOutLen) + 5) ∧
      ∀ rg : CReg r_A, rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_c.data.regs rg = s.data.regs rg := by
  obtain ⟨c_c, hExC, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩ :=
    concatPackToACode_exec (spec := trivialSpec) (w := w) (maxTime := maxTime + 1)
      hw1 (progAt_probe hProg hEnd) s hpc hZ h1 hW hDisj1 hDisj2
      hFitL1 hFitS1 hFitL2 hFitS2 hFitTot hFitDst (by pm_omega)
  have hZC : c_c.data.regs regZero = 0 :=
    (hFrC regZero (by simp [sysReg, Fin.ext_iff])).trans hZ
  have dCat := detNonQuery_of_halt_probe regZero hw1 hProg hEnd
    (isBoundedDetInstr_concatPackToA _) ⟨by pm_omega, by simp; pm_omega⟩
    (by simpa using hpcC) hZC (by pm_omega) hExC
  exact ⟨c_c, dCat, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩

/-- Shared PC bound from `ramRunHaltsAt` on any positive fuel. -/
theorem ramRunHaltsAt_pc_lt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime Q S_mem : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {fuel : ℕ} {c : RAMCfg r}
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post fuel c) :
    c.pc < p.length := by
  cases fuel with
  | zero => exact False.elim hHalts
  | succ _ =>
      by_contra hGe
      exact hHalts.2.2.2.2.2 .fault
        (by simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt])

/-- Shared `memOK` extraction from `ramRunHaltsAt` at any fuel. -/
theorem ramRunHaltsAt_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime Q S_mem : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {fuel : ℕ} {c : RAMCfg r}
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post fuel c) :
    memOK c.touched := by
  cases fuel with
  | zero => exact False.elim hHalts
  | succ _ => exact hHalts.2.2.2.1

/-- Shared query-answer inversion from `ramRunHaltsAt` on a `.query` instruction: every short answer
fits in word width, stays within `maxTime`, stays in `supportAnsAt`, and preserves `ramRunHaltsAt`
and `RAMDataFits`. -/
theorem ramRunHaltsAt_query_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime Q S_mem fuel : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c : RAMCfg r} {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c)
    (hFits : RAMDataFits w c.data)
    {ans : spec.Range q} (hShort : ShortAnsAt spec ansW q ans) :
    let bits := EncPair spec q ans
    let ws := packBits w bits
    let nw := wordsFor w (c.data.regs len)
    let c' : RAMCfg r :=
      { pc := c.pc + 1
        data := ⟨Function.update c.data.regs outLen bits.length,
          writeWords c.data.mem (c.data.regs outR) ws⟩
        time := c.time + 1 + nw + ws.length
        queries := c.queries + 1
        touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
          Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
    Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ maxTime ∧
    RAMStep.next c' ∈ supportAnsAt (spec := spec) ansW
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) ∧
    ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post fuel c' ∧ RAMDataFits w c'.data := by
  intro bits ws nw c'
  have hF12T : Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ maxTime := by
    by_contra hNot
    refine hHalts.2.2.2.2.2 .fault ?_
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, supportAnsAt,
      simulateQ_bind, mem_support_bind_iff]
    refine ⟨ans, by simp [restrictAnsAt, hShort], ?_⟩
    by_cases h1 : Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length)
    · have h2 : ¬ (c.time + 1 + nw + ws.length ≤ maxTime) := fun ht => hNot ⟨h1.1, h1.2, ht⟩
      simp [bits, ws, nw, h1.1, h1.2, h2]
    · simp [bits, ws, h1]
  have hMem : RAMStep.next c' ∈ supportAnsAt (spec := spec) ansW
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, supportAnsAt,
      simulateQ_bind, mem_support_bind_iff]
    exact ⟨ans, by simp [restrictAnsAt, hShort], by simp [bits, ws, nw, c', hF12T.1, hF12T.2.1, hF12T.2.2]⟩
  exact ⟨hF12T.1, hF12T.2.1, hF12T.2.2, hMem, hHalts.2.2.2.2.2 (.next c') hMem,
    (ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 c' rfl⟩

/-- Post-query next configuration after writing `bits` at `outR` and storing `bits.length` in
`outLen`. -/
@[expose] def ramQueryNext {r : ℕ} (w : ℕ) (c : RAMCfg r) (ptr len outR outLen : Fin r)
    (bits : List Bool) : RAMCfg r :=
  let ws := packBits w bits
  let nw := wordsFor w (c.data.regs len)
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length,
      writeWords c.data.mem (c.data.regs outR) ws⟩
    time := c.time + 1 + nw + ws.length
    queries := c.queries + 1
    touched := c.touched ∪
      Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }

/-- Positive bit-length requires at least one word. -/
theorem wordsFor_pos_of_ne_zero {w n : ℕ} (hw : 0 < w) (hn : n ≠ 0) : 1 ≤ wordsFor w n := by
  simp only [wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte]
  exact Nat.div_pos (by pm_omega) hw

/-- Non-empty `packBits` write range inside `[0, lim)` implies both `outR < lim` and end `≤ lim`. -/
theorem out_bank_bounds {w outR lim : ℕ} {bits : List Bool} (hw : 0 < w) (hBits : 1 ≤ bits.length)
    (hMem : ∀ x ∈ Finset.Ico outR (outR + (packBits w bits).length), x < lim) :
    outR < lim ∧ outR + (packBits w bits).length ≤ lim := by
  have hWsLen : (packBits w bits).length = wordsFor w bits.length := packBits_length hw bits
  have hWsPos : 1 ≤ (packBits w bits).length :=
    hWsLen ▸ wordsFor_pos_of_ne_zero hw (by pm_omega)
  exact ⟨hMem outR (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩), by
    have := hMem (outR + (packBits w bits).length - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
    pm_omega⟩

/-- An in-bank buffer range `[ptr, ptr + wordsFor w len) ⊆ [0, lim)` implies `ptr < lim` when
`len ≠ 0` and stays inside `[base, base + lim)` after relocation. -/
theorem reloc_buf_bank_bounds {w ptr len base lim : ℕ} (hw : 0 < w)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < lim) :
    (len ≠ 0 → ptr < lim) ∧
    (base ≤ (if len = 0 then base else base + ptr) ∧
      (if len = 0 then base else base + ptr) + wordsFor w len ≤ base + lim) := by
  have hPtr : len ≠ 0 → ptr < lim := fun hne => by
    have hpos := wordsFor_pos_of_ne_zero hw hne
    exact hRange ptr (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
  refine ⟨hPtr, ?_⟩
  by_cases hl0 : len = 0
  · simp [hl0, wordsFor_zero]
  · simp only [hl0, ↓reduceIte]
    have hpos := wordsFor_pos_of_ne_zero hw hl0
    have hEnd := hRange (ptr + wordsFor w len - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
    pm_omega

/-- Preserve `∀ a ∈ t, a < B` across `t ⊆ s ∪ [lo, hi)` whenever `hi ≤ B`. -/
theorem touched_lt_of_sub_ico {s t : Finset ℕ} {lo hi B : ℕ}
    (hs : ∀ a ∈ s, a < B) (ht : t ⊆ s ∪ Finset.Ico lo hi) (hHi : hi ≤ B) :
    ∀ a ∈ t, a < B := fun a ha => by
  rcases Finset.mem_union.1 (ht ha) with h0 | h1
  · exact hs a h0
  · rw [Finset.mem_Ico] at h1
    pm_omega

section NewHaltsHelpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
  {r w maxTime Q S_mem fuel : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
  {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}

/-- Extract `ramExec` equality, `ramRunHaltsAt`, `ramCanonQueriesWhere`, and `RAMDataFits` across
a deterministic `.next` step. -/
theorem ramRunHaltsAt_det_step {P_can : ℕ → List Bool → Prop} {c c' : RAMCfg r}
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c)
    (hCan : ramCanonQueriesWhere spec w P_can p maxTime ansW (fuel + 1) c)
    (hFits : RAMDataFits w c.data) (hT1 : c.time < maxTime)
    (hSt : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c')) :
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
    ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post fuel c' ∧
    ramCanonQueriesWhere spec w P_can p maxTime ansW fuel c' ∧
    RAMDataFits w c'.data := by
  have hMem : RAMStep.next c' ∈ supportAnsAt (spec := spec) ansW
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
    rw [hSt]
    simp [supportAnsAt]
  exact ⟨by rw [ramExec_step w p maxTime c hT1, hSt, pure_bind],
    hHalts.2.2.2.2.2 (.next c') hMem, hCan.2 (.next c') hMem,
    (ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 c' rfl⟩

/-- Any non-faulting `ramRunHaltsAt` step at a valid instruction requires `c.time + 1 ≤ maxTime`. -/
theorem ramRunHaltsAt_step_time1 {c : RAMCfg r} {ins : RAMInstr r} (hp : p[c.pc]? = some ins)
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c) :
    c.time + 1 ≤ maxTime := by
  by_contra hN
  have hGe1 : 1 ≤ ramInstrPreCost w RAMMacros.none ins c.data.regs := by
    cases ins
    all_goals
      simp only [ramInstrPreCost]
      pm_omega
  exact hHalts.2.2.2.2.2 .fault (by
    simp [ramStepWithin, hp, show ¬ c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime by
      pm_omega, supportAnsAt])

private theorem ramRunHaltsAt_time_lt {c : RAMCfg r}
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c) :
    c.time < maxTime := by
  rcases hp : p[c.pc]? with _ | ins
  · exact False.elim (hHalts.2.2.2.2.2 .fault (by simp [ramStepWithin, hp, supportAnsAt]))
  · exact ramRunHaltsAt_step_time1 hp hHalts

/-- A non-faulting `ramRunHaltsAt` configuration with `RAMMacros.none` cannot execute `.macro`. -/
theorem ramRunHaltsAt_macro_absurd {c : RAMCfg r} {id : ℕ} {ptr len outR outLen : Fin r}
    (hp : p[c.pc]? = some (.«macro» id ptr len outR outLen))
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c) : False :=
  hHalts.2.2.2.2.2 .fault (by
    simp [ramStepWithin, ramStep, hp, ramInstrPreCost, RAMMacros.none, supportAnsAt])

/-- Shared `.rand` step inversion from `ramRunHaltsAt`: extracts `c.time + 1 ≤ maxTime` and
per-outcome membership, `Fits`, `ramRunHaltsAt`, and `RAMDataFits`. -/
theorem ramRunHaltsAt_rand_next {c : RAMCfg r} {d s : Fin r} (hp : p[c.pc]? = some (.rand d s))
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c)
    (hFits : RAMDataFits w c.data) :
    c.time + 1 ≤ maxTime ∧
    ∀ v : Fin (c.data.regs s + 1),
      let c' : RAMCfg r := ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩
      Fits w v.val ∧
      RAMStep.next c' ∈ supportAnsAt (spec := spec) ansW
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) ∧
      ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post fuel c' ∧
      RAMDataFits w c'.data := by
  have hT1 := ramRunHaltsAt_step_time1 hp hHalts
  refine ⟨hT1, fun v => ?_⟩
  have hFv : Fits w v.val := by
    unfold Fits
    have := v.isLt
    have := hFits.1 s
    pm_omega
  have hMem : RAMStep.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ ∈
      supportAnsAt (spec := spec) ansW
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, hT1, ↓reduceIte, bind_assoc, supportAnsAt,
      simulateQ_bind, mem_support_bind_iff]
    exact ⟨v, by simp [restrictAnsAt], by simp [hFv, hT1]⟩
  exact ⟨hFv, hMem, hHalts.2.2.2.2.2 (.next _) hMem,
    (ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 _ rfl⟩

/-- Shared `.halt` step inversion from `ramRunHaltsAt`: extracts pre-cost, `Fits`, deterministic
`ramStepWithin` and `ramExec` equalities, `memOK`, and `post`. -/
theorem ramRunHaltsAt_halt_pre {c : RAMCfg r} {ptr len : Fin r}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c) :
    let nw := wordsFor w (c.data.regs len)
    let out := unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)
    let c_end : RAMCfg r :=
      { c with
        time := c.time + 1 + nw
        touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) }
    c.time + (1 + nw) ≤ maxTime ∧
    Fits w (c.data.regs ptr + nw) ∧
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.halt out c_end) ∧
    ramExec (spec := spec) w p maxTime c = pure (some (out, c_end)) ∧
    memOK c_end.touched ∧
    post out ⟨c_end.data, c_end.touched⟩ := by
  intro nw out c_end
  have hNoFault := hHalts.2.2.2.2.2 .fault
  have hpre : c.time + (1 + nw) ≤ maxTime := by
    by_contra hN
    exact hNoFault (by simp [ramStepWithin, hp, ramInstrPreCost, hN, supportAnsAt, nw])
  have hFitsIn : Fits w (c.data.regs ptr + nw) := by
    by_contra hN
    exact hNoFault (by simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hpre, hN, supportAnsAt, nw])
  have hStep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.halt out c_end) := by
    simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hpre, hFitsIn, nw, out, c_end, Nat.add_assoc]
  have hEx : ramExec (spec := spec) w p maxTime c = pure (some (out, c_end)) := by
    rw [ramExec_step w p maxTime c (by pm_omega), hStep, pure_bind]
  have hEnd := hHalts.2.2.2.2.2 (.halt out c_end) (by
    rw [hStep]
    simp [supportAnsAt])
  exact ⟨hpre, hFitsIn, hStep, hEx, hEnd.2.2.2.1, hEnd.2.2.2.2⟩

/-- Shared `.query` precondition inversion from `ramRunHaltsAt`: extracts pre-cost, `Fits`,
in-bounds query range via `memOK`, and decoded `(q, rem)`. -/
theorem ramRunHaltsAt_query_pre {c : RAMCfg r} {ptr len outR outLen : Fin r}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hHalts : ramRunHaltsAt spec w p maxTime Q S_mem ansW memOK post (fuel + 1) c) :
    c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime ∧
    Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) ∧
    memOK (c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len))) ∧
    ∃ q rem, BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) := by
  have hNoFault := hHalts.2.2.2.2.2 .fault
  have hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime := by
    by_contra hN
    exact hNoFault (by simp [ramStepWithin, hp, ramInstrPreCost, hN, supportAnsAt])
  have hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
    by_contra hN
    exact hNoFault (by simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hpre, hN, supportAnsAt])
  have hQPre := hHalts.2.2.2.2.1
  unfold ramQueryPreOK at hQPre
  rw [hp] at hQPre
  refine ⟨hpre, hFitsIn, hQPre.2.2, ?_⟩
  cases hD : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
  | none =>
      exact False.elim (hNoFault (by
        simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hpre, hFitsIn, hD, supportAnsAt]))
  | some qr => exact ⟨qr.1, qr.2, rfl⟩

end NewHaltsHelpers

/-- Direct `binTreeAux` `DetNonQuery` execution (`≤ 2 * fuel + 2` steps). -/
theorem binTreeAux_detNonQuery {r w maxTime : ℕ} {p : RAMProgram r}
    (regRet regTmp regVal : Fin r) (hNe : regRet ≠ regTmp ∧ regVal ≠ regTmp) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) (k : ℕ) (hk : k < leaves.length),
      leaves.length ≤ 2 ^ fuel → Fits w (idxBase + leaves.length) →
      ProgAt p basePC (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves) →
      ∀ (c : RAMCfg r), c.pc = basePC → c.data.regs regRet = idxBase + k →
        c.time + (2 * fuel + 2) ≤ maxTime →
        ∃ c' : RAMCfg r, DetNonQuery w p maxTime c c' ∧ c'.pc = (leaves[k]).2 ∧
          c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
          c'.touched = c.touched ∧ c'.time ≤ c.time + (2 * fuel + 2) ∧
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
        simpa [c₁, hpc] using dnq_copy c (by rw [hpc]; exact hp0) rfl (by pm_omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ := dnq_jump c₁ hp1 (by dsimp [c₁]; pm_omega)
      refine ⟨c₂, s0.trans s1, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; pm_omega, ?_, fun rg h1 _ => ?_⟩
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
        change (l₁ :: l₂ :: rest).length / 2 < (l₁ :: l₂ :: rest).length; simp; pm_omega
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
          dsimp [leftPC]; simp [Nat.add_comm, Nat.add_assoc]; pm_omega
        exact hEqL ▸ hPL0
      have hp0 : p[basePC]? = some (.const regTmp (idxBase + m)) := hHdr 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.lt regRet regTmp) leftPC) := hHdr 1 (by simp)
      have hFitM : Fits w (idxBase + m) := by
        unfold Fits at hFit ⊢; change idxBase + leaves.length < 2 ^ w at hFit; pm_omega
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp (idxBase + m), c.time + 1, c.queries, c.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitM (by pm_omega)
      have hRet1 : c₁.data.regs regRet = idxBase + k := by
        simp [c₁, RAMData.set, Function.update_of_ne hNe.1, hRet]
      have hTmp1 : c₁.data.regs regTmp = idxBase + m := by simp [c₁, RAMData.set]
      have hPow2 : leaves.length ≤ 2 * 2 ^ fuel := by
        change leaves.length ≤ 2 ^ (fuel + 1) at hPow
        rw [Nat.pow_succ] at hPow; pm_omega
      have hSub : ∀ (subIdx subPC : ℕ) (subL : List (Fin r × ℕ)) (j : ℕ) (hj : j < subL.length)
          (hSubPow : subL.length ≤ 2 ^ fuel) (hSubFit : Fits w (subIdx + subL.length))
          (hSubP : ProgAt p subPC (binTreeAux regRet regTmp regVal fuel subIdx subPC subL))
          (s1 : DetNonQuery w p maxTime c₁ ⟨subPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩)
          (hRetSub : c₁.data.regs regRet = subIdx + j) (hElem : subL[j] = leaves[k]),
          ∃ c' : RAMCfg r, DetNonQuery w p maxTime c c' ∧ c'.pc = (leaves[k]).2 ∧
            c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
            c'.time ≤ c.time + (2 * (fuel + 1) + 2) ∧ c'.data.regs (leaves[k]).1 =
              (if (leaves[k]).1 = regTmp then c'.data.regs regTmp else c.data.regs regVal) ∧
            ∀ rg : Fin r, rg ≠ (leaves[k]).1 → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg := by
        intro subIdx subPC subL j hj hSubPow hSubFit hSubP s1 hRetSub hElem
        let c₂ : RAMCfg r := ⟨subPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
        obtain ⟨c', sRec, hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_detNonQuery (maxTime := maxTime) regRet regTmp regVal hNe fuel subIdx subPC
            subL j hj hSubPow hSubFit hSubP c₂ rfl hRetSub (by dsimp [c₂, c₁]; pm_omega)
        have hVal2 : c₂.data.regs regVal = c.data.regs regVal := by
          simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe.2]
        refine ⟨c', s0.trans (s1.trans sRec), hElem ▸ hpc', hmem', hq', htc',
          by dsimp [c₂, c₁] at ht'; pm_omega, by rw [← hElem, hout', hVal2], fun rg h1 h2 => ?_⟩
        rw [hrg' rg (hElem ▸ h1) h2]; simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]
      by_cases hk_lt : k < m
      · have hLLen : leftLeaves.length = m := List.length_take_of_le (Nat.le_of_lt hm_lt)
        exact hSub idxBase leftPC leftLeaves k (hLLen ▸ hk_lt) (by rw [hLLen]; dsimp [m]; pm_omega)
          (by unfold Fits at hFit ⊢; rw [hLLen]; change idxBase + leaves.length < 2 ^ w at hFit; pm_omega)
          hPL (dnq_branch_lt_true c₁ hp1 (by rw [hRet1, hTmp1]; pm_omega) (by dsimp [c₁]; pm_omega))
          hRet1 List.getElem_take
      · have hRLen : rightLeaves.length = leaves.length - m := List.length_drop
        exact hSub (idxBase + m) (basePC + 2) rightLeaves (k - m)
          (by rw [hRLen]; dsimp [leaves, m] at hk ⊢; pm_omega) (by rw [hRLen]; dsimp [m]; pm_omega)
          (by unfold Fits at hFit ⊢; rw [hRLen]; change idxBase + leaves.length < 2 ^ w at hFit; pm_omega)
          hPR (dnq_branch_lt_false c₁ hp1 (by rw [hRet1, hTmp1]; pm_omega) (by dsimp [c₁]; pm_omega))
          (by rw [hRet1]; pm_omega)
          (by simp only [rightLeaves, List.getElem_drop, show m + (k - m) = k by pm_omega])

/-- Direct `binTreeAux` dispatch at `idxBase = 0` when the target register is disjoint from `regTmp`. -/
theorem binTreeDisp_det {r w maxTime : ℕ} {p : RAMProgram r}
    (regRet regTmp regVal : Fin r) (hNe : regRet ≠ regTmp ∧ regVal ≠ regTmp)
    (fuel basePC : ℕ) (leaves : List (Fin r × ℕ)) (k : ℕ) (hk : k < leaves.length)
    (hPow : leaves.length ≤ 2 ^ fuel) (hFit : Fits w leaves.length)
    (hProg : ProgAt p basePC (binTreeAux regRet regTmp regVal fuel 0 basePC leaves))
    {dstR : Fin r} {tgtPC : ℕ} (hLeaf : leaves[k]'hk = (dstR, tgtPC)) (hDstNe : dstR ≠ regTmp)
    (c : RAMCfg r) (hpc : c.pc = basePC) (hRet : c.data.regs regRet = k)
    (hTime : c.time + (2 * fuel + 2) ≤ maxTime) :
    ∃ c' : RAMCfg r, DetNonQuery w p maxTime c c' ∧ c'.pc = tgtPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * fuel + 2) ∧ c'.data.regs dstR = c.data.regs regVal ∧
      ∀ rg : Fin r, rg ≠ dstR → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨c', dBin, hpc', hmem', hq', htc', ht', hOut', hFr'⟩ :=
    binTreeAux_detNonQuery (w := w) (maxTime := maxTime) regRet regTmp regVal hNe fuel 0 basePC
      leaves k hk hPow (by simpa using hFit) hProg c hpc (by simpa using hRet) hTime
  rw [hLeaf] at hpc' hOut' hFr'
  simp only [hDstNe, ↓reduceIte] at hOut'
  exact ⟨c', dBin, hpc', hmem', hq', htc', ht', hOut', hFr'⟩

/-- Direct `idxTableCode` `DetNonQuery` execution (`2 * (i + 1)` steps). -/
theorem idxTableCode_detNonQuery {r w maxTime : ℕ} {p : RAMProgram r}
    {regKey regTmp : Fin r} (hNe : regKey ≠ regTmp) :
    ∀ (startIdx i basePC faultPC : ℕ) (tgts : List ℕ) (hi : i < tgts.length),
      ProgAt p basePC (idxTableCode regKey regTmp startIdx tgts faultPC) →
      ∀ (c : RAMCfg r), c.pc = basePC → c.data.regs regKey = startIdx + i →
        Fits w (startIdx + i) → c.time + 2 * (i + 1) ≤ maxTime →
        ∃ c' : RAMCfg r, DetNonQuery w p maxTime c c' ∧ c'.pc = tgts[i]'hi ∧
          (∀ rg : Fin r, rg ≠ regTmp → c'.data.regs rg = c.data.regs rg) ∧
          c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
          c'.touched = c.touched ∧ c'.time = c.time + 2 * (i + 1)
  | _, _, _, _, [], hi, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | startIdx, 0, basePC, faultPC, tgtPC :: rest, _, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, _⟩ := ProgAt.split_append hProg
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp startIdx, c.time + 1, c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨tgtPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) (by simpa using hFit) (by pm_omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ :=
        dnq_branch_eq_true c₁ hp1
          (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey]) (by dsimp [c₁]; pm_omega)
      exact ⟨c₂, s0.trans s1, rfl,
        fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne],
        rfl, rfl, rfl, rfl⟩
  | startIdx, i + 1, basePC, faultPC, tgtPC :: rest, hi, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, hTail0⟩ := ProgAt.split_append hProg
      have hTail : ProgAt p (basePC + 2) (idxTableCode regKey regTmp (startIdx + 1) rest faultPC) :=
        hTail0
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      have hFitS : Fits w startIdx := by unfold Fits at hFit ⊢; pm_omega
      let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set regTmp startIdx, c.time + 1, c.queries, c.touched⟩
      let c₂ : RAMCfg r := ⟨basePC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      have s0 : DetNonQuery w p maxTime c c₁ := by
        simpa [c₁, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitS (by pm_omega)
      have s1 : DetNonQuery w p maxTime c₁ c₂ :=
        dnq_branch_eq_false c₁ hp1
          (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey]) (by dsimp [c₁]; pm_omega)
      have hi' : i < rest.length := by simp at hi; pm_omega
      obtain ⟨c', sRec, hpc', hrg', hmem', hq', htc', ht'⟩ :=
        idxTableCode_detNonQuery (w := w) (maxTime := maxTime) hNe (startIdx + 1) i (basePC + 2)
          faultPC rest hi' hTail c₂ rfl
          (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hNe, hKey]; pm_omega)
          (by unfold Fits at hFit ⊢; pm_omega) (by dsimp [c₂, c₁]; pm_omega)
      exact ⟨c', s0.trans (s1.trans sRec), hpc',
        fun rg hne => (hrg' rg hne).trans (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]),
        hmem', hq', htc', by dsimp [c₂, c₁] at ht'; pm_omega⟩

/-- Decode `Option (List Bool × RAMCfg r)` from `ramExec` into a `Bool` (defaulting to `false`). -/
@[expose] def decodeExecBool {r : ℕ} : Option (List Bool × RAMCfg r) → Bool
  | none => false
  | some (out, _) => decodeOrDefault false out

theorem simulateQ_ramExec_rand' {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} (c : RAMCfg r) {d s : Fin r} {u : ℕ}
    (hp : p[c.pc]? = some (.rand d s)) (hs : c.data.regs s = u) (hT : c.time + 1 ≤ maxTime)
    (hFitU : u < 2 ^ w) :
    SimAns spec ansB (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec ansB) (Fin (u + 1))) >>= fun v =>
          SimAns spec ansB (ramExec (spec := spec) w p maxTime
              ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩) := by
  subst hs
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hT, ↓reduceIte, bind_assoc, simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  have hFv : Fits w v.val := by unfold Fits; have := v.isLt; pm_omega
  simp [hFv, hT]

theorem simulateQ_ramExec_query' {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} (c : RAMCfg r) {ptr len outR outLen : Fin r}
    {q : spec.Domain} {rem : List Bool} (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hPost : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansB q a },
      let bits := EncPair spec q ans.1
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ maxTime) :
    SimAns spec ansB (ramExec (spec := spec) w p maxTime c) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansB)
          { a : spec.Range q // ShortAnsAt spec ansB q a }) >>= fun ans =>
          let bits := EncPair spec q ans.1
          let ws := packBits w bits
          SimAns spec ansB (ramExec (spec := spec) w p maxTime {
                pc := c.pc + 1
                data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs outR) ws⟩
                time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                queries := c.queries + 1
                touched := c.touched ∪
                  Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }) := by
  rw [ramExec_step w p maxTime c (by pm_omega)]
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
    [BitCodec spec.Domain] [BitPair spec]
    {r w T₁ T₂ Q S_mem : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : T₁ ≤ T₂) :
    ∀ {fuel : ℕ} {c : RAMCfg r}, ramRunHaltsAt spec w p T₁ Q S_mem ansB memOK post fuel c →
      SimAns spec ansB (ramExec (spec := spec) w p T₁ c) =
        SimAns spec ansB (ramExec (spec := spec) w p T₂ c)
  | 0, _, hH => False.elim hH
  | fuel + 1, c, hH => by
      have hLt1 : c.time < T₁ := ramRunHaltsAt_time_lt hH
      have hSt := hH.2.2.2.2.2
      rw [ramExec_step w p T₁ c hLt1, ramExec_step w p T₂ c (by pm_omega),
        simulateQ_bind, simulateQ_bind]
      have hStepEq :
          SimAns spec ansB (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) =
          SimAns spec ansB (ramStepWithin (spec := spec) w RAMMacros.none T₂ p c) := by
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | instr
        · simp
        · have hpre1 : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₁ := by
            by_contra hNot
            exact hSt .fault (by unfold ramStepWithin; simp [hp, hNot, supportAnsAt])
          have hpre2 : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₂ := by pm_omega
          simp only [hpre1, hpre2, ↓reduceIte, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
          have hNoFlt : ∀ (c' : RAMCfg r),
              (st = .next c' ∨ ∃ out, st = .halt out c') → c'.time ≤ T₁ := fun c' hStEq => by
            by_contra hGt
            refine hSt .fault (by
              unfold ramStepWithin
              simp only [hp, hpre1, ↓reduceIte, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
              refine ⟨st, hst, ?_⟩
              rcases hStEq with rfl | ⟨out, rfl⟩ <;> simp [hGt])
          cases st with
          | fault => simp
          | next c' => have h := hNoFlt c' (Or.inl rfl); simp [h, show c'.time ≤ T₂ by pm_omega]
          | halt out c' => have h := hNoFlt c' (Or.inr ⟨out, rfl⟩); simp [h, show c'.time ≤ T₂ by pm_omega]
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

/-- Parametric fuel-free safety certificate from configuration `c` of any Bank-`0..3` program `prog`:
1. every `supportAnsAt ansB` run halts in `≤ maxTime`, `< 4 * bankSz w` touched, `out.length = 1`;
2. `ramCanonQueriesWhere` holds for ALL `fuel`;
3. `ramMPrimWordsAt` holds for ALL `fuel` with remaining word budget `W_rem`. -/
@[expose] def SafeFromP {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w n_ki : ℕ) {r_A : ℕ} (prog : CProg r_A) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (maxTime W_rem : ℕ) (c : CCfg r_A)
    (noHkdf : Bool := false) : Prop :=
  let W := WKI ℓ Pt S
  (∀ o ∈ supportAnsAt (spec := W) ansB (ramExec (spec := W) w prog maxTime c),
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ maxTime ∧
      (∀ a ∈ c_end.touched, a < 4 * bankSz w) ∧ out.length = 1) ∧
  (∀ fuel, ramCanonQueriesWhere W w (fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
    prog maxTime ansB fuel c) ∧
  (∀ fuel, ramMPrimWordsAt W w prog maxTime ansB fuel W_rem c) ∧
  (noHkdf = true → NoMPrimHkdfFree (SimAns W ansB (ramExec (spec := W) w prog maxTime c)))

theorem SafeFromP.mono_words {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A : ℕ} {prog : CProg r_A} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {maxTime W₁ W₂ : ℕ} {c : CCfg r_A} {noHkdf : Bool}
    (h : SafeFromP w n_ki prog ansB maxTime W₁ c noHkdf) (hLe : W₁ ≤ W₂) :
    SafeFromP w n_ki prog ansB maxTime W₂ c noHkdf := by
  refine ⟨h.1, h.2.1, fun fuel => ?_, h.2.2.2⟩
  have hM : ∀ (f : ℕ) {w1 w2 : ℕ} {x : CCfg r_A}, w1 ≤ w2 →
      ramMPrimWordsAt (WKI ℓ Pt S) w prog maxTime ansB f w1 x →
      ramMPrimWordsAt (WKI ℓ Pt S) w prog maxTime ansB f w2 x := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _; trivial
    | succ f ih =>
        intro w1 w2 x hw hW1 st hst
        have hst1 := hW1 st hst
        cases st with
        | next x' =>
            rcases hp : prog[x.pc]? with _ | instr
            · simp only [hp] at hst1 ⊢; exact ih hw hst1
            · cases instr with
              | query ptr len o1 o2 =>
                  simp only [hp] at hst1 ⊢
                  split_ifs at hst1 ⊢
                  · exact ⟨by pm_omega, ih (by pm_omega) hst1.2⟩
                  · exact ih hw hst1
              | _ => simp only [hp] at hst1 ⊢; exact ih hw hst1
        | _ => trivial
  exact hM fuel hLe (h.2.2.1 fuel)

theorem SafeFromP.of_detNonQuery {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A : ℕ} {prog : CProg r_A} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c c' : CCfg r_A} {noHkdf : Bool}
    (hDNQ : DetNonQuery w prog maxTime c c')
    (hSafe : SafeFromP w n_ki prog ansB maxTime W_rem c' noHkdf) :
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf := by
  induction hDNQ with
  | refl => exact hSafe
  | @step x x₁ _ hLtT hNoQ hSW _ ih =>
      have hNext := ih hSafe
      have hStEq : ∀ st, st ∈ supportAnsAt (spec := WKI ℓ Pt S) ansB
          (ramStepWithin (spec := WKI ℓ Pt S) w RAMMacros.none maxTime prog x) →
          st = .next x₁ := fun st hst => by
        rw [hSW] at hst
        simpa [supportAnsAt] using hst
      refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_, fun hNH => ?_⟩
      · rw [ramExec_step w prog maxTime x hLtT, hSW (spec := WKI ℓ Pt S), pure_bind] at ho
        exact hNext.1 o ho
      · cases fuel with
        | zero => trivial
        | succ f =>
            refine ⟨?_, fun st hst => by rw [hStEq st hst]; exact hNext.2.1 f⟩
            rcases hp : prog[x.pc]? with _ | instr
            · trivial
            · cases instr with
              | query a b c' d => exact False.elim (hNoQ a b c' d hp)
              | _ => trivial
      · cases fuel with
        | zero => trivial
        | succ f =>
            intro st hst; rw [hStEq st hst]
            rcases hp : prog[x.pc]? with _ | instr
            · exact hNext.2.2.1 f
            · cases instr with
              | query a b c' d => exact False.elim (hNoQ a b c' d hp)
              | _ => exact hNext.2.2.1 f
      · rw [ramExec_step w prog maxTime x hLtT, hSW (spec := WKI ℓ Pt S), pure_bind]
        exact hNext.2.2.2 hNH

theorem SafeFromP.of_rand {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A : ℕ} {prog : CProg r_A} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c : CCfg r_A} {d s : CReg r_A} {noHkdf : Bool}
    (hp : prog[c.pc]? = some (.rand d s)) (hT : c.time + 1 ≤ maxTime)
    (hFitS : Fits w (c.data.regs s))
    (hNext : ∀ v : Fin (c.data.regs s + 1), SafeFromP w n_ki prog ansB maxTime W_rem
        ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ noHkdf) :
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf := by
  let W := WKI ℓ Pt S
  have hStep : ∀ st, st ∈ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) w RAMMacros.none maxTime prog c) →
      ∃ v : Fin (c.data.regs s + 1),
        st = .next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ := fun st hst => by
    unfold supportAnsAt ramStepWithin ramStep at hst
    simp only [hp, ramInstrPreCost, hT, ↓reduceIte, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hst
    obtain ⟨v, _, hv⟩ := hst
    have hFv : Fits w v.val := by unfold Fits at hFitS ⊢; have := v.isLt; pm_omega
    simp only [hFv, ↓reduceIte] at hv
    obtain ⟨_, hEq0, hfin⟩ := hv
    simp only [simulateQ_pure] at hEq0; supp_norm
    simp only [simulateQ_pure] at hfin; supp_solve
  refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_, fun hNH => ?_⟩
  · unfold supportAnsAt at ho
    rw [simulateQ_ramExec_rand' w maxTime c hp rfl hT hFitS, mem_support_bind_iff] at ho
    obtain ⟨v, _, hv⟩ := ho; exact (hNext v).1 o hv
  · cases fuel with
    | zero => trivial
    | succ f => exact ⟨by simp [hp], fun st hst => by obtain ⟨v, rfl⟩ := hStep st hst; exact (hNext v).2.1 f⟩
  · cases fuel with
    | zero => trivial
    | succ f => intro st hst; obtain ⟨v, rfl⟩ := hStep st hst; simp only [hp]; exact (hNext v).2.2.1 f
  · rw [simulateQ_ramExec_rand' (spec := W) (ansB := ansB) w maxTime c hp rfl hT hFitS]
    exact (noMPrimHkdfFree_query_bind_iff (.inl (c.data.regs s)) _).2 fun v => (hNext v).2.2.2 hNH

theorem SafeFromP.of_query {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A : ℕ} {prog : CProg r_A} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c : CCfg r_A} {ptr len outR outLen : CReg r_A}
    {q : (WKI ℓ Pt S).Domain} {rem : List Bool} {noHkdf : Bool}
    (hp : prog[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (WKI ℓ Pt S).Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hqBuf : match unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with
      | false :: _ => True
      | _ => c.data.regs len ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S,
            unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) =
              true :: BitCodec.encode kq)
    (hAns : ∀ ans : { a : (WKI ℓ Pt S).Range q // ShortAnsAt (WKI ℓ Pt S) ansB q a },
      let bits := EncPair (WKI ℓ Pt S) q ans.1
      let ws := packBits w bits
      let c' : CCfg r_A :=
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length,
            writeWords c.data.mem (c.data.regs outR) ws⟩
          time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
          queries := c.queries + 1
          touched := c.touched ∪
            Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
            Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ maxTime ∧
      (if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
        wordsFor w (c.data.regs len) + ws.length ≤ W_rem ∧
        SafeFromP w n_ki prog ansB maxTime (W_rem - (wordsFor w (c.data.regs len) + ws.length)) c' noHkdf
      else
        SafeFromP w n_ki prog ansB maxTime W_rem c' noHkdf))
    (hQNH : noHkdf = true →
      match q with
      | .inl mp => isSharedRoNoHkdfSafeMPrimQuery mp = true
      | .inr _ => True) :
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf := by
  let W := WKI ℓ Pt S
  let nextOf (ans : { a : W.Range q // ShortAnsAt W ansB q a }) : CCfg r_A :=
    ramQueryNext w c ptr len outR outLen (EncPair W q ans.1)
  have hStep : ∀ st, st ∈ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) w RAMMacros.none maxTime prog c) →
      ∃ ans : { a : W.Range q // ShortAnsAt W ansB q a }, st = .next (nextOf ans) := fun st hst => by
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
    simp only [simulateQ_pure] at hEq0
    supp_norm
    simp only [simulateQ_pure] at hfin
    supp_solve
  have hSimQ := simulateQ_ramExec_query' (spec := W) (ansB := ansB) w maxTime c hp hpre hFitsIn hDec
    (fun ans => ⟨(hAns ans).1, (hAns ans).2.1, (hAns ans).2.2.1⟩)
  have hSafeW : ∀ ans : { a : W.Range q // ShortAnsAt W ansB q a },
      SafeFromP w n_ki prog ansB maxTime W_rem (nextOf ans) noHkdf := fun ans => by
    have hS := (hAns ans).2.2.2
    split_ifs at hS
    · exact hS.2.mono_words (Nat.sub_le _ _)
    · exact hS
  refine ⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_, fun hNH => ?_⟩
  · unfold supportAnsAt at ho
    rw [hSimQ, mem_support_bind_iff] at ho
    obtain ⟨ans, _, ha⟩ := ho
    exact (hSafeW ans).1 o ha
  · cases fuel with
    | zero => trivial
    | succ f =>
        refine ⟨by simp only [hp]; intro _; exact hqBuf, fun st hst => ?_⟩
        obtain ⟨ans, rfl⟩ := hStep st hst
        exact (hSafeW ans).2.1 f
  · cases fuel with
    | zero => trivial
    | succ f =>
        intro st hst
        obtain ⟨ans, rfl⟩ := hStep st hst
        simp only [hp]
        have hS := (hAns ans).2.2.2
        split_ifs at hS ⊢
        · have hSub : (nextOf ans).time - c.time - 1 = wordsFor w (c.data.regs len) +
              (packBits w (EncPair W q ans.1)).length := by
            dsimp only [nextOf, ramQueryNext]
            pm_omega
          rw [hSub]
          exact ⟨hS.1, hS.2.2.2.1 f⟩
        · exact hS.2.2.1 f
  · rw [hSimQ]
    refine (noMPrimHkdfFree_query_bind_iff (.inr q) _).2 ?_
    rcases q with mp | kq
    · exact ⟨hQNH hNH, fun ans => (hSafeW ans).2.2.2 hNH⟩
    · exact fun ans => (hSafeW ans).2.2.2 hNH

/-- Unified fuel-free safety certificate from configuration `c` of `P.prog`. -/
abbrev SafeFrom {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (maxTime W_rem : ℕ) (c : RAMCfg P.regs) : Prop :=
  SafeFromP P.w P.n_ki P.prog ansB maxTime W_rem c

theorem SafeFrom.mono_words {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (WKI ℓ Pt S).Domain → ℕ} {maxTime W₁ W₂ : ℕ} {c : RAMCfg P.regs}
    (h : SafeFrom P ansB maxTime W₁ c) (hLe : W₁ ≤ W₂) :
    SafeFrom P ansB maxTime W₂ c :=
  SafeFromP.mono_words h hLe

theorem SafeFrom.of_detNonQuery {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (WKI ℓ Pt S).Domain → ℕ} {maxTime W_rem : ℕ} {c c' : RAMCfg P.regs}
    (hDNQ : DetNonQuery P.w P.prog maxTime c c')
    (hSafe : SafeFrom P ansB maxTime W_rem c') :
    SafeFrom P ansB maxTime W_rem c :=
  SafeFromP.of_detNonQuery hDNQ hSafe

theorem SafeFrom.of_rand {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {maxTime W_rem : ℕ} {c : RAMCfg P.regs} {d s : Fin P.regs}
    (hp : P.prog[c.pc]? = some (.rand d s)) (hT : c.time + 1 ≤ maxTime)
    (hFitS : Fits P.w (c.data.regs s))
    (hNext : ∀ v : Fin (c.data.regs s + 1), SafeFrom P ansB maxTime W_rem
        ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩) :
    SafeFrom P ansB maxTime W_rem c :=
  SafeFromP.of_rand hp hT hFitS hNext

private theorem ramStepWithin_mem_support_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r} (hNeFlt : st ≠ .fault)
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
      | next c' | halt _ c' =>
          dsimp only at hfin; split_ifs at hfin
          · supp_solve
          · simp at hfin; exact absurd hfin hNeFlt
    · simp at hMem; exact absurd hMem hNeFlt

private theorem ramStep_queries_inv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ins : RAMInstr r} {st : RAMStep r}
    (hp : p[c.pc]? = some ins)
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    match st with
    | .fault => True
    | .halt _ c' => c'.pc = c.pc ∧ c'.data = c.data ∧ c'.queries = c.queries
    | .next c' => c'.queries = c.queries ∨
        ∃ ptr len outR outLen q rem, ins = .query ptr len outR outLen ∧
          Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) ∧
          BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
          c'.queries = c.queries + 1 := by
  unfold ramStep at hst; rw [hp] at hst
  cases ins with
  | copy _ _ | load _ _ | store _ _ | jump _ => supp_solve
  | const _ _ | bin _ _ _ _ => dsimp only at hst; split_ifs at hst <;> supp_solve
  | branch cnd _ => cases cnd <;> (dsimp only at hst; split_ifs at hst <;> supp_solve)
  | halt _ _ => dsimp only at hst; split_ifs at hst <;> supp_solve
  | rand _ _ =>
      dsimp only at hst; rw [mem_support_bind_iff] at hst; obtain ⟨_, _, h1⟩ := hst
      split_ifs at h1 <;> supp_solve
  | query ptr len outR outLen =>
      dsimp only at hst; split_ifs at hst with hFA
      · cases hD : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
        | none => rw [hD] at hst; supp_solve
        | some qr =>
            rw [hD, mem_support_bind_iff] at hst; obtain ⟨_, _, h1⟩ := hst
            split_ifs at h1
            · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1
              exact Or.inr ⟨ptr, len, outR, outLen, qr.1, qr.2, rfl, hFA, hD, rfl⟩
            · supp_solve
      · supp_solve
  | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hst; subst hst; trivial

/-- Polymorphic query-counter bound from two complementary `CfgQueryBudget` certificates:
avoids `whnf` on concrete `spec`! -/
theorem queries_le_of_cfgBudget_sum {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w maxTime : ℕ} {p : RAMProgram r}
    {Inv : RAMCfg r → Prop} {p₁ p₂ : spec.Domain → Bool} {B₁ B₂ : RAMCfg r → ℕ}
    (hB1 : CfgQueryBudget spec w p maxTime p₁ Inv B₁)
    (hB2 : CfgQueryBudget spec w p maxTime p₂ Inv B₂)
    (hPart : ∀ q : spec.Domain, p₁ q = true ∨ p₂ q = true)
    (hHaltEq : ∀ {c c' : RAMCfg r}, c'.pc = c.pc → c'.data = c.data →
      B₁ c' = B₁ c ∧ B₂ c' = B₂ c) :
    ∀ (fuel : ℕ) {c c_end : RAMCfg r} {out : List Bool}, Inv c → some (out, c_end) ∈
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
          have hH := ramStep_queries_inv hp hst0
          have ⟨hEq1, hEq2⟩ := hHaltEq hH.1 hH.2.1; pm_omega
      | next c' =>
          have hIH := ih (hB1.inv_next hInv hst) hRest
          have hMono1 := hB1.budget_mono hInv hst
          have hMono2 := hB2.budget_mono hInv hst
          obtain ⟨ins, hp, hpre, hst0⟩ := ramStepWithin_mem_support_iff (by simp) hst
          rcases ramStep_queries_inv hp hst0 with hEqQ | ⟨ptr, len, outR, outLen, q, rem, rfl, hFA, hD, hIncQ⟩
          · pm_omega
          · rcases hPart q with hp1 | hp2
            · have := (hB1.query_dec hInv hp hpre hFA hD hp1).2 hst; pm_omega
            · have := (hB2.query_dec hInv hp hpre hFA hD hp2).2 hst; pm_omega

theorem queries_le_of_capInv_layout {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (L : Bank3CapLayout) (hLV : Bank3CapLayoutValid L) (hw11 : 11 ≤ L.w) (maxTime : ℕ) :
    let W := WKI ℓ Pt S
    ∀ (fuel : ℕ) {c c_end : RAMCfg L.regs} {out : List Bool}, L.CapInv c → some (out, c_end) ∈
        support (ramRunWithin (spec := W) L.w RAMMacros.none L.prog maxTime fuel c) →
      c_end.queries + L.cfgCapB .tot c_end + L.cfgCapB .mp c_end ≤
        c.queries + L.cfgCapB .tot c + L.cfgCapB .mp c :=
  queries_le_of_cfgBudget_sum
    (hLV.cfgQueryBudget_prog (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime .tot)
    (hLV.cfgQueryBudget_prog (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime .mp)
    (fun q => by rcases q with mp | kq <;> simp [FlatBank3AbortCore.fb3aCapPred])
    (fun {c c'} hpc hd => by simp [Bank3CapLayout.cfgCapB, hpc, hd])

/-- Non-emptiness of `ShortAnsAt (WKI ℓ Pt S)` under any `ansK ≥ 2`. -/
theorem shortAnsNonemptyAt_mprim_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ansK : KeyIndQuery S → ℕ} (hAnsK : ∀ kq, 2 ≤ ansK kq) :
    ShortAnsNonemptyAt (WKI ℓ Pt S) (ansBudgetSum (mprimAnsBudget ℓ) ansK) := by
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
    dsimp [bhDfltWF]; pm_omega
  · refine ⟨hSub ?_, fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; pm_omega
  all_goals
    refine ⟨hSub ?_, by first | trivial | (intro _ _ _ h; cases h) | (intro _ h; cases h)⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm]
    simp only [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff,
      bhDfltWF, encode_option_none_len]
    pm_omega

/-- Convert `SafeFromP` at `ramLoad ... ()` into all 3 `RAMPhase*` certificates for any valid
`Bank3CapLayout` (`FB3AParams` or `FlatModel1Params`)! -/
theorem safeFromP_to_phase_certs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (L : Bank3CapLayout) (hLV : Bank3CapLayoutValid L)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ansK : KeyIndQuery S → ℕ} (hAns2 : ∀ kq, 2 ≤ ansK kq)
    {maxTime Q W_mp : ℕ} (hw11 : 11 ≤ L.w) (hQ : L.q_tot_cap + L.c_R1_cap + L.c_R2_cap ≤ Q)
    {c₀ : RAMCfg L.regs}
    (hLoad₀ : ramLoad L.w (RAMSnapshot.empty L.regs) (BitCodec.encode ()) = some c₀)
    (hSafe : SafeFromP (Pt := Pt) L.w L.n_ki L.prog (ansBudgetSum (mprimAnsBudget ℓ) ansK) maxTime W_mp c₀) :
    let W := WKI ℓ Pt S
    let ansB : (WKI ℓ Pt S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    RAMPhaseHaltsStepAt W L.w L.prog maxTime Q (4 * bankSz L.w) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz L.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty L.regs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W L.w (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ L.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      L.prog maxTime ansB (RAMSnapshot.empty L.regs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W L.w L.prog maxTime W_mp ansB
      (RAMSnapshot.empty L.regs) (BitCodec.encode ()) := by
  intro W ansB
  have hc0Eq : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hCapInv₀, hCfgInit⟩ := Bank3CapLayoutValid.capInv_of_ramLoad (L := L) hLoad₀
  have hHalts : ramRunHaltsAt W L.w L.prog maxTime Q (4 * bankSz L.w) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz L.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      maxTime c₀ := by
    refine Computational.Proofs.WordRAM.Link.TransducerLink1.np_ramRunHaltsAt_iff.2
      (ramRunHaltsAt_of_supportAnsAt W (shortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr hAns2)
        (memOK := fun touched => ∀ a ∈ touched, a < 4 * bankSz L.w)
        (fun hs hm a ha => hm a (hs ha))
        fun o ho => ?_)
    have hoEx : o ∈ supportAnsAt (spec := W) ansB (ramExec (spec := W) L.w L.prog maxTime c₀) := by
      unfold ramExec; rwa [hc0Eq.2.1, Nat.sub_zero]
    obtain ⟨out, c_end, rfl, htEnd, hMemEnd, hOutLen1⟩ := hSafe.1 _ hoEx
    have hQLe := queries_le_of_capInv_layout (S := S) (ℓ := ℓ) (Pt := Pt) L hLV hw11 maxTime maxTime
      hCapInv₀ (supportAnsAt_subset_support ansB _ ho)
    have hCfgTot : L.cfgCapB .tot c₀ = L.q_tot_cap := hCfgInit .tot
    have hCfgMp : L.cfgCapB .mp c₀ = L.c_R1_cap + L.c_R2_cap := hCfgInit .mp
    have hCardLe : c_end.touched.card ≤ 4 * bankSz L.w := by
      have hSub : c_end.touched ⊆ Finset.range (4 * bankSz L.w) :=
        fun a ha => Finset.mem_range.2 (hMemEnd a ha)
      simpa using Finset.card_le_card hSub
    have hDecOut : ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) := by
      rcases out with _ | ⟨b, _ | _⟩
      · simp at hOutLen1
      · exact ⟨b, [], rfl⟩
      · simp at hOutLen1
    exact ⟨out, c_end, rfl, htEnd, by pm_omega, hCardLe, hDecOut, hMemEnd⟩
  refine ⟨⟨c₀, hLoad₀, hHalts⟩, fun c' hL' => ?_, fun c' hL' => ?_⟩
  · rw [hLoad₀] at hL'; injection hL' with hEq; subst hEq; exact hSafe.2.1 maxTime
  · rw [hLoad₀] at hL'; injection hL' with hEq; subst hEq; exact hSafe.2.2.1 maxTime

/-- Convert `SafeFrom` at `ramLoad ... ()` into all 3 `RAMPhase*` certificates for `FB3AParams`. -/
theorem safeFrom_to_phase_certs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ansK : KeyIndQuery S → ℕ} (hAns2 : ∀ kq, 2 ≤ ansK kq)
    {maxTime Q W_mp : ℕ} (hw11 : 11 ≤ P.w) (hQ : P.q_tot_cap + P.c_R1_cap + P.c_R2_cap ≤ Q)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hSafe : SafeFrom (Pt := Pt) P (ansBudgetSum (mprimAnsBudget ℓ) ansK) maxTime W_mp c₀) :
    let W := WKI ℓ Pt S
    let ansB : (WKI ℓ Pt S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    RAMPhaseHaltsStepAt W P.w P.prog maxTime Q (4 * bankSz P.w) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W P.w (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      P.prog maxTime ansB (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W P.w P.prog maxTime W_mp ansB
      (RAMSnapshot.empty P.regs) (BitCodec.encode ()) :=
  safeFromP_to_phase_certs (fb3aCapLayout P) (fb3aCapLayoutValid P) hPt MP hP hSpqr hAns2 hw11 hQ hLoad₀ hSafe

/-- 6-tuple of `R₂` in-RAM query caps `(c_r2_mp, q_ro, q_send, q_recv, q_on, q_tot)`. -/
abbrev SixCaps := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Pure transition of `SixCaps` matching `relocR2QueryCode` + `kiCapHubCore` 1-for-1. -/
@[expose] def stepSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) (caps : SixCaps) : (WKI ℓ Pt S).Domain → Option SixCaps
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

/-- Short-circuiting runner over `unifSpec + specAnsAt (WKI ℓ Pt S) ansB`. -/
@[expose] def runRestrictedSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α : Type}
    (mx : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α) :
    SixCaps → OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (Option (α × SixCaps)) :=
  OracleComp.construct (C := fun _ => SixCaps →
      OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (Option (α × SixCaps)))
    (fun x caps => pure (some (x, caps)))
    (fun t _ rec caps =>
      match t with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (.inl u) :
            OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
              (Fin (u + 1))) >>= fun v => rec v caps
      | .inr q =>
          match stepSixCaps n_ki caps q with
          | none => pure none
          | some caps' =>
              (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (.inr q) :
                OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
                  { a : (WKI ℓ Pt S).Range q //
                    ShortAnsAt (WKI ℓ Pt S) ansB q a }) >>= fun a => rec a caps')
    mx

@[simp] theorem runRestrictedSixCaps_pure {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α : Type}
    (x : α) (caps : SixCaps) :
    runRestrictedSixCaps n_ki (pure x :
      OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α) caps =
      pure (some (x, caps)) := rfl

theorem runRestrictedSixCaps_query_inl {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki ((OracleSpec.query
          (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
          (.inl u) :
          OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (Fin (u + 1))) >>= k) caps =
      ((OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (.inl u) :
          OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (Fin (u + 1))) >>= fun v =>
        runRestrictedSixCaps n_ki (k v) caps) := rfl

theorem runRestrictedSixCaps_query_inr {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α : Type} (q : (WKI ℓ Pt S).Domain)
    (k : { a : (WKI ℓ Pt S).Range q // ShortAnsAt (WKI ℓ Pt S) ansB q a } →
      OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki ((OracleSpec.query
          (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
          (.inr q) :
          OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) { a : (WKI ℓ Pt S).Range q //
              ShortAnsAt (WKI ℓ Pt S) ansB q a }) >>= k) caps =
      match stepSixCaps n_ki caps q with
      | none => pure none
      | some caps' =>
          (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB) (.inr q) :
              OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) { a : (WKI ℓ Pt S).Range q //
                  ShortAnsAt (WKI ℓ Pt S) ansB q a }) >>= fun a =>
            runRestrictedSixCaps n_ki (k a) caps' := rfl

theorem runRestrictedSixCaps_bind {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α β : Type}
    (mx : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α)
    (f : α → OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) β)
    (caps : SixCaps) :
    runRestrictedSixCaps n_ki (mx >>= f) caps = (runRestrictedSixCaps n_ki mx caps >>= fun o =>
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
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α β : Type} (g : α → β)
    (mx : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB) α)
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
    fuel_bh = fuel' + 1 ∧ (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
    c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
    c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
  unfold stepBhCounts at h
  split_ifs at h with hf hk hc1 hc0 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨by pm_omega, by simp [hk]; pm_omega, by simp [hk], by simp [hk]⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨by pm_omega, by simp [hk]; pm_omega, by simp [hk], by simp [hk]⟩

/-! ### Shared Polymorphic Execution, Monotonicity, `simMPrimShort` & `CapsFiveOK` Helpers -/

@[expose] def decOptBool {r : ℕ} (dOut : Bool) : Option (List Bool × RAMCfg r) → Bool
  | none => dOut
  | some (out, _) => decodeOrDefault dOut out

theorem evalOracleRAM_eq_map_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w t : ℕ} {p : RAMProgram r} {dOut : Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut t () =
      decOptBool dOut <$> ramExec (spec := spec) w p t c₀ := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalOracleRAM
  have hP : ramRunPhase (spec := spec) w RAMMacros.none p t (RAMSnapshot.empty r)
      (BitCodec.encode ()) = ramExec (spec := spec) w p t c₀ := by
    unfold ramRunPhase; rw [hLoad]; dsimp only
    exact ramRunWithin_eq_ramExec w p t t c₀ (by pm_omega)
  rw [hP, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => cases h : BitCodec.decode (α := Bool) p.1 <;> simp [decOptBool, decodeOrDefault, h]

theorem ramLoad_unit_empty {r w : ℕ} (hw : 2 ≤ w) :
    ∃ c₀ : RAMCfg r, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀ ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.touched = {0} ∧
      (∀ i : Fin r, c₀.data.regs i = 0) ∧ (∀ a : ℕ, c₀.data.mem a = 0) := by
  have hF0 : Fits w 0 := Nat.two_pow_pos w
  have hF1 : Fits w 1 := by unfold Fits; have : 2 ^ 2 ≤ 2 ^ w := (by bound_solve); pm_omega
  have hUnit : (BitCodec.encode ()).length = 0 ∧ packBits w (BitCodec.encode ()) = [] :=
    ⟨rfl, by simp [BitCodec.encode, packBits_nil]⟩
  unfold ramLoad; rw [hUnit.1, hUnit.2]
  dsimp only [List.length_nil, Nat.zero_add]; simp only [hF0, hF1, and_self, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, rfl, by ext x; simp [RAMSnapshot.empty], fun _ => rfl, fun a => ?_⟩
  unfold writeWords RAMSnapshot.empty MainSecurity.RAMData.zero; dsimp only
  split_ifs with ha
  · have ha0 : a = 0 := by simp at ha; pm_omega
    subst ha0; rfl
  · rfl

theorem ramExec_rand_raw {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r) {d s : Fin r}
    (hp : p[c.pc]? = some (.rand d s)) (hT : c.time + 1 ≤ maxTime)
    (hFitS : Fits w (c.data.regs s)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OComp spec (Fin (c.data.regs s + 1))) >>= fun v =>
        ramExec (spec := spec) w p maxTime
          ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ := by
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hT, ↓reduceIte, bind_assoc]
  refine bind_congr fun v => ?_
  have hFv : Fits w v.val := by unfold Fits at hFitS ⊢; have := v.isLt; pm_omega
  simp [hFv, hT]

theorem ramExec_query_raw {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OComp spec (spec.Range q)) >>= fun ans =>
        let bits := EncPair spec q ans
        let ws := packBits w bits
        let c' : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length,
              writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ maxTime then
          ramExec (spec := spec) w p maxTime c'
        else pure none := by
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc]
  refine bind_congr fun ans => ?_
  by_cases hF1 : Fits w (EncPair spec q ans).length
  · by_cases hF2 : Fits w (c.data.regs outR + (packBits w (EncPair spec q ans)).length)
    · by_cases hT : c.time + 1 + wordsFor w (c.data.regs len) +
          (packBits w (EncPair spec q ans)).length ≤ maxTime <;>
        simp [hF1, hF2, hT]
    · simp [hF1, hF2]
  · simp [hF1]

theorem lawfulBitCodec_bhGADomain (S : Setup) (ℓ : ℕ) :
    LawfulBitCodec (BhGA S ℓ).Domain := by
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun x rest => by
    rcases x with ⟨sid⟩
    change (BitCodec.decode (α := SessionId S) (BitCodec.encode sid ++ rest)).map
      (fun (a, r) => (BHDRCtlQuery.startDR a, r)) = some (BHDRCtlQuery.startDR sid, rest)
    rw [lawful_sessionId S sid rest]; rfl
  have hParty : LawfulBitCodec CryptoGames.Party := fun p rest => by cases p <;> rfl
  have hPlain : LawfulBitCodec (Plain ℓ) := lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  have hE2EBytes : LawfulBitCodec CryptoVerification.E2E.Bytes :=
    lawfulBitCodec_list (lawfulBitCodec_bitVec 8)
  have hTransmit : LawfulBitCodec (CryptoGames.Party × Plain ℓ × Option (BitVec 512)) :=
    lawfulBitCodec_prod hParty
      (lawfulBitCodec_prod hPlain (lawfulBitCodec_option (lawfulBitCodec_bitVec 512)))
  have hChall : LawfulBitCodec (CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) :=
    lawfulBitCodec_prod hParty (lawfulBitCodec_prod hPlain
        (lawfulBitCodec_prod hPlain (lawfulBitCodec_option (lawfulBitCodec_bitVec 512))))
  have hSm := lawfulBitCodec_sum (lawfulBitCodec_sum (lawfulBitCodec_sum (lawfulBitCodec_sum
    hTransmit hChall) (lawfulBitCodec_prod hParty hE2EBytes))
    (lawfulBitCodec_prod hParty hE2EBytes)) hParty
  exact lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
    (lawfulBitCodec_prod lawfulBitCodec_nat fun x rest => hSm x rest)

theorem decode_inr_bhGA {α : Type} [BitCodec α] {S : Setup} {ℓ : ℕ} (gq : (BhGA S ℓ).Domain) :
    BitCodec.decode (α := α ⊕ (BhGA S ℓ).Domain) (true :: BitCodec.encode gq) =
      some (.inr gq, []) := by
  change (BitCodec.decode (α := (BhGA S ℓ).Domain) (BitCodec.encode gq)).map
    (fun (b, tail) => (Sum.inr b, tail)) = some (.inr gq, [])
  have h := lawfulBitCodec_bhGADomain S ℓ gq []
  rw [List.append_nil] at h; rw [h]; rfl

theorem decode_inr_keyIndQuery {α : Type} [BitCodec α] {S : Setup} (kq : KeyIndQuery S) :
    BitCodec.decode (α := α ⊕ KeyIndQuery S) (true :: BitCodec.encode kq) =
      some (.inr kq, []) := by
  change (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq)).map
    (fun (b, tail) => (Sum.inr b, tail)) = some (.inr kq, [])
  have h := lawful_keyIndQuery S kq []
  rw [List.append_nil] at h; rw [h]; rfl

theorem decode_sum_inl_transfer {A B C : Type} [BitCodec A] [BitCodec B] [BitCodec C]
    {bs : List Bool} {a : A} {rem : List Bool}
    (h : BitCodec.decode (α := A ⊕ B) (false :: bs) = some (.inl a, rem)) :
    BitCodec.decode (α := A ⊕ C) (false :: bs) = some (.inl a, rem) := by
  change (BitCodec.decode (α := A) bs).map (fun (x, r) => (Sum.inl x, r)) = some (.inl a, rem) at h
  change (BitCodec.decode (α := A) bs).map (fun (x, r) => (Sum.inl x, r)) = some (.inl a, rem)
  cases hd : BitCodec.decode (α := A) bs with
  | none => rw [hd] at h; simp at h
  | some p =>
      rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl

/-- A `Sum` bitstring starting with `false` decodes as `Sum.inl`. -/
theorem decode_sum_cons_false {A B : Type} [BitCodec A] [BitCodec B]
    {tl rem : List Bool} {q : A ⊕ B}
    (h : BitCodec.decode (α := A ⊕ B) (false :: tl) = some (q, rem)) :
    ∃ a : A, q = .inl a := by
  change (BitCodec.decode (α := A) tl).map (fun (x, r) => (Sum.inl x, r)) = some (q, rem) at h
  supp_solve

/-- Any bitstring decoding as `Sum.inl` starts with `false`. -/
theorem decode_sum_inl_head {A B : Type} [BitCodec A] [BitCodec B]
    {bs : List Bool} {a : A} {rem : List Bool}
    (h : BitCodec.decode (α := A ⊕ B) bs = some (.inl a, rem)) :
    bs.head? = some false := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · simp [BitCodec.decode] at h
  · rfl
  · change (BitCodec.decode (α := B) tl).map (fun (x, r) => (Sum.inr x, r)) = _ at h
    supp_solve

section NewQBHelpers

variable {ι : Type} {S : OracleSpec ι} {α : Type} {n : ℕ} {p : S.Domain → Bool}

/-- Polymorphic uniform-coin step preservation for `IsQueryBoundP` with `liftPred`. -/
theorem isQueryBoundP_unif_step {u : ℕ} {f : Fin (u + 1) → OracleComp (unifSpec + S) α}
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + S) (.inl u)) :
        OracleComp (unifSpec + S) _) >>= f)
      (fun t => liftPred p t = true) n) (v : Fin (u + 1)) :
    IsQueryBoundP (f v) (fun t => liftPred p t = true) n := by
  have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 v
  have hF : liftPred p (.inl u) = false := rfl
  simpa only [hF, Bool.false_eq_true, ↓reduceIte] using h1

/-- Polymorphic counted query positivity for `IsQueryBoundP` with `liftPred`. -/
theorem isQueryBoundP_query_pos {q : S.Domain} {f : S.Range q → OracleComp (unifSpec + S) α}
    (hp : p q = true)
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + S) (.inr q)) :
        OracleComp (unifSpec + S) _) >>= f)
      (fun t => liftPred p t = true) n) : 0 < n :=
  (((isQueryBoundP_query_bind_iff _ _ _ _).1 h).1).resolve_left (by simp [liftPred, hp])

/-- Polymorphic query step preservation for `IsQueryBoundP` with `liftPred`. -/
theorem isQueryBoundP_query_step {q : S.Domain} {f : S.Range q → OracleComp (unifSpec + S) α}
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + S) (.inr q)) :
        OracleComp (unifSpec + S) _) >>= f)
      (fun t => liftPred p t = true) n) (a : S.Range q) :
    IsQueryBoundP (f a) (fun t => liftPred p t = true) (if p q then n - 1 else n) :=
  ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 a

end NewQBHelpers

theorem encode_sum_inl_sigma_transfer {ι₁ ι₂ ι₃ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {W₃ : OracleSpec ι₃}
    [BitCodec W₁.Domain] [BitPair W₁] [BitCodec W₂.Domain] [BitPair W₂]
    [BitCodec W₃.Domain] [BitCodec (Σ q : W₃.Domain, W₃.Range q)]
    (q : W₁.Domain) (a : W₁.Range q) :
    BitCodec.encode (⟨Sum.inl q, a⟩ : Σ t : (W₁ + W₂).Domain, (W₁ + W₂).Range t) =
      BitCodec.encode (⟨Sum.inl q, a⟩ : Σ t : (W₁ + W₃).Domain, (W₁ + W₃).Range t) := rfl

theorem supportAnsAt_mono {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) {α : Type} (oa : OComp spec α) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) b₁ oa) :
    x ∈ supportAnsAt (spec := spec) b₂ oa := by
  induction oa using OracleComp.inductionOn generalizing x with
  | pure a => simpa [supportAnsAt] using hx
  | query_bind q k ih =>
      rcases q with u | gq
      · simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨v, _, hkv⟩ := hx; exact ⟨v, by simp, ih v hkv⟩
      · simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          bind_map_left, mem_support_bind_iff] at hx ⊢
        obtain ⟨a, _, ha⟩ := hx
        exact ⟨⟨a.1, le_trans a.2 (Nat.add_le_add_left (hle gq) _)⟩, by simp, ih a.1 ha⟩

theorem ramRunHaltsAt_mono_ans_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q)
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hmem : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r}, ramRunHaltsAt spec w p maxTime Q S b₂ memOK₁ post fuel c →
      ramRunHaltsAt spec w p maxTime Q S b₁ memOK₂ post fuel c
  | 0, _, h => False.elim h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨h1, h2, h3, hmem _ h4, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at h5 ⊢
        cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => simp only [hp] at h5 ⊢; exact ⟨h5.1, h5.2.1, hmem _ h5.2.2⟩
            | _ => trivial
      · have hst2 := supportAnsAt_mono hle _ hst
        cases st with
        | fault => exact h6 .fault hst2
        | next c' => exact ramRunHaltsAt_mono_ans_mem hle hmem (h6 (.next c') hst2)
        | halt out c' =>
            obtain ⟨a, b, d, e, f⟩ := h6 (.halt out c') hst2; exact ⟨a, b, d, hmem _ e, f⟩

theorem ramCanonQueriesWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r}, ramCanonQueriesWhere spec w qBufOK p maxTime b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p maxTime b₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ =>
      ⟨hHere, fun st hst => by
        have hst2 := supportAnsAt_mono hle _ hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_ans hle (hNext (.next c') hst2)
        | _ => trivial⟩

theorem ramMPrimCountAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w maxTime : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r}, ramMPrimCountAt spec w p maxTime b₂ fuel c_rem c →
      ramMPrimCountAt spec w p maxTime b₁ fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, h => fun st hst => by
      have h2 := h st (supportAnsAt_mono hle _ hst)
      cases st with
      | next c' =>
          dsimp only at h2 ⊢
          cases hp : p[c.pc]? with
          | none => rw [hp] at h2; exact ramMPrimCountAt_mono_ans hle h2
          | some ins =>
              rw [hp] at h2
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at h2 ⊢; split_ifs at h2 ⊢
                  · exact ⟨h2.1, ramMPrimCountAt_mono_ans hle h2.2⟩
                  · exact ramMPrimCountAt_mono_ans hle h2
              | _ => exact ramMPrimCountAt_mono_ans hle h2
      | _ => trivial

theorem ramMPrimWordsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w maxTime : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel w_rem : ℕ} {c : RAMCfg r}, ramMPrimWordsAt spec w p maxTime b₂ fuel w_rem c →
      ramMPrimWordsAt spec w p maxTime b₁ fuel w_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, w_rem, c, h => fun st hst => by
      have h2 := h st (supportAnsAt_mono hle _ hst)
      cases st with
      | next c' =>
          dsimp only at h2 ⊢
          cases hp : p[c.pc]? with
          | none => rw [hp] at h2; exact ramMPrimWordsAt_mono_ans hle h2
          | some ins =>
              rw [hp] at h2
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at h2 ⊢; split_ifs at h2 ⊢
                  · exact ⟨h2.1, ramMPrimWordsAt_mono_ans hle h2.2⟩
                  · exact ramMPrimWordsAt_mono_ans hle h2
              | _ => exact ramMPrimWordsAt_mono_ans hle h2
      | _ => trivial

theorem simulateQ_evalRAMPhase_eq_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w t_act t_decl Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀) (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀) :
    SimAns spec ansB (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs) =
    (fun o => match o with | none => ([], RAMSnapshot.empty r) | some (out, c') => (out, ⟨c'.data, c'.touched⟩)) <$>
      SimAns spec ansB (ramExec (spec := spec) w p t_act c₀) := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only
  rw [ramRunWithin_eq_ramExec w p t_decl t_decl c₀ (by pm_omega), simulateQ_bind,
    ← simulateQ_ramExec_eq_of_halts_le hLe hH, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_; cases o <;> simp

theorem none_not_mem_support_ramExec_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r}, ramRunHaltsAt spec w p maxTime Q S ansB memOK post fuel c →
      none ∉ support (SimAns spec ansB (ramExec (spec := spec) w p maxTime c))
  | 0, _, h => False.elim h
  | _ + 1, c, hH => by
      intro hNone
      rw [ramExec_step w p maxTime c (ramRunHaltsAt_time_lt hH), simulateQ_bind, mem_support_bind_iff] at hNone
      obtain ⟨st, hst, hRest⟩ := hNone
      cases st with
      | fault => exact hH.2.2.2.2.2 .fault hst
      | halt _ _ => simp at hRest
      | next c' => exact none_not_mem_support_ramExec_of_halts (hH.2.2.2.2.2 (.next c') hst) hRest

/-- `ShortAnsAt`-typed `simMPrimAdv` on `unifSpec + specAnsAt (MPrimGA ℓ Pt + W)`. -/
@[expose] noncomputable def simMPrimShort {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) :
    QueryImpl (unifSpec + specAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW))
      (OracleComp (unifSpec + specAnsAt W ansW)) where
  toFun
  | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inl u))
  | .inr (.inl mp) =>
      let impl := primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
      liftM ((fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW mp x.1).2
          (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩ :
          { a // ShortAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) (.inl mp) a })) <$>
        MonadAttach.attach (impl mp))
  | .inr (.inr q) =>
      (fun a : { x : W.Range q // ShortAnsAt W ansW q x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW q a.1).2 a.2⟩ :
          { x // ShortAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) (.inr q) x })) <$>
        liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr q))

private theorem simMPrimShort_inl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) (u : ℕ) :
    simMPrimShort hPt MP hP hSpqr W ansW (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inl u)) := rfl

private theorem simMPrimShort_inr_inl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) (mp : (MPrimGA ℓ Pt).Domain) :
    simMPrimShort hPt MP hP hSpqr W ansW (.inr (.inl mp)) =
      let impl := primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
      liftM ((fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW mp x.1).2
          (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩ :
          { a // ShortAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) (.inl mp) a })) <$>
        MonadAttach.attach (impl mp)) := rfl

private theorem simMPrimShort_inr_inr {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) (q : W.Domain) :
    simMPrimShort hPt MP hP hSpqr W ansW (.inr (.inr q)) =
      (fun a : { x : W.Range q // ShortAnsAt W ansW q x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW q a.1).2 a.2⟩ :
          { x // ShortAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) (.inr q) x })) <$>
        liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr q)) := rfl

theorem simulateQ_simMPrimShort {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    simulateQ (simMPrimShort hPt MP hP hSpqr W ansW)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W)
        (ansBudgetSum (mprimAnsBudget ℓ) ansW)) oa) =
    simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simMPrimAdv ℓ Pt MP W) oa) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  have hImplEq :
      (simMPrimShort hPt MP hP hSpqr W ansW ∘ₛ
        restrictAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW)) =
      (restrictAnsAt (spec := W) ansW ∘ₛ simMPrimAdv ℓ Pt MP W) := by
    apply QueryImpl.ext; intro q
    rcases q with u | (mp | wq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, simMPrimShort]
    · change simulateQ (simMPrimShort hPt MP hP hSpqr W ansW) (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + W)
              (ansBudgetSum (mprimAnsBudget ℓ) ansW)) (.inr (.inl mp)) :
            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + W)
              (ansBudgetSum (mprimAnsBudget ℓ) ansW)) _)) =
        simulateQ (restrictAnsAt (spec := W) ansW) (simMPrimAdv ℓ Pt MP W (.inr (.inl mp)))
      rw [simulateQ_map, simulateQ_query]
      simp only [simMPrimShort, QueryImpl.mk_apply, OracleQuery.input_query, OracleQuery.cont_query]
      rw [id_map, aflMap_liftM_probComp]
      have hAtt : ∀ {β : Type} {P : β → Prop} (X : ProbComp β)
          (f : { a : β // a ∈ support X } → { a : β // P a }),
          (∀ x, (f x).1 = x.1) → Subtype.val <$> (f <$> MonadAttach.attach X) = X := fun X f hf =>
        (Functor.map_map f Subtype.val (MonadAttach.attach X)).trans
          ((congrArg (· <$> MonadAttach.attach X) (funext hf)).trans WeaklyLawfulMonadAttach.map_attach)
      have hLiftEq :
          (liftM ((primImpl MP.P + SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
              MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) mp) :
            OracleComp (unifSpec + specAnsAt W ansW) _) =
          simulateQ (restrictAnsAt (spec := W) ansW) (simMPrimAdv ℓ Pt MP W (.inr (.inl mp))) := by
        rcases mp with p | p <;> exact (aflSimulateQ_restrictAnsAt_liftM_probComp ansW _).symm
      exact (congrArg (liftM : ProbComp _ → OracleComp (unifSpec + specAnsAt W ansW) _)
        (hAtt (P := ShortAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) (.inl mp))
          _ _ fun _ => rfl)).trans hLiftEq
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, simMPrimShort, Functor.map_map]
  rw [hImplEq]

/-- Remaining 5 `KeyInd` query caps + `n_ki` length bound on a `specAnsAt (keyIndSpec S)`
computation (shared by both 1-stage Model and 2-stage CLI Bank-2 cap stripping). -/
@[expose] def CapsFiveOK {S : Setup} {ansK : KeyIndQuery S → ℕ} {α : Type}
    (n_ki : ℕ) (caps : SixCaps)
    (Y : OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) α) : Prop :=
  IsQueryBoundP Y (fun q => liftPred (fun kq => decide (kiSubCls kq = 2)) q = true) caps.2.1 ∧
  IsQueryBoundP Y (fun q => liftPred (fun kq => decide (kiSubCls kq = 0)) q = true) caps.2.2.1 ∧
  IsQueryBoundP Y (fun q => liftPred (fun kq => decide (kiSubCls kq = 1)) q = true) caps.2.2.2.1 ∧
  IsQueryBoundP Y (fun q => liftPred (fun kq => decide (kiSubCls kq ≠ 2)) q = true) caps.2.2.2.2.1 ∧
  IsQueryBoundP Y (fun q => liftPred (fun _ => true) q = true) caps.2.2.2.2.2 ∧
  AllQ (fun q : ℕ ⊕ KeyIndQuery S =>
    match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki) Y

theorem capsFiveOK_of_resamp {S : Setup} (b_ki : QueryBudget) (n_ki c_R2_cap : ℕ)
    (oa_resamp oa_target : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit : AllGameQueriesFit n_ki oa_resamp)
    (hEq : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp oa_target) :
    CapsFiveOK n_ki (c_R2_cap, min b_ki.q_ro b_ki.q_total, min S.N_send_tot b_ki.q_total,
       min S.N_recv_tot b_ki.q_total, min b_ki.q_on b_ki.q_total, b_ki.q_total)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) oa_target) := by
  unfold eqOnAnsAt at hEq; rw [← hEq]; obtain ⟨hRo0, hSd0, hRc0, hTt0, hOn0⟩ := hQB
  have hTtR := aflIsQueryBoundP_restrictAnsAt_inr (keyIndAnsBudget S) (fun _ => true) oa_resamp
    (aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | _ <;> simp [liftPred, isGameQuery] at hq ⊢) oa_resamp hTt0)
  have hSub : ∀ (Pr : KeyIndQuery S → Bool) (PrG : ℕ ⊕ KeyIndQuery S → Prop) [DecidablePred PrG] (cap : ℕ),
      (∀ q, liftPred Pr q = true → PrG q) → IsQueryBoundP oa_resamp PrG cap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) oa_resamp)
        (fun q => liftPred Pr q = true) (min cap b_ki.q_total) := fun Pr PrG _ cap hImp hB =>
    aflIsQueryBoundP_min (aflIsQueryBoundP_restrictAnsAt_inr (keyIndAnsBudget S) Pr oa_resamp
        (aflIsQueryBoundP_mono_pred hImp oa_resamp hB))
      (aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | _ <;> simp [liftPred] at hq ⊢) _ hTtR)
  refine ⟨?_, ?_, ?_, ?_, hTtR,
    aflAllQ_restrictAnsAt (G := keyIndSpec S) n_ki (keyIndAnsBudget S) (fun _ => trivial) (fun _ ht => ht) oa_resamp hFit⟩
  · exact hSub _ (isKeyIndRoQuery (S := S)) b_ki.q_ro
      (fun q hq => by rcases q with _ | kq <;> [simp [liftPred] at hq; cases kq <;> simp [liftPred, kiSubCls, isKeyIndRoQuery] at hq ⊢]) hRo0
  · exact hSub _ (isKeyIndSendQuery (S := S)) S.N_send_tot
      (fun q hq => by rcases q with _ | kq <;> [simp [liftPred] at hq; cases kq <;> simp [liftPred, kiSubCls, isKeyIndSendQuery] at hq ⊢]) hSd0
  · exact hSub _ (isKeyIndRecvQuery (S := S)) S.N_recv_tot
      (fun q hq => by rcases q with _ | kq <;> [simp [liftPred] at hq; cases kq <;> simp [liftPred, kiSubCls, isKeyIndRecvQuery] at hq ⊢]) hRc0
  · exact hSub _ (isKeyIndOnlineQuery (S := S)) b_ki.q_on
      (fun q hq => by rcases q with _ | kq <;> [simp [liftPred] at hq; cases kq <;> simp [liftPred, kiSubCls, isKeyIndOnlineQuery] at hq ⊢]) hOn0

theorem none_not_mem_support_simMPrimShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ) {α : Type}
    (X : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (Option α))
    (h : none ∉ support X) :
    none ∉ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) X) := by
  induction X using OracleComp.inductionOn with
  | pure v => intro hn; exact h (by simpa using hn)
  | query_bind t k ihX =>
      intro hn
      rcases t with u | (mp | kq) <;>
        (simp only [simulateQ_bind, simulateQ_query, simMPrimShort,
          bind_map_left, mem_support_bind_iff,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hn
         obtain ⟨v, _, hv⟩ := hn
         exact ihX _ (fun h' => h (by simp only [mem_support_bind_iff]; exact ⟨_, by simp, h'⟩)) hv)

/-- Combined equivalence + support preservation for `runRestrictedSixCaps` under `IsQueryBoundP` and
`CapsFiveOK` (shared by `FlatBank3Abort` and `FlatModel1Exec`). -/
theorem runRestrictedSixCaps_bind_and_support_of_bounds {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type}
    (Z₁ : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α)
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1) (hcLe : c_Z1 ≤ caps.1)
    {K_un : α → OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : CapsFiveOK n_ki caps
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un)) :
    (∀ (v_dflt : β) (K_cap : α → SixCaps → OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) β),
      (∀ (x : α) (caps' : SixCaps),
        x ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁) →
        caps.1 - c_Z1 ≤ caps'.1 → CapsFiveOK n_ki caps' (K_un x) → K_cap x caps' = K_un x) →
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
        (runRestrictedSixCaps n_ki Z₁ caps) >>= fun o =>
          match o with | none => pure v_dflt | some (x, caps') => K_cap x caps') =
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un)) ∧
    (∀ {x : α} {caps' : SixCaps},
      some (x, caps') ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
        (runRestrictedSixCaps n_ki Z₁ caps)) →
      x ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁) ∧
      caps.1 - c_Z1 ≤ caps'.1 ∧ CapsFiveOK n_ki caps' (K_un x)) := by
  let OCK (γ : Type) := OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) γ
  let Goal (d : ℕ) (f_cap : OCK (Option (α × SixCaps))) (f_un : OCK α) : Prop :=
    (∀ (v_dflt : β) (K_cap : α → SixCaps → OCK β),
      (∀ x caps', x ∈ support f_un → d ≤ caps'.1 → CapsFiveOK n_ki caps' (K_un x) → K_cap x caps' = K_un x) →
      (f_cap >>= fun o => match o with
        | none => pure v_dflt
        | some (x, caps') => K_cap x caps') = (f_un >>= K_un)) ∧
    (∀ {x caps'}, some (x, caps') ∈ support f_cap →
      x ∈ support f_un ∧ d ≤ caps'.1 ∧ CapsFiveOK n_ki caps' (K_un x))
  change Goal (caps.1 - c_Z1) _ _
  induction Z₁ using OracleComp.inductionOn generalizing c_Z1 caps with
  | pure x =>
      simp only [runRestrictedSixCaps_pure, simulateQ_pure, pure_bind] at hCaps5 ⊢
      refine ⟨fun _ _ hCont => hCont x caps (by simp) (Nat.sub_le _ _) hCaps5, fun hMem => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      exact ⟨by simp, Nat.sub_le _ _, hCaps5⟩
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hMp
      have mkStep : ∀ {γ : Type} {Z₀ : OCK γ} {f_cap : γ → OCK (Option (α × SixCaps))}
          {f_un : γ → OCK α} {d : ℕ}, caps.1 - c_Z1 ≤ d →
          (∀ y ∈ support Z₀, Goal d (f_cap y) (f_un y)) →
          Goal (caps.1 - c_Z1) (Z₀ >>= f_cap) (Z₀ >>= f_un) := fun hd hY =>
        ⟨fun v_dflt K_cap hCont => by
          rw [bind_assoc, bind_assoc]
          exact OracleComp.bind_congr_of_forall_mem_support _ fun y hy => (hY y hy).1 v_dflt K_cap
            fun x caps' hx hRem hC5 => hCont x caps'
              ((mem_support_bind_iff _ _ _).2 ⟨y, hy, hx⟩) (hd.trans hRem) hC5,
         fun hMem => by
          rw [mem_support_bind_iff] at hMem
          obtain ⟨y, hy, hMemY⟩ := hMem
          obtain ⟨hxY, hRem, hC5⟩ := (hY y hy).2 hMemY
          exact ⟨(mem_support_bind_iff _ _ _).2 ⟨y, hy, hxY⟩, hd.trans hRem, hC5⟩⟩
      rcases t with u | (mp | kq)
      · rw [runRestrictedSixCaps_query_inl]
        simp only [simulateQ_bind, simulateQ_query, simMPrimShort_inl, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5 ⊢
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        have bAllStep := (allQ_query_bind_iff (fun q : ℕ ⊕ KeyIndQuery S =>
          match q with
          | .inl _ => True
          | .inr kq => (BitCodec.encode kq).length ≤ n_ki) (.inl u) _).1 bAll
        exact mkStep le_rfl fun v _ => ih v (by simpa using hMp.2 v) hcLe
          ⟨isQueryBoundP_unif_step bRo v, isQueryBoundP_unif_step bSd v,
           isQueryBoundP_unif_step bRc v, isQueryBoundP_unif_step bOn v,
           isQueryBoundP_unif_step bTt v, bAllStep.2 v⟩
      · have hcPos : 1 ≤ c_Z1 := hMp.1.resolve_left (fun hf => hf rfl)
        have hc1Ne : caps.1 ≠ 0 := by pm_omega
        have hStepEq : stepSixCaps (S := S) n_ki caps (.inl mp) = some (caps.1 - 1, caps.2) := by
          simp [stepSixCaps, hc1Ne]
        rw [runRestrictedSixCaps_query_inr, hStepEq]
        simp only [simulateQ_bind, simulateQ_query, simMPrimShort_inr_inl, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5 ⊢
        let impl := primImpl MP.P +
          SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
        let p_mp : ProbComp ((specAnsAt (WKI ℓ Pt S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK)).Range (.inl mp)) :=
          (fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
            ⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp x.1).2
              (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩) <$> MonadAttach.attach (impl mp)
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        exact mkStep (d := (caps.1 - 1) - (c_Z1 - 1)) (by pm_omega) fun ans hans => by
          have hansP : ans ∈ support p_mp := OracleComp.mem_support_of_mem_support_liftComp _ p_mp ans hans
          have lp : ∀ {P0 : KeyIndQuery S → Bool} {c0 : ℕ} {f : _ → OCK β},
              IsQueryBoundP ((liftM p_mp : OCK _) >>= f) (fun q => liftPred P0 q = true) c0 →
              IsQueryBoundP (f ans) (fun q => liftPred P0 q = true) c0 :=
            fun hB => aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp hB hansP
          exact ih ans (caps := (caps.1 - 1, caps.2)) (by simpa using hMp.2 ans) (by pm_omega)
            ⟨lp bRo, lp bSd, lp bRc, lp bOn, lp bTt, aflAllQ_liftM_prob_mem p_mp bAll hansP⟩
      · simp only [simulateQ_bind, simulateQ_query, simMPrimShort_inr_inr,
          bind_map_left, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        have bAllStep := (allQ_query_bind_iff (fun q : ℕ ⊕ KeyIndQuery S =>
          match q with
          | .inl _ => True
          | .inr kq => (BitCodec.encode kq).length ≤ n_ki) (.inr kq) _).1 bAll
        have hNotGt : ¬ n_ki < (BitCodec.encode kq).length := Nat.not_lt.mpr bAllStep.1
        have hTotNe : caps.2.2.2.2.2 ≠ 0 :=
          Nat.ne_of_gt (isQueryBoundP_query_pos (p := fun _ => true) rfl bTt)
        rcases caps with ⟨c0, c1, c2, c3, c4, c5⟩
        dsimp only at hTotNe bRo bSd bRc bOn bTt
        let d1 := if decide (kiSubCls kq = 2) = true then c1 - 1 else c1
        let d2 := if decide (kiSubCls kq = 0) = true then c2 - 1 else c2
        let d3 := if decide (kiSubCls kq = 1) = true then c3 - 1 else c3
        let d4 := if decide (kiSubCls kq ≠ 2) = true then c4 - 1 else c4
        let caps' : SixCaps := (c0, d1, d2, d3, d4, c5 - 1)
        have hStepEq : stepSixCaps n_ki (c0, c1, c2, c3, c4, c5)
            (.inr kq : (WKI ℓ Pt S).Domain) = some caps' := by
          by_cases hC2 : kiSubCls kq = 2
          · have hRoNe : c1 ≠ 0 := Nat.ne_of_gt (isQueryBoundP_query_pos (by simp [hC2]) bRo)
            simp [stepSixCaps, caps', d1, d2, d3, d4, hNotGt, hTotNe, hC2, hRoNe]
          · have hOnNe : c4 ≠ 0 := Nat.ne_of_gt (isQueryBoundP_query_pos (by simp [hC2]) bOn)
            by_cases hC0 : kiSubCls kq = 0
            · have hSdNe : c2 ≠ 0 := Nat.ne_of_gt (isQueryBoundP_query_pos (by simp [hC0]) bSd)
              simp [stepSixCaps, caps', d1, d2, d3, d4, hNotGt, hTotNe, hOnNe, hC0, hSdNe]
            · by_cases hC1 : kiSubCls kq = 1
              · have hRcNe : c3 ≠ 0 := Nat.ne_of_gt (isQueryBoundP_query_pos (by simp [hC1]) bRc)
                simp [stepSixCaps, caps', d1, d2, d3, d4, hNotGt, hTotNe, hOnNe, hC1, hRcNe]
              · simp [stepSixCaps, caps', d1, d2, d3, d4, hNotGt, hTotNe, hC2, hOnNe, hC0, hC1]
        rw [runRestrictedSixCaps_query_inr, hStepEq]
        simp only [simulateQ_bind, simulateQ_query, simMPrimShort_inr_inr, bind_map_left,
          OracleQuery.input_query, OracleQuery.cont_query, id_map]
        exact mkStep (d := caps'.1 - c_Z1) le_rfl fun a _ =>
          ih _ (by simpa using hMp.2 _) hcLe
            ⟨isQueryBoundP_query_step bRo a, isQueryBoundP_query_step bSd a,
             isQueryBoundP_query_step bRc a, isQueryBoundP_query_step bOn a,
             by simpa using isQueryBoundP_query_step bTt a, bAllStep.2 a⟩

theorem runRestrictedSixCaps_bind_eq_of_bounds {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type} (v_dflt : β)
    (Z₁ : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α)
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1) (hcLe : c_Z1 ≤ caps.1)
    {K_cap : α → SixCaps → OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) β}
    {K_un : α → OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : CapsFiveOK n_ki caps
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un))
    (hCont : ∀ (x : α) (caps' : SixCaps),
      x ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁) →
      caps.1 - c_Z1 ≤ caps'.1 → CapsFiveOK n_ki caps' (K_un x) → K_cap x caps' = K_un x) :
    (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki Z₁ caps) >>= fun o =>
        match o with | none => pure v_dflt | some (x, caps') => K_cap x caps') =
    (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un) :=
  (runRestrictedSixCaps_bind_and_support_of_bounds n_ki hPt MP hP hSpqr ansK Z₁
    hMp hcLe hCaps5).1 v_dflt K_cap hCont

theorem capsFiveOK_of_mem_support_runRestrictedSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type}
    (Z₁ : OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α)
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1) (hcLe : c_Z1 ≤ caps.1)
    {K_un : α → OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : CapsFiveOK n_ki caps
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un))
    {x : α} {caps' : SixCaps}
    (hMem : some (x, caps') ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki Z₁ caps))) :
    x ∈ support (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁) ∧
    caps.1 - c_Z1 ≤ caps'.1 ∧ CapsFiveOK n_ki caps' (K_un x) :=
  (runRestrictedSixCaps_bind_and_support_of_bounds n_ki hPt MP hP hSpqr ansK Z₁
    hMp hcLe hCaps5).2 hMem

end SafeAndCaps

/-! ## §3. `FB3ASysInv` & Deterministic Glue Segment Lemmas for `FB3AParams` -/

section GlueSegments

/-- Shared 5-register global invariant preserved across ALL Bank-`0..3` phases (`A`/`B_A`, `R₁`, `R₂`)
and glue segments (used by both 1-stage `FlatModel1Params` and 2-stage `FB3AParams`). -/
@[expose] def Bank3SysInv (w n_ki : ℕ) {r_A : ℕ} (d : RAMData (linkRegs rChain r_A)) : Prop :=
  d.regs regZero = 0 ∧ d.regs regOne = 1 ∧
  d.regs regW = w ∧ d.regs regBankSz = bankSz w ∧
  d.regs fbMaxKiLen = min (n_ki + 1) (2 ^ w - 1)

theorem Bank3SysInv.of_eq {w n_ki r_A : ℕ} {d₁ d₂ : RAMData (linkRegs rChain r_A)}
    (h : Bank3SysInv w n_ki d₁)
    (hZ : d₂.regs regZero = d₁.regs regZero) (h1 : d₂.regs regOne = d₁.regs regOne)
    (hW : d₂.regs regW = d₁.regs regW) (hBS : d₂.regs regBankSz = d₁.regs regBankSz)
    (hM : d₂.regs fbMaxKiLen = d₁.regs fbMaxKiLen) :
    Bank3SysInv w n_ki d₂ :=
  ⟨hZ.trans h.1, h1.trans h.2.1, hW.trans h.2.2.1, hBS.trans h.2.2.2.1, hM.trans h.2.2.2.2⟩

@[expose] def bank3SysRegs {r_A : ℕ} : List (CReg r_A) :=
  [regZero, regOne, regW, regBankSz, fbMaxKiLen]

theorem Bank3SysInv.of_frame {w n_ki r_A : ℕ} {d₁ d₂ : RAMData (linkRegs rChain r_A)}
    (h : Bank3SysInv w n_ki d₁) {ws : List (CReg r_A)}
    (hFr : ∀ rg : CReg r_A, rg ∉ ws → d₂.regs rg = d₁.regs rg)
    (hDisj : ∀ v ∈ (bank3SysRegs (r_A := r_A)).map Fin.val, v ∉ ws.map Fin.val) :
    Bank3SysInv w n_ki d₂ := by
  have go : ∀ rg ∈ bank3SysRegs (r_A := r_A), d₂.regs rg = d₁.regs rg := fun rg hrg =>
    hFr rg (reg_not_mem_of_val (hDisj rg.val (List.mem_map.2 ⟨rg, hrg, rfl⟩)))
  exact h.of_eq (go _ (by simp [bank3SysRegs])) (go _ (by simp [bank3SysRegs]))
    (go _ (by simp [bank3SysRegs])) (go _ (by simp [bank3SysRegs]))
    (go _ (by simp [bank3SysRegs]))

theorem Bank3SysInv.set_of_val {w n_ki r_A : ℕ} {d : RAMData (linkRegs rChain r_A)}
    (h : Bank3SysInv w n_ki d) (rg : CReg r_A) (v : ℕ)
    (hOk : ∀ u ∈ (bank3SysRegs (r_A := r_A)).map Fin.val, u ≠ rg.val) :
    Bank3SysInv w n_ki (d.set rg v) :=
  h.of_frame (ws := [rg]) (fun r hr => by
    simp only [List.mem_singleton] at hr; simp [RAMData.set, Function.update_of_ne hr])
    (fun u hu => by simp only [List.map_cons, List.map_nil, List.mem_singleton]; exact hOk u hu)

/-- Lift `Bank3SysInv` across any state preserving the five system register indices. -/
theorem Bank3SysInv.of_val_keep {w n_ki r_A : ℕ} {d₁ d₂ : RAMData (linkRegs rChain r_A)}
    (h : Bank3SysInv w n_ki d₁)
    (hK : ∀ rg : CReg r_A, rg.val ∈ ([0, 1, 2, 4, 62] : List ℕ) → d₂.regs rg = d₁.regs rg) :
    Bank3SysInv w n_ki d₂ :=
  h.of_eq (hK _ (by simp [regZero, sysReg])) (hK _ (by simp [regOne, sysReg]))
    (hK _ (by simp [regW, sysReg])) (hK _ (by simp [regBankSz, sysReg]))
    (hK _ (by simp [fbMaxKiLen, fR]))

/-- Distinct register indices imply `Function.update` leaves the other register unchanged. -/
theorem reg_upd_ne_of_val {r : ℕ} {regs : Fin r → ℕ} {a b : Fin r} {v : ℕ} (h : a.val ≠ b.val) :
    Function.update regs b v a = regs a :=
  Function.update_of_ne (reg_ne_of_val h) v regs

/-- Global invariant registers preserved across ALL phases (`A`, `R₁`, `R₂`) and ALL glue segments. -/
@[expose] def FB3ASysInv (P : FB3AParams) (d : RAMData P.regs) : Prop := d.regs regZero = 0 ∧
  d.regs regOne = 1 ∧ d.regs regW = P.w ∧
  d.regs regBankSz = bankSz P.w ∧ d.regs (sBank fb3aJ0) = bankSz P.w ∧
  d.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)

theorem FB3ASysInv.toBank3 {P : FB3AParams} {d : RAMData P.regs} (h : FB3ASysInv P d) :
    Bank3SysInv P.w P.n_ki d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem FB3ASysInv.of_bank3 {P : FB3AParams} {d : RAMData P.regs}
    (h : Bank3SysInv P.w P.n_ki d) (hSB : d.regs (sBank fb3aJ0) = bankSz P.w) :
    FB3ASysInv P d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hSB, h.2.2.2.2⟩

theorem Bank3SysInv.toFB3A {P : FB3AParams} {d : RAMData P.regs}
    (h : Bank3SysInv P.w P.n_ki d) (hSB : d.regs (sBank fb3aJ0) = bankSz P.w) :
    FB3ASysInv P d :=
  FB3ASysInv.of_bank3 h hSB

theorem FB3ASysInv.set_of_not_sys {P : FB3AParams} {d : RAMData P.regs}
    (h : FB3ASysInv P d) (rg : Fin P.regs) (v : ℕ)
    (hZ : (regZero : Fin P.regs) ≠ rg) (h1 : (regOne : Fin P.regs) ≠ rg)
    (hW : (regW : Fin P.regs) ≠ rg) (hBS : (regBankSz : Fin P.regs) ≠ rg)
    (hSB : (sBank fb3aJ0 : Fin P.regs) ≠ rg) (hM : (fbMaxKiLen : Fin P.regs) ≠ rg) :
    FB3ASysInv P (d.set rg v) :=
  ⟨(Function.update_of_ne hZ _ _).trans h.1, (Function.update_of_ne h1 _ _).trans h.2.1,
   (Function.update_of_ne hW _ _).trans h.2.2.1,
   (Function.update_of_ne hBS _ _).trans h.2.2.2.1,
   (Function.update_of_ne hSB _ _).trans h.2.2.2.2.1,
   (Function.update_of_ne hM _ _).trans h.2.2.2.2.2⟩

theorem FB3ASysInv.of_eq {P : FB3AParams} {d₁ d₂ : RAMData P.regs} (h : FB3ASysInv P d₁)
    (hZ : d₂.regs regZero = d₁.regs regZero) (h1 : d₂.regs regOne = d₁.regs regOne)
    (hW : d₂.regs regW = d₁.regs regW) (hBS : d₂.regs regBankSz = d₁.regs regBankSz)
    (hSB : d₂.regs (sBank fb3aJ0) = d₁.regs (sBank fb3aJ0))
    (hM : d₂.regs fbMaxKiLen = d₁.regs fbMaxKiLen) :
    FB3ASysInv P d₂ :=
  ⟨hZ.trans h.1, h1.trans h.2.1, hW.trans h.2.2.1, hBS.trans h.2.2.2.1,
   hSB.trans h.2.2.2.2.1, hM.trans h.2.2.2.2.2⟩

/-- Lift `FB3ASysInv` across any state preserving the six `FB3A` system register indices. -/
theorem FB3ASysInv.of_val_keep {P : FB3AParams} {d₁ d₂ : RAMData P.regs} (h : FB3ASysInv P d₁)
    (hK : ∀ rg : Fin P.regs, rg.val ∈ ([0, 1, 2, 4, 46, 62] : List ℕ) → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  h.of_eq (hK _ (by simp [regZero, sysReg])) (hK _ (by simp [regOne, sysReg]))
    (hK _ (by simp [regW, sysReg])) (hK _ (by simp [regBankSz, sysReg]))
    (hK _ (by simp [sBank, fb3aJ0, fR])) (hK _ (by simp [fbMaxKiLen, fR]))

private def fb3aSysRegs {r_A : ℕ} : List (CReg r_A) :=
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
  `(tactic| exact of_decide_eq_true rfl)

local macro "fb3a_eval_regs" : tactic =>
  `(tactic| simp only [List.cons_append, List.nil_append, straightCfgRun, straightCfgStep,
    RAMData.set, RAMBinOp.eval, reg_update_apply,
    sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, regHubCaller,
    regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fbCapR1Mp, fbCapR2Mp,
    fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot, fbBhTot, fbKindCnt0, fbKindCnt1,
    fb3aJ0, fb3aJ1, sysReg_val, fR_val, Fin.val_mk, Fin.val_zero, Fin.val_one,
    Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])

local macro "fb_dec" : term => `(of_decide_eq_true rfl)
local macro "fb_nmem" : term => `(reg_not_mem_of_val (of_decide_eq_true rfl))
local macro "fb_ne" : term => `(reg_ne_of_val (of_decide_eq_true rfl))
local macro "fb_fr" h:term : term => `($h _ (reg_not_mem_of_val (of_decide_eq_true rfl)))

private theorem frame_mono_val {r : ℕ} {d₀ d₁ : RAMData r} {ws₁ ws : List (Fin r)}
    (h1 : ∀ rg : Fin r, rg ∉ ws₁ → d₁.regs rg = d₀.regs rg)
    (hs : ∀ v ∈ ws₁.map Fin.val, v ∈ ws.map Fin.val) :
    ∀ rg : Fin r, rg ∉ ws → d₁.regs rg = d₀.regs rg :=
  fun rg h => h1 rg fun hm => by
    rcases List.mem_map.1 (hs rg.val (List.mem_map.2 ⟨rg, hm, rfl⟩)) with ⟨rg', hrg', heq⟩
    exact h (Fin.ext heq ▸ hrg')

private theorem frame_trans_val {r : ℕ} {d₀ d₁ d₂ : RAMData r} {ws₁ ws₂ ws : List (Fin r)}
    (h1 : ∀ rg : Fin r, rg ∉ ws₁ → d₁.regs rg = d₀.regs rg)
    (h2 : ∀ rg : Fin r, rg ∉ ws₂ → d₂.regs rg = d₁.regs rg)
    (hs1 : ∀ v ∈ ws₁.map Fin.val, v ∈ ws.map Fin.val)
    (hs2 : ∀ v ∈ ws₂.map Fin.val, v ∈ ws.map Fin.val) :
    ∀ rg : Fin r, rg ∉ ws → d₂.regs rg = d₀.regs rg :=
  fun rg h => (frame_mono_val h2 hs2 rg h).trans (frame_mono_val h1 hs1 rg h)

private theorem set_regs_eq {r : ℕ} {d : RAMData r} {a : Fin r} {v : ℕ} :
    (d.set a v).regs a = v := by
  simp only [RAMData.set, Function.update_self]

private theorem set_regs_ne {r : ℕ} {d : RAMData r} {a b : Fin r} {v : ℕ} (h : b ≠ a) :
    (d.set a v).regs b = d.regs b := by
  simp only [RAMData.set, Function.update_of_ne h]

private theorem frame_set {r : ℕ} {d : RAMData r} (a : Fin r) (v : ℕ) :
    ∀ rg : Fin r, rg ∉ ([a] : List (Fin r)) → (d.set a v).regs rg = d.regs rg :=
  fun _ h => set_regs_ne (fun heq => h (List.mem_singleton.2 heq))

private theorem frame_single {r : ℕ} {d₀ d₁ : RAMData r} {a : Fin r}
    (h : ∀ rg : Fin r, rg ≠ a → d₁.regs rg = d₀.regs rg) :
    ∀ rg : Fin r, rg ∉ ([a] : List (Fin r)) → d₁.regs rg = d₀.regs rg :=
  fun rg hr => h rg (fun heq => hr (List.mem_singleton.2 heq))

private theorem frame_pair {r : ℕ} {d₀ d₁ : RAMData r} {a b : Fin r}
    (h : ∀ rg : Fin r, rg ≠ a → rg ≠ b → d₁.regs rg = d₀.regs rg) :
    ∀ rg : Fin r, rg ∉ ([a, b] : List (Fin r)) → d₁.regs rg = d₀.regs rg :=
  fun rg hr => h rg (fun heq => hr (heq ▸ List.mem_cons_self (a := a) (l := [b])))
    (fun heq => hr (List.mem_cons_of_mem a (List.mem_singleton.2 heq)))

private theorem fb_w_pos {w : ℕ} (hw : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
private theorem fb_w_ge1 {w : ℕ} (hw : 64 ≤ w) : 1 ≤ w := Nat.le_trans (by decide) hw
private theorem fb_fits_min (w n : ℕ) : Fits w (min n (2 ^ w - 1)) := by
  unfold Fits; have := Nat.two_pow_pos w; omega
private theorem fb_fits_sub1 {w a : ℕ} (ha : Fits w a) : Fits w (a - 1) :=
  Nat.lt_of_le_of_lt (Nat.sub_le a 1) ha
private theorem fb_fits_of_le {w a b : ℕ} (hab : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt hab hb
private theorem fb_fits_of_le4 {w a : ℕ} (hPow : 16 * bankSz w = 2 ^ w) (ha : a ≤ 4 * bankSz w) :
    Fits w a := by
  unfold Fits; have := Nat.two_pow_pos w; omega
private theorem fb_fits_one {w : ℕ} (hw : 64 ≤ w) : Fits w 1 := by
  unfold Fits
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (fb_w_ge1 hw))
private theorem fb_fits_three {w : ℕ} (hw : 64 ≤ w) : Fits w 3 := by
  unfold Fits
  exact Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hw))
private theorem fb_slot_adv_range {w sw : ℕ} (hS : 8 * sw ≤ bankSz w) :
    3 * bankSz w ≤ fb3aAdvQSlot w sw ∧ fb3aAdvQSlot w sw + sw ≤ 4 * bankSz w := by
  unfold fb3aAdvQSlot fb3aSlot; omega
private theorem fb_slot_r1q_range {w sw : ℕ} (hS : 8 * sw ≤ bankSz w) :
    3 * bankSz w ≤ fb3aR1QSlot w sw ∧ fb3aR1QSlot w sw + sw ≤ 4 * bankSz w := by
  unfold fb3aR1QSlot fb3aSlot; omega
private theorem fb_slot_r1ans_range {w sw : ℕ} (hS : 8 * sw ≤ bankSz w) :
    3 * bankSz w ≤ fb3aR1AnsSlot w sw ∧ fb3aR1AnsSlot w sw + sw ≤ 4 * bankSz w := by
  unfold fb3aR1AnsSlot fb3aSlot; omega
private theorem fb_slot_adv_le_r1q {w sw : ℕ} :
    fb3aAdvQSlot w sw + sw ≤ fb3aR1QSlot w sw := by
  unfold fb3aAdvQSlot fb3aR1QSlot fb3aSlot; omega
private theorem fb_slot_r1q_le_r1ans {w sw : ℕ} :
    fb3aR1QSlot w sw + sw ≤ fb3aR1AnsSlot w sw := by
  unfold fb3aR1QSlot fb3aR1AnsSlot fb3aSlot; omega
private theorem fb_time_le {t a b m : ℕ} (h : t + b ≤ m) (hab : a ≤ b) : t + a ≤ m :=
  Nat.le_trans (Nat.add_le_add_left hab t) h
private theorem fb_div_words {w n : ℕ} (hw : 0 < w) : n / w + 1 ≤ wordsFor w (n + 1) := by
  unfold wordsFor
  have hne : w ≠ 0 := Nat.ne_of_gt hw
  simp only [hne, ↓reduceIte]
  rw [show n / w + 1 = (n + w) / w from (Nat.add_div_right n hw).symm]
  exact Nat.div_le_div_right (by omega)
private theorem fb_len_of_cons {w ptr len : ℕ} {mem : ℕ → ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w) (hUnp : unpackWords w mem ptr len = b :: tl) : len = tl.length + 1 := by
  have h := unpackWords_length hw mem ptr len
  rw [hUnp, List.length_cons] at h; exact h.symm

private theorem frame_mono {r : ℕ} {d₀ d₁ : RAMData r} {ws₁ ws : List (Fin r)}
    (h1 : ∀ rg : Fin r, rg ∉ ws₁ → d₁.regs rg = d₀.regs rg)
    (hs : ∀ x ∈ ws₁, x ∈ ws) : ∀ rg : Fin r, rg ∉ ws → d₁.regs rg = d₀.regs rg :=
  fun rg h => h1 rg fun hm => h (hs rg hm)

private theorem frame_append {r : ℕ} {d₀ d₁ d₂ : RAMData r} {ws₁ ws₂ : List (Fin r)}
    (h1 : ∀ rg : Fin r, rg ∉ ws₁ → d₁.regs rg = d₀.regs rg)
    (h2 : ∀ rg : Fin r, rg ∉ ws₂ → d₂.regs rg = d₁.regs rg) :
    ∀ rg : Fin r, rg ∉ ws₁ ++ ws₂ → d₂.regs rg = d₀.regs rg :=
  fun rg h => by rw [List.mem_append, not_or] at h; exact (h2 rg h.2).trans (h1 rg h.1)

private theorem frame_trans {r : ℕ} {d₀ d₁ d₂ : RAMData r} {ws₁ ws₂ ws : List (Fin r)}
    (h1 : ∀ rg : Fin r, rg ∉ ws₁ → d₁.regs rg = d₀.regs rg)
    (h2 : ∀ rg : Fin r, rg ∉ ws₂ → d₂.regs rg = d₁.regs rg)
    (hs1 : ∀ x ∈ ws₁, x ∈ ws) (hs2 : ∀ x ∈ ws₂, x ∈ ws) :
    ∀ rg : Fin r, rg ∉ ws → d₂.regs rg = d₀.regs rg :=
  fun rg h => (h2 rg fun hm => h (hs2 rg hm)).trans (h1 rg fun hm => h (hs1 rg hm))

private theorem touched_lt_ico2 {s₀ s t : Finset ℕ} {B a₁ b₁ a₂ b₂ : ℕ}
    (hSub : t ⊆ s ∪ Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂)
    (hs : ∀ a ∈ s, a ∈ s₀ ∨ a < B) (hb₁ : b₁ ≤ B) (hb₂ : b₂ ≤ B) :
    ∀ a ∈ t, a ∈ s₀ ∨ a < B := fun a ha => by
  have h1 := hSub ha
  simp only [Finset.mem_union, Finset.mem_Ico] at h1
  rcases h1 with (h | ⟨_, h⟩) | ⟨_, h⟩
  · exact hs a h
  · exact Or.inr (lt_of_lt_of_le h hb₁)
  · exact Or.inr (lt_of_lt_of_le h hb₂)

private theorem touched_lt_insert_ico2 {s₀ s t : Finset ℕ} {B x a₁ b₁ a₂ b₂ : ℕ}
    (hSub : t ⊆ insert x s ∪ Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂)
    (hs : ∀ a ∈ s, a ∈ s₀ ∨ a < B) (hx : x < B) (hb₁ : b₁ ≤ B) (hb₂ : b₂ ≤ B) :
    ∀ a ∈ t, a ∈ s₀ ∨ a < B :=
  touched_lt_ico2 hSub (fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h; exact Or.inr hx; exact hs a h) hb₁ hb₂

private theorem touched_lt_ico3 {s₀ s t : Finset ℕ} {B a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hSub : t ⊆ s ∪ Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂ ∪ Finset.Ico a₃ b₃)
    (hs : ∀ a ∈ s, a ∈ s₀ ∨ a < B) (hb₁ : b₁ ≤ B) (hb₂ : b₂ ≤ B) (hb₃ : b₃ ≤ B) :
    ∀ a ∈ t, a ∈ s₀ ∨ a < B := fun a ha => by
  rcases Finset.mem_union.1 (hSub ha) with h | h
  · exact touched_lt_ico2 (fun _ hx => hx) hs hb₁ hb₂ a h
  · exact Or.inr (lt_of_lt_of_le (Finset.mem_Ico.1 h).2 hb₃)

/-- Bundled `straightCfgRun` execution summary for straight-line non-storing segments. -/
private theorem straightSeg_noStore {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (c s : RAMCfg r)
    (n : ℕ) (hProg : ProgAt p basePC seg) (hpc : c.pc = basePC) (hTime : c.time + n ≤ maxTime)
    (hOK : straightRunOK w seg c) (hStr : seg.all instrStraightTag = true)
    (hNoSt : seg.all instrNoStore = true)
    (hs : s = straightCfgRun seg c := by rfl)
    (hLen : seg.length = n := by rfl) :
    DetNonQuery w p maxTime c s ∧ s.pc = basePC + n ∧ s.time = c.time + n ∧
    s.data.mem = c.data.mem ∧ s.queries = c.queries ∧
    (∀ rg : Fin r, rg ∉ writtenRegs seg → s.data.regs rg = c.data.regs rg) := by
  subst hs; subst hLen
  exact ⟨straightCfgRun_dnq seg c hProg hpc hTime hOK,
    by rw [straightCfgRun_pc seg c hStr, hpc], straightCfgRun_time seg c hStr,
    straightCfgRun_mem seg c hNoSt, straightCfgRun_queries seg c,
    fun rg h => straightCfgRun_reg_frame seg c rg h⟩

/-- Bundled `straightCfgRun` execution summary for pure register-only straight-line segments. -/
theorem straightSeg_pure {r w maxTime basePC : ℕ} {p seg : RAMProgram r} (c s : RAMCfg r)
    (n : ℕ) (hProg : ProgAt p basePC seg) (hpc : c.pc = basePC) (hTime : c.time + n ≤ maxTime)
    (hOK : straightRunOK w seg c) (hStr : seg.all instrStraightTag = true)
    (hNoM : seg.all instrNoMemOp = true)
    (hs : s = straightCfgRun seg c := by rfl)
    (hLen : seg.length = n := by rfl) :
    DetNonQuery w p maxTime c s ∧ s.pc = basePC + n ∧ s.time = c.time + n ∧
    s.data.mem = c.data.mem ∧ s.queries = c.queries ∧ s.touched = c.touched ∧
    (∀ rg : Fin r, rg ∉ writtenRegs seg → s.data.regs rg = c.data.regs rg) := by
  subst hs; subst hLen
  exact ⟨straightCfgRun_dnq seg c hProg hpc hTime hOK,
    by rw [straightCfgRun_pc seg c hStr, hpc], straightCfgRun_time seg c hStr,
    straightCfgRun_mem seg c (List.all_eq_true.2 fun i hi => by
      have h := List.all_eq_true.1 hNoM i hi; cases i <;> simp_all [instrNoMemOp, instrNoStore]),
    straightCfgRun_queries seg c, straightCfgRun_touched seg c hNoM,
    fun rg h => straightCfgRun_reg_frame seg c rg h⟩

/-- Shared 1-bit `.halt rPtr regOne` safety + `ramExec` lemma (`abortSeg` and `finalHaltSeg`). -/
theorem SafeFromP.of_halt1 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A : ℕ} {prog : CProg r_A} (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    {maxTime W_rem : ℕ} {noHkdf : Bool} (c : CCfg r_A) (rPtr : CReg r_A) (b : Bool)
    (hp : prog[c.pc]? = some (.halt rPtr regOne)) (h1 : c.data.regs regOne = 1)
    (hPtrLt : c.data.regs rPtr < 4 * bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs rPtr) 1 = [b])
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz w)
    (hTime : c.time + 2 ≤ maxTime) :
    let W := WKI ℓ Pt S
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf ∧
    ∃ c_end : CCfg r_A, ramExec (spec := W) w prog maxTime c = pure (some ([b], c_end)) := by
  intro W
  have hw1 : wordsFor w 1 = 1 := by
    simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact Nat.div_self (by pm_omega)
  have hFitH : Fits w (c.data.regs rPtr + 1) := by unfold Fits; pm_omega
  let c_end : CCfg r_A :=
    ⟨c.pc, c.data, c.time + 1 + 1, c.queries, c.touched ∪ Finset.Ico (c.data.regs rPtr) (c.data.regs rPtr + 1)⟩
  have hSW : ∀ {ι' : Type} {sp : OracleSpec ι'} [BitCodec sp.Domain] [BitPair sp],
      ramStepWithin (spec := sp) w RAMMacros.none maxTime prog c = pure (.halt [b] c_end) := by
    intro ι' sp _ _
    have hpre : c.time + ramInstrPreCost w RAMMacros.none (.halt rPtr regOne) c.data.regs ≤ maxTime := by
      simp only [ramInstrPreCost, h1, hw1]; pm_omega
    unfold ramStepWithin ramStep; rw [hp]
    simp only [hpre, h1, hw1, hFitH, hUnp, show c.time + 1 + 1 ≤ maxTime by pm_omega, ↓reduceIte, pure_bind, c_end]
  have hEx : ramExec (spec := W) w prog maxTime c = pure (some ([b], c_end)) := by
    rw [ramExec_step w prog maxTime c (by pm_omega), hSW (sp := W), pure_bind]
  refine ⟨⟨fun o ho => ?_, fun fuel => ?_, fun fuel => ?_, fun _ => ?_⟩, c_end, hEx⟩
  · rw [hEx] at ho; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    refine ⟨[b], c_end, ho, by dsimp [c_end]; pm_omega, fun a ha => ?_, rfl⟩
    simp only [c_end, Finset.mem_union, Finset.mem_Ico] at ha
    rcases ha with ha0 | ⟨_, ha1⟩; exact hTouched a ha0; pm_omega
  · cases fuel with
    | zero => trivial
    | succ _ => exact ⟨by rw [hp]; trivial, fun st hst => by
        rw [hSW] at hst; simp only [supportAnsAt, simulateQ_pure] at hst; supp_solve⟩
  · cases fuel with
    | zero => trivial
    | succ _ => intro st hst; rw [hSW] at hst; simp only [supportAnsAt, simulateQ_pure] at hst; supp_solve
  · rw [hEx, simulateQ_pure]; exact noMPrimHkdfFree_pure _

/-- Generic 3-instruction `abortSeg` safety + `ramExec` (`4` steps, outputs `[false]`). -/
theorem abortSeg_safe_and_exec_gen {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w slotWords n_ki r_A abortPC : ℕ} {prog : CProg r_A}
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w)
    (hSlotFit : 8 * slotWords ≤ bankSz w) (hSlotLo : 4 ≤ slotWords)
    (hAbP : ProgAt prog abortPC
      [.const regAPtr (fb3aAbortSlot w slotWords), .store regAPtr regZero, .halt regAPtr regOne])
    (ansB : (WKI ℓ Pt S).Domain → ℕ) {maxTime W_rem : ℕ} {noHkdf : Bool} (c : CCfg r_A)
    (hpc : c.pc = abortPC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz w) (hTime : c.time + 4 ≤ maxTime) :
    let W := WKI ℓ Pt S
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf ∧ ∃ c_end : CCfg r_A,
      ramExec (spec := W) w prog maxTime c = pure (some ([false], c_end)) := by
  have hAbLt4 : fb3aAbortSlot w slotWords < 4 * bankSz w := by unfold fb3aAbortSlot fb3aSlot; pm_omega
  let c₁ : CCfg r_A :=
    ⟨abortPC + 1, c.data.set regAPtr (fb3aAbortSlot w slotWords), c.time + 1, c.queries, c.touched⟩
  have s0 : DetNonQuery w prog maxTime c c₁ := by
    simpa [c₁, hpc] using dnq_const c (by rw [hpc]; simpa using hAbP 0 (by simp))
      (by unfold Fits; pm_omega) (by pm_omega)
  let c₂ : CCfg r_A :=
    ⟨abortPC + 2, ⟨c₁.data.regs, Function.update c₁.data.mem (fb3aAbortSlot w slotWords) 0⟩,
      c₁.time + 1, c₁.queries, insert (fb3aAbortSlot w slotWords) c₁.touched⟩
  have s1 : DetNonQuery w prog maxTime c₁ c₂ :=
    dnq_store c₁ (by simpa using hAbP 1 (by simp))
      (by dsimp [c₁]; fb3a_eval_regs) (by dsimp [c₁]; fb3a_eval_regs; exact hZ) (by dsimp [c₁]; pm_omega)
  have hUnp : unpackWords w c₂.data.mem (c₂.data.regs regAPtr) 1 = [false] := by
    have hAP : c₂.data.regs regAPtr = fb3aAbortSlot w slotWords := by dsimp [c₂, c₁]; fb3a_eval_regs
    rw [hAP]
    apply List.ext_getElem (by rw [unpackWords_length (by pm_omega)]; rfl)
    intro i hi1 _; have hi0 : i = 0 := by rw [unpackWords_length (by pm_omega)] at hi1; pm_omega
    subst hi0; rw [unpackWords_getElem (by pm_omega) _ _ 1 0 (by pm_omega)]; simp [c₂]
  obtain ⟨hSafe2, c_end, hEx2⟩ := SafeFromP.of_halt1 hwLo hPow ansB
    (maxTime := maxTime) (W_rem := W_rem) c₂ regAPtr false (by simpa [c₂] using hAbP 2 (by simp))
    (by dsimp [c₂, c₁]; fb3a_eval_regs; exact h1) (by dsimp [c₂, c₁]; fb3a_eval_regs; exact hAbLt4)
    hUnp (fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h0; exact hAbLt4; exact hTouched a h0)
    (by dsimp [c₂, c₁]; pm_omega)
  exact ⟨SafeFromP.of_detNonQuery (s0.trans s1) hSafe2, c_end, (s0.trans s1).ramExec_eq.trans hEx2⟩

/-- Lift `DetNonQuery` into `abortSeg` directly to `SafeFromP`. -/
theorem SafeFromP.of_abort_dnq {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w slotWords n_ki r_A abortPC : ℕ} {prog : CProg r_A}
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w)
    (hSlotFit : 8 * slotWords ≤ bankSz w) (hSlotLo : 4 ≤ slotWords)
    (hAbP : ProgAt prog abortPC
      [.const regAPtr (fb3aAbortSlot w slotWords), .store regAPtr regZero, .halt regAPtr regOne])
    (ansB : (WKI ℓ Pt S).Domain → ℕ) {maxTime W_rem : ℕ} {noHkdf : Bool} {c c_ab : CCfg r_A}
    (dAb : DetNonQuery w prog maxTime c c_ab) (hpc : c_ab.pc = abortPC)
    (hZ : c_ab.data.regs regZero = 0) (h1 : c_ab.data.regs regOne = 1)
    (hTouched : ∀ a ∈ c_ab.touched, a < 4 * bankSz w) (hTime : c_ab.time + 4 ≤ maxTime) :
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf :=
  SafeFromP.of_detNonQuery dAb
    (abortSeg_safe_and_exec_gen hwLo hPow hSlotFit hSlotLo hAbP ansB c_ab hpc hZ h1 hTouched hTime).1

/-- Lift `DetNonQuery` into `P.abortPC` directly to `SafeFromP` for `FB3AParams`. -/
theorem SafeFromP.of_fb3a_abort {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    {maxTime W_rem : ℕ} {noHkdf : Bool} {c c_ab : RAMCfg P.regs}
    (dAb : DetNonQuery P.w P.prog maxTime c c_ab) (hpc : c_ab.pc = P.abortPC)
    (hZ : c_ab.data.regs regZero = 0) (h1 : c_ab.data.regs regOne = 1)
    (hTouched : ∀ a ∈ c_ab.touched, a < 4 * bankSz P.w) (hTime : c_ab.time + 4 ≤ maxTime) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime W_rem c noHkdf :=
  SafeFromP.of_abort_dnq G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB
    dAb hpc hZ h1 hTouched hTime

/-- `abortSeg` (`PC 19..21`) halts cleanly in `4` time units outputting `[false]`. -/
theorem abortSeg_safe_and_exec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    {maxTime W_rem : ℕ} (c : RAMCfg P.regs)
    (hpc : c.pc = P.abortPC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz P.w) (hTime : c.time + 4 ≤ maxTime) :
    let W := WKI ℓ Pt S
    SafeFrom P ansB maxTime W_rem c ∧ ∃ c_end : RAMCfg P.regs,
      ramExec (spec := W) P.w P.prog maxTime c = pure (some ([false], c_end)) :=
  abortSeg_safe_and_exec_gen G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo
    P.prog_segments.2.1 ansB c hpc hZ h1 hTouched hTime

/-- Generic 2-instruction `finalHaltSeg` safety + `ramExec` (`≤ 5` steps). -/
theorem finalHaltSeg_safe_and_exec_gen {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w slotWords n_ki r_A abortPC finalHaltPC : ℕ} {prog : CProg r_A}
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w)
    (hSlotFit : 8 * slotWords ≤ bankSz w) (hSlotLo : 4 ≤ slotWords)
    (hAbP : ProgAt prog abortPC
      [.const regAPtr (fb3aAbortSlot w slotWords), .store regAPtr regZero, .halt regAPtr regOne])
    (hFinP : ProgAt prog finalHaltPC [.branch (.eq regOutLen regZero) abortPC, .halt regOutPtr regOne])
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    {maxTime W_rem : ℕ} {noHkdf : Bool} (c : CCfg r_A) (outBits : List Bool)
    (hpc : c.pc = finalHaltPC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hOutEq : unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = outBits)
    (hOutLt : c.data.regs regOutPtr < 4 * bankSz w)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz w) (hTime : c.time + 5 ≤ maxTime) :
    let W := WKI ℓ Pt S
    SafeFromP w n_ki prog ansB maxTime W_rem c noHkdf ∧ ∃ (b_res : Bool) (c_end : CCfg r_A),
      ramExec (spec := W) w prog maxTime c = pure (some ([b_res], c_end)) ∧
      decodeOrDefault false [b_res] = decodeOrDefault false outBits := by
  have hp0 : prog[finalHaltPC]? = some (.branch (.eq regOutLen regZero) abortPC) := by
    simpa using hFinP 0 (by simp)
  have hLenEq : outBits.length = c.data.regs regOutLen := by rw [← hOutEq, unpackWords_length (by pm_omega)]
  rcases outBits with _ | ⟨b0, rem⟩
  · let c₁ : CCfg r_A := ⟨abortPC, c.data, c.time + 1, c.queries, c.touched⟩
    have s0 : DetNonQuery w prog maxTime c c₁ := by
      simpa [c₁, hpc] using dnq_branch_eq_true c (by rw [hpc]; exact hp0)
        (by rw [show c.data.regs regOutLen = 0 by simpa using hLenEq.symm, hZ]) (by pm_omega)
    obtain ⟨hSafeAb, c_end, hExAb⟩ := abortSeg_safe_and_exec_gen hwLo hPow hSlotFit hSlotLo hAbP ansB
      c₁ rfl hZ h1 hTouched (by dsimp [c₁]; pm_omega)
    exact ⟨SafeFromP.of_detNonQuery s0 hSafeAb, false, c_end, s0.ramExec_eq.trans hExAb, rfl⟩
  · let c₁ : CCfg r_A := ⟨finalHaltPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
    have s0 : DetNonQuery w prog maxTime c c₁ := by
      simpa [c₁, hpc] using dnq_branch_eq_false c (by rw [hpc]; exact hp0)
        (by rw [hZ]; simp at hLenEq; pm_omega) (by pm_omega)
    have hUnp1 : unpackWords w c.data.mem (c.data.regs regOutPtr) 1 = [b0] := by
      apply List.ext_getElem (by rw [unpackWords_length (by pm_omega)]; rfl)
      intro i hi1 _; have hi0 : i = 0 := by rw [unpackWords_length (by pm_omega)] at hi1; pm_omega
      subst hi0
      have h0 := unpackWords_getElem (w := w) (by pm_omega) c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) 0 (by simp at hLenEq; pm_omega)
      rw [unpackWords_getElem (by pm_omega) _ _ 1 0 (by pm_omega), ← h0]; simp [hOutEq]
    obtain ⟨hSafe1, c_end, hEx1⟩ := SafeFromP.of_halt1 hwLo hPow ansB (maxTime := maxTime) (W_rem := W_rem)
      c₁ regOutPtr b0 (by simpa [c₁] using hFinP 1 (by simp)) h1 hOutLt hUnp1 hTouched (by dsimp [c₁]; pm_omega)
    exact ⟨SafeFromP.of_detNonQuery s0 hSafe1, b0, c_end, s0.ramExec_eq.trans hEx1, rfl⟩

/-- `finalHaltSeg` (`finalHaltPC..+1`) halts cleanly in `≤ 5` time units outputting `[b_res]` with
`decodeOrDefault false [b_res] = decodeOrDefault false outBits`. -/
theorem finalHaltSeg_safe_and_exec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    {maxTime W_rem : ℕ} (c : RAMCfg P.regs) (outBits : List Bool)
    (hpc : c.pc = P.finalHaltPC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hOutEq : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = outBits)
    (hOutLt : c.data.regs regOutPtr < 4 * bankSz P.w)
    (hTouched : ∀ a ∈ c.touched, a < 4 * bankSz P.w) (hTime : c.time + 5 ≤ maxTime) :
    let W := WKI ℓ Pt S
    SafeFrom P ansB maxTime W_rem c ∧ ∃ (b_res : Bool) (c_end : RAMCfg P.regs),
      ramExec (spec := W) P.w P.prog maxTime c = pure (some ([b_res], c_end)) ∧
      decodeOrDefault false [b_res] = decodeOrDefault false outBits :=
  finalHaltSeg_safe_and_exec_gen G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo
    P.prog_segments.2.1 P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ansB c outBits hpc hZ h1 hOutEq hOutLt hTouched hTime

/-- Generic bulk `constInstrs pairs ++ [.jump jumpPC]` boot segment execution (shared by
`FB3AParams.bootSeg` and `FlatModel1Params.bootSeg`). -/
theorem bootConsts_jump_det_gen {w r_A jumpPC maxTime : ℕ} {prog : CProg r_A}
    (pairs : List (CReg r_A × ℕ)) (hBootP : ProgAt prog 0 (constInstrs pairs ++ [.jump jumpPC]))
    (hFitsP : ∀ kv ∈ pairs, Fits w kv.2) (hNodup : (pairs.map Prod.fst).Nodup)
    (hLt73 : ∀ kv ∈ pairs, kv.1.val < 73) (c₀ : CCfg r_A)
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode ()) = some c₀)
    (hTime : pairs.length + 1 ≤ maxTime) :
    ∃ c_boot : CCfg r_A, DetNonQuery w prog maxTime c₀ c_boot ∧ c_boot.pc = jumpPC ∧
      c_boot.time = pairs.length + 1 ∧ c_boot.queries = 0 ∧
      c_boot.touched = {0} ∧ c_boot.data.mem = (fun _ => 0) ∧
      RAMDataFits w c_boot.data ∧
      (∀ (i : ℕ) (hi : i < pairs.length), c_boot.data.regs (pairs[i]'hi).1 = (pairs[i]'hi).2) ∧
      (∀ rg : CReg r_A, 73 ≤ rg.val → c_boot.data.regs rg = 0) := by
  have hLoadEq : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = (fun _ => 0) ∧
      c₀.data.mem = (fun _ => 0) ∧ c₀.touched = {0} := by
    have hUnit : (BitCodec.encode ()).length = 0 ∧ packBits w (BitCodec.encode ()) = [] :=
      ⟨rfl, by simp [BitCodec.encode, packBits_nil]⟩
    unfold ramLoad at hLoad
    rw [hUnit.1, hUnit.2] at hLoad
    dsimp only [List.length_nil, Nat.zero_add] at hLoad
    split_ifs at hLoad
    injection hLoad with hc0
    refine ⟨by rw [← hc0], by rw [← hc0], by rw [← hc0], by
      rw [← hc0]
      rfl, ?_, by
      rw [← hc0]
      ext x
      simp [RAMSnapshot.empty]⟩
    rw [← hc0]
    funext a
    dsimp only [writeWords]
    split_ifs with ha
    · have ha0 : a = 0 := by simp at ha; pm_omega
      subst ha0
      rfl
    · rfl
  obtain ⟨hc0_pc, hc0_t, hc0_q, hc0_regs, hc0_mem, hc0_tc⟩ := hLoadEq
  have hFits0 : RAMDataFits w c₀.data :=
    ⟨fun _ => hc0_regs ▸ Nat.two_pow_pos w,
     fun _ => hc0_mem ▸ Nat.two_pow_pos w⟩
  obtain ⟨hConstP, hJmpP⟩ := ProgAt.split_append hBootP
  have dConst := constInstrs_dnq (maxTime := maxTime) pairs c₀ hConstP hc0_pc hFitsP (by pm_omega)
  let cMid : CCfg r_A :=
    ⟨0 + pairs.length, ⟨applyConsts c₀.data.regs pairs, c₀.data.mem⟩,
      c₀.time + pairs.length, c₀.queries, c₀.touched⟩
  let cEnd : CCfg r_A := ⟨jumpPC, cMid.data, cMid.time + 1, cMid.queries, cMid.touched⟩
  have dJmp : DetNonQuery w prog maxTime cMid cEnd :=
    dnq_jump cMid (by simpa [cMid, constInstrs] using hJmpP 0 (by simp)) (by simp [cMid, hc0_t]; pm_omega)
  have dAll : DetNonQuery w prog maxTime c₀ cEnd := dConst.trans dJmp
  refine ⟨cEnd, dAll, rfl, by simp [cEnd, cMid, hc0_t], by simp [cEnd, cMid, hc0_q],
    by simp [cEnd, cMid, hc0_tc], by simp [cEnd, cMid, hc0_mem], dAll.preserves_ramDataFits hFits0,
    fun i hi => applyConsts_getElem_of_nodup c₀.data.regs pairs i hi hNodup, fun rg hge => ?_⟩
  change applyConsts c₀.data.regs pairs rg = 0
  rw [applyConsts_eq_of_not_mem _ _ rg, hc0_regs]
  intro kv hkv heq
  have hlt := hLt73 kv hkv; have := congrArg Fin.val heq; pm_omega

/-- 19-step deterministic execution of `bootSeg` (`PC 0..18 → r2InitPC`), via `bootConsts_jump_det_gen`. -/
theorem bootSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c₀ : RAMCfg P.regs)
    (hLoad : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hTime : 19 ≤ maxTime) :
    ∃ c_boot : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c₀ c_boot ∧
      c_boot.pc = P.r2InitPC ∧ c_boot.time = 19 ∧
      c_boot.queries = 0 ∧ c_boot.touched = {0} ∧
      c_boot.data.mem = (fun _ => 0) ∧ FB3ASysInv P c_boot.data ∧
      RAMDataFits P.w c_boot.data ∧ c_boot.data.regs regBank = 2 * bankSz P.w ∧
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
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have h2pow : P.w < 2 ^ P.w := @Nat.lt_two_pow_self P.w
  obtain ⟨c_boot, dAll, hpcB, htB, hqB, htcB, hmemB, hFitsB, hAt, hKeepZero⟩ :=
    bootConsts_jump_det_gen (w := P.w) (prog := P.prog) (jumpPC := P.r2InitPC) (maxTime := maxTime)
      P.bootConsts P.prog_segments.1
      (fun kv hkv => by
        simp only [FB3AParams.bootConsts, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.two_pow_pos P.w
        · exact fb_fits_one hwLo
        · exact h2pow
        · exact fb_fits_of_le4 hPow (by clear * -; omega)
        · exact fb_fits_of_le4 hPow (by clear * -; omega)
        · exact fb_fits_of_le4 hPow (by clear * -; omega)
        all_goals exact fb_fits_min P.w _)
      (List.Nodup.of_map Fin.val (by simp only [FB3AParams.bootConsts, List.map_map, Function.comp_def]; exact fb_dec))
      (fun kv hkv => by
        simp only [FB3AParams.bootConsts, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> exact fb_dec)
      c₀ hLoad hTime
  exact ⟨c_boot, dAll, hpcB, htB, hqB, htcB, hmemB,
    ⟨hAt 0 fb_dec, hAt 1 fb_dec, hAt 2 fb_dec,
     hAt 4 fb_dec, hAt 5 fb_dec, hAt 7 fb_dec⟩, hFitsB,
    hAt 3 fb_dec, hAt 6 fb_dec, hAt 8 fb_dec,
    hAt 9 fb_dec, hAt 10 fb_dec, hAt 11 fb_dec,
    hAt 12 fb_dec, hAt 13 fb_dec, hAt 14 fb_dec,
    hAt 15 fb_dec, hAt 16 fb_dec, hAt 17 fb_dec,
    fun i => hKeepZero _ (by dsimp only [fR, embStage]; clear * -; omega),
    fun i => hKeepZero _ (by dsimp only [fR, embStage]; clear * -; omega),
    fun j => hKeepZero _ (by dsimp only [fA, rChain]; clear * -; omega)⟩

/-- Generic `DetNonQuery` execution of any 7-instruction `mprimGuardQueryCode` block. -/
theorem mprimGuard_det_gen {w r_A abortPC maxTime dPC elsePC : ℕ} {prog : CProg r_A}
    {rPtr rLen rOut rOutLen capR : CReg r_A}
    (hNeZ : (regZero : CReg r_A) ≠ regCur ∧ (regZero : CReg r_A) ≠ regTmp3 ∧
            (regZero : CReg r_A) ≠ capR)
    (hNe1 : (regOne : CReg r_A) ≠ regCur ∧ (regOne : CReg r_A) ≠ regTmp3 ∧
            (regOne : CReg r_A) ≠ capR)
    (hCapNe : capR ≠ regCur ∧ capR ≠ regTmp3)
    (hProg : ProgAt prog dPC (mprimGuardQueryCode rPtr rLen rOut rOutLen capR abortPC elsePC))
    (c : CCfg r_A) (hw1 : 1 ≤ w) (hpc : c.pc = dPC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hFits : RAMDataFits w c.data) (hTime : c.time + 6 ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rPtr) (c.data.regs rLen)
    match bs with
    | [] =>
        ∃ c_ab : CCfg r_A, DetNonQuery w prog maxTime c c_ab ∧
          c_ab.pc = abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
          c_ab.time = c.time + 1
    | true :: _ =>
        ∃ c_el : CCfg r_A, DetNonQuery w prog maxTime c c_el ∧
          c_el.pc = elsePC ∧ c_el.data.mem = c.data.mem ∧ c_el.queries = c.queries ∧
          c_el.touched = insert (c.data.regs rPtr) c.touched ∧ c_el.time = c.time + 4 ∧
          ∀ rg : CReg r_A, rg ≠ regCur → rg ≠ regTmp3 → c_el.data.regs rg = c.data.regs rg
    | false :: _ =>
        if c.data.regs capR = 0 then
          ∃ c_ab : CCfg r_A, DetNonQuery w prog maxTime c c_ab ∧
            c_ab.pc = abortPC ∧ c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
            c_ab.touched = insert (c.data.regs rPtr) c.touched ∧ c_ab.time = c.time + 5 ∧
            ∀ rg : CReg r_A, rg ≠ regCur → rg ≠ regTmp3 → c_ab.data.regs rg = c.data.regs rg
        else
          ∃ c_q : CCfg r_A, DetNonQuery w prog maxTime c c_q ∧
            c_q.pc = dPC + 6 ∧ c_q.data.mem = c.data.mem ∧ c_q.queries = c.queries ∧
            c_q.touched = insert (c.data.regs rPtr) c.touched ∧ c_q.time = c.time + 6 ∧
            c_q.data.regs capR = c.data.regs capR - 1 ∧
            ∀ rg : CReg r_A, rg ≠ regCur → rg ≠ regTmp3 → rg ≠ capR →
              c_q.data.regs rg = c.data.regs rg := by
  let pre3 : CProg r_A :=
    [.branch (.eq rLen regZero) abortPC, .load regCur rPtr, .bin .and regTmp3 regCur regOne]
  let cap2 : CProg r_A := [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne]
  have hProgEq : mprimGuardQueryCode rPtr rLen rOut rOutLen capR abortPC elsePC =
      (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) ++ cap2 ++ [.query rPtr rLen rOut rOutLen] := rfl
  rw [hProgEq] at hProg
  obtain ⟨hP1, _⟩ := ProgAt.split_append hProg
  obtain ⟨hPre4, hCap2⟩ := ProgAt.split_append hP1
  have hLenBs : (unpackWords w c.data.mem (c.data.regs rPtr) (c.data.regs rLen)).length =
      c.data.regs rLen := unpackWords_length (by pm_omega) _ _ _
  cases hBs : unpackWords w c.data.mem (c.data.regs rPtr) (c.data.regs rLen) with
  | nil =>
      have hLen0 : c.data.regs rLen = 0 := by rw [← hLenBs, hBs]; rfl
      exact ⟨_, dnq_branch_eq_true c (by rw [hpc]; simpa [pre3] using hPre4 0 (by simp [pre3]))
        (by rw [hLen0, hZ]) (by pm_omega), rfl, rfl, rfl, rfl⟩
  | cons b tl =>
      have hLenPos : c.data.regs rLen ≠ 0 := by rw [← hLenBs, hBs]; simp
      have hBit0 : (c.data.mem (c.data.regs rPtr)).testBit 0 = b := by
        have h0 := unpackWords_getElem (w := w) (by pm_omega) c.data.mem
          (c.data.regs rPtr) (c.data.regs rLen) 0 (by pm_omega)
        simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hBs, List.getElem_cons_zero] at h0
        exact h0.symm
      have hAnd1 : c.data.mem (c.data.regs rPtr) &&& 1 = if b then 1 else 0 :=
        and_one_eq_of_testBit_zero hBit0
      have hFitAnd : Fits w (c.data.mem (c.data.regs rPtr) &&& 1) := by
        unfold Fits; have : c.data.mem (c.data.regs rPtr) &&& 1 ≤ 1 := Nat.and_le_right
        have : 2 ^ 1 ≤ 2 ^ w := (by bound_solve); pm_omega
      have hOK3 : straightRunOK w pre3 c := by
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
            hPre4 hpc (by simp [pre3]; pm_omega) hOK3 (by rw [hT3Eq, h1_3]; rfl)
          exact ⟨_, dEl, rfl, straightCfgRun_mem pre3 c (by simp [pre3, instrNoStore]),
            straightCfgRun_queries pre3 c, by simp [pre3, straightCfgRun, straightCfgStep],
            by rw [straightCfgRun_time pre3 c (by simp [pre3, instrStraightTag])]; simp [pre3],
            fun rg hC hT3 => straightCfgRun_reg_frame pre3 c rg (by
              simp [pre3, writtenRegs, instrWrittenRegs, hC, hT3])⟩
      | false =>
          have hOK4 : straightRunOK w (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) c := by
            simp only [pre3, List.cons_append, List.nil_append, straightRunOK, straightStepOK,
              straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne hNe1.1, Function.update_of_ne hNe1.2.1, hZ, h1, hAnd1]
            exact ⟨hLenPos, trivial, Nat.two_pow_pos w, by decide, trivial⟩
          let c₄ := straightCfgRun (pre3 ++ [.branch (.eq regTmp3 regOne) elsePC]) c
          have d4 := straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c hPre4 hpc (by simp [pre3]; pm_omega) hOK4
          have hFr4 : ∀ rg : CReg r_A, rg ≠ regCur → rg ≠ regTmp3 → c₄.data.regs rg = c.data.regs rg :=
            fun rg hC hT3 => straightCfgRun_reg_frame _ c rg (by
              simp [pre3, writtenRegs, instrWrittenRegs, hC, hT3])
          have hpc4 : c₄.pc = dPC + 4 := by
            rw [straightCfgRun_pc _ c (by simp [pre3, instrStraightTag]), hpc]; simp [pre3]
          have ht4 : c₄.time = c.time + 4 := by
            rw [straightCfgRun_time _ c (by simp [pre3, instrStraightTag])]; simp [pre3]
          have hCap4 : c₄.data.regs capR = c.data.regs capR := hFr4 capR hCapNe.1 hCapNe.2
          have hCap := capDecFall_dnq (w := w) (maxTime := maxTime) capR regZero regOne c₄
            (by simpa [pre3] using hCap2) hpc4 (by rw [hFr4 regZero hNeZ.1 hNeZ.2.1, hZ])
            (by rw [hFr4 regOne hNe1.1 hNe1.2.1, h1])
            (by rw [hCap4]; unfold Fits; have := hFits.1 capR; pm_omega) (by pm_omega)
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

/-- Shared 3-instruction mask+const segment inside `kiCapHubCore` (`seg14_16` and `seg20_22`). -/
private theorem kiCap_mask3_dnq {w r_A basePC mask val maxTime : ℕ}
    {prog : CProg r_A} (s : CCfg r_A)
    (hP : ProgAt prog basePC [.const regTmp3 mask, .bin .and regSrcB regCur regTmp3, .const regTmp3 val])
    (hpc : s.pc = basePC) (hFitM : Fits w mask) (hFitV : Fits w val) (hTime : s.time + 3 ≤ maxTime) :
    ∃ s' : CCfg r_A,
      DetNonQuery w prog maxTime s s' ∧ s'.pc = basePC + 3 ∧ s'.time = s.time + 3 ∧
      s'.data.mem = s.data.mem ∧ s'.queries = s.queries ∧ s'.touched = s.touched ∧
      s'.data.regs regSrcB = s.data.regs regCur &&& mask ∧ s'.data.regs regTmp3 = val ∧
      ∀ rg : CReg r_A, rg ≠ regSrcB → rg ≠ regTmp3 → s'.data.regs rg = s.data.regs rg := by
  let seg : CProg r_A :=
    [.const regTmp3 mask, .bin .and regSrcB regCur regTmp3, .const regTmp3 val]
  have hOK : straightRunOK w seg s := by
    simp only [seg, straightRunOK, straightStepOK]; fb3a_eval_regs
    exact ⟨hFitM, by unfold Fits at hFitM ⊢; exact Nat.lt_of_le_of_lt Nat.and_le_right hFitM, hFitV, trivial⟩
  let s' := straightCfgRun seg s
  obtain ⟨d, hpc', ht', hm', hq', htc', hFr⟩ :=
    straightSeg_pure (maxTime := maxTime) s s' 3 hP hpc hTime hOK rfl rfl
  exact ⟨s', d, hpc', ht', hm', hq', htc', by dsimp only [s', seg]; fb3a_eval_regs,
    by dsimp only [s', seg]; fb3a_eval_regs,
    fun rg h1 h2 => hFr rg (by simp [writtenRegs, instrWrittenRegs, h1, h2])⟩

/-- Shared 5-instruction cap-dec + mask+const segment inside `kiCapHubCore` (`12..16` and `18..22`). -/
private theorem kiCap_decAndMask3_dnq {w r_A basePC abortPC mask val maxTime : ℕ}
    {prog : CProg r_A}
    (capR : CReg r_A) (hCapNe : capR ≠ regSrcB ∧ capR ≠ regTmp3 ∧ capR ≠ regCur)
    (s : CCfg r_A) (capV : ℕ)
    (hPCap : ProgAt prog basePC [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne])
    (hPMask : ProgAt prog (basePC + 2)
      [.const regTmp3 mask, .bin .and regSrcB regCur regTmp3, .const regTmp3 val])
    (hpc : s.pc = basePC) (hZ : s.data.regs regZero = 0) (h1 : s.data.regs regOne = 1)
    (hCapEq : s.data.regs capR = capV) (hCapFit : capV < 2 ^ w)
    (hFitM : Fits w mask) (hFitV : Fits w val) (hTime : s.time + 5 ≤ maxTime) :
    if capV = 0 then
      DetNonQuery w prog maxTime s ⟨abortPC, s.data, s.time + 1, s.queries, s.touched⟩
    else
      ∃ s' : CCfg r_A,
        DetNonQuery w prog maxTime s s' ∧ s'.pc = basePC + 5 ∧ s'.time = s.time + 5 ∧
        s'.data.mem = s.data.mem ∧ s'.queries = s.queries ∧ s'.touched = s.touched ∧
        s'.data.regs capR = capV - 1 ∧ s'.data.regs regCur = s.data.regs regCur ∧
        s'.data.regs regSrcB = s.data.regs regCur &&& mask ∧ s'.data.regs regTmp3 = val ∧
        ∀ rg : CReg r_A, rg ≠ regSrcB → rg ≠ regTmp3 → rg ≠ capR →
          s'.data.regs rg = s.data.regs rg := by
  have hCap := capDecFall_dnq (w := w) (maxTime := maxTime) capR regZero regOne s hPCap hpc hZ h1
    (by rw [hCapEq]; unfold Fits; pm_omega) (by pm_omega)
  rw [hCapEq] at hCap
  split_ifs with h0
  · simpa only [h0, ↓reduceIte] using hCap
  · simp only [h0, ↓reduceIte] at hCap
    let s₂ : CCfg r_A :=
      ⟨basePC + 2, s.data.set capR (capV - 1), s.time + 2, s.queries, s.touched⟩
    obtain ⟨s', dM, hpc', ht', hm', hq', htc', hSB, hT3, hFr⟩ :=
      kiCap_mask3_dnq (maxTime := maxTime) s₂ hPMask rfl hFitM hFitV (by dsimp [s₂]; pm_omega)
    have hCur2 : s₂.data.regs regCur = s.data.regs regCur :=
      Function.update_of_ne hCapNe.2.2.symm _ _
    exact ⟨s', hCap.trans dM, by pm_omega, by dsimp [s₂] at ht'; pm_omega, hm', hq', htc',
      (hFr capR hCapNe.1 hCapNe.2.1).trans (by simp [s₂, RAMData.set]),
      (hFr regCur fb_ne fb_ne).trans hCur2, by rw [hSB, hCur2], hT3,
      fun rg h1 h2 h3 => (hFr rg h1 h2).trans (Function.update_of_ne h3 _ _)⟩

/-- Generic execution of `kiCapHubCore` on a decoded `KeyIndQuery` `true :: BitCodec.encode kq`:
matches `stepSixCaps n_ki caps (.inr kq)` 1-for-1 in `≤ 30` steps (shared by `FB3AParams` and
`FlatModel1Params`)! -/
theorem kiCapHubCore_det_gen {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n_ki r_A abortPC kiCapHubPC maxTime : ℕ} {prog : CProg r_A}
    (hCore : ProgAt prog kiCapHubPC (kiCapHubCore abortPC kiCapHubPC))
    (c : CCfg r_A) (caps : SixCaps) (kq : KeyIndQuery S) {rem : List Bool}
    (hw12 : 12 ≤ w) (hnKiFit : n_ki + 1 < 2 ^ w)
    (hpc : c.pc = kiCapHubPC) (hSys : Bank3SysInv w n_ki c.data) (hFits : RAMDataFits w c.data)
    (hCapsEq : c.data.regs fbCapR2Mp = caps.1 ∧ c.data.regs fbCapRo = caps.2.1 ∧
      c.data.regs fbCapSend = caps.2.2.1 ∧ c.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c.data.regs fbCapTot = caps.2.2.2.2.2)
    (hDec : BitCodec.decode (α := (WKI ℓ Pt S).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inr kq, rem))
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq)
    (hTime : c.time + 30 ≤ maxTime) :
    match stepSixCaps (ℓ := ℓ) (Pt := Pt) n_ki caps (.inr kq) with
    | none =>
        ∃ c_ab : CCfg r_A, DetNonQuery w prog maxTime c c_ab ∧ c_ab.pc = abortPC ∧
          Bank3SysInv w n_ki c_ab.data ∧ c_ab.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
          c_ab.time ≤ c.time + 30 ∧
          ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
            c_ab.data.regs rg = c.data.regs rg
    | some caps' =>
        ∃ c_q : CCfg r_A, DetNonQuery w prog maxTime c c_q ∧ c_q.pc = kiCapHubPC + 36 ∧
          c_q.data.mem = c.data.mem ∧ c_q.queries = c.queries ∧
          c_q.touched = insert (c.data.regs regAPtr) c.touched ∧ Bank3SysInv w n_ki c_q.data ∧
          RAMDataFits w c_q.data ∧ c_q.data.regs fbCapR2Mp = caps'.1 ∧
          c_q.data.regs fbCapRo = caps'.2.1 ∧ c_q.data.regs fbCapSend = caps'.2.2.1 ∧
          c_q.data.regs fbCapRecv = caps'.2.2.2.1 ∧ c_q.data.regs fbCapOn = caps'.2.2.2.2.1 ∧
          c_q.data.regs fbCapTot = caps'.2.2.2.2.2 ∧ c_q.time ≤ c.time + 30 ∧
          c.data.regs regALen ≤ n_ki + 1 ∧ ∀ rg : CReg r_A,
            rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn,
              fbCapTot] : List _) →
            c_q.data.regs rg = c.data.regs rg := by
  let hPC := kiCapHubPC
  let seg0_3 : CProg r_A :=
    [.branch (.eq regALen regZero) abortPC, .load regCur regAPtr,
     .bin .and regTmp3 regCur regOne, .branch (.eq regTmp3 regZero) abortPC]
  let seg4_11 : CProg r_A :=
    [.branch (.lt fbMaxKiLen regALen) abortPC, .const regTmp3 682,
     .bin .and regSrcB regCur regTmp3, .branch (.eq regSrcB regTmp3) abortPC,
     .const regTmp3 426, .bin .and regSrcB regCur regTmp3,
     .const regTmp3 170, .branch (.eq regSrcB regTmp3) abortPC]
  have hP := fun (i : ℕ) (hi : i < 37) => hCore i (by simpa [kiCapHubCore] using hi)
  have hSeg : ∀ (off : ℕ) (sub : CProg r_A),
      (kiCapHubCore (r_A := r_A) abortPC hPC).drop off = sub ++ (kiCapHubCore (r_A := r_A) abortPC hPC).drop (off + sub.length) →
      ProgAt prog (hPC + off) sub := fun off sub hEq i hi => by
    have hlt : off + i < (kiCapHubCore (r_A := r_A) abortPC hPC).length := by
      have := congrArg List.length hEq; simp only [List.length_drop, List.length_append] at this; pm_omega
    have h2 : (kiCapHubCore (r_A := r_A) abortPC hPC)[off + i] = sub[i] := by
      have := congrArg (fun l => l[i]?) hEq
      rw [List.getElem?_drop, List.getElem?_append_left hi, List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    simpa [hPC, Nat.add_assoc, h2] using hCore (off + i) hlt
  have h2pow12 : 2 ^ 12 ≤ 2 ^ w := by bound_solve
  have hFitC : ∀ v < 4096, Fits w v := fun v hv => by unfold Fits; pm_omega
  have hFitAnd : ∀ a b, b < 4096 → Fits w (a &&& b) := fun a b hb =>
    hFitC _ (Nat.lt_of_le_of_lt Nat.and_le_right hb)
  have hLenEq : c.data.regs regALen = (BitCodec.encode kq).length + 1 := by
    have h := unpackWords_length (w := w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h; simp at h; pm_omega
  let w0 := c.data.mem (c.data.regs regAPtr)
  have hBit0 : w0 &&& 1 = 1 := by
    have h0 := unpackWords_getElem (w := w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) 0 (by pm_omega)
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hUnp, List.getElem_cons_zero] at h0
    exact and_one_eq_of_testBit_zero h0.symm
  -- Steps 0..3
  have hOK03 : straightRunOK w seg0_3 c := by
    simp only [seg0_3, straightRunOK, straightStepOK]; fb3a_eval_regs
    rw [hSys.1, hSys.2.1, hBit0]
    exact ⟨by pm_omega, trivial, hFitC 1 (by decide), by decide, trivial⟩
  let s4 := straightCfgRun seg0_3 c
  obtain ⟨d04, hpc4, ht4, hm4, hq4, hS4Fr⟩ := straightSeg_noStore (maxTime := maxTime) c s4 4
    (hSeg 0 seg0_3 rfl) hpc (by pm_omega) hOK03 rfl rfl
  have htc4 : s4.touched = insert (c.data.regs regAPtr) c.touched := by simp [s4, seg0_3, straightCfgRun, straightCfgStep]
  have hS4Cur : s4.data.regs regCur = w0 := by dsimp only [s4, seg0_3]; fb3a_eval_regs; rfl
  have hSys4 : Bank3SysInv w n_ki s4.data := hSys.of_frame hS4Fr (by simp only [seg0_3]; fb3a_reg_val)
  have hMinNki : min (n_ki + 1) (2 ^ w - 1) = n_ki + 1 := Nat.min_eq_left (by pm_omega)
  by_cases hGt : n_ki < (BitCodec.encode kq).length
  · simp only [stepSixCaps, hGt, ↓reduceIte]
    have d4 := dnq_branch_lt_true (w := w) (maxTime := maxTime) s4
      (by rw [hpc4]; simpa [kiCapHubCore] using hP 4 (by decide))
      (by rw [hSys4.2.2.2.2, hMinNki, hS4Fr regALen (reg_not_mem_of_val (by simp only [seg0_3]; fb3a_reg_val)), hLenEq]; pm_omega)
      (by pm_omega)
    exact ⟨_, d04.trans d4, rfl, hSys4, by rw [htc4], by dsimp only; rw [ht4]; pm_omega,
      fun rg hrg => hS4Fr rg (by simp [seg0_3, writtenRegs, instrWrittenRegs] at hrg ⊢; exact ⟨hrg.1, hrg.2.1⟩)⟩
  · -- Steps 4..11 (canonical tag masks)
    obtain ⟨hNe682, hNe426⟩ := canon_ki_masks_ok (S := S) (w := w) (by pm_omega) kq hUnp
    obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify (α := (MPrimGA ℓ Pt).Domain) (by pm_omega) hDec hNe682 hNe426
    have hOK411 : straightRunOK w seg4_11 s4 := by
      simp only [seg4_11, straightRunOK, straightStepOK]; fb3a_eval_regs
      rw [hS4Cur, hSys4.2.2.2.2, hMinNki, hS4Fr regALen (reg_not_mem_of_val (by simp only [seg0_3]; fb3a_reg_val)), hLenEq]
      exact ⟨by pm_omega, hFitC 682 (by decide), hFitAnd _ _ (by decide), hNe682,
        hFitC 426 (by decide), hFitAnd _ _ (by decide), hFitC 170 (by decide), hNe426, trivial⟩
    let s12 := straightCfgRun seg4_11 s4
    obtain ⟨d4_12, hpc12, ht12, hm12', hq12', htc12', hS12Fr'⟩ := straightSeg_pure (maxTime := maxTime) s4 s12 8
      (hSeg 4 seg4_11 rfl) hpc4 (by pm_omega) hOK411 rfl rfl
    have d012 := d04.trans d4_12
    have hm12 : s12.data.mem = c.data.mem := hm12'.trans hm4
    have hq12 : s12.queries = c.queries := hq12'.trans hq4
    have htc12 : s12.touched = insert (c.data.regs regAPtr) c.touched := htc12'.trans htc4
    have hS12Fr : ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB] : List _) → s12.data.regs rg = c.data.regs rg :=
      frame_trans_val hS4Fr hS12Fr' fb_dec fb_dec
    have hS12Cur : s12.data.regs regCur = w0 :=
      (fb_fr hS12Fr').trans hS4Cur
    have hSys12 : Bank3SysInv w n_ki s12.data := hSys.of_frame hS12Fr (by fb3a_reg_val)
    rcases caps with ⟨c_mp, q_ro, q_send, q_recv, q_on, q_tot⟩
    dsimp only at hCapsEq
    -- Steps 12..16: `fbCapTot` dec + RO mask3
    have hD12 := kiCap_decAndMask3_dnq (maxTime := maxTime) (basePC := hPC + 12) (abortPC := abortPC)
      (mask := 2047) (val := 431) fbCapTot ⟨fb_ne, fb_ne, fb_ne⟩ s12 q_tot
      (hSeg 12 _ rfl) (by simpa [Nat.add_assoc] using hSeg 14 _ rfl) hpc12 hSys12.1 hSys12.2.1
      ((fb_fr hS12Fr).trans hCapsEq.2.2.2.2.2) (by have := hFits.1 fbCapTot; rwa [hCapsEq.2.2.2.2.2] at this)
      (hFitC 2047 (by decide)) (hFitC 431 (by decide)) (by clear * - ht12 ht4 hTime; omega)
    by_cases hTot0 : q_tot = 0
    · simp only [stepSixCaps, hGt, hTot0, ↓reduceIte] at hD12 ⊢
      exact ⟨_, d012.trans hD12, rfl, hSys12, by rw [htc12], by dsimp only; clear * - ht12 ht4; omega,
        frame_mono_val hS12Fr fb_dec⟩
    · simp only [hTot0, ↓reduceIte] at hD12
      obtain ⟨s17, d12_17, hpc17, ht17, hm17', hq17', htc17', hS17Tot, hS17Cur', hS17SB', hS17T3, hS17Fr'⟩ := hD12
      have d017 := d012.trans d12_17
      have hm17 : s17.data.mem = c.data.mem := hm17'.trans hm12
      have hq17 : s17.queries = c.queries := hq17'.trans hq12
      have htc17 : s17.touched = insert (c.data.regs regAPtr) c.touched := htc17'.trans htc12
      have hS17Cur : s17.data.regs regCur = w0 := hS17Cur'.trans hS12Cur
      have hS17SB : s17.data.regs regSrcB = w0 &&& 2047 := hS17SB'.trans (by rw [hS12Cur])
      have hS17Fr : ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB, fbCapTot] : List _) →
          s17.data.regs rg = c.data.regs rg := fun rg h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        exact (hS17Fr' rg h.2.2.1 h.2.1 h.2.2.2).trans (hS12Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h.1, h.2.1, h.2.2.1⟩))
      have hSys17 : Bank3SysInv w n_ki s17.data := hSys.of_frame hS17Fr (by fb3a_reg_val)
      let AbP (c_ab : CCfg r_A) : Prop :=
        DetNonQuery w prog maxTime c c_ab ∧ c_ab.pc = abortPC ∧ Bank3SysInv w n_ki c_ab.data ∧
        c_ab.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧ c_ab.time ≤ c.time + 30 ∧
        ∀ rg : CReg r_A,
          rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) → c_ab.data.regs rg = c.data.regs rg
      let OkP (caps' : SixCaps) (c_q : CCfg r_A) : Prop :=
        DetNonQuery w prog maxTime c c_q ∧ c_q.pc = hPC + 36 ∧ c_q.data.mem = c.data.mem ∧
        c_q.queries = c.queries ∧ c_q.touched = insert (c.data.regs regAPtr) c.touched ∧
        Bank3SysInv w n_ki c_q.data ∧ RAMDataFits w c_q.data ∧
        c_q.data.regs fbCapR2Mp = caps'.1 ∧ c_q.data.regs fbCapRo = caps'.2.1 ∧
        c_q.data.regs fbCapSend = caps'.2.2.1 ∧ c_q.data.regs fbCapRecv = caps'.2.2.2.1 ∧
        c_q.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_q.data.regs fbCapTot = caps'.2.2.2.2.2 ∧
        c_q.time ≤ c.time + 30 ∧ c.data.regs regALen ≤ n_ki + 1 ∧ ∀ rg : CReg r_A,
          rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
          c_q.data.regs rg = c.data.regs rg
      have branchLeaf : ∀ (sBr : CCfg r_A) (brOff leafOff : ℕ)
          (capR : CReg r_A) (capV cRo cSend cRecv cOn : ℕ), DetNonQuery w prog maxTime c sBr →
          sBr.pc = hPC + brOff → sBr.data.mem = c.data.mem → sBr.queries = c.queries →
          sBr.touched = insert (c.data.regs regAPtr) c.touched → sBr.time + 4 ≤ c.time + 30 →
          Bank3SysInv w n_ki sBr.data →
          prog[hPC + brOff]? = some (.branch (.eq regSrcB regTmp3) (hPC + leafOff)) →
          sBr.data.regs regSrcB = sBr.data.regs regTmp3 →
          ProgAt prog (hPC + leafOff) [.branch (.eq capR regZero) abortPC, .bin .sub capR capR regOne, .jump (hPC + 36)] →
          sBr.data.regs capR = capV → capV < 2 ^ w →
          (∀ u ∈ (bank3SysRegs (r_A := r_A)).map Fin.val, u ≠ capR.val) →
          (∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
            sBr.data.regs rg = c.data.regs rg) →
          sBr.data.regs fbCapOn = cOn → sBr.data.regs fbCapTot = q_tot - 1 →
          ((capR = fbCapRo ∧ cRo = capV - 1 ∧ cSend = q_send ∧ cRecv = q_recv) ∨
           (capR = fbCapSend ∧ cRo = q_ro ∧ cSend = capV - 1 ∧ cRecv = q_recv) ∨
           (capR = fbCapRecv ∧ cRo = q_ro ∧ cSend = q_send ∧ cRecv = capV - 1)) →
          if capV = 0 then ∃ c_ab, AbP c_ab else ∃ c_q, OkP (c_mp, cRo, cSend, cRecv, cOn, q_tot - 1) c_q := by
        intro sBr brOff leafOff capR capV cRo cSend cRecv cOn dBr hpcB hmB hqB htcB htB hSysB
          hBrIns hEqBr hPL hCapEq hCapFit hNotSys hFrB hOn0 hTot0 hCase
        let sLeaf : CCfg r_A := ⟨hPC + leafOff, sBr.data, sBr.time + 1, sBr.queries, sBr.touched⟩
        have dTo : DetNonQuery w prog maxTime c sLeaf :=
          dBr.trans (dnq_branch_eq_true (w := w) (maxTime := maxTime) sBr (hpcB ▸ hBrIns) hEqBr (by clear * - htB hTime; omega))
        have hTLeaf : sLeaf.time + 3 ≤ maxTime := by dsimp only [sLeaf]; clear * - htB hTime; omega
        have dL := capDecJump_dnq (w := w) (maxTime := maxTime) capR regZero regOne sLeaf hPL rfl
          hSysB.1 hSysB.2.1 (by show Fits w (sBr.data.regs capR - 1); rw [hCapEq]; exact fb_fits_sub1 hCapFit)
          hTLeaf
        rw [show sLeaf.data.regs capR = capV from hCapEq] at dL
        split_ifs with h0
        · simp only [h0, ↓reduceIte] at dL
          exact ⟨_, dTo.trans dL, rfl, hSysB, by rw [htcB], by dsimp only [sLeaf]; clear * - htB; omega, hFrB⟩
        · simp only [h0, ↓reduceIte] at dL
          have dAll := dTo.trans dL
          have hFr' : ∀ rg : CReg r_A,
              rg ∉ ([regCur, regTmp3, regSrcB, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
              (sBr.data.set capR (capV - 1)).regs rg = c.data.regs rg := by
            rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            all_goals exact frame_trans_val hFrB (frame_set _ _) fb_dec fb_dec
          have hCapsUpd : (sBr.data.set capR (capV - 1)).regs fbCapRo = cRo ∧
              (sBr.data.set capR (capV - 1)).regs fbCapSend = cSend ∧
              (sBr.data.set capR (capV - 1)).regs fbCapRecv = cRecv ∧
              (sBr.data.set capR (capV - 1)).regs fbCapOn = cOn ∧
              (sBr.data.set capR (capV - 1)).regs fbCapTot = q_tot - 1 := by
            rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨set_regs_eq, (set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.2.1),
                (set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.2.2.1),
                (set_regs_ne fb_ne).trans hOn0, (set_regs_ne fb_ne).trans hTot0⟩
            · exact ⟨(set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.1), set_regs_eq,
                (set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.2.2.1),
                (set_regs_ne fb_ne).trans hOn0, (set_regs_ne fb_ne).trans hTot0⟩
            · exact ⟨(set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.1),
                (set_regs_ne fb_ne).trans ((fb_fr hFrB).trans hCapsEq.2.2.1), set_regs_eq,
                (set_regs_ne fb_ne).trans hOn0, (set_regs_ne fb_ne).trans hTot0⟩
          exact ⟨_, dAll, rfl, hmB, hqB, htcB, hSysB.set_of_val capR _ hNotSys,
            dAll.preserves_ramDataFits hFits, (fb_fr hFr').trans hCapsEq.1,
            hCapsUpd.1, hCapsUpd.2.1, hCapsUpd.2.2.1, hCapsUpd.2.2.2.1, hCapsUpd.2.2.2.2,
            show sLeaf.time + 3 ≤ c.time + 30 by dsimp only [sLeaf]; clear * - htB; omega,
            by clear * - hLenEq hGt; omega, hFr'⟩
      by_cases hRo : kiSubCls kq = 2
      · simp only [stepSixCaps, hGt, hTot0, hRo, ↓reduceIte]
        have hRes := branchLeaf s17 17 33 fbCapRo q_ro (q_ro - 1) q_send q_recv q_on d017
          hpc17 hm17 hq17 htc17 (by clear * - ht17 ht12 ht4; omega) hSys17
          (by simpa [kiCapHubCore, Nat.add_assoc] using hP 17 (by decide))
          (by rw [hS17SB, hS17T3, hRoIff.2 hRo]) (hSeg 33 _ rfl)
          ((fb_fr hS17Fr).trans hCapsEq.2.1) (by have := hFits.1 fbCapRo; rwa [hCapsEq.2.1] at this)
          (by fb3a_reg_val) (frame_mono_val hS17Fr fb_dec)
          ((fb_fr hS17Fr).trans hCapsEq.2.2.2.2.1) hS17Tot (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        split_ifs at hRes ⊢ <;> exact hRes
      · -- Online path (`kiSubCls kq ≠ 2`)
        let s18 : CCfg r_A := ⟨hPC + 18, s17.data, s17.time + 1, s17.queries, s17.touched⟩
        have d17 : DetNonQuery w prog maxTime s17 s18 := by
          simpa [s18, hpc17, Nat.add_assoc] using
            dnq_branch_eq_false (w := w) (maxTime := maxTime) s17
              (by rw [hpc17]; simpa [kiCapHubCore, Nat.add_assoc] using hP 17 (by decide))
              (by rw [hS17SB, hS17T3]; exact fun h => hRo (hRoIff.1 h)) (by clear * - ht17 ht12 ht4 hTime; omega)
        have hD18 := kiCap_decAndMask3_dnq (maxTime := maxTime) (basePC := hPC + 18) (abortPC := abortPC)
          (mask := 507) (val := 107) fbCapOn ⟨fb_ne, fb_ne, fb_ne⟩ s18 q_on
          (hSeg 18 _ rfl) (by simpa [Nat.add_assoc] using hSeg 20 _ rfl) rfl hSys17.1 hSys17.2.1
          ((fb_fr hS17Fr).trans hCapsEq.2.2.2.2.1) (by have := hFits.1 fbCapOn; rwa [hCapsEq.2.2.2.2.1] at this)
          (hFitC 507 (by decide)) (hFitC 107 (by decide)) (by dsimp only [s18]; clear * - ht17 ht12 ht4 hTime; omega)
        by_cases hOn0 : q_on = 0
        · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, ↓reduceIte] at hD18 ⊢
          exact ⟨_, d017.trans (d17.trans hD18), rfl, hSys17, by rw [htc17],
            by dsimp only [s18]; clear * - ht17 ht12 ht4; omega, frame_mono_val hS17Fr fb_dec⟩
        · simp only [hOn0, ↓reduceIte] at hD18
          obtain ⟨s23, d18_23, hpc23, ht23, hm23', hq23', htc23', hS23On, _, hS23SB', hS23T3, hS23Fr'⟩ := hD18
          have d023 := d017.trans (d17.trans d18_23)
          have hm23 : s23.data.mem = c.data.mem := hm23'.trans hm17
          have hq23 : s23.queries = c.queries := hq23'.trans hq17
          have htc23 : s23.touched = insert (c.data.regs regAPtr) c.touched := htc23'.trans htc17
          have hS23SB : s23.data.regs regSrcB = w0 &&& 507 := hS23SB'.trans (by rw [hS17Cur])
          have hS23Tot : s23.data.regs fbCapTot = q_tot - 1 := (hS23Fr' fbCapTot fb_ne fb_ne fb_ne).trans hS17Tot
          have hS23Fr : ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
              s23.data.regs rg = c.data.regs rg :=
            frame_trans_val hS17Fr (ws₂ := [regSrcB, regTmp3, fbCapOn])
              (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hS23Fr' rg h.1 h.2.1 h.2.2)
              fb_dec fb_dec
          have hSys23 : Bank3SysInv w n_ki s23.data := hSys.of_frame hS23Fr (by fb3a_reg_val)
          by_cases hSend : kiSubCls kq = 0
          · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, ↓reduceIte]; simp only [hSend, ↓reduceIte]
            have hRes := branchLeaf s23 23 27 fbCapSend q_send q_ro (q_send - 1) q_recv (q_on - 1) d023
              hpc23 hm23 hq23 htc23 (by dsimp only [s18] at ht23; clear * - ht23 ht17 ht12 ht4; omega) hSys23
              (by simpa [kiCapHubCore, Nat.add_assoc] using hP 23 (by decide))
              (by rw [hS23SB, hS23T3, hSendIff.2 hSend]) (hSeg 27 _ rfl)
              ((fb_fr hS23Fr).trans hCapsEq.2.2.1) (by have := hFits.1 fbCapSend; rwa [hCapsEq.2.2.1] at this)
              (by fb3a_reg_val) hS23Fr hS23On hS23Tot (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
            split_ifs at hRes ⊢ <;> exact hRes
          · let s24 : CCfg r_A := ⟨hPC + 24, s23.data, s23.time + 1, s23.queries, s23.touched⟩
            let s25 : CCfg r_A := ⟨hPC + 25, s24.data.set regTmp3 123, s24.time + 1, s24.queries, s24.touched⟩
            have d23 : DetNonQuery w prog maxTime s23 s24 := by
              simpa [s24, hpc23, Nat.add_assoc] using
                dnq_branch_eq_false (w := w) (maxTime := maxTime) s23
                  (by rw [hpc23]; simpa [kiCapHubCore, Nat.add_assoc] using hP 23 (by decide))
                  (by rw [hS23SB, hS23T3]; exact fun h => hSend (hSendIff.1 h))
                  (by dsimp only [s18] at ht23; clear * - ht23 ht17 ht12 ht4 hTime; omega)
            have d24 : DetNonQuery w prog maxTime s24 s25 :=
              dnq_const s24 (by simpa [s24, kiCapHubCore] using hP 24 (by decide))
                (hFitC 123 (by decide)) (by dsimp only [s24, s18] at ht23 ⊢; clear * - ht23 ht17 ht12 ht4 hTime; omega)
            have d025 := d023.trans (d23.trans d24)
            have hS25Fr : ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp3, regSrcB, fbCapOn, fbCapTot] : List _) →
                s25.data.regs rg = c.data.regs rg :=
              frame_trans_val hS23Fr (frame_set regTmp3 _) fb_dec fb_dec
            have hSys25 : Bank3SysInv w n_ki s25.data := hSys.of_frame hS25Fr (by fb3a_reg_val)
            have hS25On : s25.data.regs fbCapOn = q_on - 1 := (set_regs_ne fb_ne).trans hS23On
            have hS25Tot : s25.data.regs fbCapTot = q_tot - 1 := (set_regs_ne fb_ne).trans hS23Tot
            have hS25SB : s25.data.regs regSrcB = w0 &&& 507 := (set_regs_ne fb_ne).trans hS23SB
            have hS25T3 : s25.data.regs regTmp3 = 123 := set_regs_eq
            by_cases hRecv : kiSubCls kq = 1
            · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, hSend, ↓reduceIte]; simp only [hRecv, ↓reduceIte]
              have hRes := branchLeaf s25 25 30 fbCapRecv q_recv q_ro q_send (q_recv - 1) (q_on - 1) d025
                rfl hm23 hq23 htc23 (by dsimp only [s25, s24, s18] at ht23 ⊢; clear * - ht23 ht17 ht12 ht4; omega) hSys25
                (by simpa [kiCapHubCore, Nat.add_assoc] using hP 25 (by decide))
                (by rw [hS25SB, hS25T3, hRecvIff.2 hRecv]) (hSeg 30 _ rfl)
                ((fb_fr hS25Fr).trans hCapsEq.2.2.2.1) (by have := hFits.1 fbCapRecv; rwa [hCapsEq.2.2.2.1] at this)
                (by fb3a_reg_val) hS25Fr hS25On hS25Tot (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
              split_ifs at hRes ⊢ <;> exact hRes
            · simp only [stepSixCaps, hGt, hTot0, hRo, hOn0, hSend, hRecv, ↓reduceIte]
              have d25 := dnq_branch_eq_false (w := w) (maxTime := maxTime) s25
                (by simpa [s25, kiCapHubCore] using hP 25 (by decide))
                (by rw [hS25SB, hS25T3]; exact fun h => hRecv (hRecvIff.1 h))
                (by dsimp only [s25, s24, s18] at ht23 ⊢; clear * - ht23 ht17 ht12 ht4 hTime; omega)
              have d26 := dnq_jump (w := w) (maxTime := maxTime) ⟨hPC + 26, s25.data, s25.time + 1, s25.queries, s25.touched⟩
                (by simpa [kiCapHubCore] using hP 26 (by decide))
                (by dsimp only [s25, s24, s18] at ht23 ⊢; clear * - ht23 ht17 ht12 ht4 hTime; omega)
              have dAll := d025.trans (d25.trans d26)
              exact ⟨_, dAll, rfl, hm23, hq23, htc23, hSys25, dAll.preserves_ramDataFits hFits,
                (fb_fr hS25Fr).trans hCapsEq.1, (fb_fr hS25Fr).trans hCapsEq.2.1,
                (fb_fr hS25Fr).trans hCapsEq.2.2.1, (fb_fr hS25Fr).trans hCapsEq.2.2.2.1,
                hS25On, hS25Tot, by dsimp only [s25, s24, s18] at ht23 ⊢; clear * - ht23 ht17 ht12 ht4; omega,
                by clear * - hLenEq hGt; omega, frame_mono_val hS25Fr fb_dec⟩

/-- Generic 3-instruction Bank-2 pointer relocation. -/
private theorem relocBankPtr_det_gen {w r_A r₂ maxTime curPC : ℕ} {prog : CProg r_A}
    (hPow : 16 * bankSz w = 2 ^ w) (hr₂ : r₂ ≤ 256) (dst : CReg r_A) {ptr len : Fin r₂}
    (hDstNeZ : (regZero : CReg r_A) ≠ dst) (hDstNeB : (regBank : CReg r_A) ≠ dst)
    (hDstNeR : ∀ u : Fin r₂, fR (r_A := r_A) (embStage fb3aJ1 hr₂ u) ≠ dst)
    (hProg : ProgAt prog curPC
      [.copy dst regBank, .branch (.eq (fR (embStage fb3aJ1 hr₂ len)) regZero) (curPC + 3),
       .bin .add dst (fR (embStage fb3aJ1 hr₂ ptr)) regBank])
    (c : CCfg r_A) (hpc : c.pc = curPC) (htime : c.time + 3 ≤ maxTime)
    (hZ : c.data.regs regZero = 0) (hBank : c.data.regs regBank = 2 * bankSz w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) < bankSz w) :
    ∃ c' : CCfg r_A, DetNonQuery w prog maxTime c c' ∧
      c'.pc = curPC + 3 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 3 ∧
      c'.data.regs dst = (if c.data.regs (fR (embStage fb3aJ1 hr₂ len)) = 0 then 2 * bankSz w
         else c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) + 2 * bankSz w) ∧
      ∀ rg : CReg r_A, rg ≠ dst → c'.data.regs rg = c.data.regs rg := by
  let c₁ : CCfg r_A := ⟨curPC + 1, c.data.set dst (2 * bankSz w), c.time + 1, c.queries, c.touched⟩
  have s0 : DetNonQuery w prog maxTime c c₁ := by
    simpa [c₁, hpc] using dnq_copy c (by rw [hpc]; exact hProg 0 (by simp)) hBank (by pm_omega)
  by_cases hlen0 : c.data.regs (fR (embStage fb3aJ1 hr₂ len)) = 0
  · have s1 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c₁ (hProg 1 (by simp))
      (by simp [c₁, RAMData.set, Function.update_of_ne (hDstNeR len), Function.update_of_ne hDstNeZ, hlen0, hZ])
      (by dsimp [c₁]; pm_omega)
    exact ⟨_, s0.trans s1, rfl, rfl, rfl, rfl, by dsimp [c₁]; pm_omega,
      by simp [c₁, RAMData.set, hlen0], fun rg hne => by simp [c₁, RAMData.set, Function.update_of_ne hne]⟩
  · have hPtrLt := hPtr (by pm_omega)
    let c₂ : CCfg r_A := ⟨curPC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
    have s1 : DetNonQuery w prog maxTime c₁ c₂ :=
      dnq_branch_eq_false c₁ (hProg 1 (by simp))
        (by simp [c₁, RAMData.set, Function.update_of_ne (hDstNeR len), Function.update_of_ne hDstNeZ, hlen0, hZ])
        (by dsimp [c₁]; pm_omega)
    have s2 := dnq_bin (w := w) (maxTime := maxTime) (v := c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) + 2 * bankSz w) c₂ (hProg 2 (by simp))
      (by simp [c₂, c₁, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hDstNeR ptr),
        Function.update_of_ne hDstNeB, hBank])
      (by unfold Fits; pm_omega) (by dsimp [c₂, c₁]; pm_omega)
    exact ⟨_, s0.trans (s1.trans s2), rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; pm_omega,
      by simp [RAMData.set, hlen0], fun rg hne => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hne]⟩

/-- Generic `DetNonQuery` execution of `queryAddrPre` (`≤ 6` steps) for Bank-2 `R₂`. -/
theorem queryAddrPre_det_gen {w n_ki r_A r₂ maxTime curPC : ℕ} {prog : CProg r_A}
    (hPow : 16 * bankSz w = 2 ^ w) (hr₂ : r₂ ≤ 256) {ptr len outR : Fin r₂}
    (hProg : ProgAt prog curPC
      (queryAddrPre (fR (embStage fb3aJ1 hr₂ ptr)) (fR (embStage fb3aJ1 hr₂ len))
        (fR (embStage fb3aJ1 hr₂ outR)) curPC))
    (c : CCfg r_A) (hpc : c.pc = curPC) (htime : c.time + 6 ≤ maxTime)
    (hSys : Bank3SysInv w n_ki c.data) (hBank : c.data.regs regBank = 2 * bankSz w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) < bankSz w) :
    ∃ c' : CCfg r_A, DetNonQuery w prog maxTime c c' ∧
      c'.pc = curPC + 7 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 6 ∧ c'.data.regs regTmp1 =
        (if c.data.regs (fR (embStage fb3aJ1 hr₂ len)) = 0 then 2 * bankSz w
         else c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) + 2 * bankSz w) ∧
      c'.data.regs regTmp2 = (if c.data.regs (fR (embStage fb3aJ1 hr₂ outR)) < bankSz w then
          c.data.regs (fR (embStage fb3aJ1 hr₂ outR)) + 2 * bankSz w
         else 2 * bankSz w) ∧
      ∀ rg : CReg r_A, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have hSplit : queryAddrPre (fR (r_A := r_A) (embStage fb3aJ1 hr₂ ptr))
      (fR (embStage fb3aJ1 hr₂ len)) (fR (embStage fb3aJ1 hr₂ outR)) curPC =
      [.copy regTmp1 regBank, .branch (.eq (fR (embStage fb3aJ1 hr₂ len)) regZero) (curPC + 3),
       .bin .add regTmp1 (fR (embStage fb3aJ1 hr₂ ptr)) regBank] ++
      [.copy regTmp2 regBank, .branch (.lt (fR (embStage fb3aJ1 hr₂ outR)) regBankSz) (curPC + 6),
       .jump (curPC + 7), .bin .add regTmp2 (fR (embStage fb3aJ1 hr₂ outR)) regBank] := rfl
  rw [hSplit] at hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hProg
  have hT1NeR : ∀ u : Fin r₂, fR (r_A := r_A) (embStage fb3aJ1 hr₂ u) ≠ regTmp1 :=
    fun u => (sysReg_ne_fR 16 (by decide) _).symm
  have hT2NeR : ∀ u : Fin r₂, fR (r_A := r_A) (embStage fb3aJ1 hr₂ u) ≠ regTmp2 :=
    fun u => (sysReg_ne_fR 17 (by decide) _).symm
  obtain ⟨c_mid, sMid, hpcM, hmemM, hqM, htcM, htM, hT1M, hFrM⟩ :=
    relocBankPtr_det_gen (maxTime := maxTime) hPow hr₂ regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide)) hT1NeR
      hP1 c hpc (by pm_omega) hSys.1 hBank hPtr
  let c₄ : CCfg r_A := ⟨curPC + 4, c_mid.data.set regTmp2 (2 * bankSz w), c_mid.time + 1, c_mid.queries, c_mid.touched⟩
  have s3 : DetNonQuery w prog maxTime c_mid c₄ := by
    have h := dnq_copy (w := w) (maxTime := maxTime) (v := 2 * bankSz w) c_mid
      (by rw [hpcM]; simpa using hP2 0 (by simp)) ((hFrM regBank (sysReg_ne (by decide))).trans hBank) (by pm_omega)
    simpa [c₄, hpcM, show curPC + 3 + 1 = curPC + 4 by pm_omega] using h
  have hOut4 : c₄.data.regs (fR (embStage fb3aJ1 hr₂ outR)) = c.data.regs (fR (embStage fb3aJ1 hr₂ outR)) := by
    simp [c₄, RAMData.set, Function.update_of_ne (hT2NeR outR), hFrM _ (hT1NeR outR)]
  have hBS4 : c₄.data.regs regBankSz = bankSz w := by
    simp [c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regBankSz : CReg r_A) ≠ regTmp2),
      hFrM regBankSz (sysReg_ne (by decide)), hSys.2.2.2.1]
  by_cases houtLt : c.data.regs (fR (embStage fb3aJ1 hr₂ outR)) < bankSz w
  · let c₅ : CCfg r_A := ⟨curPC + 6, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
    have s4 : DetNonQuery w prog maxTime c₄ c₅ :=
      dnq_branch_lt_true c₄ (by simpa [c₄, Nat.add_assoc] using hP2 1 (by simp)) (by rw [hOut4, hBS4]; exact houtLt) (by dsimp [c₄]; pm_omega)
    have s6 := dnq_bin (w := w) (maxTime := maxTime) (v := c.data.regs (fR (embStage fb3aJ1 hr₂ outR)) + 2 * bankSz w) c₅ (by simpa [c₅, Nat.add_assoc] using hP2 3 (by simp))
      (by simp [c₅, c₄, RAMData.set, RAMBinOp.eval, Function.update_of_ne (hT2NeR outR),
        Function.update_of_ne (sysReg_ne (by decide) : (regBank : CReg r_A) ≠ regTmp2),
        hFrM _ (hT1NeR outR), hFrM regBank (sysReg_ne (by decide)), hBank])
      (by unfold Fits; pm_omega) (by dsimp [c₅, c₄]; pm_omega)
    exact ⟨_, sMid.trans (s3.trans (s4.trans s6)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; pm_omega,
      by simp [c₅, c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regTmp1 : CReg r_A) ≠ regTmp2), hT1M],
      by simp [RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩
  · let c₅ : CCfg r_A := ⟨curPC + 5, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
    have s4 : DetNonQuery w prog maxTime c₄ c₅ :=
      dnq_branch_lt_false c₄ (by simpa [c₄, Nat.add_assoc] using hP2 1 (by simp)) (by rw [hOut4, hBS4]; exact houtLt) (by dsimp [c₄]; pm_omega)
    have s5 := dnq_jump (w := w) (maxTime := maxTime) c₅ (by simpa [c₅, Nat.add_assoc] using hP2 2 (by simp)) (by dsimp [c₅, c₄]; pm_omega)
    exact ⟨_, sMid.trans (s3.trans (s4.trans s5)), rfl, hmemM, hqM, htcM, by dsimp [c₅, c₄]; pm_omega,
      by simp [c₅, c₄, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regTmp1 : CReg r_A) ≠ regTmp2), hT1M],
      by simp [c₅, c₄, RAMData.set, houtLt],
      fun rg h1 h2 => by simp [c₅, c₄, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

/-- Generic `DetNonQuery` execution of `relocHaltCode` (`≤ 5` steps) for Bank-2 `R₂`. -/
theorem relocHaltCode_det_gen {w r_A r₂ maxTime exitPC curPC : ℕ} {prog : CProg r_A}
    (hPow : 16 * bankSz w = 2 ^ w) (hr₂ : r₂ ≤ 256) {ptr len : Fin r₂}
    (hProg : ProgAt prog curPC (relocHaltCode (r_R := rChain) (r_A := r_A)
        (embStage fb3aJ1 hr₂ ptr) (embStage fb3aJ1 hr₂ len) exitPC curPC))
    (c : CCfg r_A) (hpc : c.pc = curPC) (htime : c.time + 5 ≤ maxTime)
    (hZ : c.data.regs regZero = 0) (hBank : c.data.regs regBank = 2 * bankSz w)
    (hPtr : 0 < c.data.regs (fR (embStage fb3aJ1 hr₂ len)) →
      c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) < bankSz w) :
    ∃ c' : CCfg r_A, DetNonQuery w prog maxTime c c' ∧
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 5 ∧ c'.data.regs regOutPtr =
        (if c.data.regs (fR (embStage fb3aJ1 hr₂ len)) = 0 then 2 * bankSz w
         else c.data.regs (fR (embStage fb3aJ1 hr₂ ptr)) + 2 * bankSz w) ∧
      c'.data.regs regOutLen = c.data.regs (fR (embStage fb3aJ1 hr₂ len)) ∧
      ∀ rg : CReg r_A, rg ≠ regOutPtr → rg ≠ regOutLen → c'.data.regs rg = c.data.regs rg := by
  have hSplit : relocHaltCode (r_R := rChain) (r_A := r_A)
      (embStage fb3aJ1 hr₂ ptr) (embStage fb3aJ1 hr₂ len) exitPC curPC =
      [.copy regOutPtr regBank, .branch (.eq (fR (embStage fb3aJ1 hr₂ len)) regZero) (curPC + 3),
       .bin .add regOutPtr (fR (embStage fb3aJ1 hr₂ ptr)) regBank] ++
      [.copy regOutLen (fR (embStage fb3aJ1 hr₂ len)), .jump exitPC] := rfl
  rw [hSplit] at hProg
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append hProg
  have hOPNeR : ∀ u : Fin r₂, fR (r_A := r_A) (embStage fb3aJ1 hr₂ u) ≠ regOutPtr :=
    fun u => (sysReg_ne_fR 14 (by decide) _).symm
  obtain ⟨c_mid, sMid, hpcM, hmemM, hqM, htcM, htM, hOPM, hFrM⟩ :=
    relocBankPtr_det_gen (maxTime := maxTime) hPow hr₂ regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) hOPNeR
      hP1 c hpc (by pm_omega) hZ hBank hPtr
  have dTail := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
    [.copy regOutLen (fR (embStage fb3aJ1 hr₂ len))] c_mid
    (by simpa using hP2) hpcM (by simp; pm_omega) (by simp [straightRunOK, straightStepOK])
  exact ⟨_, sMid.trans dTail, rfl, hmemM, hqM, htcM, by dsimp [straightCfgRun, straightCfgStep]; pm_omega,
    by simp [straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : (regOutPtr : CReg r_A) ≠ regOutLen), hOPM],
    by simp [straightCfgRun, straightCfgStep, RAMData.set, hFrM _ (hOPNeR len)],
    fun rg h1 h2 => by simp [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne h2, hFrM rg h1]⟩

/-- Direct 6-step `DetNonQuery` execution of `stagePhaseRouterCode` inside `r1QSeg`
(phase `phIdx ∈ {0, 1, 2}`: `false :: _` → `r1MPrimHubPC`, `true :: _` → `r1GameQPC`). -/
theorem stagePhaseRouter_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (phIdx : ℕ) (hPh : phIdx < 3) (c : RAMCfg P.regs) (hpc : c.pc = P.r1QPC + 6 * phIdx)
    (hSys : FB3ASysInv P c.data) {hd : Bool} {tl : List Bool}
    (hBs : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = hd :: tl)
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = (if hd then P.r1GameQPC else P.r1MPrimHubPC) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs regAPtr) c.touched ∧ c'.time ≤ c.time + 6 ∧
      c'.data.regs (sSavePh fb3aJ0) = phIdx ∧ c'.data.regs (regHubCaller hrChain) = phIdx ∧
      ∀ rg : Fin P.regs, rg ≠ sSavePh fb3aJ0 → rg ≠ regHubCaller hrChain → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg := by
  have hwLo := G.hw_lo
  have h2pow : 4 ≤ 2 ^ P.w := by bound_solve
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
    · pm_omega
  let pre4 : RAMProgram P.regs :=
    [.const (sSavePh fb3aJ0) phIdx, .const (regHubCaller hrChain) phIdx,
     .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  have hSegEq : stagePhaseRouterCode fb3aJ0 phIdx phIdx P.r1MPrimHubPC P.r1GameQPC =
      (pre4 ++ [.branch (.eq regTmp1 regZero) P.r1MPrimHubPC]) ++ [.jump P.r1GameQPC] := rfl
  rw [hSegEq] at hSeg
  obtain ⟨hPre5, hJmp⟩ := ProgAt.split_append hSeg
  have hLenPos : 0 < c.data.regs regALen := by
    have h := unpackWords_length (w := P.w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hBs] at h; simp at h; pm_omega
  have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = if hd then 1 else 0 := by
    have h0 := unpackWords_getElem (w := P.w) (by pm_omega) c.data.mem
      (c.data.regs regAPtr) (c.data.regs regALen) 0 hLenPos
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hBs, List.getElem_cons_zero] at h0
    exact and_one_eq_of_testBit_zero h0.symm
  have hOK4 : straightRunOK P.w pre4 c := by
    simp only [pre4, straightRunOK, straightStepOK]; fb3a_eval_regs; rw [hSys.2.1, hBit0]
    exact ⟨by unfold Fits; pm_omega, by unfold Fits; pm_omega, trivial, by unfold Fits; cond_solve!, trivial⟩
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
        (by simp [pre4]; pm_omega) hOK4 (by rw [hT1_4, hZ4]; rfl)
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
        (by simp [pre4]; pm_omega) hOK5
      exact ⟨_, dAll, rfl,
        by rw [straightCfgRun_append]; exact straightCfgRun_mem pre4 c (by simp [pre4, instrNoStore]),
        by rw [straightCfgRun_append]; exact straightCfgRun_queries pre4 c,
        by rw [straightCfgRun_append]; exact hTc4,
        by rw [straightCfgRun_time _ c (by simp [pre4, instrStraightTag])]; simp [pre4],
        by rw [straightCfgRun_append]; exact hPh4, by rw [straightCfgRun_append]; exact hHC4,
        fun rg h1 h2 h3 => by rw [straightCfgRun_append]; exact hFr4 rg h1 h2 h3⟩

/-- Generic 10-instruction halt-bridge helper (`extractBoolBitCode regBit ++ [.const regBank bankBase]
++ loadBoolAtBankCode regBit ++ [.jump targetPC]`, shared by `advHaltSeg`, `r1HaltSeg`, and
`FlatModel1Params.advHaltSeg`). -/
theorem haltBridge_det_gen {w r_A r₀ maxTime basePC bankBase targetPC : ℕ} {prog : CProg r_A}
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w) (hBkGe : 32 ≤ bankSz w)
    (regBit : CReg r_A) (hBitFR : ∃ j : Fin rChain, regBit = fR j)
    (hProg : ProgAt prog basePC
      (extractBoolBitCode regBit basePC ++ [.const regBank bankBase] ++
        loadBoolAtBankCode regBit ++ [.jump targetPC]))
    (hEndLe : basePC + 10 ≤ prog.length) (hBankTop : bankBase + bankSz w ≤ 3 * bankSz w)
    (snap : RAMSnapshot r₀) (c : CCfg r_A)
    (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (bankBase + u) = snap.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    let b := decodeOrDefault false bs
    ∃ (c₀ : RAMCfg r₀) (c' : CCfg r_A), ramLoad w snap [b] = some c₀ ∧
      DetNonQuery w prog maxTime c c' ∧ c'.pc = targetPC ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      (∀ u < bankSz w, c'.data.mem (bankBase + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < bankBase ∨ bankBase + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      (∀ addr, c.data.mem addr < 2 ^ w → c'.data.mem addr < 2 ^ w) ∧
      c'.data.regs regBank = bankBase ∧
      (∀ rg : CReg r_A, rg ≠ regBit → rg ≠ regBank → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪ {bankBase, bankBase + 1} ∧
      c'.time ≤ c.time + 10 := by
  obtain ⟨jBit, rfl⟩ := hBitFR
  obtain ⟨hPreJ, hJmp⟩ := ProgAt.split_append hProg
  obtain ⟨hPreL, hLd⟩ := ProgAt.split_append hPreJ
  obtain ⟨hExt, hCB⟩ := ProgAt.split_append hPreL
  have hLd' : ProgAt prog (basePC + 6) (loadBoolAtBankCode (fR jBit)) := by simpa [Nat.add_assoc] using hLd
  have hCB' : prog[basePC + 5]? = some (.const regBank bankBase) := by simpa using hCB 0 (by simp)
  have hJmp' : prog[basePC + 9]? = some (.jump targetPC) := by simpa [Nat.add_assoc] using hJmp 0 (by simp)
  have hEndExt : basePC + (extractBoolBitCode (r_A := r_A) (fR jBit) basePC).length ≤ prog.length := by simp; pm_omega
  obtain ⟨c₁, hEx1, hpc1, hBit1, hFr1, hmem1, hq1, _, htc1, ht1⟩ :=
    extractBoolBitCode_exec (spec := trivialSpec) (w := w) (maxTime := maxTime + 1)
      (by pm_omega) (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _)
      (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      (progAt_probe hExt hEndExt) c hpc hZ h1 (by pm_omega)
  have hZ1 : c₁.data.regs regZero = 0 := (hFr1 regZero (sysReg_ne_fR 0 (by decide) _)).trans hZ
  have d1 := detNonQuery_of_halt_probe regZero (by pm_omega) hExt hEndExt
    (isBoundedDetInstr_extractBoolBit _ _) ⟨by pm_omega, by simp; pm_omega⟩ (by simpa using hpc1) hZ1
    (by pm_omega) hEx1
  have hFitBB : Fits w bankBase := by unfold Fits; pm_omega
  let c₂ : CCfg r_A := ⟨basePC + 6, c₁.data.set regBank bankBase, c₁.time + 1, c₁.queries, c₁.touched⟩
  have d2 : DetNonQuery w prog maxTime c₁ c₂ := by
    simpa [c₂, hpc1] using dnq_const c₁ (by rw [hpc1]; exact hCB') hFitBB (by pm_omega)
  have hEndLd : (basePC + 6) + (loadBoolAtBankCode (r_A := r_A) (fR jBit)).length ≤ prog.length := by simp; pm_omega
  have h1_2 : c₂.data.regs regOne = 1 := by
    simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regOne : CReg r_A) ≠ regBank),
      hFr1 regOne (sysReg_ne_fR 1 (by decide) _), h1]
  have hBit2 : c₂.data.regs (fR jBit) =
      if decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) then 1 else 0 := by
    simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne_fR 3 (by decide) _).symm, hBit1]
  obtain ⟨c₀, c₃, hLoad0, hEx3, hpc3, hc0pc, hc0t, hc0q, hc0r, hMem3, hOut3, hFits3, hFr3, hq3, htc3, ht3⟩ :=
    loadBoolAtBankCode_exec (spec := trivialSpec) (w := w) (maxTime := maxTime + 1)
      (bankBase := bankBase) (bankSize := bankSz w) (basePC := basePC + 6) (by pm_omega)
      (sysReg_ne_fR 16 (by decide) _).symm (by pm_omega) (by pm_omega) (progAt_probe hLd' hEndLd)
      snap (decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)))
      c₂ rfl h1_2 (by simp [c₂, RAMData.set]) hBit2 (fun u hu => by simp [c₂, RAMData.set, hmem1, hMemSnap u hu])
      (by dsimp [c₂]; pm_omega)
  have hZ3 : c₃.data.regs regZero = 0 :=
    (hFr3 regZero (sysReg_ne (by decide))).trans
      (by simp [c₂, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : (regZero : CReg r_A) ≠ regBank), hZ1])
  have d3 := detNonQuery_of_halt_probe regZero (by pm_omega) hLd' hEndLd
    (isBoundedDetInstr_loadBoolAtBank _ _) ⟨le_rfl, Nat.le_add_right _ _⟩ (by simpa using hpc3) hZ3
    (by dsimp [c₂] at ht3; pm_omega) hEx3
  let c₄ : CCfg r_A := ⟨targetPC, c₃.data, c₃.time + 1, c₃.queries, c₃.touched⟩
  have d4 : DetNonQuery w prog maxTime c₃ c₄ :=
    dnq_jump c₃ (by rw [hpc3]; exact hJmp') (by dsimp [c₂] at ht3; pm_omega)
  refine ⟨c₀, c₄, hLoad0, d1.trans (d2.trans (d3.trans d4)), rfl, hc0pc, hc0t, hc0q, hc0r,
    hMem3, fun addr ha => (hOut3 addr ha).trans (by simp [c₂, RAMData.set, hmem1]),
    fun addr ha => hFits3 addr (by simp [c₂, RAMData.set, hmem1]; exact ha),
    (hFr3 regBank (sysReg_ne (by decide))).trans (by simp [c₂, RAMData.set]),
    fun rg h1 h2 h3 => (hFr3 rg h3).trans (by simp [c₂, RAMData.set, Function.update_of_ne h2, hFr1 rg h1]),
    hq3.trans hq1, ?_, by dsimp [c₄, c₂] at ht3 ⊢; pm_omega⟩
  intro x hx; have hx' := htc3 hx
  simp only [c₂, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
  rcases hx' with hx1 | ⟨hxLo, hxHi⟩
  · exact Or.inl (by simpa [Finset.mem_insert] using htc1 hx1)
  · right; pm_omega

/-- `advHaltSeg` (`A → R₁.finishP`, `≤ 10` steps). -/
theorem advHaltSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap1 : RAMSnapshot P.R₁.r) (c : RAMCfg P.regs) (hpc : c.pc = P.advHaltPC)
    (hSys : FB3ASysInv P c.data)
    (hMem1 : ∀ u < bankSz P.w, c.data.mem (bankSz P.w + u) = snap1.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg P.R₁.r) (c' : RAMCfg P.regs), ramLoad P.w snap1 [b] = some c₀ ∧
      DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.r1FinPC ∧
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
  have hEnd : P.advHaltPC + 10 ≤ P.prog.length := by rw [P.prog_length_eq]; pm_omega
  obtain ⟨c₀, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14, h15⟩ :=
    haltBridge_det_gen G.hw_lo G.pow_eq G.bank_ge_32 (sBit fb3aJ0) ⟨_, rfl⟩ hAHP hEnd (by pm_omega)
      snap1 c hpc hSys.1 hSys.2.1 hMem1 hTime
  exact ⟨c₀, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15⟩

/-- `r1HaltSeg` (`R₁.finishP → R₂.finishP`, `≤ 10` steps, sets `regBank = 2 * bankSz P.w`). -/
theorem r1HaltSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap2 : RAMSnapshot P.R₂.r) (c : RAMCfg P.regs) (hpc : c.pc = P.r1HaltPC)
    (hSys : FB3ASysInv P c.data)
    (hMem2 : ∀ u < bankSz P.w, c.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hTime : c.time + 10 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    ∃ (c₀ : RAMCfg P.R₂.r) (c' : RAMCfg P.regs), ramLoad P.w snap2 [b] = some c₀ ∧
      DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.r2FinPC ∧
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
  have hEnd : P.r1HaltPC + 10 ≤ P.prog.length := by rw [P.prog_length_eq]; pm_omega
  exact haltBridge_det_gen G.hw_lo G.pow_eq G.bank_ge_32 (sBit fb3aJ1) ⟨_, rfl⟩ hR1HP hEnd (by pm_omega)
    snap2 c hpc hSys.1 hSys.2.1 hMem2 hTime

/-- Shared `[.const regBank bankBase] ++ ramLoadAtBankCode ++ [.jump targetPC]` execution
used by both `advQSeg_det` and `fbKindGuard_loadR2_det_gen`. -/
private theorem loadBankAndJump_dnq {w r_A r₀ maxTime basePC bankBase targetPC : ℕ}
    {prog : CProg r_A} (srcPtrR srcLenR : CReg r_A)
    (hw1 : 1 ≤ w) (hPtrNeB : srcPtrR ≠ regBank) (hLenNeB : srcLenR ≠ regBank)
    (hSrcNM : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List (CReg r_A)),
      srcPtrR ≠ x ∧ srcLenR ≠ x)
    (hBankP : ProgAt prog basePC [.const regBank bankBase])
    (hLoadP : ProgAt prog (basePC + 1) (ramLoadAtBankCode srcPtrR srcLenR (basePC + 1)))
    (hJmp : ProgAt prog (basePC + 26) [.jump targetPC])
    (hEndLd : (basePC + 1) + (ramLoadAtBankCode (r_R := rChain) (r_A := r_A) srcPtrR srcLenR (basePC + 1)).length ≤ prog.length)
    (snap : RAMSnapshot r₀) (s : CCfg r_A) (qBits : List Bool)
    (hpc : s.pc = basePC) (hFitBk : Fits w bankBase)
    (hZ : s.data.regs regZero = 0) (h1 : s.data.regs regOne = 1) (hW : s.data.regs regW = w)
    (hUnp : unpackWords w s.data.mem (s.data.regs srcPtrR) (s.data.regs srcLenR) = qBits)
    (hDisj : s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR) ≤ bankBase ∨
      bankBase + (wordsFor w (s.data.regs srcLenR) + 1) ≤ s.data.regs srcPtrR)
    (hFitLen : Fits w (s.data.regs srcLenR))
    (hFitSrc : Fits w (s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR)))
    (hFitDst : Fits w (bankBase + (wordsFor w (s.data.regs srcLenR) + 1)))
    (hFitW1 : Fits w (wordsFor w (s.data.regs srcLenR) + 1))
    (hBkWords : wordsFor w (s.data.regs srcLenR) + 1 ≤ bankSz w)
    (hMemSnap : ∀ u < bankSz w, s.data.mem (bankBase + u) = snap.data.mem u)
    (hTime : s.time + (21 * s.data.regs srcLenR + 7) ≤ maxTime) :
    ∃ (c_load : RAMCfg r₀) (c_end : CCfg r_A), ramLoad w snap qBits = some c_load ∧
      DetNonQuery w prog maxTime s c_end ∧ c_end.pc = targetPC ∧
      c_load.pc = 0 ∧ c_load.time = 0 ∧ c_load.queries = 0 ∧ c_load.data.regs = snap.data.regs ∧
      c_end.data.regs regBank = bankBase ∧
      c_end.data.mem = writeWords s.data.mem bankBase (qBits.length :: packBits w qBits) ∧
      (∀ u < bankSz w, c_end.data.mem (bankBase + u) = c_load.data.mem u) ∧
      c_end.queries = s.queries ∧ c_end.touched ⊆ insert bankBase s.touched ∪
        Finset.Ico (s.data.regs srcPtrR) (s.data.regs srcPtrR + wordsFor w (s.data.regs srcLenR)) ∪
        Finset.Ico (bankBase + 1) (bankBase + 1 + wordsFor w (s.data.regs srcLenR)) ∧
      c_end.time ≤ s.time + (21 * s.data.regs srcLenR + 7) ∧ ∀ rg : CReg r_A,
        rg ∉ ([regSrcB, regOutLen, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_end.data.regs rg = s.data.regs rg := by
  let c_b : CCfg r_A :=
    ⟨basePC + 1, s.data.set regBank bankBase, s.time + 1, s.queries, s.touched⟩
  have dBank : DetNonQuery w prog maxTime s c_b := by
    simpa [c_b, hpc] using dnq_const (w := w) (maxTime := maxTime) s
      (by rw [hpc]; simpa using hBankP 0 (by simp)) hFitBk (by pm_omega)
  have hBReg : ∀ rg : CReg r_A, rg ≠ regBank → c_b.data.regs rg = s.data.regs rg :=
    fun rg hne => Function.update_of_ne hne _ _
  have hPtrB := hBReg srcPtrR hPtrNeB; have hLenB := hBReg srcLenR hLenNeB
  obtain ⟨c_load, c_l, hLoad, dLd, hpcL, h0, h1', h2, h3, hMemL, hMemBk, hqL, htcL, htL, hFrL⟩ :=
    ramLoadAtBankCode_dnq (maxTime := maxTime) (basePC := basePC + 1) (bankBase := bankBase)
      srcPtrR srcLenR hw1 hSrcNM hLoadP hEndLd snap c_b qBits rfl
      ((hBReg regZero (reg_ne_of_val (by fb3a_reg_val))).trans hZ)
      ((hBReg regOne (reg_ne_of_val (by fb3a_reg_val))).trans h1)
      ((hBReg regW (reg_ne_of_val (by fb3a_reg_val))).trans hW) (by simp [c_b, RAMData.set])
      (by rw [hPtrB, hLenB]; exact hUnp) (by rw [hPtrB, hLenB]; exact hDisj)
      (by rw [hLenB]; exact hFitLen) (by rw [hPtrB, hLenB]; exact hFitSrc)
      (by rw [hLenB]; exact hFitDst) (by rw [hLenB]; exact hFitW1)
      (by rw [hLenB]; exact hBkWords) hMemSnap (by rw [hLenB]; dsimp [c_b]; pm_omega)
  let c_end : CCfg r_A := ⟨targetPC, c_l.data, c_l.time + 1, c_l.queries, c_l.touched⟩
  have dJmp : DetNonQuery w prog maxTime c_l c_end :=
    dnq_jump c_l (by rw [hpcL]; simpa [Nat.add_assoc] using hJmp 0 (by simp))
      (by rw [hLenB] at htL; dsimp [c_b] at htL; pm_omega)
  refine ⟨c_load, c_end, hLoad, dBank.trans (dLd.trans dJmp), rfl, h0, h1', h2, h3,
    (hFrL regBank (reg_not_mem_of_val (by fb3a_reg_val))).trans (by simp [c_b, RAMData.set]),
    hMemL, hMemBk, hqL, by rw [hPtrB, hLenB] at htcL; simpa [c_end, c_b] using htcL,
    by rw [hLenB] at htL; dsimp [c_end, c_b] at htL ⊢; pm_omega, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFrL rg (by simp [hrg])).trans (hBReg rg hrg.2.2.1)⟩

private theorem eleven_mul_div_le {w n : ℕ} (hw : 11 ≤ w) : 11 * (n / w) ≤ n := by
  calc 11 * (n / w) = (n / w) * 11 := Nat.mul_comm _ _
    _ ≤ (n / w) * w := by bound_solve
    _ ≤ n := Nat.div_mul_le_self _ _

/-- Shared 5-instruction header + `streamAppendCode` query staging into `fb3aAdvQSlot`
(shared by `FB3AParams.advQSeg` with `dstPtrR = regOutPtr` and `FlatModel1Params.advQSeg`
with `dstPtrR = regStage`, `≤ 21 * len + 7` steps). -/
theorem advQStage_det_gen {w slotWords n_ki r_A basePC maxTime : ℕ} {prog : CProg r_A}
    (dstPtrR : CReg r_A) (hDstCase : dstPtrR = regOutPtr ∨ dstPtrR = regStage)
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w) (hSlotFit : 8 * slotWords ≤ bankSz w)
    (hHdrP : ProgAt prog basePC
      [.copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
       .const dstPtrR (fb3aAdvQSlot w slotWords), .const regSrcB 0])
    (hStrP : ProgAt prog (basePC + 5)
      (streamAppendCode regAPtr regALen dstPtrR regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 5)))
    (hEndStr : (basePC + 5) + (streamAppendCode (r := linkRegs rChain r_A) regAPtr regALen dstPtrR regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 5)).length ≤ prog.length)
    (s : CCfg r_A)
    (hpc : s.pc = basePC) (hSys : Bank3SysInv w n_ki s.data) (hFits : RAMDataFits w s.data)
    (hSrcBank : s.data.regs regAPtr + wordsFor w (s.data.regs regALen) ≤ 2 * bankSz w)
    (hSlotW : wordsFor w (s.data.regs regALen) + 1 ≤ slotWords)
    (hTime : s.time + (21 * s.data.regs regALen + 7) ≤ maxTime) :
    let qBits := unpackWords w s.data.mem (s.data.regs regAPtr) (s.data.regs regALen)
    ∃ c_s : CCfg r_A, DetNonQuery w prog maxTime s c_s ∧ c_s.pc = basePC + 27 ∧
      c_s.data.mem = writeWords s.data.mem (fb3aAdvQSlot w slotWords) (packBits w qBits) ∧
      c_s.queries = s.queries ∧ c_s.data.regs regAdvSaveOut = s.data.regs regAOut ∧
      c_s.data.regs regAdvSaveRet = s.data.regs regRetIdx ∧
      c_s.data.regs regAdvSaveQLen = s.data.regs regALen ∧
      c_s.data.regs dstPtrR = fb3aAdvQSlot w slotWords ∧
      (∀ rg : CReg r_A, rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, dstPtrR, regSrcB,
          regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_s.data.regs rg = s.data.regs rg) ∧
      (∀ a ∈ c_s.touched, a ∈ s.touched ∨ a < 4 * bankSz w) ∧
      c_s.time ≤ s.time + (21 * s.data.regs regALen + 7) := by
  let hdr5 : CProg r_A :=
    [.copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
     .const dstPtrR (fb3aAdvQSlot w slotWords), .const regSrcB 0]
  have hSlotR := fb_slot_adv_range hSlotFit
  have hFitSlot : Fits w (fb3aAdvQSlot w slotWords) :=
    fb_fits_of_le4 hPow (Nat.le_trans (Nat.le_add_right _ _) hSlotR.2)
  let s5 := straightCfgRun hdr5 s
  obtain ⟨d5, hpc5, ht5, hm5, hq5, htc5, hS5Fr'⟩ := straightSeg_pure (maxTime := maxTime) s s5 5
    hHdrP hpc (fb_time_le hTime (by clear * -; omega))
    ⟨trivial, trivial, trivial, hFitSlot, Nat.two_pow_pos w, trivial⟩ rfl rfl
  have hS5Fr : ∀ rg : CReg r_A,
      rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, dstPtrR, regSrcB] : List _) →
      s5.data.regs rg = s.data.regs rg := hS5Fr'
  have hS5Sys : Bank3SysInv w n_ki s5.data :=
    hSys.of_frame hS5Fr (by rcases hDstCase with rfl | rfl <;> exact fb_dec)
  have hS5AP : s5.data.regs regAPtr = s.data.regs regAPtr :=
    hS5Fr _ (reg_not_mem_of_val (by rcases hDstCase with rfl | rfl <;> exact fb_dec))
  have hS5AL : s5.data.regs regALen = s.data.regs regALen :=
    hS5Fr _ (reg_not_mem_of_val (by rcases hDstCase with rfl | rfl <;> exact fb_dec))
  have hS5AO : s5.data.regs regAdvSaveOut = s.data.regs regAOut := by rcases hDstCase with rfl | rfl <;> (dsimp only [s5, hdr5]; fb3a_eval_regs)
  have hS5Ret : s5.data.regs regAdvSaveRet = s.data.regs regRetIdx := by rcases hDstCase with rfl | rfl <;> (dsimp only [s5, hdr5]; fb3a_eval_regs)
  have hS5QL : s5.data.regs regAdvSaveQLen = s.data.regs regALen := by rcases hDstCase with rfl | rfl <;> (dsimp only [s5, hdr5]; fb3a_eval_regs)
  have hS5Dst : s5.data.regs dstPtrR = fb3aAdvQSlot w slotWords := by rcases hDstCase with rfl | rfl <;> (dsimp only [s5, hdr5]; fb3a_eval_regs)
  have hS5SB : s5.data.regs regSrcB = 0 := by rcases hDstCase with rfl | rfl <;> (dsimp only [s5, hdr5]; fb3a_eval_regs)
  have hWLeSlot : wordsFor w (s.data.regs regALen) ≤ slotWords := Nat.le_trans (Nat.le_succ _) hSlotW
  obtain ⟨c_s, dStr, hpcS, hmemS, hqS, htcS, htS, hFrS⟩ :=
    streamAppendCode_dnq (maxTime := maxTime) dstPtrR (by rcases hDstCase with rfl | rfl <;> exact fb_nmem)
      (fb_w_ge1 hwLo) hStrP hEndStr s5 hpc5 hS5Sys.1 hS5Sys.2.1 hS5Sys.2.2.1 hS5SB
      (Or.inl (by rw [hS5AP, hS5AL, hS5Dst]; clear * - hSrcBank hSlotR; omega))
      (by rw [hS5AL]; exact hFits.1 regALen)
      (fb_fits_of_le4 hPow (by rw [hS5AP, hS5AL]; clear * - hSrcBank; omega))
      (fb_fits_of_le4 hPow (by rw [hS5Dst, hS5AL]; clear * - hWLeSlot hSlotR; omega))
      (by rw [hS5AL, ht5]; clear * - hTime; omega)
  refine ⟨c_s, d5.trans dStr, by rw [hpcS],
    by rw [hmemS, hm5, hS5Dst, hS5AP, hS5AL], hqS.trans hq5,
    (fb_fr hFrS).trans hS5AO, (fb_fr hFrS).trans hS5Ret, (fb_fr hFrS).trans hS5QL,
    (hFrS dstPtrR (by rcases hDstCase with rfl | rfl <;> exact fb_nmem)).trans hS5Dst,
    frame_trans_val hS5Fr hFrS (by rcases hDstCase with rfl | rfl <;> exact fb_dec)
      (by rcases hDstCase with rfl | rfl <;> exact fb_dec),
    touched_lt_ico2 (by rw [hS5AP, hS5AL, hS5Dst, htc5] at htcS; exact htcS)
      (fun _ h => Or.inl h) (by clear * - hSrcBank; omega) (by clear * - hWLeSlot hSlotR; omega),
    by rw [hS5AL, ht5] at htS; clear * - htS; omega⟩

/-- `advQSeg` (`A → R₁.handleP`, `56` instructions): aborts on `sFuel1 = 0` (`1` step) or stages
`A`'s query into `fb3aAdvQSlot` and `ramLoad`s Bank 1 (`≤ 42 * len + 16` steps). -/
theorem advQSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap1 : RAMSnapshot P.R₁.r) (c : RAMCfg P.regs) (hpc : c.pc = P.advQPC)
    (hSys : FB3ASysInv P c.data) (hFits : RAMDataFits P.w c.data)
    (hSrcBank : c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ bankSz P.w)
    (hSlotW : wordsFor P.w (c.data.regs regALen) + 1 ≤ P.slotWords)
    (hMem1 : ∀ u < bankSz P.w, c.data.mem (bankSz P.w + u) = snap1.data.mem u)
    (hTime : c.time + (42 * c.data.regs regALen + 16) ≤ maxTime) :
    let qBits := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    if c.data.regs (sFuel1 fb3aJ0) = 0 then
      ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
        c_ab.time = c.time + 1
    else
      ∃ (c₁_load : RAMCfg P.R₁.r) (c' : RAMCfg P.regs), ramLoad P.w snap1 qBits = some c₁_load ∧
        DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.r1HandlePC ∧
        c₁_load.pc = 0 ∧ c₁_load.time = 0 ∧ c₁_load.queries = 0 ∧
        c₁_load.data.regs = snap1.data.regs ∧ FB3ASysInv P c'.data ∧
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
        c'.queries = c.queries ∧ (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c'.time ≤ c.time + (42 * c.data.regs regALen + 16) := by
  have hPC := P.pcEqs; have hwLo := G.hw_lo; have hPow := G.pow_eq; have hSlotFit := G.hSlot_fit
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
  rw [hHdrEq] at hHdrP; obtain ⟨hCapP, hHdr5P⟩ := ProgAt.split_append hHdrP
  have hCap := capDecFall_dnq (w := P.w) (maxTime := maxTime) (sFuel1 fb3aJ0) regZero regOne c hCapP hpc
    hSys.1 hSys.2.1 (fb_fits_sub1 (hFits.1 (sFuel1 fb3aJ0))) (fb_time_le hTime (by clear * -; omega))
  split_ifs with hF0
  · simp only [hF0, ↓reduceIte] at hCap; exact ⟨_, hCap, rfl, rfl, rfl, rfl⟩
  · simp only [hF0, ↓reduceIte] at hCap
    have hSlotR := fb_slot_adv_range hSlotFit
    let s2 : RAMCfg P.regs := ⟨P.advQPC + 2, c.data.set (sFuel1 fb3aJ0) (c.data.regs (sFuel1 fb3aJ0) - 1),
      c.time + 2, c.queries, c.touched⟩
    have hS2Reg : ∀ rg : Fin P.regs, rg ≠ sFuel1 fb3aJ0 → s2.data.regs rg = c.data.regs rg :=
      fun rg hne => Function.update_of_ne hne _ _
    have hS2Sys : FB3ASysInv P s2.data := hSys.set_of_val (sFuel1 fb3aJ0) _ (by fb3a_reg_val)
    have hS2AL : s2.data.regs regALen = c.data.regs regALen := hS2Reg _ fb_ne
    have hS2AP : s2.data.regs regAPtr = c.data.regs regAPtr := hS2Reg _ fb_ne
    obtain ⟨c_s, dStg, hpcS, hMemS, hqS, hCsAO, hCsRet, hCsQL, hCsOP, hFrS, hTcS, htS⟩ :=
      advQStage_det_gen (w := P.w) (slotWords := P.slotWords) (n_ki := P.n_ki) (basePC := P.advQPC + 2)
        (maxTime := maxTime) regOutPtr (Or.inl rfl) hwLo hPow hSlotFit (by simpa [hdrCap] using hHdr5P)
        (by simpa [Nat.add_assoc] using hStrP)
        (by rw [P.prog_length_eq, show (streamAppendCode (r := linkRegs rChain P.r_A) regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (P.advQPC + 2 + 5)).length = 22 from rfl]; clear * - hPC; omega)
        s2 rfl hS2Sys.toBank3 (hCap.preserves_ramDataFits hFits)
        (by rw [hS2AP, hS2AL]; clear * - hSrcBank; omega) (by rw [hS2AL]; exact hSlotW)
        (by rw [hS2AL]; dsimp only [s2]; clear * - hTime; omega)
    let qBits := unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    have hQLen : qBits.length = c.data.regs regALen := unpackWords_length (fb_w_pos hwLo) _ _ _
    have hMemS' : c_s.data.mem = writeWords c.data.mem (fb3aAdvQSlot P.w P.slotWords) (packBits P.w qBits) := by
      rw [hS2AP, hS2AL] at hMemS; exact hMemS
    have hCsQL' : c_s.data.regs regAdvSaveQLen = c.data.regs regALen := hCsQL.trans hS2AL
    have hCsSys : FB3ASysInv P c_s.data := hS2Sys.of_frame hFrS (by fb3a_reg_val)
    have hUnpS : unpackWords P.w c_s.data.mem (fb3aAdvQSlot P.w P.slotWords) (c.data.regs regALen) = qBits := by
      rw [hMemS', ← hQLen]; exact unpackWords_writeWords_packBits (fb_w_pos hwLo) c.data.mem _ qBits
    have hWLeSlot : wordsFor P.w (c.data.regs regALen) ≤ P.slotWords := Nat.le_trans (Nat.le_succ _) hSlotW
    have hW1LeBk : wordsFor P.w (c.data.regs regALen) + 1 ≤ bankSz P.w := by clear * - hSlotW hSlotFit; omega
    obtain ⟨c₁_load, c_end, hLoad1, dLJ, hpcEnd, hc1pc, hc1t, hc1q, hc1r, _, hMemL', hMem1L, hqL, htcL, htL, hFrL⟩ :=
      loadBankAndJump_dnq (maxTime := maxTime) (basePC := P.advQPC + 29) (bankBase := bankSz P.w)
        (targetPC := P.r1HandlePC) regOutPtr regAdvSaveQLen (fb_w_ge1 hwLo) fb_ne fb_ne
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨fb_ne, fb_ne⟩)
        (by simpa [Nat.add_assoc] using hBankP) (by simpa [Nat.add_assoc] using hLoadP)
        (by simpa [Nat.add_assoc] using hJmp)
        (by rw [P.prog_length_eq, show (ramLoadAtBankCode (r_R := rChain) (r_A := P.r_A) regOutPtr regAdvSaveQLen (P.advQPC + 29 + 1)).length = 25 from rfl]; clear * - hPC; omega)
        snap1 c_s qBits (by rw [hpcS]) (fb_fits_of_le4 hPow (by clear * -; omega)) hCsSys.1 hCsSys.2.1 hCsSys.2.2.1
        (by rw [hCsOP, hCsQL']; exact hUnpS)
        (Or.inr (by rw [hCsOP, hCsQL']; clear * - hSlotR hW1LeBk; omega))
        (by rw [hCsQL']; exact hFits.1 regALen)
        (fb_fits_of_le4 hPow (by rw [hCsOP, hCsQL']; clear * - hWLeSlot hSlotR; omega))
        (fb_fits_of_le4 hPow (by rw [hCsQL']; clear * - hW1LeBk; omega))
        (fb_fits_of_le4 hPow (by rw [hCsQL']; clear * - hW1LeBk; omega))
        (by rw [hCsQL']; exact hW1LeBk)
        (fun u hu => by rw [hMemS', writeWords_out _ _ _ _ (Or.inl (by clear * - hu hSlotR; omega))]; exact hMem1 u hu)
        (by rw [hCsQL']; rw [hS2AL] at htS; dsimp only [s2] at htS; clear * - htS hTime; omega)
    have dAll := hCap.trans (dStg.trans dLJ)
    refine ⟨c₁_load, c_end, hLoad1, dAll, hpcEnd, hc1pc, hc1t, hc1q, hc1r,
      hCsSys.of_frame hFrL (by fb3a_reg_val), dAll.preserves_ramDataFits hFits,
      (fb_fr hFrL).trans ((fb_fr hFrS).trans set_regs_eq),
      (fb_fr hFrL).trans (hCsAO.trans (hS2Reg _ fb_ne)),
      (fb_fr hFrL).trans (hCsRet.trans (hS2Reg _ fb_ne)), (fb_fr hFrL).trans hCsQL',
      ?_, hMem1L, ?_, ?_,
      frame_mono_val (frame_append (frame_append (frame_single hS2Reg) hFrS) hFrL) fb_dec,
      hqL.trans hqS,
      touched_lt_insert_ico2 (by rw [hCsOP, hCsQL'] at htcL; exact htcL) hTcS
        (by have hBk := G.bank_ge_32; clear * - hBk; omega)
        (by clear * - hWLeSlot hSlotR; omega) (by clear * - hW1LeBk; omega),
      by rw [hCsQL'] at htL; rw [hS2AL] at htS; dsimp only [s2] at htS; clear * - htL htS; omega⟩
    · rw [hMemL']
      refine (unpackWords_congr (mem₁ := _) (mem₂ := c_s.data.mem) P.w (fb3aAdvQSlot P.w P.slotWords)
        (c.data.regs regALen) fun j _ => ?_).trans hUnpS
      apply writeWords_out; right; rw [List.length_cons, packBits_length (fb_w_pos hwLo), hQLen]
      clear * - hW1LeBk hSlotR; omega
    · intro addr ha
      rw [hMemL', writeWords_out _ _ _ _ (Or.inl ha), hMemS',
        writeWords_out _ _ _ _ (Or.inl (by clear * - ha hSlotR; omega))]
    · intro u hu
      rw [hMemL', writeWords_out _ _ _ _ (Or.inr (by rw [List.length_cons, packBits_length (fb_w_pos hwLo), hQLen]; clear * - hW1LeBk; omega)),
        hMemS', writeWords_out _ _ _ _ (Or.inl (by clear * - hu hSlotR; omega))]

/-- Shared `concatPackToACode ++ [.copy regRetIdx regAdvSaveRet, .jump advDispPC]` tail for
`advQRetSeg` (`FB3AParams` and `FlatModel1Params`, `≤ 21 * (qLen + outLen) + 7` steps). -/
theorem concatPackToA_advRet_tail_gen {w slotWords n_ki r_A catPC advDispPC maxTime : ℕ}
    {prog : CProg r_A}
    (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w) (hSlotFit : 8 * slotWords ≤ bankSz w)
    (hBkGe : 32 ≤ bankSz w) (hCatP : ProgAt prog catPC (concatPackToACode catPC))
    (hTail : ProgAt prog (catPC + (concatPackToACode (r_R := rChain) (r_A := r_A) catPC).length)
      [.copy regRetIdx regAdvSaveRet, .jump advDispPC])
    (hEndCat : catPC + (concatPackToACode (r_R := rChain) (r_A := r_A) catPC).length ≤ prog.length)
    (s : CCfg r_A) (qBits : List Bool)
    (qLen outLen : ℕ)
    (hpc : s.pc = catPC) (hSys : Bank3SysInv w n_ki s.data) (hFits : RAMDataFits w s.data)
    (hSt : s.data.regs regStage = fb3aAdvQSlot w slotWords)
    (hAL : s.data.regs regALen = qLen)
    (hOL : s.data.regs regOutLen = outLen)
    (hQBits : unpackWords w s.data.mem (fb3aAdvQSlot w slotWords) qLen = qBits)
    (hOutLt3 : s.data.regs regOutPtr + wordsFor w outLen ≤ 3 * bankSz w)
    (hDstLeOut : s.data.regs regAOut + wordsFor w (qLen + outLen) ≤ s.data.regs regOutPtr)
    (hSlotW : wordsFor w qLen ≤ slotWords)
    (hFitTot : Fits w (qLen + outLen))
    (hTime : s.time + (21 * (qLen + outLen) + 7) ≤ maxTime) :
    let outBits := unpackWords w s.data.mem (s.data.regs regOutPtr) outLen
    ∃ c' : CCfg r_A, DetNonQuery w prog maxTime s c' ∧ c'.pc = advDispPC ∧
      Bank3SysInv w n_ki c'.data ∧ RAMDataFits w c'.data ∧
      c'.data.regs regRetIdx = s.data.regs regAdvSaveRet ∧
      c'.data.regs regSrcB = (qBits ++ outBits).length ∧
      c'.data.mem = writeWords s.data.mem (s.data.regs regAOut) (packBits w (qBits ++ outBits)) ∧
      (∀ rg : CReg r_A,
        rg ∉ ([regRetIdx, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = s.data.regs rg) ∧
      c'.queries = s.queries ∧ (∀ a ∈ c'.touched, a ∈ s.touched ∨ a < 4 * bankSz w) ∧
      c'.time ≤ s.time + (21 * (qLen + outLen) + 7) := by
  have _ := hBkGe
  have hSlotR := fb_slot_adv_range hSlotFit
  have hQLe : wordsFor w qLen ≤ wordsFor w (qLen + outLen) := wordsFor_mono w (Nat.le_add_right _ _)
  obtain ⟨c_c, dCat, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩ :=
    concatPackToACode_dnq (maxTime := maxTime) (fb_w_ge1 hwLo) hCatP hEndCat s hpc
      hSys.1 hSys.2.1 hSys.2.2.1
      (Or.inr (by rw [hSt, hAL]; clear * - hDstLeOut hOutLt3 hSlotR hQLe; omega))
      (Or.inr (by rw [hAL, hOL]; exact hDstLeOut))
      (by rw [hAL]; exact fb_fits_of_le (Nat.le_add_right _ _) hFitTot)
      (fb_fits_of_le4 hPow (by rw [hSt, hAL]; clear * - hSlotW hSlotR; omega))
      (by rw [hOL]; exact fb_fits_of_le (Nat.le_add_left _ _) hFitTot)
      (fb_fits_of_le4 hPow (by rw [hOL]; clear * - hOutLt3; omega))
      (by rw [hAL, hOL]; exact hFitTot)
      (fb_fits_of_le4 hPow (by rw [hAL, hOL]; clear * - hDstLeOut hOutLt3; omega))
      (by rw [hAL, hOL]; clear * - hTime; omega)
  have hRetVal : c_c.data.regs regAdvSaveRet = s.data.regs regAdvSaveRet := fb_fr hFrC
  have dTail := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.copy regRetIdx regAdvSaveRet] c_c
    (by simpa [Nat.add_assoc] using hTail) hpcC
    (by rw [hAL, hOL] at htC; dsimp only [List.length_cons, List.length_nil]; clear * - htC hTime; omega) ⟨trivial, trivial⟩
  have dAll := dCat.trans dTail
  have hQUnp : unpackWords w s.data.mem (s.data.regs regStage) (s.data.regs regALen) = qBits := by
    rw [hSt, hAL]; exact hQBits
  have hOUnp : unpackWords w s.data.mem (s.data.regs regOutPtr) (s.data.regs regOutLen) =
      unpackWords w s.data.mem (s.data.regs regOutPtr) outLen := by rw [hOL]
  refine ⟨_, dAll, rfl,
    (hSys.of_frame hFrC (by fb3a_reg_val)).set_of_val regRetIdx _ (by fb3a_reg_val),
    dAll.preserves_ramDataFits hFits,
    set_regs_eq.trans hRetVal,
    (set_regs_ne (fb_ne : (regSrcB : CReg r_A) ≠ regRetIdx)).trans (by rw [hSBc, hQUnp, hOUnp]),
    by dsimp only [straightCfgRun, straightCfgStep, RAMData.set]; rw [hmemC, hQUnp, hOUnp],
    frame_trans_val hFrC (frame_set regRetIdx _) fb_dec fb_dec,
    hqC, touched_lt_ico3 (by rw [hSt, hAL, hOL] at htcC; exact htcC) (fun _ h => Or.inl h)
      (by clear * - hSlotW hSlotR; omega) (by clear * - hOutLt3; omega) (by clear * - hDstLeOut hOutLt3; omega),
    by rw [hAL, hOL] at htC; dsimp only [straightCfgRun, straightCfgStep]; clear * - htC; omega⟩

/-- `advQRetSeg` (`R₁.handleP → A`, `54` instructions): aborts on `outLen > nAns0` (`2` steps) or
concatenates `qBits ++ outBits` into `regAdvSaveOut` in Bank 0 and jumps to `advDispPC`
(`≤ 21 * (qLen + outLen) + 14` steps). -/
theorem advQRetSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c : RAMCfg P.regs) (qBits : List Bool) (hpc : c.pc = P.advQRetPC)
    (hSys : FB3ASysInv P c.data) (hFits : RAMDataFits P.w c.data)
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
      ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧
        c_ab.time = c.time + 2
    else
      ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.advDispPC ∧
        FB3ASysInv P c'.data ∧ RAMDataFits P.w c'.data ∧
        c'.data.regs regRetIdx = c.data.regs regAdvSaveRet ∧
        c'.data.regs regSrcB = (qBits ++ outBits).length ∧
        c'.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut) (packBits P.w (qBits ++ outBits)) ∧
        (∀ rg : Fin P.regs,
          rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
            regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg) ∧
        c'.queries = c.queries ∧ (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c'.time ≤ c.time + (21 * (c.data.regs regAdvSaveQLen + c.data.regs regALen) + 14) := by
  have hPC := P.pcEqs; have hwLo := G.hw_lo; have hPow := G.pow_eq; have hSlotFit := G.hSlot_fit; have hBkGe := G.bank_ge_32
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hRetP, _⟩ := P.prog_segments
  unfold FB3AParams.advQRetSeg at hRetP
  obtain ⟨hP1, hTail⟩ := ProgAt.split_append hRetP
  obtain ⟨hHdrP, hCatP⟩ := ProgAt.split_append hP1
  have hFitMin : Fits P.w (min P.nAns0 (2 ^ P.w - 1)) := fb_fits_min P.w P.nAns0
  let s1 : RAMCfg P.regs := ⟨P.advQRetPC + 1, c.data.set regTmp1 (min P.nAns0 (2 ^ P.w - 1)), c.time + 1, c.queries, c.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by
    simpa [s1, hpc] using dnq_const c (by rw [hpc]; simpa using hHdrP 0 (Nat.zero_lt_succ _)) hFitMin
      (fb_time_le hTime (by clear * -; omega))
  have hSys1 : FB3ASysInv P s1.data := hSys.set_of_val regTmp1 _ (by fb3a_reg_val)
  have hAL1 : s1.data.regs regALen = c.data.regs regALen := set_regs_ne fb_ne
  split_ifs with hGt
  · have d1 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s1 (by simpa using hHdrP 1 fb_dec)
      (by rw [hAL1]; dsimp only [s1]; rw [set_regs_eq]; exact hGt) (by dsimp only [s1]; clear * - hTime; omega)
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
    have hSlotR := fb_slot_adv_range hSlotFit
    have hFitSlot : Fits P.w (fb3aAdvQSlot P.w P.slotWords) :=
      fb_fits_of_le4 hPow (Nat.le_trans (Nat.le_add_right _ _) hSlotR.2)
    have hOK6 : straightRunOK P.w hdr6 s1 :=
      ⟨by dsimp only [straightStepOK]; rw [hAL1]; dsimp only [s1]; rw [set_regs_eq]; exact hGt, trivial, trivial, hFitSlot, trivial, trivial, trivial⟩
    let s7 := straightCfgRun hdr6 s1
    obtain ⟨d6, hpc7, ht7, hm7, hq7, htc7, hS7Fr'⟩ := straightSeg_pure (maxTime := maxTime) s1 s7 6
      (by simpa using hHdr6P) rfl (by dsimp only [s1]; clear * - hTime; omega) hOK6 rfl rfl
    dsimp only [s1, RAMData.set] at hpc7 ht7 hm7 hq7 htc7
    have dHdr := d0.trans d6
    have hS7Fr : ∀ rg : Fin P.regs,
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regTmp1] : List _) →
        s7.data.regs rg = c.data.regs rg :=
      frame_trans_val (frame_set regTmp1 _) hS7Fr' fb_dec fb_dec
    have hS7Sys : FB3ASysInv P s7.data := hSys.of_frame hS7Fr (by fb3a_reg_val)
    have hS7St : s7.data.regs regStage = fb3aAdvQSlot P.w P.slotWords := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7AL : s7.data.regs regALen = c.data.regs regAdvSaveQLen := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7AO : s7.data.regs regAOut = c.data.regs regAdvSaveOut := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7OP : s7.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    have hS7OL : s7.data.regs regOutLen = c.data.regs regALen := by dsimp only [s7, s1, hdr6]; fb3a_eval_regs
    obtain ⟨c', dTail, hpc', hB3', hFits', hRet', hSB', hMem', hFr', hq', htc', ht'⟩ :=
      concatPackToA_advRet_tail_gen (w := P.w) (slotWords := P.slotWords) (n_ki := P.n_ki)
        (catPC := P.advQRetPC + 7) (advDispPC := P.advDispPC) (maxTime := maxTime)
        hwLo hPow hSlotFit hBkGe (by simpa using hCatP) (by simpa [Nat.add_assoc] using hTail)
        (by rw [P.prog_length_eq, show (concatPackToACode (r_R := rChain) (r_A := P.r_A) (P.advQRetPC + 7)).length = 45 from rfl]; clear * - hPC; omega)
        s7 qBits (c.data.regs regAdvSaveQLen) (c.data.regs regALen)
        hpc7 hS7Sys.toBank3 (dHdr.preserves_ramDataFits hFits) hS7St hS7AL hS7OL
        (by rw [hm7]; exact hQBits) (by rw [hS7OP]; clear * - hOutBank; omega)
        (by rw [hS7AO, hS7OP]; exact Nat.le_trans hDstBank hOutBank.1)
        hSlotW hFitTot (by clear * - ht7 hTime; omega)
    have hAllFr : ∀ rg : Fin P.regs,
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
          regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg :=
      frame_trans_val hS7Fr hFr' fb_dec fb_dec
    refine ⟨c', dHdr.trans dTail, hpc',
      hB3'.toFB3A ((fb_fr hAllFr).trans hSys.2.2.2.2.1),
      hFits', hRet'.trans (fb_fr hS7Fr),
      by rw [hm7, hS7OP] at hSB'; exact hSB', by rw [hm7, hS7AO, hS7OP] at hMem'; exact hMem',
      hAllFr, hq'.trans hq7, by rw [htc7] at htc'; exact htc', by clear * - ht' ht7; omega⟩

/-- Shared `fbKindGuardCode ++ [.const regBank (2 * bankSz w)] ++ ramLoadAtBankCode ++ [.jump r2HandlePC]`
tail for `r1GameQSeg` (`FB3AParams`) and `advQSeg` (`FlatModel1Params`, `≤ 21 * len + 17` steps). -/
theorem fbKindGuard_loadR2_det_gen {S : Setup} {ℓ : ℕ}
    {w slotWords n_ki r_A r₂ abortPC kgPC r2HandlePC slotAddr maxTime : ℕ} {prog : CProg r_A}
    (lenReg : CReg r_A) (hwLo : 64 ≤ w) (hPow : 16 * bankSz w = 2 ^ w) (hBkGe : 32 ≤ bankSz w)
    (hSlotRange : 3 * bankSz w ≤ slotAddr ∧ slotAddr + slotWords ≤ 4 * bankSz w)
    (hLenNotMut : lenReg ∉ ([fbBhTot, fbKindCnt0, fbKindCnt1, regBank, regSrcB, regOutLen,
      regCur, regTmp1, regTmp2, regTmp3] : List _))
    (hKgP : ProgAt prog kgPC (fbKindGuardCode abortPC kgPC))
    (hBankP : ProgAt prog (kgPC + 12) [.const regBank (2 * bankSz w)])
    (hLoadP : ProgAt prog (kgPC + 13) (ramLoadAtBankCode regStage lenReg (kgPC + 13)))
    (hJmp : ProgAt prog (kgPC + 38) [.jump r2HandlePC])
    (hEndLd : (kgPC + 13) + (ramLoadAtBankCode (r_R := rChain) (r_A := r_A)
      regStage lenReg (kgPC + 13)).length ≤ prog.length)
    (snap2 : RAMSnapshot r₂) (l : CCfg r_A) (gq : (BhGA S ℓ).Domain)
    (hpc : l.pc = kgPC) (hSys : Bank3SysInv w n_ki l.data) (hFits : RAMDataFits w l.data)
    (hSt : l.data.regs regStage = slotAddr)
    (hQL : l.data.regs lenReg = (BitCodec.encode gq).length)
    (hUnp : unpackWords w l.data.mem slotAddr (BitCodec.encode gq).length = BitCodec.encode gq)
    (hSlotW : wordsFor w (BitCodec.encode gq).length + 1 ≤ slotWords)
    (hMem2 : ∀ u < bankSz w, l.data.mem (2 * bankSz w + u) = snap2.data.mem u)
    (hTime : l.time + (21 * (BitCodec.encode gq).length + 17) ≤ maxTime) :
    match stepBhCounts (l.data.regs fbBhTot) (l.data.regs fbKindCnt0) (l.data.regs fbKindCnt1) gq with
    | none =>
        ∃ c_ab : CCfg r_A, DetNonQuery w prog maxTime l c_ab ∧
          c_ab.pc = abortPC ∧ Bank3SysInv w n_ki c_ab.data ∧
          (∀ rg : CReg r_A, rg ∉ ([fbBhTot, regCur, regTmp1, regTmp3] : List _) →
            c_ab.data.regs rg = l.data.regs rg) ∧
          (∀ a ∈ c_ab.touched, a ∈ l.touched ∨ a < 4 * bankSz w) ∧ c_ab.time ≤ l.time + 10
    | some (fuel', c0', c1') =>
        ∃ (c₂_load : RAMCfg r₂) (c' : CCfg r_A),
          ramLoad w snap2 (BitCodec.encode gq) = some c₂_load ∧
          DetNonQuery w prog maxTime l c' ∧ c'.pc = r2HandlePC ∧
          c₂_load.pc = 0 ∧ c₂_load.time = 0 ∧ c₂_load.queries = 0 ∧
          c₂_load.data.regs = snap2.data.regs ∧
          Bank3SysInv w n_ki c'.data ∧ RAMDataFits w c'.data ∧
          c'.data.regs regBank = 2 * bankSz w ∧
          c'.data.regs fbBhTot = fuel' ∧ c'.data.regs fbKindCnt0 = c0' ∧ c'.data.regs fbKindCnt1 = c1' ∧
          c'.data.mem =
            writeWords l.data.mem (2 * bankSz w) ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)) ∧
          (∀ u < bankSz w, c'.data.mem (2 * bankSz w + u) = c₂_load.data.mem u) ∧
          (∀ rg : CReg r_A, rg ∉ ([fbBhTot, fbKindCnt0, fbKindCnt1, regBank, regSrcB, regOutLen,
              regCur, regTmp1, regTmp2, regTmp3] : List _) →
            c'.data.regs rg = l.data.regs rg) ∧
          c'.queries = l.queries ∧ (∀ a ∈ c'.touched, a ∈ l.touched ∨ a < 4 * bankSz w) ∧
          c'.time ≤ l.time + (21 * (BitCodec.encode gq).length + 17) := by
  let kgTot : CProg r_A := [.branch (.eq fbBhTot regZero) abortPC, .bin .sub fbBhTot fbBhTot regOne]
  let kgMask : CProg r_A :=
    [.load regCur regStage, .const regTmp3 4095, .bin .and regTmp1 regCur regTmp3, .const regTmp3 860]
  let kgC0 : CProg r_A := [.branch (.eq fbKindCnt0 regZero) abortPC, .bin .sub fbKindCnt0 fbKindCnt0 regOne, .jump (kgPC + 12)]
  let kgC1 : CProg r_A := [.branch (.eq fbKindCnt1 regZero) abortPC, .bin .sub fbKindCnt1 fbKindCnt1 regOne]
  have hKgP' : ProgAt prog kgPC
      (kgTot ++ (kgMask ++ ([.branch (.eq regTmp1 regTmp3) (kgPC + 10)] ++ (kgC0 ++ kgC1)))) := by
    simpa [kgTot, kgMask, kgC0, kgC1, fbKindGuardCode, Nat.add_assoc] using hKgP
  obtain ⟨hKgTot, hKgR1⟩ := ProgAt.split_append hKgP'
  obtain ⟨hKgMask, hKgR2⟩ := ProgAt.split_append hKgR1
  obtain ⟨hKgBr, hKgR3⟩ := ProgAt.split_append hKgR2
  obtain ⟨hKgC0, hKgC1⟩ := ProgAt.split_append hKgR3
  have hCapTot := capDecFall_dnq (w := w) (maxTime := maxTime) fbBhTot regZero regOne l hKgTot hpc
    hSys.1 hSys.2.1 (fb_fits_sub1 (hFits.1 fbBhTot)) (fb_time_le hTime (by clear * -; omega))
  by_cases hFuel0 : l.data.regs fbBhTot = 0
  · simp only [stepBhCounts, hFuel0, ↓reduceIte] at hCapTot ⊢
    exact ⟨_, hCapTot, rfl, hSys, fun _ _ => rfl, fun a ha => Or.inl ha, by dsimp only; clear * -; omega⟩
  · simp only [hFuel0, ↓reduceIte] at hCapTot
    let g2 : CCfg r_A :=
      ⟨kgPC + 2, l.data.set fbBhTot (l.data.regs fbBhTot - 1), l.time + 2, l.queries, l.touched⟩
    have hFit4095 : Fits w 4095 := by
      unfold Fits
      exact Nat.lt_of_lt_of_le (by decide : 4095 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hwLo))
    have hFit860 : Fits w 860 := fb_fits_of_le (by decide) hFit4095
    let w0 := l.data.mem slotAddr
    have hStG2 : g2.data.regs regStage = slotAddr := (set_regs_ne fb_ne).trans hSt
    have hOKMask : straightRunOK w kgMask g2 := by
      simp only [kgMask, straightRunOK, straightStepOK]; fb3a_eval_regs
      exact ⟨trivial, hFit4095, fb_fits_of_le (Nat.and_le_right (n := g2.data.mem (g2.data.regs regStage)) (m := 4095)) hFit4095, hFit860, trivial⟩
    let g6 := straightCfgRun kgMask g2
    obtain ⟨dMask, hpcG6, htG6', hmG6, hqG6, hG6Fr'⟩ := straightSeg_noStore (maxTime := maxTime) g2 g6 4
      (by simpa [kgTot] using hKgMask) rfl (by dsimp only [g2]; clear * - hTime; omega) hOKMask rfl rfl
    have dPre6 : DetNonQuery w prog maxTime l g6 := hCapTot.trans dMask
    have htG6 : g6.time = l.time + 6 := by dsimp only [g2] at htG6'; clear * - htG6'; omega
    have hG6Tc : ∀ a ∈ g6.touched, a ∈ l.touched ∨ a < 4 * bankSz w := fun a ha => by
      simp only [g6, kgMask, straightCfgRun, straightCfgStep, Finset.mem_insert] at ha
      rw [hStG2] at ha; rcases ha with rfl | ha'
      · exact Or.inr (by clear * - hSlotRange hSlotW; omega)
      · exact Or.inl ha'
    have hG6Fr : ∀ rg : CReg r_A,
        rg ∉ ([fbBhTot, regCur, regTmp1, regTmp3] : List _) → g6.data.regs rg = l.data.regs rg :=
      frame_trans_val (frame_set fbBhTot _) hG6Fr' fb_dec fb_dec
    have hG6Tot : g6.data.regs fbBhTot = l.data.regs fbBhTot - 1 := by dsimp only [g6, g2, kgMask]; fb3a_eval_regs
    have hG6Mask : g6.data.regs regTmp1 = w0 &&& 4095 ∧ g6.data.regs regTmp3 = 860 := by
      refine ⟨?_, ?_⟩
      · dsimp only [g6, kgMask]; fb3a_eval_regs; rw [hStG2]; rfl
      · dsimp only [g6, kgMask]; fb3a_eval_regs
    have hSysG6 : Bank3SysInv w n_ki g6.data := hSys.of_frame hG6Fr (by fb3a_reg_val)
    have hMaskIff : w0 &&& 4095 = 860 ↔ bhQueryKind gq = 1 := bhQueryKind_mask_iff (Nat.le_trans (by decide) hwLo) gq hUnp
    -- Execute kind branch (`kgPC + 6 .. kgPC + 12`): either aborts or decrements `fbKindCnt{0,1}`.
    have hKindBranch :
        match stepBhCounts (l.data.regs fbBhTot) (l.data.regs fbKindCnt0) (l.data.regs fbKindCnt1) gq with
        | none =>
            ∃ c_ab : CCfg r_A,
              DetNonQuery w prog maxTime l c_ab ∧ c_ab.pc = abortPC ∧ Bank3SysInv w n_ki c_ab.data ∧
              (∀ rg : CReg r_A, rg ∉ ([fbBhTot, regCur, regTmp1, regTmp3] : List _) →
                c_ab.data.regs rg = l.data.regs rg) ∧
              (∀ a ∈ c_ab.touched, a ∈ l.touched ∨ a < 4 * bankSz w) ∧ c_ab.time ≤ l.time + 10
        | some (fuel', c0', c1') =>
            fuel' = l.data.regs fbBhTot - 1 ∧ ∃ c_k : CCfg r_A,
              DetNonQuery w prog maxTime g6 c_k ∧ c_k.pc = kgPC + 12 ∧ c_k.data.mem = l.data.mem ∧
              c_k.queries = l.queries ∧ c_k.touched = g6.touched ∧ c_k.time ≤ g6.time + 4 ∧
              c_k.data.regs fbKindCnt0 = c0' ∧ c_k.data.regs fbKindCnt1 = c1' ∧
              ∀ rg : CReg r_A, rg ≠ fbKindCnt0 → rg ≠ fbKindCnt1 → c_k.data.regs rg = g6.data.regs rg := by
      by_cases hk1 : bhQueryKind gq = 1
      · let g10 : CCfg r_A := ⟨kgPC + 10, g6.data, g6.time + 1, g6.queries, g6.touched⟩
        have dk6 : DetNonQuery w prog maxTime g6 g10 :=
          dnq_branch_eq_true g6 (by rw [hpcG6]; simpa [kgTot, kgMask, Nat.add_assoc] using hKgBr 0 (Nat.zero_lt_succ _))
            (by rw [hG6Mask.1, hG6Mask.2, hMaskIff.2 hk1]) (by clear * - htG6 hTime; omega)
        have hC1 : g10.data.regs fbKindCnt1 = l.data.regs fbKindCnt1 := fb_fr hG6Fr
        have hCap1 := capDecFall_dnq (w := w) (maxTime := maxTime) fbKindCnt1 regZero regOne g10
          (by simpa [kgTot, kgMask, kgC0, Nat.add_assoc] using hKgC1) rfl hSysG6.1 hSysG6.2.1
          (by rw [hC1]; exact fb_fits_sub1 (hFits.1 fbKindCnt1)) (by dsimp only [g10]; clear * - htG6 hTime; omega)
        rw [hC1] at hCap1; by_cases hc1_0 : l.data.regs fbKindCnt1 = 0
        · simp only [stepBhCounts, hFuel0, hk1, hc1_0, ↓reduceIte] at hCap1 ⊢
          exact ⟨_, dPre6.trans (dk6.trans hCap1), rfl, hSysG6, hG6Fr, hG6Tc, by dsimp only [g10]; clear * - htG6; omega⟩
        · simp only [stepBhCounts, hFuel0, hk1, hc1_0, ↓reduceIte] at hCap1 ⊢
          exact ⟨trivial, _, dk6.trans hCap1, rfl, hmG6, hqG6, rfl, by dsimp only [g10]; clear * -; omega,
            (set_regs_ne (fb_ne : (fbKindCnt0 : CReg r_A) ≠ fbKindCnt1)).trans (fb_fr hG6Fr),
            set_regs_eq, fun _ _ h1 => set_regs_ne h1⟩
      · let g7 : CCfg r_A := ⟨kgPC + 7, g6.data, g6.time + 1, g6.queries, g6.touched⟩
        have dk6 : DetNonQuery w prog maxTime g6 g7 := by
          simpa [g7, hpcG6, show kgPC + 6 + 1 = kgPC + 7 from rfl] using
            dnq_branch_eq_false (w := w) (maxTime := maxTime) g6
              (by rw [hpcG6]; simpa [kgTot, kgMask, Nat.add_assoc] using hKgBr 0 (Nat.zero_lt_succ _))
              (by rw [hG6Mask.1, hG6Mask.2]; exact fun h => hk1 (hMaskIff.1 h)) (by clear * - htG6 hTime; omega)
        have hC0 : g7.data.regs fbKindCnt0 = l.data.regs fbKindCnt0 := fb_fr hG6Fr
        have hCap0 := capDecJump_dnq (w := w) (maxTime := maxTime) fbKindCnt0 regZero regOne g7
          (by simpa [kgTot, kgMask, kgC0, Nat.add_assoc] using hKgC0) rfl hSysG6.1 hSysG6.2.1
          (by rw [hC0]; exact fb_fits_sub1 (hFits.1 fbKindCnt0)) (by dsimp only [g7]; clear * - htG6 hTime; omega)
        rw [hC0] at hCap0; by_cases hc0_0 : l.data.regs fbKindCnt0 = 0
        · simp only [stepBhCounts, hFuel0, hk1, hc0_0, ↓reduceIte] at hCap0 ⊢
          exact ⟨_, dPre6.trans (dk6.trans hCap0), rfl, hSysG6, hG6Fr, hG6Tc, by dsimp only [g7]; clear * - htG6; omega⟩
        · simp only [stepBhCounts, hFuel0, hk1, hc0_0, ↓reduceIte] at hCap0 ⊢
          exact ⟨trivial, _, dk6.trans hCap0, rfl, hmG6, hqG6, rfl, by dsimp only [g7]; clear * -; omega,
            set_regs_eq,
            (set_regs_ne (fb_ne : (fbKindCnt1 : CReg r_A) ≠ fbKindCnt0)).trans (fb_fr hG6Fr),
            fun _ h0 _ => set_regs_ne h0⟩
    cases hStBh : stepBhCounts (l.data.regs fbBhTot) (l.data.regs fbKindCnt0) (l.data.regs fbKindCnt1) gq with
    | none => rw [hStBh] at hKindBranch; exact hKindBranch
    | some fc =>
        rcases fc with ⟨fuel', c0', c1'⟩; rw [hStBh] at hKindBranch
        obtain ⟨rfl, c_k, dKg, hpcK, hmemK, hqK, htcK, htK, hc0K, hc1K, hFrK⟩ := hKindBranch
        have dToK := dPre6.trans dKg
        have hSysK : Bank3SysInv w n_ki c_k.data :=
          hSysG6.of_frame (frame_pair hFrK) (by fb3a_reg_val)
        have hStK : c_k.data.regs regStage = slotAddr :=
          (hFrK regStage fb_ne fb_ne).trans ((fb_fr hG6Fr).trans hSt)
        have hLenNM : lenReg ≠ fbBhTot ∧ lenReg ≠ fbKindCnt0 ∧ lenReg ≠ fbKindCnt1 ∧ lenReg ≠ regBank ∧
            lenReg ≠ regSrcB ∧ lenReg ≠ regOutLen ∧ lenReg ≠ regCur ∧ lenReg ≠ regTmp1 ∧
            lenReg ≠ regTmp2 ∧ lenReg ≠ regTmp3 := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hLenNotMut
        have hQLK : c_k.data.regs lenReg = (BitCodec.encode gq).length :=
          (hFrK lenReg hLenNM.2.1 hLenNM.2.2.1).trans
            ((hG6Fr lenReg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hLenNM.1, hLenNM.2.2.2.2.2.2.1, hLenNM.2.2.2.2.2.2.2.1, hLenNM.2.2.2.2.2.2.2.2.2⟩)).trans hQL)
        have hFitLen : Fits w (BitCodec.encode gq).length := by rw [← hQL]; exact hFits.1 lenReg
        have hW1LeBk : wordsFor w (BitCodec.encode gq).length + 1 ≤ bankSz w := by clear * - hSlotW hSlotRange; omega
        have hSlotEnd : slotAddr + wordsFor w (BitCodec.encode gq).length ≤ 4 * bankSz w := by clear * - hSlotW hSlotRange; omega
        obtain ⟨c₂_load, c_end, hLoad2, dLJ, hpcEnd, hc2pc, hc2t, hc2q, hc2r, hBkEnd, hMemL0, hMem2', hqL, htcL, htL, hFrL⟩ :=
          loadBankAndJump_dnq (maxTime := maxTime) (basePC := kgPC + 12) (bankBase := 2 * bankSz w)
            (targetPC := r2HandlePC) regStage lenReg (fb_w_ge1 hwLo) fb_ne hLenNM.2.2.2.1
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.1⟩
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.2.1⟩
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.2.2.1⟩
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.2.2.2.1⟩
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.2.2.2.2.1⟩
                            · exact ⟨fb_ne, hLenNM.2.2.2.2.2.2.2.2.2⟩)
            hBankP hLoadP hJmp hEndLd snap2 c_k (BitCodec.encode gq) hpcK (fb_fits_of_le4 hPow (by clear * -; omega))
            hSysK.1 hSysK.2.1 hSysK.2.2.1 (by rw [hStK, hQLK, hmemK]; exact hUnp)
            (Or.inr (by rw [hStK, hQLK]; clear * - hSlotRange hW1LeBk; omega)) (by rw [hQLK]; exact hFitLen)
            (fb_fits_of_le4 hPow (by rw [hStK, hQLK]; exact hSlotEnd))
            (fb_fits_of_le4 hPow (by rw [hQLK]; clear * - hW1LeBk; omega))
            (fb_fits_of_le4 hPow (by rw [hQLK]; clear * - hW1LeBk; omega))
            (by rw [hQLK]; exact hW1LeBk)
            (fun u hu => by rw [hmemK]; exact hMem2 u hu) (by rw [hQLK]; clear * - htK htG6 hTime; omega)
        have dAll := dToK.trans dLJ
        refine ⟨c₂_load, c_end, hLoad2, dAll, hpcEnd, hc2pc, hc2t, hc2q, hc2r,
          hSysK.of_frame hFrL (by fb3a_reg_val), dAll.preserves_ramDataFits hFits, hBkEnd,
          (fb_fr hFrL).trans ((hFrK fbBhTot fb_ne fb_ne).trans hG6Tot),
          (fb_fr hFrL).trans hc0K, (fb_fr hFrL).trans hc1K, by rw [hMemL0, hmemK], hMem2',
          frame_mono_val (frame_append (frame_append hG6Fr (frame_pair hFrK)) hFrL) fb_dec,
          hqL.trans hqK,
          touched_lt_insert_ico2 (by rw [hStK, hQLK, htcK] at htcL; exact htcL) hG6Tc
            (by clear * - hBkGe; omega) hSlotEnd (by clear * - hW1LeBk; omega),
          by rw [hQLK] at htL; clear * - htL htK htG6; omega⟩

/-- `r1GameQSeg` (`R₁ → R₂.handleP`, `71` instructions): strips leading `true` tag bit into
`fb3aR1QSlot`, guards `len ≤ nIO` + `fbKindGuardCode` (`stepBhCounts`), and `ramLoad`s Bank 2
(`≤ 22 * len + 40` steps). -/
theorem r1GameQSeg_det {S : Setup} {ℓ : ℕ}
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (snap2 : RAMSnapshot P.R₂.r) (c : RAMCfg P.regs) (gq : (BhGA S ℓ).Domain)
    (hpc : c.pc = P.r1GameQPC) (hSys : FB3ASysInv P c.data) (hFits : RAMDataFits P.w c.data)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode gq)
    (hSrcBank : bankSz P.w ≤ c.data.regs regAPtr ∧
      c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ 2 * bankSz P.w)
    (hSlotW : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords)
    (hMem2 : ∀ u < bankSz P.w, c.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hTime : c.time + (22 * (BitCodec.encode gq).length + 40) ≤ maxTime) :
    if min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length then
      ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧
        (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
        c_ab.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40)
    else
      match stepBhCounts (c.data.regs fbBhTot) (c.data.regs fbKindCnt0) (c.data.regs fbKindCnt1) gq with
      | none =>
          ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
            c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧
            (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
            c_ab.time ≤ c.time + (22 * (BitCodec.encode gq).length + 40)
      | some (fuel', c0', c1') =>
          ∃ (c₂_load : RAMCfg P.R₂.r) (c' : RAMCfg P.regs),
            ramLoad P.w snap2 (BitCodec.encode gq) = some c₂_load ∧
            DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.r2HandlePC ∧
            c₂_load.pc = 0 ∧ c₂_load.time = 0 ∧ c₂_load.queries = 0 ∧
            c₂_load.data.regs = snap2.data.regs ∧ FB3ASysInv P c'.data ∧
            RAMDataFits P.w c'.data ∧ c'.data.regs regBank = 2 * bankSz P.w ∧
            c'.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut ∧
            c'.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx ∧
            c'.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length ∧
            c'.data.regs fbBhTot = fuel' ∧ c'.data.regs fbKindCnt0 = c0' ∧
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
            c'.queries = c.queries ∧ (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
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
  have hSlotR1 := fb_slot_r1q_range hSlotFit
  have hSlotAdv := fb_slot_adv_range hSlotFit
  have hRawLen : c.data.regs regALen = (BitCodec.encode gq).length + 1 :=
    fb_len_of_cons (fb_w_pos hwLo) hUnp
  have hDivLe : 11 * ((c.data.regs regALen - 1) / P.w) ≤ (BitCodec.encode gq).length := by
    rw [hRawLen, Nat.add_sub_cancel]; exact eleven_mul_div_le (Nat.le_trans (by decide) hwLo)
  have hWLeSlot : wordsFor P.w (BitCodec.encode gq).length ≤ P.slotWords := Nat.le_trans (Nat.le_succ _) hSlotW
  -- Step 1: 5 header setup instructions (`r1GameQPC .. +4`)
  let hdr5 : RAMProgram P.regs :=
    [.copy (sSaveOut fb3aJ0) regAOut, .copy (sSaveRet fb3aJ0) regRetIdx,
     .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (fb3aR1QSlot P.w P.slotWords)]
  have hFitSlot1 : Fits P.w (fb3aR1QSlot P.w P.slotWords) :=
    fb_fits_of_le4 hPow (Nat.le_trans (Nat.le_add_right _ _) hSlotR1.2)
  have hOK5 : straightRunOK P.w hdr5 c := ⟨trivial, trivial, trivial, trivial, hFitSlot1, trivial⟩
  let s5 := straightCfgRun hdr5 c
  obtain ⟨dHdr, hpc5, ht5, hm5, hq5, htc5, hS5Fr'⟩ := straightSeg_pure (maxTime := maxTime) c s5 5 hHdrP hpc
    (fb_time_le hTime (by clear * -; omega)) hOK5 rfl rfl
  have hS5Fr : ∀ rg : Fin P.regs,
      rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, regOutPtr, regOutLen, regStage] : List _) →
      s5.data.regs rg = c.data.regs rg := hS5Fr'
  have hS5Sys : FB3ASysInv P s5.data := hSys.of_frame hS5Fr (by fb3a_reg_val)
  have hS5SO : s5.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5SR : s5.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5OL : s5.data.regs regOutLen = c.data.regs regALen := by dsimp only [s5, hdr5]; fb3a_eval_regs
  have hS5St : s5.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by dsimp only [s5, hdr5]; fb3a_eval_regs
  -- Step 2: `wordShiftRight1PackCode` (`r1GameQPC + 5 .. + 28`)
  have hShrP' : ProgAt P.prog (P.r1GameQPC + 5) (wordShiftRight1PackCode (P.r1GameQPC + 5)) := by simpa using hShrP
  have hEndShr : (P.r1GameQPC + 5) + (wordShiftRight1PackCode (r_R := rChain) (r_A := P.r_A) (P.r1GameQPC + 5)).length ≤ P.prog.length := by
    rw [P.prog_length_eq, show (wordShiftRight1PackCode (r_R := rChain) (r_A := P.r_A) (P.r1GameQPC + 5)).length = 24 from rfl]; clear * - hPC; omega
  obtain ⟨c_s, hExS, hpcS, _hStS, hSBS, hMemS, hqS, htcS, htS, hFrS⟩ :=
    wordShiftRight1PackCode_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
      (Nat.le_trans (by decide) hwLo) (progAt_probe hShrP' hEndShr) s5 hpc5 hS5Sys.1 hS5Sys.2.1 hS5Sys.2.2.1
      (by rw [hS5OL, hRawLen]; exact Nat.succ_pos _) (by rw [hS5OL]; exact hFits.1 regALen) (fun j _ => by rw [hm5]; exact hFits.2 _)
      (Or.inl (by rw [hS5OP, hS5OL, hS5St]; clear * - hSrcBank hSlotR1; omega))
      (fb_fits_of_le4 hPow (by rw [hS5OP, hS5OL]; clear * - hSrcBank; omega))
      (fb_fits_of_le4 hPow (by rw [hS5St, hS5OL, hRawLen, Nat.add_sub_cancel]; clear * - hWLeSlot hSlotR1; omega))
      (by rw [hS5OL, ht5]; clear * - hDivLe hTime; omega)
  have hZS : c_s.data.regs regZero = 0 := (fb_fr hFrS).trans hS5Sys.1
  have dShr := detNonQuery_of_halt_probe regZero (fb_w_ge1 hwLo) hShrP' hEndShr
    (isBoundedDetInstr_wordShiftRight1 _) ⟨hpc5 ▸ le_rfl, by rw [hpc5, show (wordShiftRight1PackCode (r_R := rChain) (r_A := P.r_A) (P.r1GameQPC + 5)).length = 24 from rfl]; clear * -; omega⟩ (by simpa using hpcS) hZS
    (by rw [hS5OL, ht5] at htS; clear * - htS hDivLe hTime; omega) hExS
  have dToS := dHdr.trans dShr
  have hSysS : FB3ASysInv P c_s.data := hS5Sys.of_frame hFrS (by fb3a_reg_val)
  have hUnp5 : unpackWords P.w s5.data.mem (s5.data.regs regOutPtr) (s5.data.regs regOutLen) =
      true :: BitCodec.encode gq := by rw [hm5, hS5OP, hS5OL]; exact hUnp
  have hMemS' : c_s.data.mem = writeWords c.data.mem (fb3aR1QSlot P.w P.slotWords) (packBits P.w (BitCodec.encode gq)) := by
    rw [hMemS, hUnp5, hm5, hS5St]; rfl
  have hMemOutS : ∀ addr, (addr < fb3aR1QSlot P.w P.slotWords ∨
      fb3aR1QSlot P.w P.slotWords + wordsFor P.w (BitCodec.encode gq).length ≤ addr) →
      c_s.data.mem addr = c.data.mem addr := fun addr ha => by
    rw [hMemS']; apply writeWords_out; rw [packBits_length (fb_w_pos hwLo)]; exact ha
  have hUnpS' : unpackWords P.w c_s.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length =
      BitCodec.encode gq := by
    rw [hMemS']; exact unpackWords_writeWords_packBits (fb_w_pos hwLo) c.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq)
  have hSBSEq : c_s.data.regs regSrcB = (BitCodec.encode gq).length := by rw [hSBS, hS5OL, hRawLen, Nat.add_sub_cancel]
  have hTcS : ∀ a ∈ c_s.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w :=
    touched_lt_ico2 (by rw [hS5OP, hS5OL, hS5St, htc5] at htcS; exact htcS) (fun _ h => Or.inl h)
      (by clear * - hSrcBank; omega) (by rw [hRawLen, Nat.add_sub_cancel]; clear * - hWLeSlot hSlotR1; omega)
  -- Step 3: 3 length-guard instructions (`r1GameQPC + 29 .. + 31`)
  let lenPre : RAMProgram P.regs := [.copy (sSaveQLen fb3aJ0) regSrcB, .const regTmp1 (min P.nIO (2 ^ P.w - 1))]
  have hLenEq : ([RAMInstr.copy (sSaveQLen fb3aJ0) regSrcB, .const regTmp1 (min P.nIO (2 ^ P.w - 1)),
      .branch (.lt regTmp1 regSrcB) P.abortPC] : RAMProgram P.regs) =
      lenPre ++ [.branch (.lt regTmp1 regSrcB) P.abortPC] := rfl
  rw [hLenEq] at hLenP; obtain ⟨hLenPreP, hLenBrP⟩ := ProgAt.split_append hLenP
  have hFitNIO : Fits P.w (min P.nIO (2 ^ P.w - 1)) := fb_fits_min P.w P.nIO
  have hLenPreP' : ProgAt P.prog (P.r1GameQPC + 29) lenPre := by simpa [Nat.add_assoc] using hLenPreP
  let l2 := straightCfgRun lenPre c_s
  obtain ⟨dL2, hpcL2, htL2, hmL2, hqL2, htcL2, hL2Fr'⟩ := straightSeg_pure (maxTime := maxTime) c_s l2 2
    hLenPreP' hpcS (by rw [hS5OL, ht5] at htS; clear * - htS hDivLe hTime; omega)
    ⟨trivial, hFitNIO, trivial⟩ rfl rfl
  have dToL2 := dToS.trans dL2
  have hL2SB : l2.data.regs regSrcB = (BitCodec.encode gq).length := (fb_fr hL2Fr').trans hSBSEq
  have hL2T1 : l2.data.regs regTmp1 = min P.nIO (2 ^ P.w - 1) := by dsimp only [l2, lenPre]; fb3a_eval_regs
  have hSysL2 : FB3ASysInv P l2.data := hSysS.of_frame hL2Fr' (by fb3a_reg_val)
  have hBrIns : P.prog[l2.pc]? = some (.branch (.lt regTmp1 regSrcB) P.abortPC) := by
    rw [hpcL2]; simpa [lenPre, Nat.add_assoc] using hLenBrP 0 (Nat.zero_lt_succ _)
  split_ifs with hGtIO
  · exact ⟨_, dToL2.trans (dnq_branch_lt_true l2 hBrIns (by rw [hL2T1, hL2SB]; exact hGtIO)
        (by rw [hS5OL, ht5] at htS; clear * - htL2 htS hDivLe hTime; omega)), rfl, hSysL2,
      by rw [htcL2]; exact hTcS,
      by rw [hS5OL, ht5] at htS; dsimp only; clear * - htL2 htS hDivLe; omega⟩
  · -- Step 4: `fbKindGuardCode` (`r1GameQPC + 32 .. + 43`)
    let kgPC := P.r1GameQPC + 32
    let l3 : RAMCfg P.regs := ⟨kgPC, l2.data, l2.time + 1, l2.queries, l2.touched⟩
    have dBrF : DetNonQuery P.w P.prog maxTime l2 l3 := by
      simpa [l3, kgPC, hpcL2, Nat.add_assoc] using
        dnq_branch_lt_false l2 hBrIns (by rw [hL2T1, hL2SB]; exact hGtIO)
          (by rw [hS5OL, ht5] at htS; clear * - htL2 htS hDivLe hTime; omega)
    have dToL3 := dToL2.trans dBrF
    have hL3Fr : ∀ rg : Fin P.regs,
        rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, regOutPtr, regOutLen,
          regStage, regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        l3.data.regs rg = c.data.regs rg :=
      frame_mono_val (frame_append (frame_append hS5Fr hFrS) hL2Fr') fb_dec
    have hSt3 : l3.data.regs regStage = fb3aR1QSlot P.w P.slotWords :=
      (fb_fr hL2Fr').trans ((fb_fr hFrS).trans hS5St)
    have hQL3 : l3.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length := by
      dsimp only [l3, l2, lenPre]; fb3a_eval_regs; exact hSBSEq
    have hSO3 : l3.data.regs (sSaveOut fb3aJ0) = c.data.regs regAOut :=
      (fb_fr hL2Fr').trans ((fb_fr hFrS).trans hS5SO)
    have hSR3 : l3.data.regs (sSaveRet fb3aJ0) = c.data.regs regRetIdx :=
      (fb_fr hL2Fr').trans ((fb_fr hFrS).trans hS5SR)
    have hKgRes := fbKindGuard_loadR2_det_gen (S := S) (ℓ := ℓ) (w := P.w) (slotWords := P.slotWords)
      (n_ki := P.n_ki) (abortPC := P.abortPC) (kgPC := kgPC) (r2HandlePC := P.r2HandlePC)
      (slotAddr := fb3aR1QSlot P.w P.slotWords) (maxTime := maxTime) (sSaveQLen fb3aJ0)
      hwLo hPow hBkGe hSlotR1 fb_nmem
      (by simpa [kgPC, Nat.add_assoc] using hKgP) (by simpa [kgPC, Nat.add_assoc] using hBankP)
      (by simpa [kgPC, Nat.add_assoc] using hLoadP) (by simpa [kgPC, Nat.add_assoc] using hJmp)
      (by rw [P.prog_length_eq, show (ramLoadAtBankCode (r_R := rChain) (r_A := P.r_A) regStage (sSaveQLen fb3aJ0) (kgPC + 13)).length = 25 from rfl]; dsimp only [kgPC]; clear * - hPC; omega)
      snap2 l3 gq rfl hSysL2.toBank3
      (dToL3.preserves_ramDataFits hFits) hSt3 hQL3 (by rw [hmL2]; exact hUnpS') hSlotW
      (fun u hu => by rw [hmL2]; exact (hMemOutS _ (Or.inl (by clear * - hu hSlotR1; omega))).trans (hMem2 u hu))
      (by rw [hS5OL, ht5] at htS; dsimp only [l3]; clear * - htL2 htS hDivLe hTime; omega)
    rw [fb_fr hL3Fr, fb_fr hL3Fr, fb_fr hL3Fr] at hKgRes
    cases hStBh : stepBhCounts (c.data.regs fbBhTot) (c.data.regs fbKindCnt0) (c.data.regs fbKindCnt1) gq with
    | none =>
        rw [hStBh] at hKgRes
        obtain ⟨c_ab, dKg, hpcAb, hB3Ab, hFrAb, hTcAb, htAb⟩ := hKgRes
        exact ⟨c_ab, dToL3.trans dKg, hpcAb,
          hB3Ab.toFB3A ((fb_fr hFrAb).trans hSysL2.2.2.2.2.1),
          fun a ha => by rcases hTcAb a ha with haL | ha4; rw [htcL2] at haL; exact hTcS a haL; exact Or.inr ha4,
          by rw [hS5OL, ht5] at htS; dsimp only [l3] at htAb; clear * - htAb htL2 htS hDivLe; omega⟩
    | some fc =>
        rcases fc with ⟨fuel', c0', c1'⟩
        rw [hStBh] at hKgRes
        obtain ⟨c₂_load, c', hLoad2, dKg, hpc', h2pc, h2t, h2q, h2r, hB3', hFits', hBank',
          hTot', hC0', hC1', hMem', hMem2', hFr', hq', hTc', ht'⟩ := hKgRes
        have hAllFr : ∀ rg : Fin P.regs,
            rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0,
              fbKindCnt1, regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank,
              regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg :=
          frame_mono_val (frame_append hL3Fr hFr') fb_dec
        have hW1LeBk : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ bankSz P.w := by clear * - hSlotW hSlotFit; omega
        refine ⟨c₂_load, c', hLoad2, dToL3.trans dKg, hpc', h2pc, h2t, h2q, h2r,
          hB3'.toFB3A ((fb_fr hAllFr).trans hSys.2.2.2.2.1),
          hFits', hBank', (fb_fr hFr').trans hSO3, (fb_fr hFr').trans hSR3, (fb_fr hFr').trans hQL3,
          hTot', hC0', hC1', ?_, hMem2', ?_, ?_, hAllFr, hq'.trans (hqL2.trans (hqS.trans hq5)),
          fun a ha => by rcases hTc' a ha with haL | ha4; rw [htcL2] at haL; exact hTcS a haL; exact Or.inr ha4,
          by rw [hS5OL, ht5] at htS; dsimp only [l3] at ht'; clear * - ht' htL2 htS hDivLe; omega⟩
        · rw [hMem', hmL2]
          refine (unpackWords_congr (mem₁ := _) (mem₂ := c_s.data.mem) P.w (fb3aR1QSlot P.w P.slotWords)
            (BitCodec.encode gq).length fun j _ => ?_).trans hUnpS'
          apply writeWords_out; right; rw [List.length_cons, packBits_length (fb_w_pos hwLo)]; clear * - hW1LeBk hSlotR1; omega
        · intro addr ha; rw [hMem', hmL2, writeWords_out _ _ _ _ (Or.inl (by clear * - ha; omega))]
          exact hMemOutS addr (Or.inl (by clear * - ha hSlotR1; omega))
        · intro u hu
          rw [hMem', hmL2, writeWords_out _ _ _ _ (Or.inr (by rw [List.length_cons, packBits_length (fb_w_pos hwLo)]; clear * - hW1LeBk hSlotAdv; omega))]
          exact hMemOutS _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) fb_slot_adv_le_r1q))

/-- `r1GameRetSeg` (`R₂.handleP → R₁`, `90` instructions): Catch-C early-abort on `outBits = []`
(`1` step) or `outLen > nAns1` (`3` steps), else concatenates `true :: (qBits ++ outBits)` into
`sSaveOut fb3aJ0` (Bank 1) and dispatches to `r1InitDisp`/`r1HandleDisp`/`r1FinDisp`
(`≤ 22 * (qLen + outLen) + 39` steps)! -/
theorem r1GameRetSeg_det (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    (c : RAMCfg P.regs) (qBits : List Bool) (phIdx : ℕ) (hPh : phIdx < 3)
    (hpc : c.pc = P.r1GameRetPC) (hSys : FB3ASysInv P c.data) (hFits : RAMDataFits P.w c.data)
    (hPhReg : c.data.regs (sSavePh fb3aJ0) = phIdx)
    (hQBits : unpackWords P.w c.data.mem (fb3aR1QSlot P.w P.slotWords) (c.data.regs (sSaveQLen fb3aJ0)) = qBits)
    (hOutBank : 2 * bankSz P.w ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ 3 * bankSz P.w)
    (hDstBank : bankSz P.w ≤ c.data.regs (sSaveOut fb3aJ0) ∧ c.data.regs (sSaveOut fb3aJ0) +
        wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1) ≤ 2 * bankSz P.w)
    (hSlotW1 : wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0)) ≤ P.slotWords)
    (hSlotW2 : wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) ≤ P.slotWords)
    (hFitTot1 : Fits P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1))
    (hTime : c.time + (22 * (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) + 39) ≤ maxTime) :
    let outBits := unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
    if c.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c.data.regs regOutLen then
      ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
        c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧
        c_ab.time ≤ c.time + 3
    else
      ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧
        c'.pc = ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) ∧
        FB3ASysInv P c'.data ∧ RAMDataFits P.w c'.data ∧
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
        c'.queries = c.queries ∧ (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz P.w) ∧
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
    exact ⟨_, dnq_branch_eq_true c (by rw [hpc]; simpa using hHdrP 0 (Nat.zero_lt_succ _))
      (by rw [hOL0, hSys.1]) (fb_time_le hTime (by clear * -; omega)),
      rfl, hSys, rfl, by dsimp only; clear * -; omega⟩
  · have hFitMin : Fits P.w (min P.nAns1 (2 ^ P.w - 1)) := fb_fits_min P.w P.nAns1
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
    have hOK2 : straightRunOK P.w hdrPre2 c := ⟨by dsimp only [straightStepOK]; rw [hSys.1]; exact hOL0, hFitMin, trivial⟩
    let s2 := straightCfgRun hdrPre2 c
    obtain ⟨d01, hpc2, ht2, hm2, hq2, htc2, hS2Fr⟩ := straightSeg_pure (maxTime := maxTime) c s2 2 hP01 hpc
      (fb_time_le hTime (by clear * -; omega)) hOK2 rfl rfl
    have hSys2 : FB3ASysInv P s2.data := hSys.of_frame hS2Fr (by fb3a_reg_val)
    have hOL2 : s2.data.regs regOutLen = c.data.regs regOutLen := by dsimp only [s2, hdrPre2]; fb3a_eval_regs
    have hT1_2 : s2.data.regs regTmp1 = min P.nAns1 (2 ^ P.w - 1) := by dsimp only [s2, hdrPre2]; fb3a_eval_regs
    by_cases hGt : min P.nAns1 (2 ^ P.w - 1) < c.data.regs regOutLen
    · simp only [hOL0, hGt, false_or, ↓reduceIte]
      have d2 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s2
        (by rw [hpc2]; simpa [hdrPre2, hdrPost4] using hP25 0 (Nat.zero_lt_succ _))
        (by rw [hT1_2, hOL2]; exact hGt) (by clear * - ht2 hTime; omega)
      exact ⟨_, d01.trans d2, rfl, hSys2, htc2, by dsimp only; clear * - ht2; omega⟩
    · simp only [hOL0, hGt, or_self, ↓reduceIte]
      have hSlotR1 := fb_slot_r1q_range hSlotFit
      have hSlotRA := fb_slot_r1ans_range hSlotFit
      have hFitS1 : Fits P.w (fb3aR1QSlot P.w P.slotWords) :=
        fb_fits_of_le4 hPow (Nat.le_trans (Nat.le_add_right _ _) hSlotR1.2)
      have hFitS2 : Fits P.w (fb3aR1AnsSlot P.w P.slotWords) :=
        fb_fits_of_le4 hPow (Nat.le_trans (Nat.le_add_right _ _) hSlotRA.2)
      have hOK4 : straightRunOK P.w hdrPost4 s2 :=
        ⟨by dsimp only [straightStepOK]; rw [hT1_2, hOL2]; exact hGt, hFitS1, trivial, hFitS2, trivial⟩
      let s6 := straightCfgRun hdrPost4 s2
      obtain ⟨d25, hpc6', ht6', hm6', hq6', htc6', hS6Fr'⟩ := straightSeg_pure (maxTime := maxTime) s2 s6 4
        (by simpa [hdrPre2] using hP25) hpc2 (by clear * - ht2 hTime; omega) hOK4 rfl rfl
      have dHdr := d01.trans d25
      have hpc6 : s6.pc = P.r1GameRetPC + 6 := hpc6'
      have ht6 : s6.time = c.time + 6 := by clear * - ht6' ht2; omega
      have hm6 : s6.data.mem = c.data.mem := hm6'.trans hm2
      have hq6 : s6.queries = c.queries := hq6'.trans hq2
      have htc6 : s6.touched = c.touched := htc6'.trans htc2
      have hS6Fr : ∀ rg : Fin P.regs,
          rg ∉ ([regStage, regALen, regAOut, regTmp1] : List _) → s6.data.regs rg = c.data.regs rg :=
        frame_trans_val hS2Fr hS6Fr' fb_dec fb_dec
      have hS6Sys : FB3ASysInv P s6.data := hSys.of_frame hS6Fr (by fb3a_reg_val)
      have hS6St : s6.data.regs regStage = fb3aR1QSlot P.w P.slotWords := by dsimp only [s6, hdrPost4]; fb3a_eval_regs
      have hS6AL : s6.data.regs regALen = c.data.regs (sSaveQLen fb3aJ0) := by dsimp only [s6, s2, hdrPost4, hdrPre2]; fb3a_eval_regs
      have hS6AO : s6.data.regs regAOut = fb3aR1AnsSlot P.w P.slotWords := by dsimp only [s6, hdrPost4]; fb3a_eval_regs
      have hS6OP : s6.data.regs regOutPtr = c.data.regs regOutPtr := fb_fr hS6Fr
      have hS6OL : s6.data.regs regOutLen = c.data.regs regOutLen := fb_fr hS6Fr
      -- Step 2: `concatPackToACode` (`r1GameRetPC + 6 .. + 50`)
      have hCatP' : ProgAt P.prog (P.r1GameRetPC + 6) (concatPackToACode (P.r1GameRetPC + 6)) := by simpa using hCatP
      have hEndCat : (P.r1GameRetPC + 6) + (concatPackToACode (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 6)).length ≤ P.prog.length := by
        rw [P.prog_length_eq, show (concatPackToACode (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 6)).length = 45 from rfl]; clear * - hPC; omega
      have hTotDiv : 11 * ((c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w) ≤
          c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := eleven_mul_div_le (Nat.le_trans (by decide) hwLo)
      obtain ⟨c_c, dCat, hpcC, hSBc, hmemC, hqC, htcC, htC, hFrC⟩ :=
        concatPackToACode_dnq (maxTime := maxTime) (fb_w_ge1 hwLo) hCatP' hEndCat s6 hpc6
          hS6Sys.1 hS6Sys.2.1 hS6Sys.2.2.1
          (Or.inl (by rw [hS6St, hS6AL, hS6AO]; exact Nat.le_trans (Nat.add_le_add_left hSlotW1 _) fb_slot_r1q_le_r1ans))
          (Or.inl (by rw [hS6OP, hS6OL, hS6AO]; clear * - hOutBank hSlotRA; omega))
          (by rw [hS6AL]; exact hFits.1 (sSaveQLen fb3aJ0))
          (fb_fits_of_le4 hPow (by rw [hS6St, hS6AL]; clear * - hSlotW1 hSlotR1; omega))
          (by rw [hS6OL]; exact hFits.1 regOutLen)
          (fb_fits_of_le4 hPow (by rw [hS6OP, hS6OL]; clear * - hOutBank; omega))
          (by rw [hS6AL, hS6OL]; exact fb_fits_of_le (Nat.le_succ _) hFitTot1)
          (fb_fits_of_le4 hPow (by rw [hS6AO, hS6AL, hS6OL]; clear * - hSlotW2 hSlotRA; omega))
          (by rw [hS6AL, hS6OL, ht6]; clear * - hTime; omega)
      have dToC := dHdr.trans dCat
      have hFitsC := dToC.preserves_ramDataFits hFits
      have hSysC : FB3ASysInv P c_c.data := hS6Sys.of_frame hFrC (by fb3a_reg_val)
      let outBits := unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
      have hQUnp : unpackWords P.w s6.data.mem (s6.data.regs regStage) (s6.data.regs regALen) = qBits := by
        rw [hm6, hS6St, hS6AL]; exact hQBits
      have hOUnp : unpackWords P.w s6.data.mem (s6.data.regs regOutPtr) (s6.data.regs regOutLen) = outBits := by
        rw [hm6, hS6OP, hS6OL]
      have hCatLen : (qBits ++ outBits).length = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        rw [List.length_append, ← hQBits, unpackWords_length (fb_w_pos hwLo), unpackWords_length (fb_w_pos hwLo)]
      have hSBcEq : c_c.data.regs regSrcB = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        rw [hSBc, hQUnp, hOUnp, hCatLen]
      -- Step 3: 4 setup instrs (`r1GameRetPC + 51 .. + 54`)
      let mid4 : RAMProgram P.regs :=
        [.const regOutPtr (fb3aR1AnsSlot P.w P.slotWords), .copy regOutLen regSrcB,
         .copy regStage (sSaveOut fb3aJ0), .const regPaused 1]
      have hOKMid : straightRunOK P.w mid4 c_c := ⟨hFitS2, trivial, trivial, fb_fits_one hwLo, trivial⟩
      let m4 := straightCfgRun mid4 c_c
      obtain ⟨dMid, hpcM4', htM4', hmM4, hqM4', htcM4, hM4Fr'⟩ :=
        straightSeg_pure (maxTime := maxTime) (basePC := P.r1GameRetPC + 51) c_c m4 4
          (by simpa [Nat.add_assoc] using hMidP) (by rw [hpcC])
          (by rw [hS6AL, hS6OL, ht6] at htC; clear * - htC hTime; omega) hOKMid rfl rfl
      have hpcM4 : m4.pc = P.r1GameRetPC + 55 := hpcM4'
      have htM4 : m4.time = c_c.time + 4 := htM4'
      have hqM4 : m4.queries = c.queries := hqM4'.trans (hqC.trans hq6)
      have hM4Fr : ∀ rg : Fin P.regs,
          rg ∉ ([regOutPtr, regOutLen, regStage, regPaused] : List _) → m4.data.regs rg = c_c.data.regs rg := hM4Fr'
      have hSysM4 : FB3ASysInv P m4.data := hSysC.of_frame hM4Fr (by fb3a_reg_val)
      have hSO_c : c_c.data.regs (sSaveOut fb3aJ0) = c.data.regs (sSaveOut fb3aJ0) :=
        (fb_fr hFrC).trans (fb_fr hS6Fr)
      have hM4OP : m4.data.regs regOutPtr = fb3aR1AnsSlot P.w P.slotWords := by dsimp only [m4, mid4]; fb3a_eval_regs
      have hM4OL : m4.data.regs regOutLen = c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen := by
        dsimp only [m4, mid4]; fb3a_eval_regs; exact hSBcEq
      have hM4St : m4.data.regs regStage = c.data.regs (sSaveOut fb3aJ0) := by
        dsimp only [m4, mid4]; fb3a_eval_regs; exact hSO_c
      have hM4Pa : m4.data.regs regPaused = if true then 1 else 0 := by dsimp only [m4, mid4]; fb3a_eval_regs
      -- Step 4: `wordShiftLeft1Code` (`r1GameRetPC + 55 .. + 80`)
      have hShlP' : ProgAt P.prog (P.r1GameRetPC + 55) (wordShiftLeft1Code (P.r1GameRetPC + 55)) := by simpa [Nat.add_assoc] using hShlP
      have hEndShl : (P.r1GameRetPC + 55) + (wordShiftLeft1Code (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 55)).length ≤ P.prog.length := by
        rw [P.prog_length_eq, show (wordShiftLeft1Code (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 55)).length = 26 from rfl]; clear * - hPC; omega
      have hDivWords : (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen) / P.w + 1 ≤
          wordsFor P.w (c.data.regs (sSaveQLen fb3aJ0) + c.data.regs regOutLen + 1) :=
        fb_div_words (fb_w_pos hwLo)
      obtain ⟨c_sh, hExSh, hpcSh, _, hSBsh, hMemSh, hqSh, htcSh, htSh, hFrSh⟩ :=
        wordShiftLeft1Code_exec (spec := trivialSpec) (w := P.w) (maxTime := maxTime + 1)
          (Nat.le_trans (by decide) hwLo) (progAt_probe hShlP' hEndShl) true m4 hpcM4 hSysM4.1 hSysM4.2.1 hSysM4.2.2.1
          hM4Pa (by rw [hM4OL]; exact hFitTot1) (fun j _ => by rw [hmM4]; exact hFitsC.2 _)
          (Or.inr (by rw [hM4St, hM4OP, hM4OL]; clear * - hDstBank hDivWords hSlotRA; omega))
          (fb_fits_of_le4 hPow (by rw [hM4OP, hM4OL]; clear * - hSlotW2 hSlotRA; omega))
          (fb_fits_of_le4 hPow (by rw [hM4St, hM4OL]; clear * - hDstBank hDivWords; omega))
          (by rw [hM4OL, htM4]; rw [hS6AL, hS6OL, ht6] at htC; clear * - htC hTotDiv hTime; omega)
      have hZSh : c_sh.data.regs regZero = 0 := (fb_fr hFrSh).trans hSysM4.1
      have dShl := detNonQuery_of_halt_probe regZero (fb_w_ge1 hwLo) hShlP' hEndShl
        (isBoundedDetInstr_wordShiftLeft1 _) ⟨hpcM4 ▸ le_rfl, by rw [hpcM4, show (wordShiftLeft1Code (r_R := rChain) (r_A := P.r_A) (P.r1GameRetPC + 55)).length = 26 from rfl]; clear * -; omega⟩ (by simpa using hpcSh) hZSh
        (by rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; clear * - htSh htC hTotDiv hTime; omega) hExSh
      -- Step 5: 2 restore instrs + `idxTableCode`
      let rest2 : RAMProgram P.regs := [.copy regOutLen regSrcB, .copy regRetIdx (sSaveRet fb3aJ0)]
      have hRestP' : ProgAt P.prog (P.r1GameRetPC + 81) rest2 := by
        simpa [rest2, Nat.add_assoc] using hRestP
      let r2 := straightCfgRun rest2 c_sh
      obtain ⟨dR2, hpcR2, htR2, hmR2, hqR2', htcR2, hR2Fr'⟩ := straightSeg_pure (maxTime := maxTime) c_sh r2 2
        hRestP' hpcSh
        (by rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; clear * - htSh htC hTotDiv hTime; omega)
        ⟨trivial, trivial, trivial⟩ rfl rfl
      have hqR2 : r2.queries = c.queries := hqR2'.trans (hqSh.trans hqM4)
      have hR2Fr : ∀ rg : Fin P.regs, rg ∉ ([regOutLen, regRetIdx] : List _) → r2.data.regs rg = c_sh.data.regs rg := hR2Fr'
      have hSR_sh : c_sh.data.regs (sSaveRet fb3aJ0) = c.data.regs (sSaveRet fb3aJ0) :=
        (fb_fr hFrSh).trans ((fb_fr hM4Fr).trans ((fb_fr hFrC).trans (fb_fr hS6Fr)))
      have hPh_sh : c_sh.data.regs (sSavePh fb3aJ0) = phIdx :=
        (fb_fr hFrSh).trans ((fb_fr hM4Fr).trans ((fb_fr hFrC).trans ((fb_fr hS6Fr).trans hPhReg)))
      have hSBshEq : c_sh.data.regs regSrcB = (true :: (qBits ++ outBits)).length := by
        rw [hSBsh, hM4OL, ← hCatLen, List.length_cons]
      have hIdxP' : ProgAt P.prog (P.r1GameRetPC + 83)
          (idxTableCode (sSavePh fb3aJ0) regTmp1 0 [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC) := by
        simpa [Nat.add_assoc] using hIdxP
      obtain ⟨c_end, dIdx, hpcEnd, hFrIdx, hmemEnd, hqEnd, htcEnd, htEnd⟩ :=
        idxTableCode_detNonQuery (w := P.w) (maxTime := maxTime)
          (fb_ne : (sSavePh fb3aJ0 : Fin P.regs) ≠ regTmp1)
          0 phIdx (P.r1GameRetPC + 83) P.abortPC [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] hPh hIdxP' r2 hpcR2
          (by rw [fb_fr hR2Fr, Nat.zero_add]; exact hPh_sh)
          (fb_fits_of_le (by clear * - hPh; omega) (fb_fits_three hwLo))
          (by rw [htR2]; rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; clear * - hPh htSh htC hTotDiv hTime; omega)
      have dAll := dToC.trans (dMid.trans (dShl.trans (dR2.trans dIdx)))
      have hUnpM4 : unpackWords P.w m4.data.mem (m4.data.regs regOutPtr) (m4.data.regs regOutLen) = qBits ++ outBits := by
        rw [hmM4, hM4OP, hM4OL, hmemC, hS6AO, hQUnp, hOUnp, ← hCatLen]
        exact unpackWords_writeWords_packBits (fb_w_pos hwLo) s6.data.mem (fb3aR1AnsSlot P.w P.slotWords) _
      have hSysR2 : FB3ASysInv P r2.data :=
        (hSysM4.of_frame hFrSh (by fb3a_reg_val)).of_frame hR2Fr (by fb3a_reg_val)
      refine ⟨c_end, dAll, hpcEnd,
        hSysR2.of_frame (frame_single hFrIdx) (by fb3a_reg_val),
        dAll.preserves_ramDataFits hFits,
        (hFrIdx regRetIdx fb_ne).trans (by dsimp only [r2, rest2]; fb3a_eval_regs; exact hSR_sh),
        (hFrIdx regOutLen fb_ne).trans (by dsimp only [r2, rest2]; fb3a_eval_regs; exact hSBshEq),
        ?_, ?_, hqEnd.trans hqR2, ?_, ?_⟩
      · intro addr hOut2
        rw [hmemEnd, hmR2, hMemSh, hM4St, hUnpM4]
        unfold writeWords; split_ifs with hIn
        · rfl
        · rw [hmM4, hmemC, hS6AO, hQUnp, hOUnp, hm6]
          apply writeWords_out; rw [packBits_length (fb_w_pos hwLo), hCatLen]
          rcases hOut2 with hL | hR
          · exact Or.inl hL
          · exact Or.inr (Nat.le_trans (Nat.add_le_add_left hSlotW2 _) hR)
      · exact frame_mono_val
          (frame_append (frame_append (frame_append (frame_append (frame_append hS6Fr hFrC) hM4Fr) hFrSh)
            hR2Fr) (frame_single hFrIdx)) fb_dec
      · exact touched_lt_ico2 (by rw [htcEnd, htcR2]; rw [hM4OP, hM4OL, hM4St, htcM4] at htcSh; exact htcSh)
          (touched_lt_ico3 (by rw [hS6St, hS6AL, hS6OP, hS6OL, hS6AO, htc6] at htcC; exact htcC)
            (fun _ h => Or.inl h) (by clear * - hSlotW1 hSlotR1; omega) (by clear * - hOutBank; omega)
            (by clear * - hSlotW2 hSlotRA; omega))
          (by clear * - hSlotW2 hSlotRA; omega) (by clear * - hDstBank hDivWords; omega)
      · rw [htEnd, htR2]; rw [hM4OL, htM4] at htSh; rw [hS6AL, hS6OL, ht6] at htC; clear * - hPh htSh htC hTotDiv; omega

end GlueSegments

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue

