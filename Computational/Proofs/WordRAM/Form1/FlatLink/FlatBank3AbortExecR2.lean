/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue -- proof-setup: allow-public-import Bank3SysInv, FB3AParams, FB3AGeom, SafeFrom, SafeFromP, SixCaps, DetNonQuery, FB3ASysInv appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import KindLoopWithin, KindObsLoop, ramMPrimCountAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import NoMPrimHkdfFree, KindNoHkdfLoop appear in public signatures
import Computational.Proofs.WordRAM.Compile.PmOmega
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import ProofLib.Arm64.Solvers

/-!
# Unified Bank-2 `R₂` Phase Execution & Observational Simulation (`FlatBank3AbortExecR2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `DEqS` / `runPhaseCapMP` / `FB3AObsState` helpers and re-export aliases of shared
   `FlatBank3AbortGlue` execution/monotonicity lemmas.
2. Unified `Bank3R2Ctx` engine (`Bank3R2Rel`, `bank3R2_step`, `bank3R2Phase_safe`
   parameterized over `noHkdf : Bool`, `bank3R2Phase_rel`,
   `bank3R2Fin_roundtrip_{safe,rel}`) serving BOTH 2-stage CLI (`FB3AParams`) and
   1-stage Model (`FlatModel1Params`).
3. Thin `FB3AParams` wrappers (`FB3AR2Rel`, `IsR2PreservedReg`, `fb3aR2Phase_{safeP,safe,deq}`,
   `fb3aR2Fin_roundtrip_{safeP,safe,obs}`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2

open scoped BigOperators ENNReal
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  KindNoHkdfLoop NoMPrimHkdfFree noMPrimHkdfFree_map_iff noMPrimHkdfFree_query_bind_iff
  ramMPrimWordsAt
)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (
  aflMap_liftM_probComp aflSimulateQ_restrictAnsAt_liftM_probComp
)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (
  DetNonQuery dnq_jump instrNoMemOp instrNoStore instrStraightTag instrWrittenRegs isDetRAMInstr
  reg_ne_of_val reg_not_mem_of_val reg_update_apply relocDetCode relocDetCode_length_le
  relocDetStep_dnq straightCfgRun straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_reg_frame straightCfgRun_time straightCfgRun_touched straightCfgStep straightRunOK
  straightStepOK writtenRegs
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (
  FB3AGeom FB3AParams advQuerySitesAux_getElem_of_query fb3aAbortSlot fb3aJ0 fb3aJ1 fbBhTot fbCapOn
  fbCapR1Mp fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen
  kiCapHubCore mprimGuardQueryCode mprimGuardQueryCode_length relocR2Body_length
  relocR2Body_progAt_instr relocR2Disp relocR2DispLeaves relocR2DispLeaves_length relocR2DispPC
  relocR2Instr relocR2InstrLen relocR2Off relocR2Off_succ_of_lt relocR2Off_zero relocR2QueryCode
  relocR2Target relocR2Unit
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (
  Bank3SysInv Bank3SysInv.of_val_keep FB3ASysInv SafeFrom SafeFromP SafeFromP.of_abort_dnq SixCaps
  abortSeg_safe_and_exec_gen bank3SysRegs bhDfltWF binTreeDisp_det decodeExecBool decode_inr_bhGA
  decode_inr_keyIndQuery decode_sum_cons_false decode_sum_inl_transfer encode_sum_inl_sigma_transfer
  finalHaltSeg_safe_and_exec_gen haltBridge_det_gen idxTableCode_detNonQuery kiCapHubCore_det_gen
  mprimGuard_det_gen none_not_mem_support_ramExec_of_halts out_bank_bounds queryAddrPre_det_gen
  ramCanonQueriesWhere_mono_ans ramMPrimCountAt_mono_ans ramMPrimWordsAt_mono_ans ramQueryNext
  ramRunHaltsAt_halt_pre ramRunHaltsAt_macro_absurd ramRunHaltsAt_memOK ramRunHaltsAt_mono_ans_mem
  ramRunHaltsAt_pc_lt ramRunHaltsAt_query_ans ramRunHaltsAt_query_pre ramRunHaltsAt_rand_next
  relocHaltCode_det_gen reloc_buf_bank_bounds runRestrictedSixCaps runRestrictedSixCaps_map
  runRestrictedSixCaps_pure runRestrictedSixCaps_query_inl runRestrictedSixCaps_query_inr
  simMPrimShort simulateQ_evalRAMPhase_eq_ramExec simulateQ_ramExec_query' simulateQ_ramExec_rand'
  simulateQ_simMPrimShort stepBhCounts stepSixCaps touched_lt_of_sub_ico
)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (
  KindLoopWithin RAMPhaseMPrimCountAt ramMPrimCountAt
)
open Computational.Proofs.WordRAM.Link.BankedChainExec (
  bankSz embStage embStage_injective hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit
  sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet
)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (
  RAMDataFits fA fR fR_injective linkRegs packBits_mem_lt queryAddrPre queryAddrPre_length
  ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regBank regBankSz regCur
  regOne regOutLen regOutPtr regRetIdx regSrcB regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg unpackWords_bank_eq writeWords_bank_eq writeWords_out
)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (
  extractBoolBitCode idxTableCode loadBoolAtBankCode regHubCaller
)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (
  advDispFuel advDispFuel_le_of_lt_pow advQuerySitesAux le_two_pow_advDispFuel mapCond
)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (bhGame)
open OracleComp (support_simulateQ_subset)
open _root_.MainSecurity (
  BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMMacros RAMProgram RAMSnapshot RAMStep
  ShortAnsAt ansBudgetSum decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere ramLoad
  ramRunHaltsAt ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords
)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Setup keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))
local notation:max "AnsB " ℓ:arg Pt:arg ansK:arg => ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
local notation:max "OCAns " S:arg ansK:arg => OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK)
local notation:max "Emb2 " hr₂:arg i:arg => fR (embStage fb3aJ1 hr₂ i)
local notation:max "ShortA " sp:arg b:arg q:arg => { a : OracleSpec.Range sp q // ShortAnsAt sp b q a }
local notation:max "CapsAt " d:arg c:arg =>
  RAMData.regs d fbCapR2Mp = c.1 ∧ RAMData.regs d fbCapRo = c.2.1 ∧
  RAMData.regs d fbCapSend = c.2.2.1 ∧ RAMData.regs d fbCapRecv = c.2.2.2.1 ∧
  RAMData.regs d fbCapOn = c.2.2.2.2.1 ∧ RAMData.regs d fbCapTot = c.2.2.2.2.2
local notation:max "R2Canon " S:arg =>
  (fun _ qbs => match qbs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
local notation:max "EncPair " W:arg q:arg a:arg =>
  BitCodec.encode (⟨q, a⟩ : Sigma (OracleSpec.Range W))

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Re-Exports, `runPhaseCapMP`, `DEqS` & Bank-2 Observational State Machine -/

section SimHelpers

export Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
  (decode_sum_inl_transfer encode_sum_inl_sigma_transfer)

theorem fb3aDecode_inr_bhGA {α : Type} [BitCodec α] {S : Setup} {ℓ : ℕ} (gq : (BhGA S ℓ).Domain) :
    BitCodec.decode (α := α ⊕ (BhGA S ℓ).Domain) (true :: BitCodec.encode gq) =
      some (.inr gq, []) :=
  decode_inr_bhGA gq

theorem fb3aRamRunHaltsAt_mono_ans_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : spec.Domain → ℕ}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q) {mem₁ mem₂ : Finset ℕ → Prop} (hMem : ∀ s, mem₁ s → mem₂ s)
    {post : List Bool → RAMSnapshot r → Prop} {fuel : ℕ} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ans₂ mem₁ post fuel c) :
    ramRunHaltsAt spec w p maxTime Q S ans₁ mem₂ post fuel c :=
  ramRunHaltsAt_mono_ans_mem hLe hMem h

theorem fb3aRamCanonQueriesWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {P : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) {fuel : ℕ} {c : RAMCfg r}
    (h : ramCanonQueriesWhere spec w P p maxTime ans₂ fuel c) :
    ramCanonQueriesWhere spec w P p maxTime ans₁ fuel c :=
  ramCanonQueriesWhere_mono_ans hLe h

theorem fb3aRamMPrimCountAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : spec.Domain → ℕ}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q) {fuel c_mp : ℕ} {c : RAMCfg r}
    (h : ramMPrimCountAt spec w p maxTime ans₂ fuel c_mp c) :
    ramMPrimCountAt spec w p maxTime ans₁ fuel c_mp c :=
  ramMPrimCountAt_mono_ans hLe h

theorem fb3aRamMPrimWordsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : spec.Domain → ℕ}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q) {fuel w_mp : ℕ} {c : RAMCfg r}
    (h : ramMPrimWordsAt spec w p maxTime ans₂ fuel w_mp c) :
    ramMPrimWordsAt spec w p maxTime ans₁ fuel w_mp c :=
  ramMPrimWordsAt_mono_ans hLe h

theorem fb3aNone_not_mem_support_ramExec_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {fuel : ℕ} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansB memOK post fuel c) :
    none ∉ support (SimAns spec ansB (ramExec (spec := spec) w p maxTime c)) :=
  none_not_mem_support_ramExec_of_halts h

theorem fb3aSimulateQ_evalRAMPhase_eq_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r w t_act t_decl Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀) (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀) :
    SimAns spec ansB (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs) =
    (fun o : Option (List Bool × RAMCfg r) =>
      match o with
      | some (out, c) => (out, ⟨c.data, c.touched⟩)
      | none => ([], RAMSnapshot.empty r)) <$>
      SimAns spec ansB (ramExec (spec := spec) w p t_act c₀) :=
  (simulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH).trans
    (congrArg (· <$> _) (funext fun o => by cases o <;> rfl))

noncomputable abbrev fb3aSimMPrimShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) :=
  simMPrimShort hPt MP hP hSpqr W ansW

theorem fb3aSimulateQ_simMPrimShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    SimAns W ansW (simulateQ (simMPrimAdv ℓ Pt MP W) oa) =
      simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr W ansW)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W)
          (ansBudgetSum (mprimAnsBudget ℓ) ansW)) oa) :=
  (simulateQ_simMPrimShort hPt MP hP hSpqr ansW oa).symm

/-- `fb3aSimMPrimShort` sends uniform coin queries `.inl u` directly to uniform coin queries. -/
theorem fb3aSimMPrimShort_inl {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitPair W]
    (ansW : W.Domain → ℕ) (u : ℕ) :
    fb3aSimMPrimShort hPt MP hP hSpqr W ansW (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inl u)) := rfl

/-- Support-aware congruence for `DEqS` bind. -/
theorem fb3aDeqS_bind_of_mem_support {ι α β : Type} {W' : OracleSpec ι}
    (X : OracleComp (unifSpec + W') α) {f g : α → OracleComp (unifSpec + W') β}
    (h : ∀ a ∈ support X, DEqS (advCoin W') (f a) (g a)) :
    DEqS (advCoin W') (X >>= f) (X >>= g) := by
  conv_lhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := X), bind_map_left]
  conv_rhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := X), bind_map_left]
  exact DEqS.bind (DEqS.refl _) fun x => h x.1 x.2

/-- Single discarded coin draw is `DEqS`-equivalent to `pure v₀`. -/
theorem fb3aDeqS_coin_const {ι : Type} (W' : OracleSpec ι) {α : Type} (n : ℕ) (v₀ : α) :
    DEqS (advCoin W') ((OracleSpec.query (spec := unifSpec + W') (.inl n) :
        OracleComp (unifSpec + W') (Fin (n + 1))) >>= fun _ => pure v₀)
      (pure v₀) := by
  intro σ impl hc s
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_pure]
  have hc_n : (impl (.inl n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n]) := by
    have hcu := hc n s; rw [advCoin, simulateQ_HasQuery_query] at hcu; exact hcu
  have hConst : (((fun u => (u, s)) <$> ($[0..n] : ProbComp (Fin (n + 1)))) >>=
      fun p => (pure (v₀, p.2) : ProbComp (α × σ))) =ᵈ (pure (v₀, s) : ProbComp (α × σ)) := by
    simp only [bind_map_left]; exact OracleComp.EvalDistEq.bind_const _ _
  exact (EvalDistEq.bind hc_n fun p => EvalDistEq.refl (pure (v₀, p.2) : ProbComp _)).trans hConst

/-- Un-clamped `keyIndSpec S` counterpart of `runRestrictedSixCaps`. -/
@[expose] def fb3aRunPhaseCapMP {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (oa : OracleComp (unifSpec + (WKI ℓ Pt S)) α) :
    SixCaps → OComp (keyIndSpec S) (Option (α × SixCaps)) :=
  OracleComp.construct (C := fun _ => SixCaps → OComp (keyIndSpec S) (Option (α × SixCaps)))
    (fun x caps => pure (some (x, caps)))
    (fun t _ r caps =>
      match t with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
              OComp (keyIndSpec S) (Fin (u + 1))) >>= fun v => r v caps
      | .inr q =>
          match stepSixCaps n_ki caps q with
          | none => pure none
          | some caps' => (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr q)) >>= fun a => r a caps')
    oa

theorem fb3aSimulateQ_restrictAnsAt_runPhaseCapMP {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + (WKI ℓ Pt S)) α) (caps : SixCaps) :
    SimAns (keyIndSpec S) ansK (fb3aRunPhaseCapMP n_ki MP oa caps) =
      simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
        (runRestrictedSixCaps n_ki (simulateQ (restrictAnsAt (spec := WKI ℓ Pt S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK)) oa)
          caps) := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure x => simp [fb3aRunPhaseCapMP, runRestrictedSixCaps]
  | query_bind t mx ih =>
      let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
      let S' := unifSpec + specAnsAt (WKI ℓ Pt S) ansB
      have hResQ : ∀ (q : (WKI ℓ Pt S).Domain)
          (k : (WKI ℓ Pt S).Range q → OracleComp (unifSpec + (WKI ℓ Pt S)) α),
          SimAns (WKI ℓ Pt S) ansB (liftM ((unifSpec + (WKI ℓ Pt S)).query (.inr q)) >>= k) =
          ((OracleSpec.query (spec := S') (.inr q) : OracleComp S' _) >>= fun ans =>
            SimAns (WKI ℓ Pt S) ansB (k ans.1)) :=
        fun _ _ => by simp [restrictAnsAt]; rfl
      rcases t with u | (mp | kq)
      · have hR : SimAns (WKI ℓ Pt S) ansB
            (liftM ((unifSpec + (WKI ℓ Pt S)).query (.inl u)) >>= mx) =
            ((OracleSpec.query (spec := S') (.inl u) : OracleComp S' _) >>= fun v =>
              SimAns (WKI ℓ Pt S) ansB (mx v)) := by
          simp [restrictAnsAt]; rfl
        rw [hR, runRestrictedSixCaps_query_inl]
        change SimAns (keyIndSpec S) ansK
            ((OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OComp (keyIndSpec S) _) >>=
              fun v => fb3aRunPhaseCapMP n_ki MP (mx v) caps) = _
        simp only [simulateQ_bind, simulateQ_query, restrictAnsAt, fb3aSimMPrimShort, simMPrimShort]
        exact congrArg _ (funext fun v => ih v caps)
      · rw [hResQ (.inl mp) mx, runRestrictedSixCaps_query_inr]
        change SimAns (keyIndSpec S) ansK (match stepSixCaps n_ki caps (.inl mp) with
             | none => pure none
             | some caps' => simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp)) >>=
                 fun a => fb3aRunPhaseCapMP n_ki MP (mx a) caps') = _
        cases stepSixCaps n_ki caps (.inl mp) with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, fb3aSimMPrimShort, simMPrimShort,
              OracleQuery.input_query, OracleQuery.cont_query, id_map]
            let impl := primImpl MP.P +
              SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
                MP.sP.decT MP.sP.lam
            have hA : SimAns (keyIndSpec S) ansK
                (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
                (liftM (impl mp) : OCAns S ansK _) := by
              rcases mp with p | p <;> exact aflSimulateQ_restrictAnsAt_liftM_probComp ansK _
            have hSub : ∀ {β γ : Type} {P : β → Prop} (X : ProbComp β)
                (f : Subtype (MonadAttach.CanReturn X) → { a : β // P a })
                (hf : ∀ x, (f x).1 = x.1)
                (k : β → OCAns S ansK γ),
                ((liftM (f <$> MonadAttach.attach X) : OracleComp _ _) >>= fun ans => k ans.1) =
                ((liftM X : OracleComp _ _) >>= k) := fun X f hf k => by
              rw [← aflMap_liftM_probComp, bind_map_left]
              have hEq : (fun x => k (f x).1) = (fun x => k x.1) := funext fun x => by rw [hf x]
              rw [hEq, ← bind_map_left (f := Subtype.val), aflMap_liftM_probComp,
                WeaklyLawfulMonadAttach.map_attach]
            refine Eq.trans ?_ (hSub (P := ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp))
              (impl mp) _ (fun _ => rfl)
              (fun v => simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
                (runRestrictedSixCaps n_ki (SimAns (WKI ℓ Pt S) ansB (mx v)) caps'))).symm
            rw [hA]
            exact bind_congr fun v => ih v caps'
      · rw [hResQ (.inr kq) mx, runRestrictedSixCaps_query_inr]
        change SimAns (keyIndSpec S) ansK (match stepSixCaps n_ki caps (.inr kq) with
             | none => pure none
             | some caps' => simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inr kq)) >>=
                 fun a => fb3aRunPhaseCapMP n_ki MP (mx a) caps') = _
        cases stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) n_ki caps (.inr kq) with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, simulateQ_HasQuery_query, simMPrimAdv,
              fb3aSimMPrimShort, simMPrimShort, restrictAnsAt, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, bind_map_left]
            exact bind_congr fun ans => ih ans.1 caps'

theorem fb3aSupport_runPhaseCapMP_subset {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + (WKI ℓ Pt S)) α) (caps : SixCaps)
    {x : α} {caps' : SixCaps}
    (h : some (x, caps') ∈ support (SimAns (keyIndSpec S) ansK
      (fb3aRunPhaseCapMP n_ki MP oa caps))) :
    x ∈ support (SimAns (keyIndSpec S) ansK
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa)) := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure a =>
      simp only [fb3aRunPhaseCapMP, OracleComp.construct_pure, simulateQ_pure] at h ⊢
      supp_solve
  | query_bind t mx ih =>
      rcases t with u | q
      · change some (x, caps') ∈ support (SimAns (keyIndSpec S) ansK
            ((OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
              OComp (keyIndSpec S) (Fin (u + 1))) >>=
              fun v => fb3aRunPhaseCapMP n_ki MP (mx v) caps)) at h
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
          simulateQ_query, restrictAnsAt, simMPrimAdv] at h ⊢
        supp_solve [ih]
      · change some (x, caps') ∈ support (SimAns (keyIndSpec S) ansK
            (match stepSixCaps n_ki caps q with
             | none => pure none
             | some c1 => simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr q) >>=
                 fun a => fb3aRunPhaseCapMP n_ki MP (mx a) c1)) at h
        cases hSt : stepSixCaps n_ki caps q with
        | none => rw [hSt] at h; simp only [simulateQ_pure] at h; supp_solve
        | some c1 =>
            rw [hSt] at h
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
              simulateQ_query] at h ⊢
            supp_solve [ih]

theorem fb3aSupport_runRestrictedSixCaps_fst {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (WKI ℓ Pt S).Domain → ℕ} {α : Type}
    (X : OComp (specAnsAt (WKI ℓ Pt S) ansB) α) (caps : SixCaps) {x : α} {caps' : SixCaps}
    (h : some (x, caps') ∈ support (runRestrictedSixCaps n_ki X caps)) :
    x ∈ support X := by
  induction X using OracleComp.inductionOn generalizing caps with
  | pure a =>
      simp only [runRestrictedSixCaps_pure] at h ⊢
      supp_solve
  | query_bind t mx ih =>
      rcases t with u | q
      · rw [runRestrictedSixCaps_query_inl] at h
        supp_solve [ih]
      · rw [runRestrictedSixCaps_query_inr] at h
        cases hSt : stepSixCaps n_ki caps q with
        | none => rw [hSt] at h; supp_solve
        | some c1 => rw [hSt] at h; supp_solve [ih]

theorem fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {r w t_act t_decl Q S_mem : ℕ} {p_R : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀) (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt (WKI ℓ Pt S) w p_R t_act Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) ansK) memOK post fuel c₀)
    (caps : SixCaps)
    {G : (List Bool × RAMSnapshot r) × SixCaps → OCAns S ansK Bool} :
    (SimAns (keyIndSpec S) ansK (fb3aRunPhaseCapMP n_ki MP
        (evalRAMPhase (spec := WKI ℓ Pt S) w RAMMacros.none p_R t_decl snap bs)
        caps) >>= fun o => match o with | none => pure false | some p => G p) =
    (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki (simulateQ (restrictAnsAt (spec := WKI ℓ Pt S)
          (ansBudgetSum (mprimAnsBudget ℓ) ansK))
          (ramExec (spec := WKI ℓ Pt S) w p_R t_act c₀)) caps) >>= fun o =>
      match o with
      | none => pure false
      | some (some (out_R, c_end), caps_ex) => G ((out_R, ⟨c_end.data, c_end.touched⟩), caps_ex)
      | some (none, _) => pure false) := by
  rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP n_ki hPt MP hP hSpqr ansK _ caps,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH, runRestrictedSixCaps_map,
    simulateQ_map, bind_map_left]
  have hNoNone := fb3aNone_not_mem_support_ramExec_of_halts hH
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => rfl
  | some p =>
      rcases p with ⟨o_exec, caps_ex⟩
      cases o_exec with
      | some _ => rfl
      | none =>
          exfalso
          have hSub := support_simulateQ_subset _ _ ho
          exact hNoNone (fb3aSupport_runRestrictedSixCaps_fst n_ki _ caps hSub)

theorem kindLoopWithin_finish_spec {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO S_R fuel c0 c1 T_rem c_rem W_rem : ℕ} {R : OracleRAMTransducer}
    {snap : RAMSnapshot R.r}
    (h : KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap)
    (b_out : Bool) :
    let W_chal := WKI ℓ Pt S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    ∃ tF cF wF : ℕ, tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
      MainSecurity.RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
        (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      MainSecurity.RAMPhaseCanonQueriesWhere W_chal w R2Canon S
        R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
      Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.RAMPhaseMPrimWordsAt
        W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out) := by
  cases fuel with
  | zero => exact h b_out
  | succ _ => exact h.1 b_out

/-- Live Bank-2 observational state between `R₁`'s `BhGA` queries: `(snap2, caps, fuel_bh, c0, c1)`. -/
abbrev FB3AObsLive (P : FB3AParams) : Type := RAMSnapshot P.R₂.r × SixCaps × ℕ × ℕ × ℕ

/-- `Option (FB3AObsLive P)` (`none` = absorbing abort state returning `bhDfltWF` and `false`). -/
abbrev FB3AObsState (P : FB3AParams) : Type := Option (FB3AObsLive P)

/-- Observational Bank-2 `R₂.initP` step matching `P.prog` after `bootSeg`. -/
@[expose] def fb3aObsInitComp {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    OComp (keyIndSpec S) (FB3AObsState P) :=
  fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none
      P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()))
    (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap) >>= fun o =>
  match o with
  | none => pure none
  | some ((_, snap₀), caps₁) =>
      pure (some (snap₀, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))

/-- Observational Bank-2 `R₂.handleP` handler matching `r1GameQSeg → r2HandleSeg → r1GameRetSeg`. -/
@[expose] def fb3aObsHandleImpl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (BhGA S ℓ) (StateT (FB3AObsState P) (OComp (keyIndSpec S))) :=
  QueryImpl.mk fun gq => StateT.mk fun st =>
    match st with
    | none => pure (bhDfltWF S ℓ gq, none)
    | some (snap, caps, fuel_bh, c0, c1) =>
        if (BitCodec.encode gq).length ≤ P.nIO then
          match stepBhCounts fuel_bh c0 c1 gq with
          | none => pure (bhDfltWF S ℓ gq, none)
          | some (fuel', c0', c1') =>
              fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none
                  P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq)
                  snap (BitCodec.encode gq))
                caps >>= fun o =>
              match o with
              | none => pure (bhDfltWF S ℓ gq, none)
              | some ((out_R, snap'), caps') =>
                  if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then
                    pure (bhDfltWF S ℓ gq, none)
                  else
                    pure ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
        else pure (bhDfltWF S ℓ gq, none)

/-- Observational Bank-2 `R₂.finishP` step matching `r1HaltSeg → r2FinSeg → finalHaltSeg`. -/
@[expose] def fb3aObsFinComp {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    Bool × FB3AObsState P → OComp (keyIndSpec S) Bool
  | (_, none) => pure false
  | (b_out, some (snap, caps, _, _, _)) =>
      fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none
          P.R₂.finishP P.R₂.tFin snap (BitCodec.encode b_out))
        caps >>= fun o =>
      match o with
      | none => pure false
      | some ((out_R, _), _) => pure (decodeOrDefault false out_R)

end SimHelpers

/-! ## §2. Unified `Bank3R2Ctx` Engine (Shared by CLI `FB3AParams` and Model `FlatModel1Params`) -/

local macro "b3r2_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, bank3SysRegs, sysReg, fR, fA, regZero, regOne, regW, regBank,
      regBankSz, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
      regTmp3, regCur, regSrcB, regHubCaller, regAdvSaveOut, regAdvSaveRet,
      regAdvSaveQLen, sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, embStage, rChain, hrChain, linkRegs,
      writtenRegs, instrWrittenRegs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true, Fin.val_mk, Fin.val_zero, Fin.val_one,
      List.append_nil, List.cons_append, List.nil_append]
    try decide
    try pm_omega))

local macro "b3r2_eval_regs" : tactic =>
  `(tactic| (
    simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg, fR,
      regAPtr, regALen, regAOut, regRetIdx, regTmp1, regTmp2, regHubCaller, hrChain, rChain,
      embStage, fb3aJ1, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]))

section UnifiedBank3R2

/-- Shared Bank-2 `R₂` execution context for both 2-stage CLI (`FB3AParams`) and 1-stage Model
(`FlatModel1Params`). -/
structure Bank3R2Ctx where
  w : ℕ
  slotWords : ℕ
  n_ki : ℕ
  r_A : ℕ
  R₂ : OracleRAMTransducer
  hr₂ : R₂.r ≤ 256
  abortPC : ℕ
  kiCapHubPC : ℕ
  r2InitDisp : ℕ
  r2HandleDisp : ℕ
  r2FinDisp : ℕ
  prog : RAMProgram (linkRegs rChain r_A)
  G : FB3AGeom w slotWords
  hAbP : ProgAt prog abortPC
    [.const regAPtr (fb3aAbortSlot w slotWords), .store regAPtr regZero, .halt regAPtr regOne]
  hKiP : ProgAt prog kiCapHubPC (kiCapHubCore abortPC kiCapHubPC ++
      idxTableCode (regHubCaller hrChain) regTmp1 0 [r2InitDisp, r2HandleDisp, r2FinDisp] abortPC)

/-- Unified 5-system-register Bank-2 lockstep relation for `relocR2Unit`. -/
@[expose] def Bank3R2Rel (C : Bank3R2Ctx) (caps : SixCaps)
    (c_R : RAMCfg C.R₂.r) (c_L : CCfg C.r_A) : Prop :=
  Bank3SysInv C.w C.n_ki c_L.data ∧ RAMDataFits C.w c_L.data ∧
  c_L.data.regs regBank = 2 * bankSz C.w ∧ c_L.data.regs fbCapR2Mp = caps.1 ∧
  c_L.data.regs fbCapRo = caps.2.1 ∧ c_L.data.regs fbCapSend = caps.2.2.1 ∧
  c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧ c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧
  c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  (∀ i : Fin C.R₂.r, c_L.data.regs (Emb2 C.hr₂ i) = c_R.data.regs i) ∧
  (∀ addr < bankSz C.w, c_L.data.mem (2 * bankSz C.w + addr) = c_R.data.mem addr)

/-- Disjointness contract for a preserved-register predicate across `relocR2Unit` + `kiCapHubSeg`. -/
@[expose] def R2PresDisj (C : Bank3R2Ctx) (IsPres : CReg C.r_A → Prop) : Prop :=
  ∀ {rg x : CReg C.r_A}, IsPres rg →
    (x.val < 23 ∨ (64 ≤ x.val ∧ x.val ≤ 69) ∨ (406 ≤ x.val ∧ x.val < 406 + C.R₂.r)) → rg ≠ x

private theorem R2PresDisj.val_bounds {C : Bank3R2Ctx} {IsPres : CReg C.r_A → Prop}
    (hPD : R2PresDisj C IsPres) {rg : CReg C.r_A} (hP : IsPres rg) :
    23 ≤ rg.val ∧ (rg.val < 64 ∨ 69 < rg.val) ∧ (rg.val < 406 ∨ 406 + C.R₂.r ≤ rg.val) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact hPD hP (Or.inl (by pm_omega)) rfl
  · by_contra h
    exact hPD hP (Or.inr (Or.inl (by pm_omega))) rfl
  · by_contra h
    exact hPD hP (Or.inr (Or.inr (by pm_omega))) rfl

private theorem R2PresDisj.ne_embR2 {C : Bank3R2Ctx} {IsPres : CReg C.r_A → Prop}
    (hPD : R2PresDisj C IsPres) {rg : CReg C.r_A} (hP : IsPres rg) (i : Fin C.R₂.r) :
    rg ≠ Emb2 C.hr₂ i :=
  hPD hP (Or.inr (Or.inr ⟨by b3r2_reg_val, by
    have := i.isLt
    b3r2_reg_val⟩))

private theorem Bank3R2Rel.regs {C : Bank3R2Ctx} {caps : SixCaps}
    {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A} (h : Bank3R2Rel C caps c_R c_L) :
    ∀ i : Fin C.R₂.r, c_L.data.regs (Emb2 C.hr₂ i) = c_R.data.regs i :=
  h.2.2.2.2.2.2.2.2.2.1

private theorem Bank3R2Rel.mem {C : Bank3R2Ctx} {caps : SixCaps}
    {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A} (h : Bank3R2Rel C caps c_R c_L) :
    ∀ u < bankSz C.w, c_L.data.mem (2 * bankSz C.w + u) = c_R.data.mem u :=
  h.2.2.2.2.2.2.2.2.2.2

private theorem embR2_ne_of_val (C : Bank3R2Ctx) {x : CReg C.r_A}
    (hx : x.val < 406) (d : Fin C.R₂.r) :
    x ≠ Emb2 C.hr₂ d :=
  reg_ne_of_val (by b3r2_reg_val)

private theorem capsAt_of_keep {r_A : ℕ} {d₁ d₂ : RAMData (linkRegs rChain r_A)} {caps : SixCaps}
    (h : CapsAt d₁ caps)
    (hKeep : ∀ rg : CReg r_A, rg.val ∈ ([64, 65, 66, 67, 68, 69] : List ℕ) → d₂.regs rg = d₁.regs rg) :
    CapsAt d₂ caps :=
  ⟨(hKeep _ (by b3r2_reg_val)).trans h.1, (hKeep _ (by b3r2_reg_val)).trans h.2.1,
   (hKeep _ (by b3r2_reg_val)).trans h.2.2.1, (hKeep _ (by b3r2_reg_val)).trans h.2.2.2.1,
   (hKeep _ (by b3r2_reg_val)).trans h.2.2.2.2.1, (hKeep _ (by b3r2_reg_val)).trans h.2.2.2.2.2⟩

private theorem Bank3R2Rel.of_low {C : Bank3R2Ctx} {caps : SixCaps}
    {c_R c_R' : RAMCfg C.R₂.r} {c_L c_L' : CCfg C.r_A} (hRel : Bank3R2Rel C caps c_R c_L)
    (hKeep : ∀ rg : CReg C.r_A,
      rg.val ∈ ([0, 1, 2, 3, 4, 62, 64, 65, 66, 67, 68, 69] : List ℕ) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits C.w c_L'.data)
    (hEmb' : ∀ i : Fin C.R₂.r, c_L'.data.regs (Emb2 C.hr₂ i) = c_R'.data.regs i)
    (hMem' : ∀ u < bankSz C.w, c_L'.data.mem (2 * bankSz C.w + u) = c_R'.data.mem u) :
    Bank3R2Rel C caps c_R' c_L' :=
  ⟨hRel.1.of_eq (hKeep regZero (by b3r2_reg_val)) (hKeep regOne (by b3r2_reg_val))
      (hKeep regW (by b3r2_reg_val)) (hKeep regBankSz (by b3r2_reg_val))
      (hKeep fbMaxKiLen (by b3r2_reg_val)),
    hFits', (hKeep regBank (by b3r2_reg_val)).trans hRel.2.2.1,
    (hKeep fbCapR2Mp (by b3r2_reg_val)).trans hRel.2.2.2.1,
    (hKeep fbCapRo (by b3r2_reg_val)).trans hRel.2.2.2.2.1,
    (hKeep fbCapSend (by b3r2_reg_val)).trans hRel.2.2.2.2.2.1,
    (hKeep fbCapRecv (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.1,
    (hKeep fbCapOn (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep fbCapTot (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1, hEmb', hMem'⟩

theorem r2_ramDataFits_query_after {r w : ℕ} {d : RAMData r}
    (hFits : RAMDataFits w d) (outLen : Fin r) (outAddr : ℕ) (bits : List Bool)
    (hF1 : Fits w bits.length) :
    RAMDataFits w ⟨Function.update d.regs outLen bits.length, writeWords d.mem outAddr (packBits w bits)⟩ :=
  ⟨fun rg => by
    dsimp only; by_cases h : rg = outLen
    · subst h; rw [Function.update_self]; exact hF1
    · rw [Function.update_of_ne h]; exact hFits.1 rg,
   fun addr => by
    dsimp only
    by_cases hIn : outAddr ≤ addr ∧ addr < outAddr + (packBits w bits).length
    · have hGet := Computational.Proofs.WordRAM.Link.NativePhaseReloc.writeWords_in
        d.mem outAddr (packBits w bits) (addr - outAddr) (by pm_omega)
      rw [show outAddr + (addr - outAddr) = addr by pm_omega] at hGet
      rw [hGet]; exact packBits_mem_lt bits (List.getElem_mem _)
    · rw [writeWords_out _ _ _ _ (by pm_omega)]; exact hFits.2 addr⟩

theorem Bank3R2Rel.set_embR2 {C : Bank3R2Ctx} {caps : SixCaps}
    {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A} (hRel : Bank3R2Rel C caps c_R c_L)
    (d : Fin C.R₂.r) {v : ℕ} (hv : Fits C.w v) (c_R' : RAMCfg C.R₂.r) (c_L' : CCfg C.r_A)
    (hdR : c_R'.data = c_R.data.set d v)
    (hdL : c_L'.data = c_L.data.set (Emb2 C.hr₂ d) v) :
    Bank3R2Rel C caps c_R' c_L' :=
  hRel.of_low (fun rg hrg => by
      have hLo : rg.val < 406 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; pm_omega
      rw [hdL]; simp [RAMData.set, Function.update_of_ne (embR2_ne_of_val C hLo d)])
    ⟨fun rg => by
      rw [hdL]; dsimp only [RAMData.set]
      by_cases h : rg = Emb2 C.hr₂ d
      · subst h; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne h]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩
    (fun i => by
      rw [hdL, hdR]; dsimp only [RAMData.set]
      by_cases hEq : i = d
      · subst hEq; simp
      · rw [Function.update_of_ne (fun h => hEq (embStage_injective fb3aJ1 C.hr₂ (fR_injective h))),
            Function.update_of_ne hEq]; exact hRel.2.2.2.2.2.2.2.2.2.1 i)
    (fun addr haddr => by rw [hdL, hdR]; exact hRel.2.2.2.2.2.2.2.2.2.2 addr haddr)

theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc₀ : ℕ) (rem : RAMProgram r), (advQuerySitesAux pc₀ rem).length ≤ rem.length
  | _, [] => le_rfl
  | pc₀, x :: xs => by
      have ih := advQuerySitesAux_length_le (pc₀ + 1) xs
      cases x <;> simp [advQuerySitesAux] <;> pm_omega

private abbrev R2CanonPred (S : Setup) : ℕ → List Bool → Prop :=
  fun _ qbs => match qbs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

private structure R2PhaseCtx (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (C : Bank3R2Ctx) (IsPres : CReg C.r_A → Prop) where
  hPD : R2PresDisj C IsPres
  p_R : RAMProgram C.R₂.r
  phIdx : ℕ
  basePC : ℕ
  exitPC : ℕ
  hPh : phIdx < 3
  hDispTgt : ([C.r2InitDisp, C.r2HandleDisp, C.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R
  hLen40 : p_R.length < 2 ^ 40
  hnKiFit : C.n_ki + 1 < 2 ^ C.w
  hProg : ProgAt C.prog basePC (relocR2Unit C.hr₂ phIdx basePC exitPC C.kiCapHubPC C.abortPC p_R)
  maxTime_R : ℕ
  Q_R : ℕ
  S_R : ℕ
  maxTime_L : ℕ
  ansB : (WKI ℓ Pt S).Domain → ℕ
  post_R : List Bool → RAMSnapshot C.R₂.r → Prop

local macro "b3_ne" : term => `(reg_ne_of_val (by b3r2_reg_val))
local macro "b3_nmem" : term => `(reg_not_mem_of_val (by b3r2_reg_val))

section R2Engine

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {C : Bank3R2Ctx} {IsPres : CReg C.r_A → Prop}

private structure R2Good (E : R2PhaseCtx S ℓ Pt C IsPres) (fuel c_mp w_mp : ℕ) (caps : SixCaps)
    (c_R : RAMCfg C.R₂.r) (c_L : CCfg C.r_A) : Prop where
  hH : ramRunHaltsAt (WKI ℓ Pt S) C.w E.p_R E.maxTime_R E.Q_R E.S_R E.ansB
    (fun s => ∀ a ∈ s, a < bankSz C.w) E.post_R fuel c_R
  hCan : ramCanonQueriesWhere (WKI ℓ Pt S) C.w (R2CanonPred S) E.p_R E.maxTime_R E.ansB fuel c_R
  hCnt : ramMPrimCountAt (WKI ℓ Pt S) C.w E.p_R E.maxTime_R E.ansB fuel c_mp c_R
  hWds : ramMPrimWordsAt (WKI ℓ Pt S) C.w E.p_R E.maxTime_R E.ansB fuel w_mp c_R
  hFitsR : RAMDataFits C.w c_R.data
  hRel : Bank3R2Rel C caps c_R c_L
  hpcL : c_L.pc = E.basePC + relocR2Off E.p_R c_R.pc

private structure R2Delta (c_L c_L' : CCfg C.r_A) : Prop where
  hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz C.w) (3 * bankSz C.w)
  hMemOut : ∀ addr, (addr < 2 * bankSz C.w ∨ 3 * bankSz C.w ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr
  hPres : ∀ rg, IsPres rg → c_L'.data.regs rg = c_L.data.regs rg

private structure R2Exit (E : R2PhaseCtx S ℓ Pt C IsPres)
    (c_mp w_mp : ℕ) (caps : SixCaps) (c_R : RAMCfg C.R₂.r) (c_L : CCfg C.r_A)
    (out_R : List Bool) (c_R_end : RAMCfg C.R₂.r) (c_exit : CCfg C.r_A)
    (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ) : Prop where
  hpc : c_exit.pc = E.exitPC
  hPost : E.post_R out_R ⟨c_R_end.data, c_R_end.touched⟩
  hFits : RAMDataFits C.w c_R_end.data
  hRel : Bank3R2Rel C caps_ex c_R_end c_exit
  hOutEq : unpackWords C.w c_exit.data.mem (c_exit.data.regs regOutPtr)
    (c_exit.data.regs regOutLen) = out_R
  hOutB : 2 * bankSz C.w ≤ c_exit.data.regs regOutPtr ∧
    c_exit.data.regs regOutPtr + wordsFor C.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz C.w
  hCMp : c_mp_ex ≤ c_mp
  hWMp : w_mp_ex ≤ w_mp
  hCap : caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2
  hTime : c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
    c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3
  hTc : ∀ a ∈ c_exit.touched, a < 4 * bankSz C.w
  hMemOut : ∀ addr, (addr < 2 * bankSz C.w ∨ 3 * bankSz C.w ≤ addr) →
    c_exit.data.mem addr = c_L.data.mem addr
  hPres : ∀ rg, IsPres rg → c_exit.data.regs rg = c_L.data.regs rg

private theorem R2Exit.lift {E : R2PhaseCtx S ℓ Pt C IsPres}
    {c_mp c_mp' w_mp w_mp' : ℕ} {caps caps' : SixCaps}
    {c_R c_R' : RAMCfg C.R₂.r} {c_L c_L' : CCfg C.r_A}
    {out_R : List Bool} {c_R_end : RAMCfg C.R₂.r} {c_exit : CCfg C.r_A}
    {caps_ex : SixCaps} {c_mp_ex w_mp_ex : ℕ}
    (hEx : R2Exit E c_mp' w_mp' caps' c_R' c_L' out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex)
    (hD : R2Delta (C := C) (IsPres := IsPres) c_L c_L')
    (hCM : c_mp' ≤ c_mp) (hWM : w_mp' ≤ w_mp) (hCapM : caps'.2.2.2.2.2 ≤ caps.2.2.2.2.2)
    (hTB : c_L'.time + 2 * (E.maxTime_R - c_R'.time) + 12 * c_mp' + 140 * caps'.2.2.2.2.2 ≤
      c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2) :
    R2Exit E c_mp w_mp caps c_R c_L out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex :=
  ⟨hEx.hpc, hEx.hPost, hEx.hFits, hEx.hRel, hEx.hOutEq, hEx.hOutB,
   Nat.le_trans hEx.hCMp hCM, Nat.le_trans hEx.hWMp hWM, Nat.le_trans hEx.hCap hCapM,
   by
     have := hEx.hTime
     pm_omega,
   hEx.hTc,
   fun a ha => (hEx.hMemOut a ha).trans (hD.hMemOut a ha),
   fun rg hP => (hEx.hPres rg hP).trans (hD.hPres rg hP)⟩

private abbrev R2ExecR (E : R2PhaseCtx S ℓ Pt C IsPres) (x : RAMCfg C.R₂.r) :=
  SimAns (WKI ℓ Pt S) E.ansB (ramExec (spec := WKI ℓ Pt S) C.w E.p_R E.maxTime_R x)

private abbrev R2ExecL (E : R2PhaseCtx S ℓ Pt C IsPres) (x : CCfg C.r_A) :=
  SimAns (WKI ℓ Pt S) E.ansB (ramExec (spec := WKI ℓ Pt S) C.w C.prog E.maxTime_L x)

private structure R2PhaseHooks (E : R2PhaseCtx S ℓ Pt C IsPres)
    (Inv : RAMCfg C.R₂.r → Prop)
    (Supp : SixCaps → RAMCfg C.R₂.r → List Bool → RAMCfg C.R₂.r → SixCaps → Prop)
    (Goal : ℕ → ℕ → SixCaps → RAMCfg C.R₂.r → CCfg C.r_A → Prop)
    (ExitGoal : List Bool → RAMCfg C.R₂.r → CCfg C.r_A → SixCaps → ℕ → ℕ → Prop) : Prop where
  hDet : ∀ {c_mp w_mp : ℕ} {caps : SixCaps} {c_R c_R' : RAMCfg C.R₂.r} {c_L c_L' : CCfg C.r_A},
    Inv c_R →
    ramExec (spec := WKI ℓ Pt S) C.w E.p_R E.maxTime_R c_R =
      ramExec (spec := WKI ℓ Pt S) C.w E.p_R E.maxTime_R c_R' →
    DetNonQuery C.w C.prog E.maxTime_L c_L c_L' →
    (Inv c_R' → (∀ o c' k, Supp caps c_R' o c' k → Supp caps c_R o c' k) →
      Goal c_mp w_mp caps c_R' c_L') →
    Goal c_mp w_mp caps c_R c_L
  hRand : ∀ {c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A}
      {d s : Fin C.R₂.r} {nextR : Fin (c_R.data.regs s + 1) → RAMCfg C.R₂.r}
      {nextL : Fin (c_R.data.regs s + 1) → CCfg C.r_A},
    Inv c_R → C.prog[c_L.pc]? = some (.rand (Emb2 C.hr₂ d) (Emb2 C.hr₂ s)) →
    c_L.data.regs (Emb2 C.hr₂ s) = c_R.data.regs s → c_R.data.regs s < 2 ^ C.w →
    c_L.time + 1 ≤ E.maxTime_L →
    (∀ v, nextL v =
      ⟨c_L.pc + 1, c_L.data.set (Emb2 C.hr₂ d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩) →
    R2ExecR E c_R = (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) E.ansB)
      (.inl (c_R.data.regs s))) >>= fun v => R2ExecR E (nextR v)) →
    R2ExecL E c_L = (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) E.ansB)
      (.inl (c_R.data.regs s))) >>= fun v => R2ExecL E (nextL v)) →
    (∀ v, Inv (nextR v) → (∀ o c' k, Supp caps (nextR v) o c' k → Supp caps c_R o c' k) →
      Goal c_mp w_mp caps (nextR v) (nextL v)) →
    Goal c_mp w_mp caps c_R c_L
  hHalt : ∀ {c_mp w_mp : ℕ} {caps : SixCaps} {c_R c_R_end : RAMCfg C.R₂.r} {c_L c_exit : CCfg C.r_A}
      {out_R : List Bool},
    ramExec (spec := WKI ℓ Pt S) C.w E.p_R E.maxTime_R c_R = pure (some (out_R, c_R_end)) →
    DetNonQuery C.w C.prog E.maxTime_L c_L c_exit →
    (Supp caps c_R out_R c_R_end caps → ExitGoal out_R c_R_end c_exit caps c_mp w_mp) →
    Goal c_mp w_mp caps c_R c_L
  hAbort : ∀ {c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L c_ab : CCfg C.r_A}
      {q : (WKI ℓ Pt S).Domain} {nextR : ShortA (WKI ℓ Pt S) E.ansB q → RAMCfg C.R₂.r},
    stepSixCaps C.n_ki caps q = none →
    R2ExecR E c_R = (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) E.ansB)
      (.inr q)) >>= fun ans => R2ExecR E (nextR ans)) →
    DetNonQuery C.w C.prog E.maxTime_L c_L c_ab → c_ab.pc = C.abortPC →
    Bank3SysInv C.w C.n_ki c_ab.data → (∀ a ∈ c_ab.touched, a < 4 * bankSz C.w) →
    c_ab.time + 4 ≤ E.maxTime_L → Goal c_mp w_mp caps c_R c_L
  hQuery : ∀ {c_mp w_mp : ℕ} {caps caps' : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L c_q : CCfg C.r_A}
      {rPtr rLen rOut rOutLen : CReg C.r_A} {q : (WKI ℓ Pt S).Domain} {rem : List Bool}
      {nextR : ShortA (WKI ℓ Pt S) E.ansB q → RAMCfg C.R₂.r}
      {nextL : ShortA (WKI ℓ Pt S) E.ansB q → CCfg C.r_A},
    Inv c_R → stepSixCaps C.n_ki caps q = some caps' →
    DetNonQuery C.w C.prog E.maxTime_L c_L c_q →
    C.prog[c_q.pc]? = some (.query rPtr rLen rOut rOutLen) →
    c_q.time + (1 + wordsFor C.w (c_q.data.regs rLen)) ≤ E.maxTime_L →
    Fits C.w (c_q.data.regs rPtr + wordsFor C.w (c_q.data.regs rLen)) →
    BitCodec.decode (α := (WKI ℓ Pt S).Domain)
      (unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen)) = some (q, rem) →
    (match unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) with
      | false :: _ => True
      | _ => c_q.data.regs rLen ≤ C.n_ki + 1 ∧ ∃ kq : KeyIndQuery S,
          unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) =
            true :: BitCodec.encode kq) →
    (((unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen)).head? =
        some false) ↔ q.isLeft = true) →
    R2ExecR E c_R = (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) E.ansB)
      (.inr q)) >>= fun ans => R2ExecR E (nextR ans)) →
    R2ExecL E c_L = (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) E.ansB)
      (.inr q)) >>= fun ans => R2ExecL E (nextL ans)) →
    (∀ ans : ShortA (WKI ℓ Pt S) E.ansB q,
      let bits := EncPair (WKI ℓ Pt S) q ans.1
      let ws := packBits C.w bits
      let nw := wordsFor C.w (c_q.data.regs rLen)
      Fits C.w bits.length ∧ Fits C.w (c_q.data.regs rOut + ws.length) ∧
      (ramQueryNext C.w c_q rPtr rLen rOut rOutLen bits).time ≤ E.maxTime_L ∧
      DetNonQuery C.w C.prog E.maxTime_L
        (ramQueryNext C.w c_q rPtr rLen rOut rOutLen bits) (nextL ans) ∧
      (q.isLeft = true → nw + ws.length ≤ w_mp) ∧
      (Inv (nextR ans) →
        (∀ o c' k, Supp caps' (nextR ans) o c' k → Supp caps c_R o c' k) →
        Goal (if q.isLeft then c_mp - 1 else c_mp)
          (if q.isLeft then w_mp - (nw + ws.length) else w_mp) caps' (nextR ans) (nextL ans))) →
    Goal c_mp w_mp caps c_R c_L

private abbrev R2RecFn (E : R2PhaseCtx S ℓ Pt C IsPres)
    (Inv : RAMCfg C.R₂.r → Prop)
    (Supp : SixCaps → RAMCfg C.R₂.r → List Bool → RAMCfg C.R₂.r → SixCaps → Prop)
    (Goal : ℕ → ℕ → SixCaps → RAMCfg C.R₂.r → CCfg C.r_A → Prop)
    (fuel c_mp w_mp : ℕ) (caps : SixCaps) (c_R : RAMCfg C.R₂.r) (c_L : CCfg C.r_A) : Prop :=
  ∀ {c_mp' w_mp' : ℕ} {caps' : SixCaps} {c_R' : RAMCfg C.R₂.r} {c_L' : CCfg C.r_A},
    R2Good E fuel c_mp' w_mp' caps' c_R' c_L' → Inv c_R' →
    R2Delta (C := C) (IsPres := IsPres) c_L c_L' →
    c_mp' ≤ c_mp → w_mp' ≤ w_mp → caps'.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
    c_L'.time + 2 * (E.maxTime_R - c_R'.time) + 12 * c_mp' + 140 * caps'.2.2.2.2.2 ≤
      c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 →
    (∀ o c' k, Supp caps' c_R' o c' k → Supp caps c_R o c' k) →
    Goal c_mp' w_mp' caps' c_R' c_L'

private theorem stepSixCaps_inr_tot {n_ki : ℕ} {caps caps' : SixCaps} {kq : KeyIndQuery S}
    (h : stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) n_ki caps (.inr kq) = some caps') :
    1 ≤ caps.2.2.2.2.2 ∧ caps'.2.2.2.2.2 = caps.2.2.2.2.2 - 1 := by
  rcases caps with ⟨u1, u2, u3, u4, u5, u6⟩
  unfold stepSixCaps at h
  dsimp only at h
  split_ifs at h
  all_goals
    simp only [Option.some.injEq] at h
    subst h
    dsimp only
    exact ⟨by pm_omega, rfl⟩

private theorem bank3R2_step_query (E : R2PhaseCtx S ℓ Pt C IsPres)
    {Inv : RAMCfg C.R₂.r → Prop}
    {Supp : SixCaps → RAMCfg C.R₂.r → List Bool → RAMCfg C.R₂.r → SixCaps → Prop}
    {Goal : ℕ → ℕ → SixCaps → RAMCfg C.R₂.r → CCfg C.r_A → Prop}
    {ExitGoal : List Bool → RAMCfg C.R₂.r → CCfg C.r_A → SixCaps → ℕ → ℕ → Prop}
    (H : R2PhaseHooks E Inv Supp Goal ExitGoal)
    {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A}
    (hGood : R2Good E (fuel + 1) c_mp w_mp caps c_R c_L) (hInv : Inv c_R)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz C.w)
    (hTimeL : c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp +
      140 * caps.2.2.2.2.2 + 52 ≤ E.maxTime_L)
    (hRec : R2RecFn E Inv Supp Goal fuel c_mp w_mp caps c_R c_L)
    {ptr len outR outLen : Fin C.R₂.r} (hpc_lt : c_R.pc < E.p_R.length)
    (hI : E.p_R[c_R.pc]'hpc_lt = .query ptr len outR outLen)
    (hDispP : ProgAt C.prog (relocR2DispPC E.basePC E.p_R)
      (relocR2Disp C.hr₂ E.basePC C.abortPC E.p_R))
    (hSegL : ProgAt C.prog (E.basePC + relocR2Off E.p_R c_R.pc)
      (relocR2Instr C.hr₂ E.p_R E.phIdx E.basePC E.exitPC C.kiCapHubPC C.abortPC
        (E.basePC + relocR2Off E.p_R c_R.pc) (advQuerySitesAux 0 (E.p_R.take c_R.pc)).length
        (.query ptr len outR outLen))) :
    Goal c_mp w_mp caps c_R c_L := by
  let W := WKI ℓ Pt S
  obtain ⟨hHalts, hCanon, hCnt, hWds, hFitsR, hRel, hpcL⟩ := hGood
  have hwLo := C.G.hw_lo
  have hPow := C.G.pow_eq
  have hBkGe := C.G.bank_ge_32
  have hp_R : E.p_R[c_R.pc]? = some (.query ptr len outR outLen) := by
    rw [List.getElem?_eq_getElem hpc_lt, hI]
  let curPC := E.basePC + relocR2Off E.p_R c_R.pc
  let dPC := curPC + 7
  let qIdx := (advQuerySitesAux 0 (E.p_R.take c_R.pc)).length
  have hSegQ : ProgAt C.prog curPC
      (queryAddrPre (Emb2 C.hr₂ ptr) (Emb2 C.hr₂ len) (Emb2 C.hr₂ outR) curPC ++
       (mprimGuardQueryCode regTmp1 (Emb2 C.hr₂ len) regTmp2 (Emb2 C.hr₂ outLen)
          fbCapR2Mp C.abortPC (dPC + 8) ++
        [.jump (dPC + 14), .copy regAPtr regTmp1, .copy regALen (Emb2 C.hr₂ len),
         .copy regAOut regTmp2, .const regRetIdx qIdx, .const (regHubCaller hrChain) E.phIdx,
         .jump C.kiCapHubPC])) := by
    simpa only [relocR2Instr, relocR2QueryCode, List.append_assoc] using hSegL
  obtain ⟨hAddrP, h23⟩ := ProgAt.split_append hSegQ
  obtain ⟨hMpP0, hTail6⟩ := ProgAt.split_append h23
  have hMpP : ProgAt C.prog dPC (mprimGuardQueryCode regTmp1 (Emb2 C.hr₂ len) regTmp2
      (Emb2 C.hr₂ outLen) fbCapR2Mp C.abortPC (dPC + 8)) := by
    simpa only [queryAddrPre_length, dPC, curPC] using hMpP0
  have hTailP : ProgAt C.prog (dPC + 7)
      [.jump (dPC + 14), .copy regAPtr regTmp1, .copy regALen (Emb2 C.hr₂ len),
       .copy regAOut regTmp2, .const regRetIdx qIdx, .const (regHubCaller hrChain) E.phIdx,
       .jump C.kiCapHubPC] := by
    simpa only [queryAddrPre_length, mprimGuardQueryCode_length, dPC, curPC] using hTail6
  obtain ⟨hpre_R, hFitsIn_R, hMemPre, q, rem, hDec_R⟩ := ramRunHaltsAt_query_pre hp_R hHalts
  have hRangeIn : ∀ x ∈ Finset.Ico (c_R.data.regs ptr)
      (c_R.data.regs ptr + wordsFor C.w (c_R.data.regs len)), x < bankSz C.w :=
    fun x hx => hMemPre x (Finset.mem_union_right _ hx)
  obtain ⟨hPtrLt, hInBank⟩ := reloc_buf_bank_bounds (base := 2 * bankSz C.w) (by pm_omega) hRangeIn
  obtain ⟨c_d, dPre, hpcD, hmemD, _, htcD, htD, hT1D, hT2D, hFrD⟩ :=
    queryAddrPre_det_gen (maxTime := E.maxTime_L) hPow C.hr₂ hAddrP c_L hpcL (by pm_omega)
      hRel.1 hRel.2.2.1 (by
        rw [hRel.regs len, hRel.regs ptr]
        exact fun h => hPtrLt (by pm_omega))
  rw [hRel.regs len, hRel.regs ptr] at hT1D
  rw [hRel.regs outR] at hT2D
  have hLenD : c_d.data.regs (Emb2 C.hr₂ len) = c_R.data.regs len :=
    (hFrD _ (embR2_ne_of_val C (by b3r2_reg_val) len).symm
      (embR2_ne_of_val C (by b3r2_reg_val) len).symm).trans (hRel.regs len)
  have hUnpEq : unpackWords C.w c_d.data.mem (c_d.data.regs regTmp1)
      (c_d.data.regs (Emb2 C.hr₂ len)) =
      unpackWords C.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len) := by
    rw [hmemD, hT1D, hLenD]
    exact unpackWords_bank_eq hRel.mem hRangeIn
  have hCanonHere := hCanon.1
  simp only [hp_R] at hCanonHere
  have hSysD : Bank3SysInv C.w C.n_ki c_d.data :=
    Bank3SysInv.of_val_keep hRel.1 fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      exact hFrD rg b3_ne b3_ne
  have hFitsD : RAMDataFits C.w c_d.data := dPre.preserves_ramDataFits hRel.2.1
  let nextR (ans : ShortA W E.ansB q) : RAMCfg C.R₂.r :=
    ramQueryNext C.w c_R ptr len outR outLen (EncPair W q ans.1)
  have hAnsR (ans : ShortA W E.ansB q) :=
    let res := ramRunHaltsAt_query_ans hp_R hpre_R hFitsIn_R hDec_R hHalts hFitsR ans.2
    And.intro res.1 (And.intro res.2.1 (And.intro res.2.2.1 (And.intro res.2.2.2.2.1
      (And.intro (hCanon.2 (.next (nextR ans)) res.2.2.2.1) (And.intro res.2.2.2.2.2
        (And.intro (fun x hx => ramRunHaltsAt_memOK res.2.2.2.2.1 x (Finset.mem_union_right _ hx))
          (And.intro (ramRunHaltsAt_pc_lt res.2.2.2.2.1)
            (And.intro (hp_R ▸ hCnt (.next (nextR ans)) res.2.2.2.1)
              (hp_R ▸ hWds (.next (nextR ans)) res.2.2.2.1)))))))))
  have hSimR : R2ExecR E c_R =
      liftM (OracleSpec.query (spec := unifSpec + specAnsAt W E.ansB) (.inr q)) >>=
        fun ans => R2ExecR E (nextR ans) :=
    simulateQ_ramExec_query' C.w E.maxTime_R c_R hp_R hpre_R hFitsIn_R hDec_R
      fun ans => ⟨(hAnsR ans).1, (hAnsR ans).2.1, (hAnsR ans).2.2.1⟩
  have hT1InBank : 2 * bankSz C.w ≤ c_d.data.regs regTmp1 ∧
      c_d.data.regs regTmp1 < 3 * bankSz C.w := by
    rw [hT1D]
    split_ifs with hl0
    · pm_omega
    · have := hPtrLt hl0
      pm_omega
  have hTcQuerySub : ∀ (wsLen : ℕ), (wsLen = 0 ∨ c_R.data.regs outR + wsLen ≤ bankSz C.w) →
      ∀ x, (x = c_d.data.regs regTmp1 ∨ x ∈ c_L.touched) ∨
        (c_d.data.regs regTmp1 ≤ x ∧ x < c_d.data.regs regTmp1 + wordsFor C.w (c_R.data.regs len)) ∨
        (c_R.data.regs outR + 2 * bankSz C.w ≤ x ∧ x < c_R.data.regs outR + 2 * bankSz C.w + wsLen) →
      x ∈ c_L.touched ∪ Finset.Ico (2 * bankSz C.w) (3 * bankSz C.w) := fun wsLen hEnd x hx => by
    rcases hx with (rfl | hx0) | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact Finset.mem_union_right _ (Finset.mem_Ico.2 hT1InBank)
    · exact Finset.mem_union_left _ hx0
    · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by
        rw [hT1D] at hx2
        split_ifs at hInBank hx2
        all_goals pm_omega⟩)
    · rcases hEnd with rfl | hEnd
      · pm_omega
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
  have hMpRes := mprimGuard_det_gen (maxTime := E.maxTime_L)
    ⟨b3_ne, b3_ne, b3_ne⟩ ⟨b3_ne, b3_ne, b3_ne⟩ ⟨b3_ne, b3_ne⟩
    hMpP c_d (by pm_omega) hpcD hSysD.1 hSysD.2.1 hFitsD (by pm_omega)
  have mkQStep : ∀ (rPtr rLen rOut rOutLen : CReg C.r_A) (caps' : SixCaps) (c_q : CCfg C.r_A),
      stepSixCaps C.n_ki caps q = some caps' → DetNonQuery C.w C.prog E.maxTime_L c_L c_q →
      C.prog[c_q.pc]? = some (.query rPtr rLen rOut rOutLen) →
      c_q.data.regs rPtr = c_d.data.regs regTmp1 → c_q.data.regs rLen = c_R.data.regs len →
      c_q.data.regs rOut = c_d.data.regs regTmp2 → c_q.data.mem = c_L.data.mem →
      c_q.touched ⊆ insert (c_d.data.regs regTmp1) c_L.touched →
      c_q.time + (1 + wordsFor C.w (c_R.data.regs len)) ≤ E.maxTime_L →
      (match unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) with
        | false :: _ => True
        | _ => c_q.data.regs rLen ≤ C.n_ki + 1 ∧ ∃ kq : KeyIndQuery S,
            unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) =
              true :: BitCodec.encode kq) →
      (((unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen)).head? =
          some false) ↔ q.isLeft = true) →
      (∀ ans : ShortA W E.ansB q,
        let c_af := ramQueryNext C.w c_q rPtr rLen rOut rOutLen (EncPair W q ans.1)
        ∃ c_n : CCfg C.r_A, 1 ≤ (EncPair W q ans.1).length ∧ c_af.time ≤ E.maxTime_L ∧
          DetNonQuery C.w C.prog E.maxTime_L c_af c_n ∧
          c_n.data.mem = c_af.data.mem ∧ c_n.touched = c_af.touched ∧
          c_n.pc = E.basePC + relocR2Off E.p_R (nextR ans).pc ∧
          (if q.isLeft then
             caps'.2.2.2.2.2 = caps.2.2.2.2.2 ∧
             c_n.time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 12
           else
             1 ≤ caps.2.2.2.2.2 ∧ caps'.2.2.2.2.2 = caps.2.2.2.2.2 - 1 ∧
             c_n.time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 140) ∧
          RAMDataFits C.w c_n.data ∧ CapsAt c_n.data caps' ∧
          c_n.data.regs (Emb2 C.hr₂ outLen) = (EncPair W q ans.1).length ∧
          (∀ rg : CReg C.r_A, (rg.val < 10 ∨ (23 ≤ rg.val ∧ rg.val < 64) ∨ 69 < rg.val) →
            rg ≠ Emb2 C.hr₂ outLen → c_n.data.regs rg = c_L.data.regs rg)) →
      Goal c_mp w_mp caps c_R c_L := by
    intro rPtr rLen rOut rOutLen caps' c_q hSt dToQ hpQ hQPtr hQLen hQOut hMemQ hTcQ
      hPreQ' hBufQ hHeadIff hPostEx
    choose nextL hPost using hPostEx
    have hUnpQ : unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) =
        unpackWords C.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len) := by
      rw [hMemQ, hQPtr, hQLen]
      exact hmemD.symm ▸ hLenD.symm ▸ hUnpEq
    have hDecQ : BitCodec.decode (α := W.Domain)
        (unpackWords C.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen)) = some (q, rem) :=
      hUnpQ.symm ▸ hDec_R
    have hPreQ : c_q.time + (1 + wordsFor C.w (c_q.data.regs rLen)) ≤ E.maxTime_L := hQLen.symm ▸ hPreQ'
    have hFitsInQ : Fits C.w (c_q.data.regs rPtr + wordsFor C.w (c_q.data.regs rLen)) := by
      rw [hQPtr, hQLen, hT1D]
      unfold Fits
      pm_omega
    have hOutB (ans : ShortA W E.ansB q) :=
      let ⟨hOutRLt, hOutEndLt⟩ := out_bank_bounds (by pm_omega) (hPost ans).1 (hAnsR ans).2.2.2.2.2.2.1
      have hOutEq : c_q.data.regs rOut = c_R.data.regs outR + 2 * bankSz C.w := by
        rw [hQOut, hT2D]
        cond_solve!
      And.intro hOutRLt (And.intro hOutEndLt (And.intro hOutEq
        (hOutEq.symm ▸ (show Fits C.w
            (c_R.data.regs outR + 2 * bankSz C.w + (packBits C.w (EncPair W q ans.1)).length) by
          unfold Fits
          pm_omega))))
    have hSimL : R2ExecL E c_L =
        liftM (OracleSpec.query (spec := unifSpec + specAnsAt W E.ansB) (.inr q)) >>=
          fun ans => R2ExecL E (nextL ans) := by
      rw [R2ExecL, dToQ.ramExec_eq, simulateQ_ramExec_query' C.w E.maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
        fun ans => ⟨(hAnsR ans).1, (hOutB ans).2.2.2, (hPost ans).2.1⟩]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ =>
        congrArg (SimAns W E.ansB) (hPost ans).2.2.1.ramExec_eq
    refine H.hQuery hInv hSt dToQ hpQ hPreQ hFitsInQ hDecQ hBufQ hHeadIff hSimR hSimL fun ans => ?_
    obtain ⟨_, hAfT, dPost, hMemAf, hTcAf, hpcN, hBnd, hFitsN, hCapsN, hOutN, hKeep⟩ := hPost ans
    obtain ⟨hF1, _, htNR, hHA, hCanA, hFR, _, _, hCntA, hWdsA⟩ := hAnsR ans
    change (nextR ans).time ≤ E.maxTime_R at htNR
    obtain ⟨hOutRLt, hOutEndLt, hOutEq, hF2Q⟩ := hOutB ans
    have hMemEqN : (nextL ans).data.mem = writeWords c_L.data.mem
        (c_R.data.regs outR + 2 * bankSz C.w) (packBits C.w (EncPair W q ans.1)) := by
      rw [hMemAf, ramQueryNext, hMemQ, hOutEq]
    have hRelN : Bank3R2Rel C caps' (nextR ans) (nextL ans) :=
      ⟨Bank3SysInv.of_val_keep hRel.1 fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
          exact hKeep rg (by b3r2_reg_val) (embR2_ne_of_val C (by b3r2_reg_val) outLen),
       hFitsN,
       (hKeep _ (by b3r2_reg_val) (embR2_ne_of_val C (by b3r2_reg_val) outLen)).trans hRel.2.2.1,
       hCapsN.1, hCapsN.2.1, hCapsN.2.2.1, hCapsN.2.2.2.1, hCapsN.2.2.2.2.1, hCapsN.2.2.2.2.2,
       fun i => by
         dsimp only [nextR, ramQueryNext]
         by_cases hEq : i = outLen
         · subst hEq
           rw [Function.update_self]
           exact hOutN
         · rw [Function.update_of_ne hEq, hKeep _ (Or.inr (Or.inr (by b3r2_reg_val)))
             (fun h => hEq (embStage_injective fb3aJ1 C.hr₂ (fR_injective h)))]
           exact hRel.regs i,
       fun u hu => by
         rw [hMemEqN]
         dsimp only [nextR, ramQueryNext]
         simpa [hOutRLt] using
           (writeWords_bank_eq (outR := c_R.data.regs outR) hRel.mem
             (hAnsR ans).2.2.2.2.2.2.1).1 u hu⟩
    have hDeltaN : R2Delta (C := C) (IsPres := IsPres) c_L (nextL ans) :=
      ⟨fun x hx => by
          rw [hTcAf] at hx
          dsimp only [ramQueryNext] at hx
          rw [hQPtr, hOutEq, hQLen] at hx
          simp only [Finset.mem_union, Finset.mem_Ico] at hx
          rcases hx with (hx0 | hx1) | hx2
          · exact hTcQuerySub _ (Or.inr hOutEndLt) x (Or.inl (Finset.mem_insert.1 (hTcQ hx0)))
          · exact hTcQuerySub _ (Or.inr hOutEndLt) x (Or.inr (Or.inl hx1))
          · exact hTcQuerySub _ (Or.inr hOutEndLt) x (Or.inr (Or.inr hx2)),
       fun addr hOut => hMemEqN ▸ writeWords_out _ _ _ _ (by
         rcases hOut with h | h
         all_goals pm_omega),
       fun rg hP =>
         have ⟨h23, h64, _⟩ := R2PresDisj.val_bounds E.hPD hP
         hKeep rg (by pm_omega) (R2PresDisj.ne_embR2 E.hPD hP outLen)⟩
    have hDtEq : (nextR ans).time - c_R.time - 1 = wordsFor C.w (c_R.data.regs len) +
        (packBits C.w (EncPair W q ans.1)).length := by
      dsimp only [nextR, ramQueryNext]
      pm_omega
    have hTNR : c_R.time < (nextR ans).time := by
      dsimp only [nextR, ramQueryNext]
      pm_omega
    dsimp only at hCntA hWdsA
    rw [← hUnpQ] at hCntA hWdsA
    refine ⟨hF1, hF2Q, hAfT, dPost, fun hL => ?_, fun hInv' hSupp => ?_⟩
    · simp only [hHeadIff.2 hL, ↓reduceIte, hDtEq] at hWdsA
      exact hQLen.symm ▸ hWdsA.1
    · by_cases hL : q.isLeft = true
      · simp only [hHeadIff.2 hL, ↓reduceIte, hDtEq] at hCntA hWdsA
        simp only [hL, ↓reduceIte, hQLen] at hBnd ⊢
        exact hRec ⟨hHA, hCanA, hCntA.2, hWdsA.2, hFR, hRelN, hpcN⟩ hInv' hDeltaN
          (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hSupp
      · have hH0 : (unpackWords C.w c_q.data.mem (c_q.data.regs rPtr)
            (c_q.data.regs rLen)).head? ≠ some false := fun h => hL (hHeadIff.1 h)
        have hLF : q.isLeft = false := Bool.eq_false_iff.mpr hL
        simp only [hH0, ↓reduceIte] at hCntA hWdsA
        simp only [hLF, Bool.false_eq_true, ↓reduceIte] at hBnd ⊢
        exact hRec ⟨hHA, hCanA, hCntA, hWdsA, hFR, hRelN, hpcN⟩ hInv' hDeltaN
          le_rfl le_rfl (by pm_omega) (by pm_omega) hSupp
  cases hBs : unpackWords C.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len) with
  | nil =>
      rw [hBs] at hDec_R
      simp [BitCodec.decode] at hDec_R
  | cons b tl =>
      rw [hUnpEq, hBs] at hMpRes
      cases b with
      | false =>
          obtain ⟨mp, rfl⟩ := decode_sum_cons_false (hBs ▸ hDec_R)
          have hMpCapD : c_d.data.regs fbCapR2Mp = caps.1 :=
            (hFrD _ b3_ne b3_ne).trans hRel.2.2.2.1
          rw [hMpCapD] at hMpRes
          by_cases hc1 : caps.1 = 0
          · simp only [hc1, ↓reduceIte] at hMpRes
            obtain ⟨c_ab, dMp, hpcAb, _, _, htcAb, htAb, hFrAb⟩ := hMpRes
            exact H.hAbort (by simp [stepSixCaps, hc1]) hSimR (dPre.trans dMp) hpcAb
              (Bank3SysInv.of_val_keep hSysD fun rg hrg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                exact hFrAb rg b3_ne b3_ne)
              (touched_lt_of_sub_ico hTc (fun x hx =>
                hTcQuerySub 0 (Or.inl rfl) x (Or.inl (Finset.mem_insert.1 (htcD ▸ htcAb ▸ hx)))) (by pm_omega))
              (by pm_omega)
          · simp only [hc1, ↓reduceIte] at hMpRes
            obtain ⟨c_q, dMp, hpcQ, hmemQ, _, htcQ, htQ, hCapQ, hFrQ⟩ := hMpRes
            let caps' : SixCaps := (caps.1 - 1, caps.2)
            have hLenQ : c_q.data.regs (Emb2 C.hr₂ len) = c_R.data.regs len :=
              (hFrQ _ (embR2_ne_of_val C (by b3r2_reg_val) len).symm
                (embR2_ne_of_val C (by b3r2_reg_val) len).symm
                (embR2_ne_of_val C (by b3r2_reg_val) len).symm).trans hLenD
            have hT1Q : c_q.data.regs regTmp1 = c_d.data.regs regTmp1 := hFrQ _ b3_ne b3_ne b3_ne
            have hT2Q : c_q.data.regs regTmp2 = c_d.data.regs regTmp2 := hFrQ _ b3_ne b3_ne b3_ne
            have hUnpQ : unpackWords C.w c_q.data.mem (c_q.data.regs regTmp1)
                (c_q.data.regs (Emb2 C.hr₂ len)) = false :: tl := by
              rw [hmemQ, hT1Q, hLenQ, ← hLenD, hUnpEq, hBs]
            refine mkQStep regTmp1 (Emb2 C.hr₂ len) regTmp2 (Emb2 C.hr₂ outLen) caps' c_q
              (by simp [stepSixCaps, hc1, caps']) (dPre.trans dMp)
              (hpcQ.symm ▸ by simpa [mprimGuardQueryCode] using hMpP 6 (by simp))
              hT1Q hLenQ hT2Q (hmemQ.trans hmemD) (by rw [htcQ, htcD]) (by pm_omega)
              (hUnpQ.symm ▸ trivial) (by simp [hUnpQ]) fun ans => ?_
            let c_af :=
              ramQueryNext C.w c_q regTmp1 (Emb2 C.hr₂ len) regTmp2 (Emb2 C.hr₂ outLen)
                (EncPair W (.inl mp) ans.1)
            let c_n : CCfg C.r_A := ⟨dPC + 14, c_af.data, c_af.time + 1, c_af.queries, c_af.touched⟩
            obtain ⟨hF1, _, htNR, _, _, _, _, _, _, _⟩ := hAnsR ans
            dsimp only [nextR, ramQueryNext] at htNR
            have hKeepMp : ∀ rg : CReg C.r_A, rg.val ∉ ([16, 17, 18, 19, 64] : List ℕ) →
                rg ≠ Emb2 C.hr₂ outLen → c_n.data.regs rg = c_L.data.regs rg := fun rg hV hNe => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hV
              dsimp only [c_n, c_af, ramQueryNext]
              rw [Function.update_of_ne hNe, hFrQ rg b3_ne b3_ne b3_ne, hFrD rg b3_ne b3_ne]
            have hNextLT : c_n.time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 12 := by
              dsimp only [c_n, c_af, nextR, ramQueryNext]
              rw [hLenQ]
              pm_omega
            have hKeepCap : ∀ rg : CReg C.r_A, 65 ≤ rg.val → rg.val ≤ 69 →
                c_n.data.regs rg = c_L.data.regs rg := fun rg h1 h2 =>
              hKeepMp rg (by b3r2_reg_val) (embR2_ne_of_val C (by b3r2_reg_val) outLen)
            have hCapsN : CapsAt c_n.data caps' :=
              ⟨by
                dsimp only [c_n, c_af, ramQueryNext, caps']
                rw [Function.update_of_ne (embR2_ne_of_val C (by b3r2_reg_val) outLen), hCapQ],
               (hKeepCap _ (by b3r2_reg_val) (by b3r2_reg_val)).trans hRel.2.2.2.2.1,
               (hKeepCap _ (by b3r2_reg_val) (by b3r2_reg_val)).trans hRel.2.2.2.2.2.1,
               (hKeepCap _ (by b3r2_reg_val) (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.1,
               (hKeepCap _ (by b3r2_reg_val) (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
               (hKeepCap _ (by b3r2_reg_val) (by b3r2_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1⟩
            refine ⟨c_n, by simp [BitCodec.encode],
              by dsimp only [c_n, c_af, nextR, ramQueryNext] at hNextLT ⊢
                 pm_omega,
              dnq_jump c_af (by
                  change C.prog[c_q.pc + 1]? = _
                  rw [hpcQ]
                  simpa [dPC, Nat.add_assoc] using hTailP 0 (by simp))
                (by dsimp only [c_n, c_af, nextR, ramQueryNext] at hNextLT ⊢
                    pm_omega),
              rfl, rfl,
              by dsimp only [c_n, nextR, ramQueryNext, dPC]
                 rw [relocR2Off_succ_of_lt E.p_R hpc_lt, hI]
                 simp [relocR2InstrLen]
                 pm_omega,
              ⟨rfl, hNextLT⟩,
              r2_ramDataFits_query_after (dMp.preserves_ramDataFits hFitsD) _ _ _ hF1,
              hCapsN, Function.update_self _ _ _, fun rg hR hNe => hKeepMp rg (by b3r2_reg_val) hNe⟩
      | true =>
          have hCH := hCanonHere (by pm_omega)
          rw [hBs] at hCH
          obtain ⟨kq, hkEq⟩ := hCH
          have hqEq : q = .inr kq := by
            rw [hBs, hkEq, decode_inr_keyIndQuery kq] at hDec_R
            exact (Prod.mk.inj (Option.some.inj hDec_R)).1.symm
          subst hqEq
          obtain ⟨c_el, dMp, hpcEl, hmemEl, _, htcEl, htEl, hFrEl⟩ := hMpRes
          have h2pow40 : 2 ^ 40 ≤ 2 ^ C.w := by bound_solve
          have hSitesLen : (advQuerySitesAux 0 E.p_R).length ≤ E.p_R.length :=
            advQuerySitesAux_length_le 0 E.p_R
          obtain ⟨hqIdxLt, hSiteEq⟩ := advQuerySitesAux_getElem_of_query E.p_R hpc_lt hI
          have hFitQIdx : Fits C.w qIdx := by
            unfold Fits
            dsimp only [qIdx] at hqIdxLt ⊢
            have := E.hLen40
            pm_omega
          have hFitPh : Fits C.w E.phIdx := by
            unfold Fits
            have := E.hPh
            pm_omega
          let setup5 : RAMProgram (linkRegs rChain C.r_A) :=
            [.copy regAPtr regTmp1, .copy regALen (Emb2 C.hr₂ len), .copy regAOut regTmp2,
             .const regRetIdx qIdx, .const (regHubCaller hrChain) E.phIdx]
          have hSetupP : ProgAt C.prog (dPC + 8) (setup5 ++ [.jump C.kiCapHubPC]) := by
            simpa [Nat.add_assoc] using (ProgAt.split_append (s₁ := [.jump (dPC + 14)])
                (s₂ := setup5 ++ [.jump C.kiCapHubPC]) hTailP).2
          let e5 := straightCfgRun setup5 c_el
          let e6 : CCfg C.r_A := ⟨C.kiCapHubPC, e5.data, e5.time + 1, e5.queries, e5.touched⟩
          have dSetup : DetNonQuery C.w C.prog E.maxTime_L c_el e6 :=
            straightCfgRun_dnq_jump setup5 c_el hSetupP hpcEl
              (by simp only [setup5, List.length_cons, List.length_nil]
                  pm_omega)
              (by simp [setup5, straightRunOK, straightStepOK, hFitQIdx, hFitPh])
          have dToHub := dPre.trans (dMp.trans dSetup)
          have htE6 : e6.time = c_el.time + 6 := by
            dsimp only [e6, e5]
            rw [straightCfgRun_time setup5 c_el (by simp [setup5, instrStraightTag])]
            simp [setup5]
          have hmemE6 : e6.data.mem = c_el.data.mem :=
            straightCfgRun_mem setup5 c_el (by simp [setup5, instrNoStore])
          have htcE6 : e6.touched = c_el.touched :=
            straightCfgRun_touched setup5 c_el (by simp [setup5, instrNoMemOp])
          have hE6OfL : ∀ rg : CReg C.r_A,
              rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regHubCaller hrChain,
                regTmp1, regTmp2, regCur, regTmp3] : List _) →
              e6.data.regs rg = c_L.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (straightCfgRun_reg_frame setup5 c_el rg
                (by simp [setup5, writtenRegs, instrWrittenRegs, hrg])).trans
              ((hFrEl rg hrg.2.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.2).trans
                (hFrD rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2.1))
          have hSysE6 : Bank3SysInv C.w C.n_ki e6.data := hRel.1.of_frame hE6OfL (by b3r2_reg_val)
          have hFitsE6 : RAMDataFits C.w e6.data := dToHub.preserves_ramDataFits hRel.2.1
          have hCapsE6 : CapsAt e6.data caps :=
            capsAt_of_keep ⟨hRel.2.2.2.1, hRel.2.2.2.2.1, hRel.2.2.2.2.2.1,
              hRel.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.2.1⟩
              fun rg hrg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                exact hE6OfL rg b3_nmem
          have hE6AP : e6.data.regs regAPtr = c_d.data.regs regTmp1 := by
            dsimp only [e6, e5, setup5]
            b3r2_eval_regs
            exact hFrEl _ b3_ne b3_ne
          have hE6AL : e6.data.regs regALen = c_R.data.regs len := by
            dsimp only [e6, e5, setup5]
            b3r2_eval_regs
            split_ifs
            · pm_omega
            · exact (hFrEl _ (embR2_ne_of_val C (by b3r2_reg_val) len).symm
                (embR2_ne_of_val C (by b3r2_reg_val) len).symm).trans hLenD
          have hE6AO : e6.data.regs regAOut = c_d.data.regs regTmp2 := by
            dsimp only [e6, e5, setup5]
            b3r2_eval_regs
            exact hFrEl _ b3_ne b3_ne
          have hUnpE6 : unpackWords C.w e6.data.mem (e6.data.regs regAPtr) (e6.data.regs regALen) =
              true :: BitCodec.encode kq := by
            rw [hmemE6, hmemEl, hE6AP, hE6AL, ← hLenD, hUnpEq, hBs, hkEq]
          have hDecE6 : BitCodec.decode (α := W.Domain)
              (unpackWords C.w e6.data.mem (e6.data.regs regAPtr) (e6.data.regs regALen)) =
              some (.inr kq, rem) := by
            rw [hUnpE6, ← hkEq, ← hBs]
            exact hDec_R
          have hInsE6 : insert (e6.data.regs regAPtr) e6.touched =
              insert (c_d.data.regs regTmp1) c_L.touched := by
            rw [hE6AP, htcE6, htcEl, htcD, Finset.insert_idem]
          obtain ⟨hCoreP, hIdxP0⟩ := ProgAt.split_append C.hKiP
          have hKiRes := kiCapHubCore_det_gen (S := S) (ℓ := ℓ) (Pt := Pt) (w := C.w) (n_ki := C.n_ki)
            (maxTime := E.maxTime_L) hCoreP e6 caps kq (by pm_omega) E.hnKiFit rfl
            hSysE6 hFitsE6 hCapsE6 hDecE6 hUnpE6 (by pm_omega)
          cases hSt : stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) C.n_ki caps (.inr kq) with
          | none =>
              rw [hSt] at hKiRes
              obtain ⟨c_ab, dKi, hpcAb, hSysAb, hTcAb, htAb, _⟩ := hKiRes
              exact H.hAbort hSt hSimR (dToHub.trans dKi) hpcAb hSysAb
                (touched_lt_of_sub_ico hTc (fun x hx =>
                  hTcQuerySub 0 (Or.inl rfl) x (Or.inl (Finset.mem_insert.1 (hInsE6 ▸ hTcAb hx))))
                  (by pm_omega))
                (by pm_omega)
          | some caps' =>
              rw [hSt] at hKiRes
              obtain ⟨c_q, dKi, hpcQ, hmemQ, _, htcQ, hSysQ, hFitsQ,
                hCQ1, hCQ2, hCQ3, hCQ4, hCQ5, hCQ6, htQ, hLenLeKi, hFrQ⟩ := hKiRes
              have hCap1 := stepSixCaps_inr_tot hSt
              have hQAP : c_q.data.regs regAPtr = c_d.data.regs regTmp1 := (hFrQ _ b3_nmem).trans hE6AP
              have hQAL : c_q.data.regs regALen = c_R.data.regs len := (hFrQ _ b3_nmem).trans hE6AL
              have hQAO : c_q.data.regs regAOut = c_d.data.regs regTmp2 := (hFrQ _ b3_nmem).trans hE6AO
              have hUnpQ : unpackWords C.w c_q.data.mem (c_q.data.regs regAPtr)
                  (c_q.data.regs regALen) = true :: BitCodec.encode kq := by
                rw [hmemQ, hQAP, hQAL, ← hE6AP, ← hE6AL]
                exact hUnpE6
              refine mkQStep regAPtr regALen regAOut regOutLen caps' c_q hSt
                (dToHub.trans dKi) (hpcQ.symm ▸ by simpa [kiCapHubCore] using hCoreP 36 (by simp))
                hQAP hQAL hQAO (hmemQ.trans (hmemE6.trans (hmemEl.trans hmemD)))
                (by rw [htcQ, hInsE6]) (by pm_omega)
                (hUnpQ.symm ▸ ⟨(hQAL.trans hE6AL.symm).symm ▸ hLenLeKi, kq, rfl⟩)
                (by simp [hUnpQ]) fun ans => ?_
              obtain ⟨hF1, _, htNR, _, _, _, _, hPcNextLt, _, _⟩ := hAnsR ans
              dsimp only [nextR, ramQueryNext] at htNR
              let c_af :=
                ramQueryNext C.w c_q regAPtr regALen regAOut regOutLen (EncPair W (.inr kq) ans.1)
              have hPhLt := E.hPh
              have hFuel40 : advDispFuel (advQuerySitesAux 0 E.p_R).length ≤ 40 :=
                advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen E.hLen40)
              have hAfterT : c_af.time + 6 +
                  (2 * advDispFuel (advQuerySitesAux 0 E.p_R).length + 2) ≤ E.maxTime_L := by
                dsimp only [c_af, ramQueryNext]
                rw [hQAL]
                pm_omega
              obtain ⟨c_idx, dIdx, hpcIdx, hFrIdx, hmemIdx, _, htcIdx, htIdx⟩ :=
                idxTableCode_detNonQuery (w := C.w) (maxTime := E.maxTime_L)
                  (b3_ne : (regHubCaller hrChain : CReg C.r_A) ≠ regTmp1) 0 E.phIdx
                  (C.kiCapHubPC + 37) C.abortPC
                  [C.r2InitDisp, C.r2HandleDisp, C.r2FinDisp] E.hPh (by simpa using hIdxP0) c_af
                  (show c_q.pc + 1 = C.kiCapHubPC + 37 by pm_omega)
                  (by
                    dsimp only [c_af, ramQueryNext]
                    rw [Function.update_of_ne b3_ne, hFrQ _ b3_nmem, Nat.zero_add]
                    dsimp only [e6, e5, setup5]
                    b3r2_eval_regs)
                  (by simpa using hFitPh) (by pm_omega)
              rw [E.hDispTgt] at hpcIdx
              let leaves := relocR2DispLeaves (r_A := C.r_A) C.hr₂ E.p_R E.basePC C.abortPC
              have hLeavesLen : leaves.length = (advQuerySitesAux 0 E.p_R).length :=
                relocR2DispLeaves_length C.hr₂ E.p_R E.basePC C.abortPC
              obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
                binTreeDisp_det (w := C.w) (maxTime := E.maxTime_L) regRetIdx regTmp1 regOutLen
                  ⟨b3_ne, b3_ne⟩ (advDispFuel (advQuerySitesAux 0 E.p_R).length)
                  (relocR2DispPC E.basePC E.p_R) leaves qIdx (hLeavesLen ▸ hqIdxLt)
                  (hLeavesLen.symm ▸ le_two_pow_advDispFuel _)
                  (by
                    unfold Fits
                    rw [hLeavesLen]
                    have := E.hLen40
                    pm_omega) hDispP
                  (tgtPC := relocR2Target E.p_R E.basePC C.abortPC (c_R.pc + 1))
                  (by simp [leaves, relocR2DispLeaves, qIdx, hSiteEq])
                  (embR2_ne_of_val C (x := regTmp1) (by b3r2_reg_val) outLen).symm c_idx hpcIdx
                  (by
                    rw [hFrIdx _ b3_ne]
                    dsimp only [c_af, ramQueryNext]
                    rw [Function.update_of_ne b3_ne, hFrQ _ b3_nmem]
                    dsimp only [e6, e5, setup5]
                    b3r2_eval_regs)
                  (by pm_omega)
              have hRegPost : ∀ rg : CReg C.r_A, rg ≠ Emb2 C.hr₂ outLen → rg ≠ regTmp1 →
                  rg ≠ regOutLen → c_n.data.regs rg = c_q.data.regs rg := fun rg h1 h2 h3 => by
                rw [hFrN rg h1 h2, hFrIdx rg h2]
                dsimp only [c_af, ramQueryNext]
                rw [Function.update_of_ne h3]
              have dPost := dIdx.trans dBin
              refine ⟨c_n, by simp [BitCodec.encode],
                by
                  change c_af.time ≤ E.maxTime_L
                  pm_omega,
                dPost,
                hmemN.trans hmemIdx, htcN.trans htcIdx,
                by rw [hpcN]
                   simp [relocR2Target, hPcNextLt, nextR, ramQueryNext],
                ⟨hCap1.1, hCap1.2, by
                  dsimp only [c_af, nextR, ramQueryNext] at htIdx htN ⊢
                  rw [hQAL] at htIdx
                  pm_omega⟩,
                dPost.preserves_ramDataFits (r2_ramDataFits_query_after hFitsQ _ _ _ hF1),
                capsAt_of_keep ⟨hCQ1, hCQ2, hCQ3, hCQ4, hCQ5, hCQ6⟩ fun rg hrg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                  exact hRegPost rg (embR2_ne_of_val C (by b3r2_reg_val) outLen) b3_ne b3_ne,
                hOutN.trans (by
                  rw [hFrIdx _ b3_ne]
                  dsimp only [c_af, ramQueryNext]
                  exact Function.update_self _ _ _),
                fun rg hR hNe =>
                  (hRegPost rg hNe b3_ne b3_ne).trans
                    ((hFrQ rg b3_nmem).trans (hE6OfL rg b3_nmem))⟩

/-- Unified single-instruction lockstep simulation for Bank-2 `relocR2Unit` on any `R2PhaseCtx`. -/
private theorem bank3R2_step (E : R2PhaseCtx S ℓ Pt C IsPres)
    {Inv : RAMCfg C.R₂.r → Prop}
    {Supp : SixCaps → RAMCfg C.R₂.r → List Bool → RAMCfg C.R₂.r → SixCaps → Prop}
    {Goal : ℕ → ℕ → SixCaps → RAMCfg C.R₂.r → CCfg C.r_A → Prop}
    {ExitGoal : List Bool → RAMCfg C.R₂.r → CCfg C.r_A → SixCaps → ℕ → ℕ → Prop}
    (H : R2PhaseHooks E Inv Supp Goal ExitGoal)
    {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A}
    (hGood : R2Good E (fuel + 1) c_mp w_mp caps c_R c_L) (hInv : Inv c_R)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz C.w)
    (hTimeL : c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp +
      140 * caps.2.2.2.2.2 + 52 ≤ E.maxTime_L)
    (hRec : R2RecFn E Inv Supp Goal fuel c_mp w_mp caps c_R c_L)
    (hExit : ∀ out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex,
      Supp caps c_R out_R c_R_end caps_ex →
      R2Exit E c_mp w_mp caps c_R c_L out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex →
      ExitGoal out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex) :
    Goal c_mp w_mp caps c_R c_L := by
  obtain ⟨hHalts, hCanon, hCnt, hWds, hFitsR, hRel, hpcL⟩ := hGood
  let W := WKI ℓ Pt S
  have hwLo := C.G.hw_lo
  have hPow := C.G.pow_eq
  have hBkGe := C.G.bank_ge_32
  have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W) E.ansB
      (ramStepWithin (spec := W) C.w RAMMacros.none E.maxTime_R E.p_R c_R) :=
    hHalts.2.2.2.2.2 .fault
  have hpc_lt : c_R.pc < E.p_R.length := ramRunHaltsAt_pc_lt hHalts
  have hp_R : E.p_R[c_R.pc]? = some (E.p_R[c_R.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
  obtain ⟨hBodyP, hDispP0⟩ := ProgAt.split_append E.hProg
  have hDispP : ProgAt C.prog (relocR2DispPC E.basePC E.p_R)
      (relocR2Disp C.hr₂ E.basePC C.abortPC E.p_R) := by
    simpa only [relocR2Body_length, relocR2DispPC] using hDispP0
  have hSegL := relocR2Body_progAt_instr C.hr₂ E.phIdx E.basePC E.exitPC C.kiCapHubPC C.abortPC
    E.p_R hBodyP c_R.pc hpc_lt
  by_cases hDet : isDetRAMInstr (E.p_R[c_R.pc]'hpc_lt) = true
  · let regOf : Fin C.R₂.r → CReg C.r_A := fun i => Emb2 C.hr₂ i
    let code := relocDetCode regOf (some (regTmp1, regBank)) E.p_R.length E.basePC C.abortPC
      (relocR2Off E.p_R) (E.p_R[c_R.pc]'hpc_lt)
    have hCode : ProgAt C.prog c_L.pc code := by
      rw [hpcL]
      cases hI : E.p_R[c_R.pc]'hpc_lt with
      | branch cnd _ =>
          cases cnd
          all_goals simpa [hI, code, relocDetCode, relocR2Instr, relocR2Target, mapCond, regOf] using hSegL
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          simpa [hI, code, relocDetCode, relocR2Instr, relocR2Target, regOf] using hSegL
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
          simp [hI, isDetRAMInstr] at hDet
    have hOffSucc : relocR2Off E.p_R (c_R.pc + 1) = relocR2Off E.p_R c_R.pc + code.length := by
      rw [relocR2Off_succ_of_lt E.p_R hpc_lt]
      dsimp only [code]
      cases hI : E.p_R[c_R.pc]'hpc_lt with
      | branch cnd _ =>
          cases cnd
          all_goals rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
          simp [hI, isDetRAMInstr] at hDet
    have hLenLe := relocDetCode_length_le regOf (some (regTmp1, regBank)) E.p_R.length E.basePC C.abortPC
      (relocR2Off E.p_R) (E.p_R[c_R.pc]'hpc_lt) hDet
    simp only [Option.isSome_some, ↓reduceIte] at hLenLe
    obtain ⟨c_R', c_L', hSW, dR, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem', hMemOut',
      hTc'⟩ :=
      relocDetStep_dnq (G := W) (w := C.w) (maxTime_L := E.maxTime_L) (bankBase := 2 * bankSz C.w)
        (bankSize := bankSz C.w) regOf
        (fun _ _ h => embStage_injective fb3aJ1 C.hr₂ (fR_injective h))
        (some (regTmp1, regBank)) (relocR2Off E.p_R) hp_R hDet hCode hpcL hOffSucc
        hRel.regs hRel.mem (fun _ h => by cases h; exact hRel.2.2.1)
        (fun _ i h => by cases h; exact (embR2_ne_of_val C (x := regTmp1) (by b3r2_reg_val) i).symm)
        (by simp) (by pm_omega) (by pm_omega)
        (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
        (fun c' hSt => ramRunHaltsAt_memOK
          (hHalts.2.2.2.2.2 (.next c') (by rw [hSt]; simp [supportAnsAt])))
        (fun c' hSt => ramRunHaltsAt_pc_lt
          (hHalts.2.2.2.2.2 (.next c') (by rw [hSt]; simp [supportAnsAt])))
    have hMemR : RAMStep.next c_R' ∈ supportAnsAt (spec := W) E.ansB
        (ramStepWithin (spec := W) C.w RAMMacros.none E.maxTime_R E.p_R c_R) := by
      rw [hSW]
      simp [supportAnsAt]
    have hCnt' := hCnt (.next c_R') hMemR
    have hWds' := hWds (.next c_R') hMemR
    rw [hp_R] at hCnt' hWds'
    have hRel' : Bank3R2Rel C caps c_R' c_L' :=
      hRel.of_low (fun rg hrg => by
          have hrg' : rg.val < 406 ∧ rg.val ≠ 16 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
            pm_omega
          exact hFr' rg (fun i => embR2_ne_of_val C hrg'.1 i)
            (fun _ h => by cases h; exact reg_ne_of_val (by simp [regTmp1, sysReg]; pm_omega)))
        (dL.preserves_ramDataFits hRel.2.1) hRegs' hMem'
    have hG' : R2Good E fuel c_mp w_mp caps c_R' c_L' := by
      cases hI : E.p_R[c_R.pc]'hpc_lt with
      | query _ _ _ _ =>
          rw [hI] at hDet
          cases hDet
      | _ =>
          rw [hI] at hCnt' hWds'
          exact ⟨hHalts.2.2.2.2.2 (.next c_R') hMemR, hCanon.2 (.next c_R') hMemR, hCnt', hWds',
            (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support E.ansB _ hMemR)).1 c_R' rfl,
            hRel', hpc'⟩
    exact H.hDet hInv dR.ramExec_eq dL fun hInv' hSupp =>
      hRec hG' hInv'
        ⟨by simpa [show 2 * bankSz C.w + bankSz C.w = 3 * bankSz C.w by pm_omega] using hTc',
         fun a ha => hMemOut' a (by
           rcases ha with h | h
           · exact Or.inl h
           · exact Or.inr (by pm_omega)),
         fun rg hP => hFr' rg (fun i => R2PresDisj.ne_embR2 E.hPD hP i)
           (fun _ h => by
             cases h
             exact E.hPD hP (Or.inl (by b3r2_reg_val)))⟩
        le_rfl le_rfl le_rfl (by pm_omega) hSupp
  cases hI : E.p_R[c_R.pc]'hpc_lt with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hI, isDetRAMInstr] at hDet
  | rand d s =>
      rw [hI] at hp_R hSegL
      obtain ⟨htR, hRandV⟩ := ramRunHaltsAt_rand_next hp_R hHalts hFitsR
      have hpL0 : C.prog[c_L.pc]? = some (.rand (Emb2 C.hr₂ d) (Emb2 C.hr₂ s)) := by
        rw [hpcL]
        simpa [relocR2Instr] using hSegL 0 (by simp [relocR2InstrLen])
      let nextR : Fin (c_R.data.regs s + 1) → RAMCfg C.R₂.r := fun v =>
        ⟨c_R.pc + 1, c_R.data.set d v.val, c_R.time + 1, c_R.queries, c_R.touched⟩
      let nextL : Fin (c_R.data.regs s + 1) → CCfg C.r_A := fun v =>
        ⟨c_L.pc + 1, c_L.data.set (Emb2 C.hr₂ d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      refine H.hRand hInv hpL0 (hRel.regs s) (hFitsR.1 s) (by pm_omega) (fun _ => rfl)
        (simulateQ_ramExec_rand' C.w E.maxTime_R c_R hp_R rfl htR (hFitsR.1 s))
        (simulateQ_ramExec_rand' C.w E.maxTime_L c_L hpL0 (hRel.regs s) (by pm_omega) (hFitsR.1 s))
        fun v hInv' hSupp => ?_
      obtain ⟨hFv, hMemV, hH', hFits'⟩ := hRandV v
      have hCnt' := hCnt (.next (nextR v)) hMemV
      have hWds' := hWds (.next (nextR v)) hMemV
      simp only [hp_R] at hCnt' hWds'
      exact hRec
        ⟨hH', hCanon.2 (.next (nextR v)) hMemV, hCnt', hWds', hFits',
         hRel.set_embR2 d hFv (nextR v) (nextL v) rfl rfl,
         by
           dsimp only [nextL, nextR]
           rw [hpcL, relocR2Off_succ_of_lt E.p_R hpc_lt, hI]
           rfl⟩
        hInv'
        ⟨Finset.subset_union_left, fun _ _ => rfl, fun rg hP => by
           simp [RAMData.set, Function.update_of_ne (R2PresDisj.ne_embR2 E.hPD hP d)]⟩
        le_rfl le_rfl le_rfl (by
          dsimp only [nextL, nextR]
          pm_omega) hSupp
  | «macro» _ _ _ _ _ =>
      rw [hI] at hp_R
      exact False.elim (ramRunHaltsAt_macro_absurd hp_R hHalts)
  | halt ptr len =>
      rw [hI] at hp_R hSegL
      obtain ⟨htR, _, _, hExR, hMemEnd, hPostEnd⟩ := ramRunHaltsAt_halt_pre hp_R hHalts
      let nw := wordsFor C.w (c_R.data.regs len)
      let out_R := unpackWords C.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)
      let c_R_end : RAMCfg C.R₂.r :=
        { c_R with
          time := c_R.time + 1 + nw
          touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) }
      have hRangeH : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw),
          x < bankSz C.w := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
      obtain ⟨hPtrLt, hOutBounds0⟩ :=
        reloc_buf_bank_bounds (base := 2 * bankSz C.w) (by pm_omega) hRangeH
      obtain ⟨c_exit, dEx, hpcEx, hmemEx, _, htcEx, htEx, hOPEx, hOLEx, hFrEx⟩ :=
        relocHaltCode_det_gen (maxTime := E.maxTime_L) hPow C.hr₂
          (by simpa [relocR2Instr] using hSegL) c_L hpcL (by pm_omega) hRel.1.1 hRel.2.2.1
          (by
            rw [hRel.regs len, hRel.regs ptr]
            exact fun h => hPtrLt (by pm_omega))
      rw [hRel.regs len, hRel.regs ptr] at hOPEx
      rw [hRel.regs len] at hOLEx
      exact H.hHalt (out_R := out_R) (c_R_end := c_R_end) hExR dEx fun hMem =>
        hExit out_R c_R_end c_exit caps c_mp w_mp hMem
          ⟨hpcEx, hPostEnd, hFitsR,
           hRel.of_low (fun rg hrg => by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
               exact hFrEx rg b3_ne b3_ne)
             (dEx.preserves_ramDataFits hRel.2.1)
             (fun i => (hFrEx _ (embR2_ne_of_val C (by b3r2_reg_val) i).symm
               (embR2_ne_of_val C (by b3r2_reg_val) i).symm).trans (hRel.regs i))
             (hmemEx.symm ▸ hRel.mem),
           by
             rw [hmemEx, hOPEx, hOLEx]
             exact unpackWords_bank_eq hRel.mem hRangeH,
           by
             rw [hOPEx, hOLEx]
             split_ifs at hOutBounds0 ⊢
             all_goals exact ⟨by pm_omega, by pm_omega⟩,
           le_rfl, le_rfl, le_rfl, by pm_omega, htcEx.symm ▸ hTc, fun a _ => congrFun hmemEx a,
           fun rg hP => hFrEx rg (E.hPD hP (Or.inl (by b3r2_reg_val)))
             (E.hPD hP (Or.inl (by b3r2_reg_val)))⟩
  | query ptr len outR outLen =>
      rw [hI] at hSegL
      exact bank3R2_step_query E H ⟨hHalts, hCanon, hCnt, hWds, hFitsR, hRel, hpcL⟩ hInv hTc hTimeL
        hRec hpc_lt hI hDispP hSegL

private theorem bank3R2Phase_rec (E : R2PhaseCtx S ℓ Pt C IsPres)
    {Inv : RAMCfg C.R₂.r → Prop}
    {Supp : SixCaps → RAMCfg C.R₂.r → List Bool → RAMCfg C.R₂.r → SixCaps → Prop}
    {Goal : ℕ → ℕ → SixCaps → RAMCfg C.R₂.r → CCfg C.r_A → Prop}
    {ExitGoal : List Bool → RAMCfg C.R₂.r → CCfg C.r_A → SixCaps → ℕ → ℕ → Prop}
    (H : R2PhaseHooks E Inv Supp Goal ExitGoal) :
    ∀ {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A},
      R2Good E fuel c_mp w_mp caps c_R c_L → Inv c_R →
      (∀ a ∈ c_L.touched, a < 4 * bankSz C.w) →
      c_L.time + 2 * (E.maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ E.maxTime_L →
      (∀ out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex,
        Supp caps c_R out_R c_R_end caps_ex →
        R2Exit E c_mp w_mp caps c_R c_L out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex →
        ExitGoal out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex) →
      Goal c_mp w_mp caps c_R c_L
  | 0, _, _, _, _, _, hG, _, _, _, _ => False.elim hG.hH
  | fuel + 1, _, _, _, _, _, hG, hInv, hTc, hTime, hExit =>
      bank3R2_step E H hG hInv hTc hTime
        (fun hG' hInv' hD hCM hWM hCapM hTB hSupp =>
          bank3R2Phase_rec E H hG' hInv'
            (touched_lt_of_sub_ico hTc hD.hTouched (by
              have := C.G.bank_ge_32
              pm_omega))
            (by pm_omega)
            fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem hEx =>
              hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex (hSupp _ _ _ hMem)
                (hEx.lift hD hCM hWM hCapM hTB))
        hExit

end R2Engine

/-- Unified `SafeFromP` (and `NoMPrimHkdfFree` when `noHkdf = true`) phase lifting
for Bank-2 `relocR2Unit`. -/
theorem bank3R2Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3R2Ctx) {IsPres : CReg C.r_A → Prop} (hPD : R2PresDisj C IsPres)
    {p_R : RAMProgram C.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([C.r2InitDisp, C.r2HandleDisp, C.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40) (hnKiFit : C.n_ki + 1 < 2 ^ C.w)
    (hProg : ProgAt C.prog basePC (relocR2Unit C.hr₂ phIdx basePC exitPC C.kiCapHubPC C.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L W_other : ℕ} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot C.R₂.r → Prop}
    {noHkdf : Bool} {fuel c_mp w_mp : ℕ} {caps : SixCaps}
    {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A}
    (hH : ramRunHaltsAt (WKI ℓ Pt S) C.w p_R maxTime_R Q_R S_R ansB
      (fun s => ∀ a ∈ s, a < bankSz C.w) post_R fuel c_R)
    (hCan : ramCanonQueriesWhere (WKI ℓ Pt S) C.w R2Canon S p_R maxTime_R ansB fuel c_R)
    (hCnt : ramMPrimCountAt (WKI ℓ Pt S) C.w p_R maxTime_R ansB fuel c_mp c_R)
    (hWds : ramMPrimWordsAt (WKI ℓ Pt S) C.w p_R maxTime_R ansB fuel w_mp c_R)
    (hNoR : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) C.w p_R maxTime_R c_R)))
    (hFR : RAMDataFits C.w c_R.data) (hRel : Bank3R2Rel C caps c_R c_L)
    (hpc : c_L.pc = basePC + relocR2Off p_R c_R.pc)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz C.w)
    (hTime : c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L)
    (hExit : ∀ (out_R : List Bool) (c_R_end : RAMCfg C.R₂.r) (c_exit : CCfg C.r_A)
       (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ),
      some (out_R, c_R_end) ∈ support (SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) C.w p_R maxTime_R c_R)) →
      c_exit.pc = exitPC → post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
      RAMDataFits C.w c_R_end.data → Bank3R2Rel C caps_ex c_R_end c_exit →
      unpackWords C.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R →
      2 * bankSz C.w ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor C.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz C.w →
      c_mp_ex ≤ c_mp → w_mp_ex ≤ w_mp → caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
      c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
        c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_exit.touched, a < 4 * bankSz C.w) →
      (∀ addr, (addr < 2 * bankSz C.w ∨ 3 * bankSz C.w ≤ addr) → c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsPres rg → c_exit.data.regs rg = c_L.data.regs rg) →
      SafeFromP C.w C.n_ki C.prog ansB maxTime_L (W_other + w_mp_ex) c_exit noHkdf) :
    SafeFromP C.w C.n_ki C.prog ansB maxTime_L (W_other + w_mp) c_L noHkdf := by
  let E : R2PhaseCtx S ℓ Pt C IsPres :=
    ⟨hPD, p_R, phIdx, basePC, exitPC, hPh, hDispTgt, hLen40, hnKiFit, hProg,
     maxTime_R, Q_R, S_R, maxTime_L, ansB, post_R⟩
  refine bank3R2Phase_rec E
    (Inv := fun x => noHkdf = true → NoMPrimHkdfFree (R2ExecR E x))
    (Supp := fun _ x out_R c_end _ => some (out_R, c_end) ∈ support (R2ExecR E x))
    (Goal := fun _ wm _ _ xL => SafeFromP C.w C.n_ki C.prog ansB maxTime_L (W_other + wm) xL noHkdf)
    (ExitGoal := fun _ _ xEx _ _ wm =>
      SafeFromP C.w C.n_ki C.prog ansB maxTime_L (W_other + wm) xEx noHkdf)
    ⟨fun hNo hExR dL hRec =>
        SafeFromP.of_detNonQuery dL (hRec
          (fun h => by
            have h0 := hNo h
            dsimp only [R2ExecR, E] at h0 ⊢
            rwa [hExR] at h0)
          fun _ _ _ hM => by
            dsimp only [R2ExecR, E] at hM ⊢
            rwa [hExR]),
     fun hNo hpL hsEq hFitS hTL1 hNLDef hSimR _ hRec =>
        SafeFromP.of_rand hpL hTL1 (hsEq ▸ hFitS) fun v => by
          let v' : Fin (_ + 1) := Fin.cast (by rw [hsEq]) v
          have hStep := hRec v'
            (fun h => ((noMPrimHkdfFree_query_bind_iff (.inl _) _).1 (hSimR ▸ hNo h)) v')
            fun _ _ _ hM => hSimR.symm ▸ (mem_support_bind_iff _ _ _).2 ⟨v', by simp, hM⟩
          exact (hNLDef v') ▸ hStep,
     fun hExR dEx hG => SafeFromP.of_detNonQuery dEx (hG (by simp [R2ExecR, E, hExR])),
     fun _ _ dAb hpcAb hSysAb hTcAb hTAb =>
        SafeFromP.of_abort_dnq C.G.hw_lo C.G.pow_eq C.G.hSlot_fit C.G.hSlot_lo C.hAbP ansB dAb
          hpcAb hSysAb.1 hSysAb.2.1 hTcAb hTAb,
     fun {_ _ _ _ c_R _ _ _ _ _ _ q _ nextR _} hNo _ dQ hpQ hPreQ hFitsInQ hDecQ hqBufQ hHeadIff
         hSimR _ hBr =>
        SafeFromP.of_detNonQuery dQ (SafeFromP.of_query hpQ hPreQ hFitsInQ hDecQ hqBufQ
          (fun ans => by
            obtain ⟨hF1, hF2, hAfT, dPost, hWLe, hRec⟩ := hBr ans
            refine ⟨hF1, hF2, hAfT, ?_⟩
            have hSuppA : ∀ o c' (_k : SixCaps), some (o, c') ∈ support (R2ExecR E (nextR ans)) →
                some (o, c') ∈ support (R2ExecR E c_R) :=
              fun _ _ _ hM => hSimR.symm ▸ (mem_support_bind_iff _ _ _).2 ⟨ans, by simp, hM⟩
            cases q with
            | inl mp =>
                simp only [hHeadIff.2 rfl, ↓reduceIte]
                refine ⟨by
                  have := hWLe rfl
                  pm_omega, ?_⟩
                rw [Nat.add_sub_assoc (hWLe rfl)]
                exact SafeFromP.of_detNonQuery dPost (hRec
                  (fun h => ((noMPrimHkdfFree_query_bind_iff (.inr (.inl mp)) _).1
                    (hSimR ▸ hNo h)).2 ans) hSuppA)
            | inr kq =>
                have hNF : (unpackWords C.w _ _ _).head? ≠ some false := fun h => by
                  have := hHeadIff.1 h
                  simp at this
                simp only [hNF, ↓reduceIte]
                exact SafeFromP.of_detNonQuery dPost (hRec
                  (fun h => ((noMPrimHkdfFree_query_bind_iff (.inr (.inr kq)) _).1
                    (hSimR ▸ hNo h)) ans) hSuppA))
          (fun hNH => by
            cases q with
            | inl mp =>
                exact ((noMPrimHkdfFree_query_bind_iff (.inr (.inl mp)) _).1 (hSimR ▸ hNo hNH)).1
            | inr _ => trivial))⟩
    ⟨hH, hCan, hCnt, hWds, hFR, hRel, hpc⟩ hNoR hTc hTime
    fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem hEx =>
      hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem hEx.hpc hEx.hPost hEx.hFits hEx.hRel
        hEx.hOutEq hEx.hOutB hEx.hCMp hEx.hWMp hEx.hCap hEx.hTime hEx.hTc hEx.hMemOut hEx.hPres

/-- Unified parametric relational equivalence (`Eq` for 1-stage Model AND `DEqS` for 2-stage CLI)
for Bank-2 `relocR2Unit`. -/
theorem bank3R2Phase_rel {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (C : Bank3R2Ctx) {IsPres : CReg C.r_A → Prop} (hPD : R2PresDisj C IsPres)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    (Rel : OCAns S ansK Bool → OCAns S ansK Bool → Prop) (hRefl : ∀ x, Rel x x)
    (hBind : ∀ {α : Type} (X : OCAns S ansK α) {f g : α → OCAns S ansK Bool},
      (∀ a ∈ support X, Rel (f a) (g a)) → Rel (X >>= f) (X >>= g))
    {p_R : RAMProgram C.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([C.r2InitDisp, C.r2HandleDisp, C.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40) (hnKiFit : C.n_ki + 1 < 2 ^ C.w)
    (hProg : ProgAt C.prog basePC (relocR2Unit C.hr₂ phIdx basePC exitPC C.kiCapHubPC C.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L : ℕ} {post_R : List Bool → RAMSnapshot C.R₂.r → Prop}
    {F_cont : List Bool → RAMSnapshot C.R₂.r → SixCaps → OCAns S ansK Bool} :
    let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
    let simS := simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    ∀ {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg C.R₂.r} {c_L : CCfg C.r_A},
      ramRunHaltsAt (WKI ℓ Pt S) C.w p_R maxTime_R Q_R S_R ansB (fun s => ∀ a ∈ s, a < bankSz C.w) post_R fuel c_R →
      ramCanonQueriesWhere (WKI ℓ Pt S) C.w R2Canon S p_R maxTime_R ansB fuel c_R →
      ramMPrimCountAt (WKI ℓ Pt S) C.w p_R maxTime_R ansB fuel c_mp c_R →
      ramMPrimWordsAt (WKI ℓ Pt S) C.w p_R maxTime_R ansB fuel w_mp c_R →
      RAMDataFits C.w c_R.data → Bank3R2Rel C caps c_R c_L →
      c_L.pc = basePC + relocR2Off p_R c_R.pc → (∀ a ∈ c_L.touched, a < 4 * bankSz C.w) →
      c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg C.R₂.r) (c_exit : CCfg C.r_A) (caps_ex : SixCaps),
        some (some (out_R, c_R_end), caps_ex) ∈
          support (simulateQ simS (runRestrictedSixCaps C.n_ki (SimAns (WKI ℓ Pt S) ansB
              (ramExec (spec := WKI ℓ Pt S) C.w p_R maxTime_R c_R)) caps)) →
        c_exit.pc = exitPC → post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits C.w c_R_end.data → Bank3R2Rel C caps_ex c_R_end c_exit →
        unpackWords C.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R →
        2 * bankSz C.w ≤ c_exit.data.regs regOutPtr ∧ c_exit.data.regs regOutPtr + wordsFor C.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz C.w →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 → c_exit.time + 140 * caps_ex.2.2.2.2.2 ≤
          c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
        (∀ a ∈ c_exit.touched, a < 4 * bankSz C.w) →
        (∀ addr, (addr < 2 * bankSz C.w ∨ 3 * bankSz C.w ≤ addr) → c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsPres rg → c_exit.data.regs rg = c_L.data.regs rg) →
        Rel (simulateQ simS (decodeExecBool <$> SimAns (WKI ℓ Pt S) ansB
              (ramExec (spec := WKI ℓ Pt S) C.w C.prog maxTime_L c_exit)))
          (F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex)) →
      Rel (simulateQ simS (decodeExecBool <$> SimAns (WKI ℓ Pt S) ansB
            (ramExec (spec := WKI ℓ Pt S) C.w C.prog maxTime_L c_L)))
        (simulateQ simS (runRestrictedSixCaps C.n_ki (SimAns (WKI ℓ Pt S) ansB
              (ramExec (spec := WKI ℓ Pt S) C.w p_R maxTime_R c_R)) caps) >>= fun o =>
          match o with
          | none => pure false
          | some (some (out_R, c_R_end), caps_ex) => F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex
          | some (none, _) => pure false) := by
  intro ansB simS fuel c_mp w_mp caps c_R c_L hH hCan hCnt hWds hFR hRel hpc hTc hTime hExit
  let E : R2PhaseCtx S ℓ Pt C IsPres :=
    ⟨hPD, p_R, phIdx, basePC, exitPC, hPh, hDispTgt, hLen40, hnKiFit, hProg,
     maxTime_R, Q_R, S_R, maxTime_L, ansB, post_R⟩
  refine bank3R2Phase_rec E
    (Inv := fun _ => True)
    (Supp := fun k x out_R c_end k_ex =>
      some (some (out_R, c_end), k_ex) ∈ support (simulateQ simS (runRestrictedSixCaps C.n_ki (R2ExecR E x) k)))
    (Goal := fun _ _ k xR xL =>
      Rel (simulateQ simS (decodeExecBool <$> R2ExecL E xL))
        (simulateQ simS (runRestrictedSixCaps C.n_ki (R2ExecR E xR) k) >>= fun o =>
          match o with
          | none => pure false
          | some (some (out_R, c_R_end), caps_ex) => F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex
          | some (none, _) => pure false))
    (ExitGoal := fun out_R c_end xEx k_ex _ _ =>
      Rel (simulateQ simS (decodeExecBool <$> R2ExecL E xEx)) (F_cont out_R ⟨c_end.data, c_end.touched⟩ k_ex))
    ⟨fun _ hExR dL hRec => by
        dsimp only [R2ExecL, R2ExecR, E] at hRec ⊢
        rw [dL.ramExec_eq, hExR]
        exact hRec trivial fun _ _ _ hM => hExR ▸ hM,
     fun _ _ _ _ _ _ hSimR hSimL hRec => by
        rw [hSimL, hSimR, map_bind, runRestrictedSixCaps_query_inl]
        simp only [simulateQ_bind, bind_assoc]
        exact hBind _ fun v _ => hRec v trivial fun _ _ _ hM => by
          rw [hSimR, runRestrictedSixCaps_query_inl, simulateQ_bind]
          supp_solve,
     fun hExR dEx hG => by
        dsimp only [R2ExecL, R2ExecR, E] at hExR hG ⊢
        rw [dEx.ramExec_eq, hExR, simulateQ_pure, runRestrictedSixCaps_pure, simulateQ_pure, pure_bind]
        exact hG (by simp [hExR]),
     fun hStepNone hSimR dAb hpcAb hSysAb hTcAb hTAb => by
        obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec_gen (n_ki := C.n_ki)
          (maxTime := maxTime_L) (W_rem := 0) (noHkdf := false)
          C.G.hw_lo C.G.pow_eq C.G.hSlot_fit C.G.hSlot_lo C.hAbP ansB _ hpcAb
          hSysAb.1 hSysAb.2.1 hTcAb hTAb
        rw [R2ExecL, dAb.ramExec_eq, hExAb, hSimR, runRestrictedSixCaps_query_inr, hStepNone]
        simp only [simulateQ_pure, map_pure, pure_bind, decodeExecBool, decodeOrDefault, BitCodec.decode]
        exact hRefl _,
     fun _ hStepSome _ _ _ _ _ _ _ hSimR hSimL hBr => by
        rw [hSimL, hSimR, map_bind, runRestrictedSixCaps_query_inr, hStepSome]
        simp only [simulateQ_bind, bind_assoc]
        exact hBind _ fun ans _ => (hBr ans).2.2.2.2.2 trivial fun _ _ _ hM => by
          rw [hSimR, runRestrictedSixCaps_query_inr, hStepSome, simulateQ_bind]
          supp_solve⟩
    ⟨hH, hCan, hCnt, hWds, hFR, hRel, hpc⟩ trivial hTc hTime
    fun out_R c_R_end c_ex caps_ex _ _ hMem hEx =>
      hExit out_R c_R_end c_ex caps_ex hMem hEx.hpc hEx.hPost hEx.hFits hEx.hRel
        hEx.hOutEq hEx.hOutB hEx.hCap (by
          have hT := hEx.hTime
          dsimp only [E] at hT
          pm_omega) hEx.hTc hEx.hMemOut hEx.hPres

end UnifiedBank3R2

/-! ## §3. Unified `haltSeg → r2FinSeg → finalHaltSeg` Exit Bridges -/

section UnifiedR2FinBridge

/-- Shared entry setup from any 10-instruction Bank-2 `haltBridge` (`r1HaltSeg` or `advHaltSeg`)
into `r2FinSeg`. -/
theorem bank3R2Fin_entry_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3R2Ctx) {nIO haltPC r2FinPC maxTime_L : ℕ}
    (hHaltP : ProgAt C.prog haltPC
      (extractBoolBitCode (sBit fb3aJ1) haltPC ++ [.const regBank (2 * bankSz C.w)] ++
        loadBoolAtBankCode (sBit fb3aJ1) ++ [.jump r2FinPC]))
    (hEndLe : haltPC + 10 ≤ C.prog.length) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz C.w)
    {snap2 : RAMSnapshot C.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : CCfg C.r_A) (b_out : Bool)
    (hpcH : c_h.pc = haltPC) (hSysH : Bank3SysInv C.w C.n_ki c_h.data)
    (hFitsH : RAMDataFits C.w c_h.data) (hFitsSnap : RAMDataFits C.w snap2.data)
    (hCapsH : CapsAt c_h.data caps)
    (hEmbR2H : ∀ i : Fin C.R₂.r, c_h.data.regs (Emb2 C.hr₂ i) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz C.w, c_h.data.mem (2 * bankSz C.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz C.w)
    (hOutDec : decodeOrDefault false (unpackWords C.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz C.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ C.w nIO S_R2 C.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    ∃ (tF cF wF : ℕ) (c_R0 : RAMCfg C.R₂.r) (c_fin0 : CCfg C.r_A),
      tF ≤ C.R₂.tFin ∧ tF ≤ T_R2_rem ∧ cF ≤ c_R2_rem ∧ wF ≤ W_R2_rem ∧
      ramLoad C.w snap2 (BitCodec.encode b_out) = some c_R0 ∧
      DetNonQuery C.w C.prog maxTime_L c_h c_fin0 ∧
      c_fin0.pc = r2FinPC + relocR2Off C.R₂.finishP c_R0.pc ∧ c_R0.time = 0 ∧
      c_fin0.time + 2 * (tF - c_R0.time) + 12 * cF + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L ∧
      c_fin0.time + 2 * tF + 12 * cF + 140 * caps.2.2.2.2.2 + 12 ≤ maxTime_L ∧
      (∀ a ∈ c_fin0.touched, a < 4 * bankSz C.w) ∧ RAMDataFits C.w c_R0.data ∧ Bank3R2Rel C caps c_R0 c_fin0 ∧
      ramRunHaltsAt (WKI ℓ Pt S) C.w C.R₂.finishP tF tF S_R2 ansB (fun s => ∀ a ∈ s, a < bankSz C.w) (fun _ _ => True) tF c_R0 ∧
      ramCanonQueriesWhere (WKI ℓ Pt S) C.w R2Canon S C.R₂.finishP tF ansB tF c_R0 ∧
      ramMPrimCountAt (WKI ℓ Pt S) C.w C.R₂.finishP tF ansB tF cF c_R0 ∧
      ramMPrimWordsAt (WKI ℓ Pt S) C.w C.R₂.finishP tF ansB tF wF c_R0 := by
  have hBkGe := C.G.bank_ge_32
  obtain ⟨c_R0, c_fin0, hLoad0, dAH, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0, hFrF0, _, hTcF0, htF0⟩ :=
    haltBridge_det_gen (maxTime := maxTime_L) (bankBase := 2 * bankSz C.w) C.G.hw_lo C.G.pow_eq hBkGe
      (sBit fb3aJ1) ⟨_, rfl⟩ hHaltP hEndLe (by pm_omega) snap2 c_h hpcH hSysH.1 hSysH.2.1 hMemSnapH (by pm_omega)
  rw [hOutDec] at hLoad0
  obtain ⟨tF, cF, wF, htFDecl, htFLe, hcFLe, hwFLe, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    kindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0); subst c_R0'
  have hKeepF : ∀ rg : CReg C.r_A, rg.val ∉ ([3, 16, 57] : List ℕ) → c_fin0.data.regs rg = c_h.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFrF0 rg (reg_ne_of_val (by b3r2_reg_val)) (reg_ne_of_val (by b3r2_reg_val)) (reg_ne_of_val (by b3r2_reg_val))
  have hCapsF0 : CapsAt c_fin0.data caps :=
    capsAt_of_keep hCapsH fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      exact hKeepF rg (by b3r2_reg_val)
  have hRelF0 : Bank3R2Rel C caps c_R0 c_fin0 :=
    ⟨Bank3SysInv.of_val_keep hSysH fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        exact hKeepF rg (by b3r2_reg_val),
     dAH.preserves_ramDataFits hFitsH, hBankF0,
     hCapsF0.1, hCapsF0.2.1, hCapsF0.2.2.1, hCapsF0.2.2.2.1, hCapsF0.2.2.2.2.1, hCapsF0.2.2.2.2.2,
     fun i => (hKeepF _ (by b3r2_reg_val)).trans ((hEmbR2H i).trans (congrFun hc0r i).symm), hMemF0⟩
  have hTcF0' : ∀ a ∈ c_fin0.touched, a < 4 * bankSz C.w := fun a ha => by
    have ha1 := hTcF0 ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with (rfl | haH) | (rfl | rfl) <;> [exact hAPtrLt; exact hTcH a haH; pm_omega; pm_omega]
  exact ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, htFLe, hcFLe, hwFLe, hLoadF, dAH,
    by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero], hc0t, by rw [hc0t]; pm_omega, by pm_omega,
    hTcF0', ramDataFits_ramLoad hFitsSnap hLoad0, hRelF0,
    ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF,
    ramCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF),
    ramMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF),
    ramMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF)⟩

theorem bank3R2Fin_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3R2Ctx) {nIO haltPC r2FinPC finalHaltPC maxTime_L W_other : ℕ}
    (hHaltP : ProgAt C.prog haltPC
      (extractBoolBitCode (sBit fb3aJ1) haltPC ++ [.const regBank (2 * bankSz C.w)] ++
        loadBoolAtBankCode (sBit fb3aJ1) ++ [.jump r2FinPC]))
    (hEndLe : haltPC + 10 ≤ C.prog.length)
    (hFinUnitP : ProgAt C.prog r2FinPC (relocR2Unit C.hr₂ 2 r2FinPC finalHaltPC C.kiCapHubPC C.abortPC C.R₂.finishP))
    (hFinalP : ProgAt C.prog finalHaltPC [.branch (.eq regOutLen regZero) C.abortPC, .halt regOutPtr regOne])
    (hDisp2 : C.r2FinDisp = relocR2DispPC r2FinPC C.R₂.finishP) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz C.w) (hLen40 : C.R₂.finishP.length < 2 ^ 40) (hnKiFit : C.n_ki + 1 < 2 ^ C.w)
    {noHkdf : Bool}
    {snap2 : RAMSnapshot C.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : CCfg C.r_A) (b_out : Bool)
    (hpcH : c_h.pc = haltPC) (hSysH : Bank3SysInv C.w C.n_ki c_h.data)
    (hFitsH : RAMDataFits C.w c_h.data) (hFitsSnap : RAMDataFits C.w snap2.data)
    (hCapsH : CapsAt c_h.data caps)
    (hEmbR2H : ∀ i : Fin C.R₂.r, c_h.data.regs (Emb2 C.hr₂ i) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz C.w, c_h.data.mem (2 * bankSz C.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz C.w)
    (hOutDec : decodeOrDefault false
      (unpackWords C.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz C.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ C.w nIO S_R2 C.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hNHFin : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
        (evalRAMPhase (spec := WKI ℓ Pt S) C.w RAMMacros.none
          C.R₂.finishP C.R₂.tFin snap2 (BitCodec.encode b_out))))
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    SafeFromP C.w C.n_ki C.prog ansB maxTime_L (W_other + W_R2_rem) c_h noHkdf := by
  obtain ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, _, _, hwFLe, hLoadF, dAH, hpcF0, hc0t,
    hT1, hT2, hTcF0, hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    bank3R2Fin_entry_prep C hHaltP hEndLe ansB hAnsLe
      S_R2 hSR2Le c_h b_out hpcH hSysH hFitsH hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt hOutDec hTcH hLoop hTimeH
  have hNHExec : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) C.w C.R₂.finishP tF c_R0)) := fun hNH => by
    have hF := hNHFin hNH
    rw [simulateQ_evalRAMPhase_eq_ramExec hLoadF htFDecl hHF] at hF
    exact (noMPrimHkdfFree_map_iff _ _).1 hF
  refine SafeFromP.of_detNonQuery dAH
    (SafeFromP.mono_words (W₁ := W_other + wF) (W₂ := W_other + W_R2_rem) ?_ (by pm_omega))
  exact bank3R2Phase_safe C (IsPres := fun _ => False) (fun h _ => False.elim h) (phIdx := 2) (by decide)
    hDisp2 hLen40 hnKiFit hFinUnitP hHF hCanF hCntF hWdsF hNHExec hFR0 hRelF0 hpcF0 hTcF0 hT1
    fun out_R _ c_ex _ _ _ _ hpcEx _ _ hREx hOEq hOB _ _ _ htEx hTcEx _ _ =>
      (finalHaltSeg_safe_and_exec_gen (noHkdf := noHkdf) C.G.hw_lo C.G.pow_eq C.G.hSlot_fit C.G.hSlot_lo
        C.hAbP hFinalP ansB c_ex out_R hpcEx
        hREx.1.1 hREx.1.2.1 hOEq (by pm_omega) hTcEx (by rw [hc0t] at htEx; pm_omega)).1

theorem bank3R2Fin_roundtrip_rel {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (C : Bank3R2Ctx) {nIO haltPC r2FinPC finalHaltPC maxTime_L : ℕ}
    (hHaltP : ProgAt C.prog haltPC
      (extractBoolBitCode (sBit fb3aJ1) haltPC ++ [.const regBank (2 * bankSz C.w)] ++
        loadBoolAtBankCode (sBit fb3aJ1) ++ [.jump r2FinPC]))
    (hEndLe : haltPC + 10 ≤ C.prog.length)
    (hFinUnitP : ProgAt C.prog r2FinPC (relocR2Unit C.hr₂ 2 r2FinPC finalHaltPC C.kiCapHubPC C.abortPC C.R₂.finishP))
    (hFinalP : ProgAt C.prog finalHaltPC [.branch (.eq regOutLen regZero) C.abortPC, .halt regOutPtr regOne])
    (hDisp2 : C.r2FinDisp = relocR2DispPC r2FinPC C.R₂.finishP)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (Rel : OCAns S ansK Bool → OCAns S ansK Bool → Prop) (hRefl : ∀ x, Rel x x)
    (hBind : ∀ {α : Type} (X : OCAns S ansK α) {f g : α → OCAns S ansK Bool},
      (∀ a ∈ support X, Rel (f a) (g a)) → Rel (X >>= f) (X >>= g))
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz C.w) (hLen40 : C.R₂.finishP.length < 2 ^ 40) (hnKiFit : C.n_ki + 1 < 2 ^ C.w)
    {snap2 : RAMSnapshot C.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : CCfg C.r_A) (b_out : Bool)
    (hpcH : c_h.pc = haltPC) (hSysH : Bank3SysInv C.w C.n_ki c_h.data)
    (hFitsH : RAMDataFits C.w c_h.data) (hFitsSnap : RAMDataFits C.w snap2.data)
    (hCapsH : CapsAt c_h.data caps)
    (hEmbR2H : ∀ i : Fin C.R₂.r, c_h.data.regs (Emb2 C.hr₂ i) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz C.w, c_h.data.mem (2 * bankSz C.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz C.w)
    (hOutDec : decodeOrDefault false (unpackWords C.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz C.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ C.w nIO S_R2 C.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
    let simS := simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    Rel (simulateQ simS (decodeExecBool <$> SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) C.w C.prog maxTime_L c_h)))
      (simulateQ simS (runRestrictedSixCaps C.n_ki (SimAns (WKI ℓ Pt S) ansB
            (evalRAMPhase (spec := WKI ℓ Pt S) C.w RAMMacros.none C.R₂.finishP C.R₂.tFin snap2 (BitCodec.encode b_out))) caps) >>=
        fun o => match o with | none => pure false | some (p, _) => pure (decodeOrDefault false p.1)) := by
  dsimp only
  let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
  let simS := simMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  obtain ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, _, _, _, hLoadF, dAH, hpcF0, hc0t, hT1, hT2, hTcF0, hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    bank3R2Fin_entry_prep C hHaltP hEndLe ansB (fun q => by rcases q with _ | kq; exact le_rfl; exact hAnsKLe kq)
      S_R2 hSR2Le c_h b_out hpcH hSysH hFitsH hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt hOutDec hTcH hLoop hTimeH
  rw [dAH.ramExec_eq, simulateQ_evalRAMPhase_eq_ramExec hLoadF htFDecl hHF, runRestrictedSixCaps_map,
    simulateQ_map (mx := runRestrictedSixCaps _ _ _), bind_map_left]
  have hMain := bank3R2Phase_rel C (IsPres := fun _ => False) (fun h _ => False.elim h) hPt MP hP hSpqr ansK
    Rel hRefl hBind (phIdx := 2) (by decide) hDisp2 hLen40 hnKiFit hFinUnitP
    (F_cont := fun out_R _ _ => pure (decodeOrDefault false out_R)) hHF hCanF hCntF hWdsF hFR0 hRelF0 hpcF0 hTcF0 hT1
    fun out_R _ c_ex _ _ hpcEx _ _ hREx hOEq hOB _ htEx hTcEx _ _ => by
      obtain ⟨_, b_res, c_end, hExFin, hDecFin⟩ :=
        finalHaltSeg_safe_and_exec_gen (n_ki := C.n_ki) (maxTime := maxTime_L) (W_rem := 0) (noHkdf := false)
          C.G.hw_lo C.G.pow_eq C.G.hSlot_fit C.G.hSlot_lo C.hAbP hFinalP ansB c_ex out_R hpcEx
          hREx.1.1 hREx.1.2.1 hOEq (by pm_omega) hTcEx (by rw [hc0t] at htEx; pm_omega)
      rw [hExFin]; simp only [simulateQ_pure, map_pure, decodeExecBool, hDecFin]; exact hRefl _
  exact Eq.ndrec (motive := fun x => Rel _ x) hMain
    (bind_congr fun o => by rcases o with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl)

end UnifiedR2FinBridge

/-! ## §4. Thin `FB3AParams` Wrappers (Preserving All Public `FB3A` Seam Signatures) -/

section FB3AWrappers

/-- Instantiate `Bank3R2Ctx` for 2-stage CLI `FB3AParams`. -/
abbrev fb3aR2Ctx (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) : Bank3R2Ctx where
  w := P.w
  slotWords := P.slotWords
  n_ki := P.n_ki
  r_A := P.r_A
  R₂ := P.R₂
  hr₂ := P.hr₂
  abortPC := P.abortPC
  kiCapHubPC := P.kiCapHubPC
  r2InitDisp := P.r2InitDisp
  r2HandleDisp := P.r2HandleDisp
  r2FinDisp := P.r2FinDisp
  prog := P.prog
  G := G
  hAbP := P.prog_segments.2.1
  hKiP := P.prog_segments.2.2.2.1

/-- Lockstep state relation for Bank-2 `R₂` (`relocR2Unit`) inside `FB3AParams.prog`. -/
@[expose] def FB3AR2Rel (P : FB3AParams) (caps : SixCaps)
    (c_R : RAMCfg P.R₂.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧ RAMDataFits P.w c_L.data ∧
  c_L.data.regs regBank = 2 * bankSz P.w ∧ c_L.data.regs fbCapR2Mp = caps.1 ∧
  c_L.data.regs fbCapRo = caps.2.1 ∧ c_L.data.regs fbCapSend = caps.2.2.1 ∧
  c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧ c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧
  c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (Emb2 P.hr₂ i) = c_R.data.regs i) ∧
  (∀ addr < bankSz P.w, c_L.data.mem (2 * bankSz P.w + addr) = c_R.data.mem addr)

theorem FB3AR2Rel.toBank3 {P : FB3AParams} (G : FB3AGeom P.w P.slotWords) {caps : SixCaps}
    {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs} (h : FB3AR2Rel P caps c_R c_L) :
    Bank3R2Rel (fb3aR2Ctx P G) caps c_R c_L :=
  ⟨h.1.toBank3, h.2⟩

theorem FB3AR2Rel.of_bank3 {P : FB3AParams} (G : FB3AGeom P.w P.slotWords) {caps : SixCaps}
    {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs} (h : Bank3R2Rel (fb3aR2Ctx P G) caps c_R c_L)
    (hSB : c_L.data.regs (sBank fb3aJ0) = bankSz P.w) :
    FB3AR2Rel P caps c_R c_L :=
  ⟨h.1.toFB3A hSB, h.2⟩

/-- Registers completely untouched by Bank-2 `relocR2Unit` + `kiCapHubSeg`. -/
@[expose] def IsR2PreservedReg (P : FB3AParams) (rg : Fin P.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = sFuel1 fb3aJ0 ∨ rg = sSaveOut fb3aJ0 ∨ rg = sSaveRet fb3aJ0 ∨
  rg = sSaveQLen fb3aJ0 ∨ rg = sSavePh fb3aJ0 ∨ rg = sBit fb3aJ0 ∨
  rg = fbCapR1Mp ∨ rg = fbBhTot ∨ rg = fbKindCnt0 ∨ rg = fbKindCnt1 ∨
  (∃ j : Fin P.R₁.r, rg = fR (embStage fb3aJ0 P.hr₁ j)) ∨ (∃ j : Fin P.r_A, rg = fA j)

private theorem isR2PresOrSBank_disj (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) :
    R2PresDisj (fb3aR2Ctx P G) (fun rg => IsR2PreservedReg P rg ∨ rg = sBank fb3aJ0) := by
  intro rg x hP hx heq; subst heq
  have hhr2 := P.hr₂; have hhr1 := P.hr₁
  rcases hP with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl
  all_goals
    try (have := j.isLt)
    simp only [fb3aR2Ctx, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sBank, sFuel1,
      sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit, fbCapR1Mp, fbBhTot, fbKindCnt0, fbKindCnt1,
      embStage, fb3aJ0, rChain, fR, fA, Fin.val_mk] at hx
    pm_omega

/-- Parametric `SafeFromP` (`noHkdf : Bool`) phase lifting for Bank-2 `relocR2Unit` (`FB3AParams`). -/
theorem fb3aR2Phase_safeP {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L W_other : ℕ} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {noHkdf : Bool} {fuel c_mp w_mp : ℕ} {caps : SixCaps}
    {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs}
    (hH : ramRunHaltsAt (WKI ℓ Pt S) P.w p_R maxTime_R Q_R S_R ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R)
    (hCan : ramCanonQueriesWhere (WKI ℓ Pt S) P.w R2Canon S p_R maxTime_R ansB fuel c_R)
    (hCnt : ramMPrimCountAt (WKI ℓ Pt S) P.w p_R maxTime_R ansB fuel c_mp c_R)
    (hWds : ramMPrimWordsAt (WKI ℓ Pt S) P.w p_R maxTime_R ansB fuel w_mp c_R)
    (hNoR : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) P.w p_R maxTime_R c_R)))
    (hFR : RAMDataFits P.w c_R.data) (hRel : FB3AR2Rel P caps c_R c_L)
    (hpc : c_L.pc = basePC + relocR2Off p_R c_R.pc)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L)
    (hExit : ∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
      (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ),
      some (out_R, c_R_end) ∈ support (SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) P.w p_R maxTime_R c_R)) →
      c_exit.pc = exitPC → post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ → RAMDataFits P.w c_R_end.data →
      FB3AR2Rel P caps_ex c_R_end c_exit →
      unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R →
      2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
      c_mp_ex ≤ c_mp → w_mp_ex ≤ w_mp → caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
      c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
        c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
      SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + w_mp_ex) c_exit noHkdf) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + w_mp) c_L noHkdf :=
  bank3R2Phase_safe (fb3aR2Ctx P G) (isR2PresOrSBank_disj P G) hPh hDispTgt hLen40 hnKiFit hProg
    hH hCan hCnt hWds hNoR hFR (hRel.toBank3 G) hpc hTc hTime
    fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3
        (FB3AR2Rel.of_bank3 G h4 ((h13 (sBank fb3aJ0) (Or.inr rfl)).trans hRel.1.2.2.2.2.1))
        h5 h6 h7 h8 h9 h10 h11 h12 fun rg hP => h13 rg (Or.inl hP)

/-- `SafeFrom` phase lifting for Bank-2 `relocR2Unit` (`FB3AParams`). -/
theorem fb3aR2Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L W_other : ℕ} {ansB : (WKI ℓ Pt S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs}
    (hH : ramRunHaltsAt (WKI ℓ Pt S) P.w p_R maxTime_R Q_R S_R ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R)
    (hCan : ramCanonQueriesWhere (WKI ℓ Pt S) P.w R2Canon S p_R maxTime_R ansB fuel c_R)
    (hCnt : ramMPrimCountAt (WKI ℓ Pt S) P.w p_R maxTime_R ansB fuel c_mp c_R)
    (hWds : ramMPrimWordsAt (WKI ℓ Pt S) P.w p_R maxTime_R ansB fuel w_mp c_R)
    (hFR : RAMDataFits P.w c_R.data) (hRel : FB3AR2Rel P caps c_R c_L)
    (hpc : c_L.pc = basePC + relocR2Off p_R c_R.pc)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L)
    (hExit : ∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
      (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ),
      c_exit.pc = exitPC → post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ → RAMDataFits P.w c_R_end.data →
      FB3AR2Rel P caps_ex c_R_end c_exit →
      unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R →
      2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
      c_mp_ex ≤ c_mp → w_mp_ex ≤ w_mp → caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
      c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
        c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
      SafeFrom P ansB maxTime_L (W_other + w_mp_ex) c_exit) :
    SafeFrom P ansB maxTime_L (W_other + w_mp) c_L :=
  fb3aR2Phase_safeP P G hPh hDispTgt hLen40 hnKiFit hProg hH hCan hCnt hWds
    (fun h => absurd h (by decide)) hFR hRel hpc hTc hTime
    fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex _ =>
      hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex

/-- `DEqS`-level observational equivalence for Bank-2 `relocR2Unit` (`FB3AParams`). -/
theorem fb3aR2Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (ansK : KeyIndQuery S → ℕ)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L : ℕ} {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {F_cont : List Bool → RAMSnapshot P.R₂.r → SixCaps → OCAns S ansK Bool}
    {fuel c_mp w_mp : ℕ} {caps : SixCaps} {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs}
    (hH : ramRunHaltsAt (WKI ℓ Pt S) P.w p_R maxTime_R Q_R S_R
      (AnsB ℓ Pt ansK) (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R)
    (hCan : ramCanonQueriesWhere (WKI ℓ Pt S) P.w R2Canon S
      p_R maxTime_R (AnsB ℓ Pt ansK) fuel c_R)
    (hCnt : ramMPrimCountAt (WKI ℓ Pt S) P.w p_R maxTime_R (AnsB ℓ Pt ansK) fuel c_mp c_R)
    (hWds : ramMPrimWordsAt (WKI ℓ Pt S) P.w p_R maxTime_R (AnsB ℓ Pt ansK) fuel w_mp c_R)
    (hFR : RAMDataFits P.w c_R.data) (hRel : FB3AR2Rel P caps c_R c_L)
    (hpc : c_L.pc = basePC + relocR2Off p_R c_R.pc)
    (hTc : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L)
    (hExit : ∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs) (caps_ex : SixCaps),
      some (some (out_R, c_R_end), caps_ex) ∈
        support (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
          (runRestrictedSixCaps P.n_ki (SimAns (WKI ℓ Pt S) (AnsB ℓ Pt ansK)
              (ramExec (spec := WKI ℓ Pt S) P.w p_R maxTime_R c_R)) caps)) →
      c_exit.pc = exitPC → post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ → RAMDataFits P.w c_R_end.data →
      FB3AR2Rel P caps_ex c_R_end c_exit →
      unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R →
      2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧ c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
      caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
      c_exit.time + 140 * caps_ex.2.2.2.2.2 ≤ c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
      DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
          (decodeExecBool <$> SimAns (WKI ℓ Pt S) (AnsB ℓ Pt ansK)
            (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_exit)))
        (F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex)) :
    let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (simulateQ simS (decodeExecBool <$> SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L)))
      (simulateQ simS (runRestrictedSixCaps P.n_ki (SimAns (WKI ℓ Pt S) ansB
            (ramExec (spec := WKI ℓ Pt S) P.w p_R maxTime_R c_R)) caps) >>= fun o =>
        match o with
        | none => pure false
        | some (some (out_R, c_R_end), caps_ex) => F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex
        | some (none, _) => pure false) := by
  dsimp only
  have h := bank3R2Phase_rel (fb3aR2Ctx P G) (isR2PresOrSBank_disj P G) hPt MP hP hSpqr ansK
    (DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))) DEqS.refl fb3aDeqS_bind_of_mem_support
    hPh hDispTgt hLen40 hnKiFit hProg hH hCan hCnt hWds hFR (hRel.toBank3 G) hpc hTc hTime
    fun out_R c_R_end c_ex caps_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      hExit out_R c_R_end c_ex caps_ex hMem h1 h2 h3
        (FB3AR2Rel.of_bank3 G h4 ((h11 (sBank fb3aJ0) (Or.inr rfl)).trans hRel.1.2.2.2.2.1))
        h5 h6 h7 h8 h9 h10 fun rg hP => h11 rg (Or.inl hP)
  exact Eq.ndrec (motive := fun rhs => DEqS _ _ rhs) h
    (bind_congr fun o => by rcases o with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl)

/-- Parametric `SafeFromP` (`noHkdf : Bool`) exit bridge from `r1HaltPC` through
`r1HaltSeg → r2FinSeg → finalHaltSeg`. -/
theorem fb3aR2Fin_roundtrip_safeP {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w) (hLen40 : P.R₂.finishP.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {noHkdf : Bool} {maxTime_L W_other : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ} (c_h : RAMCfg P.regs)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : CapsAt c_h.data caps)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (Emb2 P.hr₂ i) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hNoLoop : noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ fuel_bh c0 c1 snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + W_R2_rem) c_h noHkdf :=
  bank3R2Fin_roundtrip_safe (fb3aR2Ctx P G) (nIO := P.nIO)
    P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := P.pcEqs; dsimp only [fb3aR2Ctx]; rw [P.prog_length_eq]; pm_omega)
    P.prog_segments.2.2.2.2.2.2.1
    P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    ansB hAnsLe S_R2 hSR2Le hLen40 hnKiFit c_h _ hpcH hSysH.toBank3 hFitsH hFitsSnap
    hCapsH hEmbR2H hMemSnapH hAPtrLt rfl hTcH hLoop
    (fun hNH => by cases fuel_bh with | zero => exact hNoLoop hNH _ | succ _ => exact (hNoLoop hNH).1 _)
    hTimeH

/-- `DEqS` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`
matching `fb3aObsFinComp`. -/
theorem fb3aR2Fin_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w) (hLen40 : P.R₂.finishP.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ} (c_h : RAMCfg P.regs) (b_out : Bool)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : CapsAt c_h.data caps)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (Emb2 P.hr₂ i) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hOutDec : decodeOrDefault false (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansK := keyIndAnsBudget S
    let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (simulateQ simS (decodeExecBool <$> SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_h)))
      (SimAns (keyIndSpec S) ansK
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1)))) := by
  dsimp only
  let ansK := keyIndAnsBudget S
  let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsB ℓ Pt ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hObsEq :
      SimAns (keyIndSpec S) ansK
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1))) =
      (simulateQ simS (runRestrictedSixCaps P.n_ki (SimAns (WKI ℓ Pt S) ansB
            (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.finishP P.R₂.tFin snap2 (BitCodec.encode b_out))) caps) >>=
        fun o => match o with | none => pure false | some (p, _) => pure (decodeOrDefault false p.1)) := by
    unfold fb3aObsFinComp
    rw [simulateQ_bind, fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
    exact bind_congr fun o => by rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> simp
  rw [hObsEq]
  have h := bank3R2Fin_roundtrip_rel (fb3aR2Ctx P G) (nIO := P.nIO)
    P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := P.pcEqs; dsimp only [fb3aR2Ctx]; rw [P.prog_length_eq]; pm_omega)
    P.prog_segments.2.2.2.2.2.2.1
    P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    hPt MP hP hSpqr ansK (fun _ => by unfold ansK keyIndAnsBudget; pm_omega)
    (DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))) DEqS.refl fb3aDeqS_bind_of_mem_support
    S_R2 hSR2Le hLen40 hnKiFit c_h b_out hpcH hSysH.toBank3 hFitsH hFitsSnap hCapsH
    hEmbR2H hMemSnapH hAPtrLt hOutDec hTcH hLoop hTimeH
  dsimp only [fb3aR2Ctx] at h
  exact Eq.ndrec (motive := fun rhs => DEqS _ _ rhs) h
    (bind_congr fun o => by rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> rfl)

end FB3AWrappers

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2
