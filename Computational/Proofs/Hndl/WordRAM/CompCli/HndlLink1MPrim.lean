/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithin appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec -- proof-setup: allow-public-import HMGeom, HndlMPrimCert1 appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import KemIndCcaMPrimRAMWithin, HkdfPrfMPrimRAMWithin, MPrimChalHonest appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 -- proof-setup: allow-public-import HndlRes1, kemCcaAdvOf, hkdfPrfAdvOf appear in public signatures
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Single-Stage HNDL `MPrim` Passthrough Word-RAM Linker (`HndlLink1MPrim`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Assembles the execution gadgets of `HndlLink1MPrimExec` and the syntactic query/description bounds
of `HndlLink1MPrimProg` into the complete 1-stage `MPrimGA ℓ Pt` passthrough Word-RAM linker:

1. **Answer-Budget Narrowing, Honest-Input Bounds, & `mprimEval1Hndl` Query Bounds (§1):**
   * Narrows `KeyIndHndlMPrimRAMWithin` from `HndlHop1Wrap.hndlKeyIndAnsBudget` to
     `SignalPqxdh.Hndl.hndlKeyIndAnsBudget S b 0`.
   * Pulls `AdvGameBounded` across `simMPrimAdv` onto `simulateQ (restrictHonest H_in)`.
   * Transfers `hRes.queryCaps` + `g_B` `MPrimGA` call bounds onto all 3 oracle classes of
     `mprimEval1Hndl` (`primSpec ≤ qPrimR + cAdvK`, `sessPrimSpec ≤ cAdvK`, `C ≤ qChalR`).
2. **Adversary Loop Halting & Honest Observational Equivalence (§2):**
   * `advLoop_halts`: proves halting in `≤ 2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK`
     for both uniform and kind-split transducer schedules.
   * `advLoop_obs`: proves exact honest-challenger observational equivalence with
     `mprimHandleLoopHndl` + `finishP`.
3. **Unified Core & Concrete HNDL `MPrim` Linkers (§3):**
   * `hndlLink1MPrim_core`: builds the native macro-free `TargetRAMWithin` witness with all 3
     syntactic class query bounds, description bound `pqxdhDescH D_tight D_B`, and honest
     equivalence to `mprimEval1Hndl`.
   * `hndlLink1MPrim_kemCca` and `hndlLink1MPrim_hkdfPrf`: produce `KemIndCcaMPrimRAMWithin` and
     `HkdfPrfMPrimRAMWithin` witnesses preserving `KemIndCca` and `HkdfPrf` advantage, yielding
     direct bounds by `InSecKemIndCcaMPrim` and `InSecHkdfPrfMPrim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep
  RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase packBits ramInstrPreCost ramKindIO ramLoad
  ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary
  KeyIndQuery KeyIndResponse Primitives QueryBudget Setup isPrimQuery keyIndSpec primImpl
  primQueryBudget primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhDescH pqxdhTimeH primAnsBudget
  ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv KemIndCca KemIndCcaAdv hkdfPrfAnsBudget
  hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hndlKeyIndAnsBound
  hndlKeyIndAnsBudget kemCcaAnsBudget kemCcaSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countQuery)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  RAMHandleChainHaltsByKind RAMHandleLoopHaltsByKind UnitInHonest isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded liftChalPred pqChalAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight_jump straightData)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz rChain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  exec_branch_eq_true fR packBits_length packBits_mem_lt
  ramDataFits_ramStepWithin ramInstrBits_ge_six
  regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2 regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero supportAnsAt_bind supportAnsAt_subset_support unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred ramExec
  ramExec_det_halt ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2)
open Computational.Proofs.WordRAM.Link.TransducerCompose (advQuerySitesAux_len_le)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (embA1 embA1_injective
  np_ramRunHaltsAt_iff np_ramRunHaltsAt_of_phaseSupport ramPhaseHaltsStepAt_of_ramExec
  ramRunHaltsAt_weaken_memOK restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux adv_step_classify_at compileAdvUnit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_right_mem_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (regKiFuel regKiRem0
  regKiRem1 regKiSavePh)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest KemCcaInHonest
  hkdfPrfChalPreds hndlHkdfPrfWire hndlKemCcaWire kemCcaChalPreds pqChalAnsBudget_eq_hkdfPrf
  pqChalAnsBudget_eq_kemCca)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRAMHandleChainHonestResp
  HndlRAMHandleLoopHonestResp HndlRes1 hkdfPrfAdvOf kemCcaAdvOf)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (KeyIndHndlMPrimRAMWithin)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (HkdfPrfMPrimRAMWithin
  InSecHkdfPrfMPrim InSecKemIndCcaMPrim KemIndCcaMPrimRAMWithin MPrimAnsHonest MPrimChalHonest
  MPrimHkdfPrfHonest MPrimKemCcaHonest embedChalHndl hkdfPrf_adv_le_of_mprimEval1Hndl
  isQueryBoundP_routeMPrimToChal_chal_of isQueryBoundP_routeMPrimToChal_prim_of
  kemIndCca_adv_le_of_mprimEval1Hndl le_inSecHkdfPrfMPrim le_inSecKemIndCcaMPrim
  mprimAnsHonest_shortAnsAt mprimChalHonest_shortAnsAt mprimEval1Hndl
  mprimEval1Hndl_honest_congr_adv mprimHandleLoopHndl mprimHkdfPrf_shortAns_nonempty
  mprimKemCca_shortAns_nonempty mprimProbImpl routeMPrimToChal routeMPrimToHkdfPrf
  routeMPrimToKemCca)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HMCfg HMProg HMReg
  HndlMPrim1Layout HndlMPrimCert1 clsPredThreeLeft embHM embHM_injective hmBankBase hmDfltBase
  hmStageBase hndlMPrim1Prog hndlMPrim1Prog_parts hndlMPrim1Prog_queryBound
  hndlMPrim1Prog_ramProgramBits_le regBSaveOut regBSaveQL regBSaveRet regRCaller regSaveOL
  regSaveOP)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec (HMGeom HMGlobalInv
  decode_sum_inl_transfer hmAbort_exec hmAdvDisp_exec hmAdvHHandler_exec hmAdvQHandler_ki_exec
  hmAdvQHandler_mprim_exec hmBoot_exec hmDispatch3Left_exec hmHdlExit_exec hmPhaseBasePC
  hmPhaseExitPC hmPhaseProg hmRPhaseMutRegs hmRPhase_halts hmRPhase_obs hmReg_val_ne hm_embA1_val
  hm_embHM_val memFitBelow_writeWords_packBits memFit_writeWords_packBits)

local macro "hm_ne" : term =>
  `(hmReg_val_ne (by
    simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.sysReg, fR,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    omega))

local macro "hm_nm" : term =>
  `(by
    simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, Fin.ext_iff,
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.sysReg, fR,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega)

local macro "hm_ne_emb" : term =>
  `(fun i => by have := i.isLt; exact hm_ne)

/-! ## §1. Answer-Budget Narrowing, Honest-Input Bounds, & `mprimEval1Hndl` Query Bounds -/

section NarrowAndQB

private theorem supportAnsAt_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ans : spec.Domain → ℕ) {α : Type} (a : α) :
    supportAnsAt (spec := spec) ans (pure a) = {a} := by
  simp [supportAnsAt]

private theorem writeWords_at_in (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (a : ℕ)
    (h1 : base ≤ a) (h2 : a < base + ws.length) :
    writeWords m base ws a = ws[a - base]'(by omega) := by
  have h := writeWords_in m base ws (a - base) (by omega)
  rwa [Nat.add_sub_cancel' h1] at h

private theorem ramLoad_time_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) : c₀.time = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; cases h; rfl

private theorem ramLoad_regs_zero {r w : ℕ} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w (RAMSnapshot.empty r) bs = some c₀) (i : Fin r) : c₀.data.regs i = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; cases h; rfl

private theorem div_lt_wordsFor {w i n : ℕ} (hw0 : 0 < w) (hi : i < n) : i / w < wordsFor w n := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw0
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem ramLoad_mem_lt {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) (hS : ∀ a, snap.data.mem a < 2 ^ w) (a : ℕ) :
    c₀.data.mem a < 2 ^ w := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h with hF; cases h; dsimp only
  by_cases ha : a < 1 + (packBits w bs).length
  · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
    rcases a with _ | a'
    · exact hF.1
    · exact packBits_mem_lt _ (List.getElem_mem _)
  · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hS a

/-- `SignalPqxdh.Hndl.hndlKeyIndAnsBudget S b 0` is pointwise `≤ HndlHop1Wrap.hndlKeyIndAnsBudget S b`. -/
theorem hndlKeyIndAnsBudget_zero_le_wrap (S : Setup) (b : QueryBudget) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S b 0 kq ≤ HndlHop1Wrap.hndlKeyIndAnsBudget S b kq := by
  cases kq <;>
    dsimp only [hndlKeyIndAnsBudget, HndlHop1Wrap.hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;>
    omega

private theorem supportAnsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {oa : OracleComp (unifSpec + spec) α} {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ans₁ oa) :
    x ∈ supportAnsAt (spec := spec) ans₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simpa [supportAnsAt] using hx
  | query_bind q _ ih =>
    simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hx ⊢
    rcases q with u | sq
    · obtain ⟨v, hv, hxv⟩ := hx; exact ⟨v, hv, ih v hxv⟩
    · obtain ⟨a, ha, hxa⟩ := hx
      simp only [restrictAnsAt, support_map, Set.mem_image] at ha ⊢
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
      exact ⟨a', ⟨⟨a', le_trans ha' (Nat.add_le_add_left (hLe sq) _)⟩, by simp, rfl⟩, ih a' hxa⟩

private theorem ramRunHaltsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q Sp ans₂ memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q Sp ans₁ memOK post fuel c
  | 0, _, h => h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
    ⟨h1, h2, h3, h4, h5, fun st hst => by
      have hN := hNext st (supportAnsAt_mono_ans hLe hst)
      cases st with
      | fault => exact hN
      | halt _ _ => exact hN
      | next _ => exact ramRunHaltsAt_mono_ans hLe hN⟩

private theorem ramCanonQueriesWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      MainSecurity.ramCanonQueriesWhere spec w qBufOK p maxTime ans₂ fuel c →
      MainSecurity.ramCanonQueriesWhere spec w qBufOK p maxTime ans₁ fuel c
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hCur, hNext⟩ =>
    ⟨hCur, fun st hst => by
      have hN := hNext st (supportAnsAt_mono_ans hLe hst)
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next _ => exact ramCanonQueriesWhere_mono_ans hLe hN⟩

private theorem eqOnAnsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ans₂ oa₁ oa₂) :
    eqOnAnsAt (spec := spec) ans₁ oa₁ oa₂ := by
  let liftImpl : QueryImpl (unifSpec + specAnsAt spec ans₂)
      (OracleComp (unifSpec + specAnsAt spec ans₁)) := fun q =>
    match q with
    | .inl u => query (spec := unifSpec + specAnsAt spec ans₁) (.inl u)
    | .inr sq => (fun (a : { a : spec.Range sq // ShortAnsAt spec ans₁ sq a }) =>
        (⟨a.1, le_trans a.2 (Nat.add_le_add_left (hLe sq) _)⟩ :
          { a : spec.Range sq // ShortAnsAt spec ans₂ sq a })) <$>
        query (spec := unifSpec + specAnsAt spec ans₁) (.inr sq)
  have hComp : ∀ (oa : OracleComp (unifSpec + spec) α),
      simulateQ (restrictAnsAt (spec := spec) ans₁) oa =
        simulateQ liftImpl (simulateQ (restrictAnsAt (spec := spec) ans₂) oa) := fun oa => by
    rw [← QueryImpl.simulateQ_compose]
    refine congrArg (fun f => simulateQ f oa) (funext fun q => ?_)
    rcases q with u | sq
    · simp [QueryImpl.compose, restrictAnsAt, liftImpl]
    · simp [QueryImpl.compose, restrictAnsAt, liftImpl, map_eq_bind_pure_comp]
  unfold eqOnAnsAt at h ⊢
  rw [hComp oa₁, hComp oa₂, h]

private theorem restrictHonest_eq_of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans : spec.Domain → ℕ} {H : (q : spec.Domain) → spec.Range q → Prop}
    (hImp : ∀ q a, H q a → ShortAnsAt spec ans q a)
    {α : Type} {X Y : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ans X Y) :
    simulateQ (restrictHonest H) X = simulateQ (restrictHonest H) Y := by
  let liftImpl : QueryImpl (unifSpec + specAnsAt spec ans)
      (OracleComp (unifSpec + specHonest spec H)) := fun q =>
    match q with
    | .inl u => query (spec := unifSpec + specHonest spec H) (.inl u)
    | .inr sq => (fun (a : { a : spec.Range sq // H sq a }) =>
        (⟨a.1, hImp sq a.1 a.2⟩ : { a : spec.Range sq // ShortAnsAt spec ans sq a })) <$>
        query (spec := unifSpec + specHonest spec H) (.inr sq)
  have hComp : ∀ (oa : OracleComp (unifSpec + spec) α),
      simulateQ (restrictHonest H) oa =
        simulateQ liftImpl (simulateQ (restrictAnsAt (spec := spec) ans) oa) := fun oa => by
    rw [← QueryImpl.simulateQ_compose]
    refine congrArg (fun f => simulateQ f oa) (funext fun q => ?_)
    rcases q with u | sq
    · simp [QueryImpl.compose, restrictHonest, restrictAnsAt, liftImpl]
    · simp [QueryImpl.compose, restrictHonest, restrictAnsAt, liftImpl, map_eq_bind_pure_comp]
  rw [hComp X, hComp Y, hEq]

/-- Honest input-oracle predicate on `MPrimGA ℓ Pt + keyIndSpec S`:
`MPrimAnsHonest` on `.inl mpq` and `ShortAnsAt` at `hndlKeyIndAnsBudget S b 0` on `.inr kq`. -/
@[expose] def MPrimKeyIndInHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (S : Setup) (b : QueryBudget) (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) → (MPrimGA ℓ Pt + keyIndSpec S).Range q → Prop
  | .inl mpq, a => MPrimAnsHonest ℓ Pt MP mpq a
  | .inr kq, a => ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq a

private theorem mprimKeyIndInHonest_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {b : QueryBudget} {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q)
    (h : MPrimKeyIndInHonest ℓ Pt S b MP q a) :
    ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) q a := by
  rcases q with mpq | kq
  · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2
      (mprimAnsHonest_shortAnsAt mpq a h)
  · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq a).2 h

private theorem liftM_mem_support_l1 {ι : Type} {G : OracleSpec ι} {α : Type}
    {m : ProbComp α} {a : α} (hm : a ∈ support m) :
    a ∈ support (liftM m : OracleComp (unifSpec + G) α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa using hm
  | query_bind u _ ih =>
    rcases (mem_support_bind_iff _ _ _).1 hm with ⟨v, _, hv⟩
    change a ∈ support ((liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) _) >>= _)
    exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hv⟩

private theorem isQueryBoundP_bind_add_l1 {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P]
    {m₁ : OracleComp spec α} {m₂ : α → OracleComp spec β} {k₁ k₂ : ℕ}
    (h₁ : IsQueryBoundP m₁ P k₁) (h₂ : ∀ a, IsQueryBoundP (m₂ a) P k₂) :
    IsQueryBoundP (m₁ >>= m₂) P (k₁ + k₂) := by
  induction m₁ using OracleComp.inductionOn generalizing k₁ with
  | pure a => rw [pure_bind]; exact IsQueryBoundP.mono (h₂ a) (Nat.le_add_left k₂ k₁)
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁; rw [bind_assoc, isQueryBoundP_query_bind_iff]
    by_cases hq : P q
    · simp only [hq, not_true_eq_false, false_or, ↓reduceIte] at h₁ ⊢
      have := h₁.1
      exact ⟨by omega, fun u => (show k₁ - 1 + k₂ = k₁ + k₂ - 1 by omega) ▸ ih u (h₁.2 u)⟩
    · simp only [hq, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₁ ⊢
      exact fun u => ih u (h₁ u)

private theorem isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {S : Setup} {b : QueryBudget} {MP : ModelPrimBundle ℓ Pt}
    (P : (unifSpec + keyIndSpec S).Domain → Bool)
    (hInl : ∀ u, P (.inl u) = false)
    {α : Type} (Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) {m : ℕ}
    (hBnd : IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y) (fun q => P q = true) m) :
    IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP)) Y)
      (fun q => (match q with
        | .inl _ => false | .inr (.inl _) => false | .inr (.inr kq) => P (.inr kq)) = true) m := by
  induction Y using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
    rcases q with u | (mpq | kq)
    · rw [simulateQ_bind, simulateQ_spec_query] at hBnd ⊢
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hBnd
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
      have h2 := h1.2 v
      rw [show (if P (.inl u) = true then m - 1 else m) = m by simp [hInl u]] at h2
      simpa using ih v h2
    · rw [simulateQ_bind, simulateQ_spec_query] at hBnd ⊢
      dsimp only [restrictHonest]
      rw [bind_map_left]
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun ⟨a, ha⟩ => ?_⟩
      have haSupp : a ∈ support (mprimProbImpl ℓ Pt MP mpq) := by
        rcases mpq with pq | spq <;> exact ha.1
      have hNext : IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a))
          (fun q => P q = true) m := by
        rcases mpq with pq | spq
        · exact isQueryBoundP_of_bind_right_mem_support
            (liftM (mprimProbImpl ℓ Pt MP (.inl pq)) : OracleComp (unifSpec + keyIndSpec S) _)
            (fun v => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v))
            (fun q => P q = true) (liftM_mem_support_l1 haSupp) hBnd
        · exact isQueryBoundP_of_bind_right_mem_support
            (liftM (mprimProbImpl ℓ Pt MP (.inr spq)) : OracleComp (unifSpec + keyIndSpec S) _)
            (fun v => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v))
            (fun q => P q = true) (liftM_mem_support_l1 haSupp) hBnd
      simpa using ih a hNext
    · rw [simulateQ_bind, simulateQ_spec_query] at hBnd ⊢
      dsimp only [restrictHonest]
      rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hBnd
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨?_, fun ⟨a, _⟩ => ?_⟩
      · simpa using h1.1
      · cases hp : P (.inr kq)
        · have h2 := h1.2 a
          rw [show (if P (.inr kq) = true then m - 1 else m) = m by simp [hp]] at h2
          simpa [hp] using ih a h2
        · have h2 := h1.2 a
          rw [show (if P (.inr kq) = true then m - 1 else m) = m - 1 by simp [hp]] at h2
          simpa [hp] using ih a h2

private theorem isQueryBoundP_restrictHonest_of {ι : Type} {W : OracleSpec ι}
    {H : (q : W.Domain) → W.Range q → Prop}
    (P : (unifSpec + W).Domain → Bool)
    {α : Type} (X : OracleComp (unifSpec + W) α) {m : ℕ}
    (h : IsQueryBoundP X (fun q => P q = true) m) :
    IsQueryBoundP (simulateQ (restrictHonest H) X)
      (fun q => (match q with | .inl u => P (.inl u) | .inr sq => P (.inr sq)) = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with u | sq
    · refine (isQueryBoundP_query_bind_iff ..).2 ⟨h.1, fun v => ?_⟩
      cases hp : P (.inl u)
      · have h2 := h.2 v
        rw [show (if P (.inl u) = true then m - 1 else m) = m by simp [hp]] at h2
        simpa [hp] using ih v h2
      · have h2 := h.2 v
        rw [show (if P (.inl u) = true then m - 1 else m) = m - 1 by simp [hp]] at h2
        simpa [hp] using ih v h2
    · dsimp only [restrictHonest]; rw [bind_map_left]
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨h.1, fun ⟨a, _⟩ => ?_⟩
      cases hp : P (.inr sq)
      · have h2 := h.2 a
        rw [show (if P (.inr sq) = true then m - 1 else m) = m by simp [hp]] at h2
        simpa [hp] using ih a h2
      · have h2 := h.2 a
        rw [show (if P (.inr sq) = true then m - 1 else m) = m - 1 by simp [hp]] at h2
        simpa [hp] using ih a h2

private theorem isQueryBoundP_embedChalHndl_zero_sess {ℓ : ℕ} {Pt : Type}
    {ιC : Type} {C : OracleSpec ιC} {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + C)) α) :
    IsQueryBoundP (simulateQ (embedChalHndl ℓ Pt C) Z)
      (fun q => q matches .inr (.inl (.inr _))) 0 := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with u | (pq | cq) <;>
      exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩

private theorem isQueryBoundP_mprimEval1Hndl_sess {ℓ : ℕ} {Pt : Type}
    {ιG ιC ιT : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel cAdvK : ℕ)
    (hMP : IsQueryBoundP oa (fun q => q matches .inr (.inl _)) cAdvK) :
    IsQueryBoundP (mprimEval1Hndl ℓ Pt R w ws oa x qFuel)
      (fun q => q matches .inr (.inl (.inr _))) cAdvK := by
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel c : ℕ)
      (snap : RAMSnapshot R.r),
      IsQueryBoundP oa' (fun q => q matches .inr (.inl _)) c →
      IsQueryBoundP (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa' fuel snap)
        (fun q => q matches .inr (.inl (.inr _))) c := by
    intro oa'; induction oa' with
    | pure _ => intro _ c _ _; exact isQueryBoundP_pure _ _ _
    | queryBind q mx ih =>
      intro fuel c snap hQ
      change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query q) >>= mx) _ c at hQ
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | ((pq | spq) | gq)
      · change IsQueryBoundP
          ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inl u)) : OracleComp _ _) >>=
            fun v => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
              (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx v) fuel snap) _ c
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
        simpa using ih v fuel c snap (by simpa using hQ.2 v)
      · change IsQueryBoundP
          ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl (.inl pq)))) : OracleComp _ _) >>=
            fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
              (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx a) fuel snap) _ c
        have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun a => ?_⟩
        simpa using (ih a fuel (c - 1) snap (by simpa using hQ.2 a)).mono (by omega)
      · change IsQueryBoundP
          ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl (.inr spq)))) : OracleComp _ _) >>=
            fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
              (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx a) fuel snap) _ c
        have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr hcPos, fun a => ?_⟩
        simpa using ih a fuel (c - 1) snap (by simpa using hQ.2 a)
      · cases fuel with
        | zero => exact isQueryBoundP_pure _ _ _
        | succ fuel' =>
          change IsQueryBoundP (simulateQ (embedChalHndl ℓ Pt C) _ >>=
            fun p : List Bool × RAMSnapshot R.r =>
              mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                (mx (ws.game.decR gq p.1)) fuel' p.2) _ c
          refine (isQueryBoundP_bind_add_l1
            (isQueryBoundP_embedChalHndl_zero_sess (ℓ := ℓ) (Pt := Pt) _)
            (fun (p : List Bool × RAMSnapshot R.r) =>
              ih (ws.game.decR gq p.1) fuel' c p.2 (by simpa using hQ.2 _))).mono (by omega)
  unfold mprimEval1Hndl
  refine (isQueryBoundP_bind_add_l1 (isQueryBoundP_embedChalHndl_zero_sess _)
    fun (p₀ : List Bool × RAMSnapshot R.r) =>
      isQueryBoundP_bind_add_l1 (hLoop oa qFuel cAdvK p₀.2 hMP)
        fun (p₁ : Bool × RAMSnapshot R.r) =>
          isQueryBoundP_bind_add_l1 (isQueryBoundP_embedChalHndl_zero_sess _) fun _ =>
            isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem isQueryBoundP_embedChalHndl_bind {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    (P_W : (primSpec + C).Domain → Bool)
    {α β : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α)
    (k₁ : α → OracleComp (unifSpec + (primSpec + C)) β)
    (k₂ : α → OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C)
      (MPrimChalHonest ℓ Pt C ansC honestChal MP)) β)
    {m c : ℕ}
    (hZ : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C)
        (ansBudgetSum primAnsBudget ansC)) (Z >>= k₁))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) m)
    (hK : ∀ v m', IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C)
        (ansBudgetSum primAnsBudget ansC)) (k₁ v))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) m' →
      IsQueryBoundP (k₂ v)
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq)
          | .inr (.inr cq) => P_W (.inr cq)
          | _ => false) = true) (m' + c)) :
    IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (simulateQ (embedChalHndl ℓ Pt C) Z) >>= k₂)
      (fun q => (match q with
        | .inr (.inl (.inl pq)) => P_W (.inl pq)
        | .inr (.inr cq) => P_W (.inr cq)
        | _ => false) = true) (m + c) := by
  induction Z using OracleComp.inductionOn generalizing m with
  | pure a =>
    simp only [pure_bind] at hZ
    simpa only [simulateQ_pure, pure_bind] using hK a m hZ
  | query_bind q mx ih =>
    simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hZ ⊢
    rcases q with u | (pq | cq)
    · have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
      have h2 := h1.2 v
      rw [show (if liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
          P_W (.inl u) = true then m - 1 else m) = m from rfl, ← simulateQ_bind] at h2
      simpa using ih v h2
    · dsimp only [restrictAnsAt, restrictHonest, embedChalHndl] at hZ ⊢
      rw [bind_map_left] at hZ
      rw [simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      cases hp : P_W (.inl pq)
      · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hp]), fun ⟨a, ha⟩ => ?_⟩
        have hSh : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inl pq) a :=
          (shortAnsAt_sum_inl_iff primSpec C _ _ pq a).2 ha.2
        have h2 := h1.2 ⟨a, hSh⟩
        rw [show (if liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            P_W (.inr (.inl pq)) = true then m - 1 else m) = m by simp [liftChalPred, hp],
          ← simulateQ_bind] at h2
        simpa [hp] using ih a h2
      · have hmPos : 0 < m := h1.1.resolve_left (by simp [liftChalPred, hp])
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by omega), fun ⟨a, ha⟩ => ?_⟩
        have hSh : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inl pq) a :=
          (shortAnsAt_sum_inl_iff primSpec C _ _ pq a).2 ha.2
        have h2 := h1.2 ⟨a, hSh⟩
        rw [show (if liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            P_W (.inr (.inl pq)) = true then m - 1 else m) = m - 1 by simp [liftChalPred, hp],
          ← simulateQ_bind] at h2
        simpa [hp, Nat.sub_add_comm hmPos] using ih a h2
    · dsimp only [restrictAnsAt, restrictHonest, embedChalHndl] at hZ ⊢
      rw [bind_map_left] at hZ
      rw [simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      cases hp : P_W (.inr cq)
      · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hp]), fun ⟨a, ha⟩ => ?_⟩
        have hSh : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inr cq) a :=
          (shortAnsAt_sum_inr_iff primSpec C _ _ cq a).2 ha.2
        have h2 := h1.2 ⟨a, hSh⟩
        rw [show (if liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            P_W (.inr (.inr cq)) = true then m - 1 else m) = m by simp [liftChalPred, hp],
          ← simulateQ_bind] at h2
        simpa [hp] using ih a h2
      · have hmPos : 0 < m := h1.1.resolve_left (by simp [liftChalPred, hp])
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by omega), fun ⟨a, ha⟩ => ?_⟩
        have hSh : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inr cq) a :=
          (shortAnsAt_sum_inr_iff primSpec C _ _ cq a).2 ha.2
        have h2 := h1.2 ⟨a, hSh⟩
        rw [show (if liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            P_W (.inr (.inr cq)) = true then m - 1 else m) = m - 1 by simp [liftChalPred, hp],
          ← simulateQ_bind] at h2
        simpa [hp, Nat.sub_add_comm hmPos] using ih a h2

private theorem runRAMHandleLoop_liftM_bind_l1 {ιG ιW α aOut : Type} {G : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change runRAMHandleLoop w RAMMacros.none handleP tStep game cAOut
        (((liftM ((unifSpec + G).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + G) α)) >>= k) fuel snap =
      ((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= _
    rw [bind_assoc, bind_assoc]
    change ((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>= _) = _
    exact bind_congr ih

private theorem restrictAnsAt_liftM_bind {ι α β : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (m : ProbComp α) (k : α → OracleComp (unifSpec + W) β) :
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= k) =
      (liftM m : OracleComp (unifSpec + specAnsAt W ansW) α) >>=
        fun a => simulateQ (restrictAnsAt (spec := W) ansW) (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change simulateQ (restrictAnsAt (spec := W) ansW)
        (((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= k) =
      ((liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansW) α)) >>= _
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_spec_query]
    exact bind_congr ih

private theorem isQueryBoundP_mprimEval1Hndl_prim_or_chal {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {ιG ιC ιT : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel qR cAdvK : ℕ)
    (P_W : (primSpec + C).Domain → Bool) (chargePrim : Bool)
    (hNoPrim : chargePrim = false → ∀ pq, P_W (.inl pq) = false)
    (hMP : IsQueryBoundP oa (fun q => q matches .inr (.inl _)) cAdvK)
    (hKer : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
        (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) qR) :
    IsQueryBoundP
      (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (mprimEval1Hndl ℓ Pt R w ws oa x qFuel))
      (fun q => (match q with
        | .inr (.inl (.inl pq)) => P_W (.inl pq)
        | .inr (.inr cq) => P_W (.inr cq)
        | _ => false) = true) (qR + if chargePrim then cAdvK else 0) := by
  let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
  let ansW := ansBudgetSum (W₁ := primSpec) primAnsBudget ansC
  have hFin : ∀ (bOut : Bool) (snap₁ : RAMSnapshot R.r) (m : ℕ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
          (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap₁
            (ws.cAOut.encode bOut) >>= fun p => pure (ws.cOut.decodeOut p.1)))
        (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m →
      IsQueryBoundP (simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin snap₁ (ws.cAOut.encode bOut)) >>= fun p => pure (ws.cOut.decodeOut p.1)))
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq)
          | .inr (.inr cq) => P_W (.inr cq)
          | _ => false) = true) m := fun bOut snap₁ m hF => by
    rw [simulateQ_bind]
    have h0 := isQueryBoundP_embedChalHndl_bind (c := 0) P_W
      (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode bOut))
      (fun p => pure (ws.cOut.decodeOut p.1))
      (fun p => simulateQ (restrictHonest H) (pure (ws.cOut.decodeOut p.1))) hF
      (fun _ _ _ => by simp)
    simpa only [Nat.add_zero] using h0
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel m c : ℕ)
      (snap : RAMSnapshot R.r),
      IsQueryBoundP oa' (fun q => q matches .inr (.inl _)) c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
          (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap >>= fun p₁ =>
            evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
              (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1)))
        (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m →
      IsQueryBoundP (simulateQ (restrictHonest H)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
            ws.game ws.cAOut oa' fuel snap >>= fun p₁ =>
            simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
              R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p => pure (ws.cOut.decodeOut p.1)))
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq)
          | .inr (.inr cq) => P_W (.inr cq)
          | _ => false) = true) (m + if chargePrim then c else 0) := by
    intro oa'; induction oa' with
    | pure bOut =>
      intro _ m c snap _ hK
      simp only [mprimHandleLoopHndl, runRAMHandleLoop] at hK ⊢
      exact (hFin bOut snap m hK).mono (Nat.le_add_right _ _)
    | queryBind q mx ih =>
      intro fuel m c snap hQ hK
      change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query q) >>= mx) _ c at hQ
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | (mpq | gq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
            ((liftM ((unifSpec + (primSpec + C)).query (.inl u)) : OracleComp _ _) >>=
              fun v => runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) fuel snap >>= fun p₁ =>
                evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                  (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1))) _ m at hK
        change IsQueryBoundP (simulateQ (restrictHonest H)
            ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inl u)) : OracleComp _ _) >>=
              fun v => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx v) fuel snap >>= fun p₁ =>
                simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
                  R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p => pure (ws.cOut.decodeOut p.1)))
            _ _
        rw [simulateQ_bind, simulateQ_spec_query] at hK ⊢
        have h1 := (isQueryBoundP_query_bind_iff ..).1 hK
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
        have h2 := h1.2 v
        rw [show (if liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W (.inl u) = true
            then m - 1 else m) = m from rfl] at h2
        simpa using ih v fuel m c snap (by simpa using hQ.2 v) h2
      · have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        have hKstep : ∀ a, MPrimAnsHonest ℓ Pt MP mpq a →
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
              (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) fuel snap >>= fun p₁ =>
                evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                  (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1)))
              (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m := by
          intro a ha
          have haSupp : a ∈ support (mprimProbImpl ℓ Pt MP mpq) := by
            rcases mpq with pq | spq <;> exact ha.1
          have hSimMp : simMPrimAdv ℓ Pt MP G (.inr (.inl mpq)) = liftM (mprimProbImpl ℓ Pt MP mpq) := by
            rcases mpq with pq | spq <;> rfl
          rw [show (queryBind (.inr (.inl mpq)) mx : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) =
              liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query (.inr (.inl mpq))) >>= mx from rfl,
            simulateQ_bind (impl := simMPrimAdv ℓ Pt MP G), simulateQ_spec_query, hSimMp] at hK
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
              (runRAMHandleLoop w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game)
                ws.game ws.cAOut ((liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + G) _) >>=
                  fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v))
                fuel snap >>= _))
              (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m at hK
          rw [runRAMHandleLoop_liftM_bind_l1, bind_assoc, restrictAnsAt_liftM_bind] at hK
          exact isQueryBoundP_of_bind_right_mem_support
            (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + specAnsAt (primSpec + C) ansW) _)
            (fun v => simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
              (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) fuel snap >>= fun p₁ =>
                evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                  (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1)))
            _ (liftM_mem_support_l1 haSupp) hK
        change IsQueryBoundP (simulateQ (restrictHonest H)
            (((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl mpq))) : OracleComp _ _) >>=
              fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx a) fuel snap) >>=
              fun p₁ => simulateQ (embedChalHndl ℓ Pt C)
                (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                  (ws.cAOut.encode p₁.1)) >>= fun p => pure (ws.cOut.decodeOut p.1)))
            _ _
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]; rw [bind_map_left]
        rcases mpq with pq | spq
        · cases hCh : chargePrim
          · have hF : P_W (.inl pq) = false := hNoPrim hCh pq
            refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hF]), fun ⟨a, ha⟩ => ?_⟩
            simpa [hF, hCh] using ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)
          · by_cases hP : P_W (.inl pq) = true
            · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by simp; omega), fun ⟨a, ha⟩ => ?_⟩
              have hNext := ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)
              simpa [hP, hCh, Nat.add_sub_assoc hcPos] using hNext
            · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hP]), fun ⟨a, ha⟩ => ?_⟩
              have hNext := ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)
              simpa [hP, hCh] using hNext.mono (by simp only [hCh, ↓reduceIte]; omega)
        · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun ⟨a, ha⟩ => ?_⟩
          have hNext := ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)
          have hMono : m + (if chargePrim then c - 1 else 0) ≤ m + (if chargePrim then c else 0) := by
            cases chargePrim
            · exact le_rfl
            · exact Nat.add_le_add_left (Nat.sub_le c 1) m
          simpa using hNext.mono hMono
      · cases fuel with
        | zero =>
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
              (pure (ws.cAOut.defaultVal, snap) >>= _)) _ m at hK
          change IsQueryBoundP (simulateQ (restrictHonest H)
              (pure (ws.cAOut.defaultVal, snap) >>= _)) _ _
          simp only [pure_bind] at hK ⊢
          exact (hFin ws.cAOut.defaultVal snap m hK).mono (Nat.le_add_right _ _)
        | succ fuel' =>
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
              ((evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq) >>=
                fun p => runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
                  (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                  (simulateQ (simMPrimAdv ℓ Pt MP G) (mx (ws.game.decR gq p.1))) fuel' p.2) >>=
                fun p₁ => evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                  (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1))) _ m at hK
          change IsQueryBoundP (simulateQ (restrictHonest H)
              ((simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
                R.handleP (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)) >>=
                fun p => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP
                  (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                  (mx (ws.game.decR gq p.1)) fuel' p.2) >>=
                fun p₁ => simulateQ (embedChalHndl ℓ Pt C)
                  (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
                    (ws.cAOut.encode p₁.1)) >>= fun p => pure (ws.cOut.decodeOut p.1)))
              _ _
          rw [bind_assoc] at hK ⊢
          rw [simulateQ_bind]
          exact isQueryBoundP_embedChalHndl_bind (c := if chargePrim then c else 0) P_W _ _ _ hK
            (fun p m' hM' => ih (ws.game.decR gq p.1) fuel' m' c p.2 (by simpa using hQ.2 _) hM')
  unfold mprimEval1Hndl; unfold OracleRAMTransducer.evalKernel at hKer
  rw [simulateQ_bind]
  exact isQueryBoundP_embedChalHndl_bind (c := if chargePrim then cAdvK else 0) P_W _ _ _ hKer
    (fun p₀ m' hM' => hLoop oa qFuel m' cAdvK p₀.2 hMP hM')

private theorem isQueryBoundP_ramStepWithin_one_l1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (c : RAMCfg r) (pred : ι → Bool) :
    IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c)
      (fun t => liftPred pred t = true) 1 := by
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | ins
  · simp
  · dsimp only; split_ifs with hPre
    · rw [show (1 : ℕ) = 1 + 0 from rfl]
      refine isQueryBoundP_bind_add_l1 ?_
        (fun st => by cases st <;> (dsimp only; try split_ifs) <;> simp)
      unfold ramStep; simp only [hp]
      cases ins with
      | rand _ _ =>
        change IsQueryBoundP (liftM ((unifSpec + W).query (.inl _)) >>= _) _ 1
        rw [isQueryBoundP_query_bind_iff]; simp [liftPred]
      | query ptr len _ _ =>
        dsimp only; split_ifs
        · rcases BitCodec.decode (α := W.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qr
          · simp
          · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr qr.1)) >>= _) _ 1
            rw [isQueryBoundP_query_bind_iff]
            exact ⟨Or.inr (by decide), fun _ => by split_ifs <;> simp⟩
        · simp
      | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
      | halt _ _ => dsimp only; split_ifs <;> simp
      | _ => simp
    · simp

private theorem isQueryBoundP_ramRunWithin_fuel_l1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (pred : ι → Bool) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
        (fun t => liftPred pred t = true) fuel
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
    simp only [ramRunWithin]; rw [show fuel + 1 = 1 + fuel from Nat.add_comm fuel 1]
    refine isQueryBoundP_bind_add_l1 (isQueryBoundP_ramStepWithin_one_l1 w maxTime p c pred)
      fun st => ?_
    cases st with
    | next c' => exact isQueryBoundP_ramRunWithin_fuel_l1 w maxTime p pred fuel c'
    | _ => simp

private theorem isQueryBoundP_evalRAMPhase_fuel_l1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w fuel : ℕ) (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool)
    (pred : ι → Bool) :
    IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs)
      (fun t => liftPred pred t = true) fuel := by
  unfold evalRAMPhase ramRunPhase; rw [← Nat.add_zero fuel]
  refine isQueryBoundP_bind_add_l1 ?_ (fun o => by cases o <;> simp)
  cases ramLoad w snap bs with
  | none => simp
  | some c₀ => exact isQueryBoundP_ramRunWithin_fuel_l1 w fuel p pred fuel c₀

private theorem isQueryBoundP_runRAMHandleLoop_unif_l1 {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {aOut : Type}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w tStep : ℕ) (handleP : RAMProgram r) (tStepFn : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (hStepLe : ∀ gq : G.Domain, tStepFn gq ≤ tStep) (pred : ιW → Bool) :
    ∀ {oa : OracleComp (unifSpec + G) aOut} (fuel : ℕ) (snap : RAMSnapshot r),
      IsQueryBoundP
        (runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStepFn game cAOut oa fuel snap)
        (fun t => liftPred pred t = true) (fuel * tStep) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind q _ ih =>
    intro fuel snap; rcases q with u | gq
    · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
      exact fun v => ih v fuel snap
    · cases fuel with
      | zero => exact isQueryBoundP_pure _ _ _
      | succ fuel' =>
        rw [show (fuel' + 1) * tStep = tStep + fuel' * tStep by rw [Nat.succ_mul, Nat.add_comm]]
        change IsQueryBoundP
          (evalRAMPhase (spec := W) w RAMMacros.none handleP (tStepFn gq) snap (game.encQ gq) >>= _)
          (fun t => liftPred pred t = true) _
        exact isQueryBoundP_bind_add_l1
          ((isQueryBoundP_evalRAMPhase_fuel_l1 w (tStepFn gq) handleP snap (game.encQ gq) pred).mono
            (hStepLe gq))
          fun p => ih (game.decR gq p.1) fuel' p.2

private theorem isQueryBoundP_runRAMHandleLoop_split2_l1 {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {aOut : Type}
    [BitCodec G.Domain] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w n : ℕ) (handleP : RAMProgram r) (tStepFn : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (kindOf : G.Domain → Fin 2) (hKindEq : ∀ gq, game.kind gq = (kindOf gq).val)
    (stepMax : Fin 2 → ℕ)
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n →
      tStepFn gq ≤ stepMax (kindOf gq))
    (pred : ιW → Bool) :
    ∀ {oa : OracleComp (unifSpec + G) aOut} (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r),
      AllGameQueriesFit n oa →
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind game k.val q = true) (rem k)) →
      IsQueryBoundP
        (runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStepFn game cAOut oa fuel snap)
        (fun t => liftPred pred t = true) (rem 0 * stepMax 0 + rem 1 * stepMax 1) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind q _ ih =>
    intro fuel rem snap hFit hKB; rcases q with u | gq
    · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
      exact fun v => ih v fuel rem snap (hFit v) fun k => by
        have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 v
        simp only [isGameKind, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
    · cases fuel with
      | zero => exact isQueryBoundP_pure _ _ _
      | succ fuel' =>
        let k₀ := kindOf gq
        have hPos : 0 < rem k₀ := by
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k₀)).1 with hNot | hGt
          · simp [isGameKind, hKindEq, k₀] at hNot
          · exact hGt
        let rem' := Function.update rem k₀ (rem k₀ - 1)
        have hSumEq : rem 0 * stepMax 0 + rem 1 * stepMax 1 =
            stepMax k₀ + (rem' 0 * stepMax 0 + rem' 1 * stepMax 1) := by
          have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
          rcases hk01 with hk | hk
          · rw [hk] at hPos ⊢
            simp only [rem', hk, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            have h1 : rem 0 = (rem 0 - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
            omega
          · rw [hk] at hPos ⊢
            simp only [rem', hk, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            have h1 : rem 1 = (rem 1 - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
            omega
        rw [hSumEq]
        change IsQueryBoundP
          (evalRAMPhase (spec := W) w RAMMacros.none handleP (tStepFn gq) snap (game.encQ gq) >>= _) _ _
        refine isQueryBoundP_bind_add_l1
          ((isQueryBoundP_evalRAMPhase_fuel_l1 w (tStepFn gq) handleP snap (game.encQ gq) pred).mono
            (hStepFuel gq hFit.1))
          fun p => ih (game.decR gq p.1) fuel' rem' p.2 (hFit.2 _) fun k => ?_
        have hSub := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 (game.decR gq p.1)
        rwa [show (if isGameKind game k.val (.inr gq) = true then rem k - 1 else rem k) = rem' k by
          by_cases hkk : k = k₀
          · subst hkk; simp [isGameKind, hKindEq, rem', k₀]
          · have hne : (kindOf gq).val ≠ k.val := fun hv => hkk (Fin.ext hv.symm)
            simp [isGameKind, hKindEq, rem', Function.update_of_ne hkk, hne]] at hSub

private theorem isQueryBoundP_restrictAnsAt_of_l1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (pred : W.Domain → Bool) {α : Type}
    (X : OracleComp (unifSpec + W) α) {m : ℕ}
    (h : IsQueryBoundP X (fun q => liftPred pred q = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) X)
      (fun q => liftChalPred (W := specAnsAt W ansW) pred q = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with u | wq
    · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [liftChalPred]), fun v => ?_⟩
      have h2 := h.2 v
      rw [show (if liftPred pred (.inl u) = true then m - 1 else m) = m from rfl] at h2
      rw [show (if liftChalPred (W := specAnsAt W ansW) pred (.inl u) = true then m - 1 else m) = m from rfl]
      exact ih v h2
    · dsimp only [restrictAnsAt]; rw [bind_map_left]
      cases hp : pred wq
      · refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [liftChalPred, hp]), fun a => ?_⟩
        have h2 := h.2 a.1
        rw [show (if liftPred pred (.inr wq) = true then m - 1 else m) = m by simp [liftPred, hp]] at h2
        rw [show (if liftChalPred (W := specAnsAt W ansW) pred (.inr wq) = true then m - 1 else m) = m
          by simp [liftChalPred, hp]]
        exact ih a.1 h2
      · have hm : 0 < m := h.1.resolve_left (by simp [liftPred, hp])
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr hm, fun a => ?_⟩
        have h2 := h.2 a.1
        rw [show (if liftPred pred (.inr wq) = true then m - 1 else m) = m - 1 by simp [liftPred, hp]] at h2
        rw [show (if liftChalPred (W := specAnsAt W ansW) pred (.inr wq) = true then m - 1 else m) = m - 1
          by simp [liftChalPred, hp]]
        exact ih a.1 h2

private theorem isQueryBoundP_evalKernel_min_fuel_l1 {ιC ιT : Type} {C : OracleSpec ιC}
    {T : OracleSpec ιT} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In : Type} {S : Setup} {b : QueryBudget} {w n_ki T_unif T_split : ℕ}
    (ansC : C.Domain → ℕ) (pred : (primSpec + C).Domain → Bool)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Bool)
    (hGameEq : ws.game = keyIndGame S)
    (R : OracleRAMTransducer)
    (hTimeU : R.tInit + b.q_total * R.tStep + R.tFin ≤ T_unif)
    (htStepKLen : R.tStepK.length = 2)
    (hKindSum : R.tInit +
      (keyIndKindCounts b 0 * (R.tStepK.getD 0 0 + ramKindIO w n_ki) +
       keyIndKindCounts b 1 * (R.tStepK.getD 1 0 + ramKindIO w n_ki)) + R.tFin ≤ T_split)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n_ki oa)
    (x : In) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        pred q = true)
      (min T_unif T_split) := by
  refine isQueryBoundP_restrictAnsAt_of_l1 (ansBudgetSum primAnsBudget ansC) pred _ ?_
  unfold OracleRAMTransducer.evalKernel
  by_cases hU : T_unif ≤ T_split
  · rw [min_eq_left hU]
    have hStepU : ∀ kq : KeyIndQuery S, stepFuel w R.tStep R.tStepK ws.game kq ≤ R.tStep := by
      intro kq; unfold stepFuel
      rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
    refine (isQueryBoundP_bind_add_l1
      (isQueryBoundP_evalRAMPhase_fuel_l1 w R.tInit R.initP (RAMSnapshot.empty R.r) (ws.cIn.encode x) pred)
      fun p₀ => isQueryBoundP_bind_add_l1
        (isQueryBoundP_runRAMHandleLoop_unif_l1 (W := primSpec + C) w R.tStep R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut hStepU pred b.q_total p₀.2)
        fun p₁ => isQueryBoundP_bind_add_l1
          (isQueryBoundP_evalRAMPhase_fuel_l1 w R.tFin R.finishP p₁.2 (ws.cAOut.encode p₁.1) pred)
          fun _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · rw [min_eq_right (le_of_not_ge hU)]
    let sk : Fin 2 → ℕ := fun k => R.tStepK.getD k.val 0 + ramKindIO w n_ki
    have hStepS : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
        stepFuel w R.tStep R.tStepK ws.game kq ≤ sk (keyIndQueryKind kq) := by
      intro kq hLen; dsimp only [sk]; unfold stepFuel
      rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
      · rw [hKeq] at htStepKLen; simp at htStepKLen
      · refine le_trans (Nat.min_le_right _ _) ?_
        have hKVal : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
        have hLtLen : (keyIndQueryKind kq).val < (hd :: tl).length := by
          rw [← hKeq, htStepKLen]; exact (keyIndQueryKind kq).isLt
        have hGetD : (hd :: tl).getD (ws.game.kind kq) R.tStep =
            (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
          simp [List.getD, hKVal, List.getElem?_eq_getElem hLtLen]
        have hMulLe : MainSecurity.runnerIOK * ((ws.game.encQ kq).length / w + 1) ≤ ramKindIO w n_ki := by
          unfold ramKindIO; rw [hGameEq]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
        rw [hGetD]; exact Nat.add_le_add_left hMulLe _
    refine (isQueryBoundP_bind_add_l1
      (isQueryBoundP_evalRAMPhase_fuel_l1 w R.tInit R.initP (RAMSnapshot.empty R.r) (ws.cIn.encode x) pred)
      fun p₀ => isQueryBoundP_bind_add_l1
        (isQueryBoundP_runRAMHandleLoop_split2_l1 (W := primSpec + C) w n_ki R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut keyIndQueryKind
          (fun _ => by rw [hGameEq]; rfl) sk hStepS pred b.q_total (keyIndKindCounts b) p₀.2
          hAdvBnd.2.2 hAdvBnd.2.1)
        fun p₁ => isQueryBoundP_bind_add_l1
          (isQueryBoundP_evalRAMPhase_fuel_l1 w R.tFin R.finishP p₁.2 (ws.cAOut.encode p₁.1) pred)
          fun _ => isQueryBoundP_pure _ _ 0).mono (by dsimp only [sk, Fin.val_zero, Fin.val_one] at *; omega)

private theorem support_embedChalHndl_restrictHonest_l1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    {α : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (simulateQ (embedChalHndl ℓ Pt C) Z))) :
    x ∈ supportHonest honestChal Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp [supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    dsimp only [supportHonest]; rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | (pq | cq)
    · exact (mem_support_bind_iff ..).2
        ⟨v, by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest], ih v hxv⟩
    · dsimp only [embedChalHndl] at hv; rw [simulateQ_spec_query] at hv
      dsimp only [restrictHonest] at hv; rw [support_map, Set.mem_image] at hv
      obtain ⟨⟨a, hHon⟩, -, rfl⟩ := hv
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]
      exact ⟨⟨a, hPrimHon pq a hHon.1⟩, by simp, ih a hxv⟩
    · dsimp only [embedChalHndl] at hv; rw [simulateQ_spec_query] at hv
      dsimp only [restrictHonest] at hv; rw [support_map, Set.mem_image] at hv
      obtain ⟨⟨a, hHon⟩, -, rfl⟩ := hv
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]
      exact ⟨⟨a, hHon.1⟩, by simp, ih a hxv⟩

end NarrowAndQB

/-! ## §2. Adversary Loop Halting & Honest Observational Equivalence -/

section AdvLoop

private theorem advStep_det_preserves_hmInv {r_B w bankSize Q_L : ℕ}
    {c_B' : RAMCfg r_B} {c_L c_L' : HMCfg r_B}
    (hFitB' : RAMDataFits w c_B'.data)
    (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hFr : ∀ rg : HMReg r_B, (∀ j : Fin r_B, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem4 : ∀ a < 4 * bankSz w, c_L'.data.mem a = c_B'.data.mem a)
    (hMemHi : ∀ a, 4 * bankSz w ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hq : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (4 * bankSz w)) :
    HMGlobalInv w bankSize Q_L c_L' :=
  { hZ := (hFr _ hm_ne_emb).trans hInv.hZ
    hO := (hFr _ hm_ne_emb).trans hInv.hO
    hW := (hFr _ hm_ne_emb).trans hInv.hW
    hBank := (hFr _ hm_ne_emb).trans hInv.hBank
    hBankSz := (hFr _ hm_ne_emb).trans hInv.hBankSz
    hMemFit := fun a ha => by
      by_cases h4 : a < 4 * bankSz w
      · rw [hMem4 a h4]; exact hFitB'.2 a
      · rw [hMemHi a (by omega)]; exact hInv.hMemFit a ha
    hTouched := fun a ha => by
      rcases Finset.mem_union.1 (hTc ha) with h0 | h4
      · exact hInv.hTouched a h0
      · rw [Finset.mem_Ico] at h4; omega
    hCap0Fit := by rw [hFr _ hm_ne_emb]; exact hInv.hCap0Fit
    hCap1Fit := by rw [hFr _ hm_ne_emb]; exact hInv.hCap1Fit
    hCap2Fit := by rw [hFr _ hm_ne_emb]; exact hInv.hCap2Fit
    hFuelFit := by rw [hFr _ hm_ne_emb]; exact hInv.hFuelFit
    hRem0Fit := by rw [hFr _ hm_ne_emb]; exact hInv.hRem0Fit
    hRem1Fit := by rw [hFr _ hm_ne_emb]; exact hInv.hRem1Fit
    hQSum := by
      rw [hq, hFr _ hm_ne_emb, hFr _ hm_ne_emb, hFr _ hm_ne_emb]; exact hInv.hQSum }

private theorem decode_mprim_sum_pair_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') =
      BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q') := rfl

private theorem qBufOK_keyInd_extract {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {w n_ki rawLen : ℕ} {mem : ℕ → ℕ} {ptr : ℕ} {kq : KeyIndQuery S} {rem : List Bool}
    (hw0 : 0 < w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w mem ptr rawLen) = some (.inr kq, rem))
    (hOK : match unpackWords w mem ptr rawLen with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq' : KeyIndQuery S,
          unpackWords w mem ptr rawLen = true :: BitCodec.encode kq') :
    rawLen = (BitCodec.encode kq).length + 1 ∧
      (BitCodec.encode kq).length ≤ n_ki ∧
      unpackWords w mem ptr rawLen = true :: BitCodec.encode kq := by
  have hLen := unpackWords_length hw0 mem ptr rawLen
  cases hU : unpackWords w mem ptr rawLen with
  | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
  | cons b tl =>
    cases b
    · rw [hU] at hDec; simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨_, _, hEq⟩ := hDec; cases hEq
    · rw [hU] at hOK hDec hLen
      obtain ⟨hRL, kq', hEq⟩ := hOK
      rw [hEq] at hDec hLen
      change Option.map (fun p : KeyIndQuery S × List Bool => (Sum.inr p.1, p.2))
        (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq')) = some (.inr kq, rem) at hDec
      rw [← List.append_nil (BitCodec.encode kq'), lawful_keyIndQuery S kq' []] at hDec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
      obtain ⟨hEqK, _⟩ := hDec
      subst hEqK
      simp only [List.length_cons] at hLen
      exact ⟨by omega, by omega, hEq⟩

private theorem ico_hi_le_of_pos {a len B : ℕ} (hPos : 1 ≤ len)
    (h : ∀ x ∈ Finset.Ico a (a + len), x < B) : a + len ≤ B := by
  have hLast := h (a + len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  omega

private theorem bool_decode_eq_some_iff {bs : List Bool} {y : Bool} {rem : List Bool} :
    BitCodec.decode (α := Bool) bs = some (y, rem) ↔ bs = y :: rem := by
  cases bs with
  | nil => simp [BitCodec.decode]
  | cons b tl => simp [BitCodec.decode]

private theorem hmDispatchRet_adv_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (c : HMCfg r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = 32 →
    c.data.regs regZero = 0 →
    c.data.regs regRCaller = 0 →
    c.time + 3 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.advDispPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 3 ∧
      c'.data.regs regSrcB = c.data.regs regOutLen ∧
      ∀ rg : HMReg r_B, rg ≠ regSrcB → c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hZ hRC hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hP32 : p[32]? = some (.branch (.eq regRCaller regZero) L.advMPrimRetPC) :=
    hParts.2.2.1 0 (by simp [HndlLink1MPrimProg.hmDispatchRet])
  have hPM : ProgAt p L.advMPrimRetPC ([.copy regSrcB regOutLen] ++ [.jump L.advDispPC]) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let c1 : HMCfg r_B := ⟨L.advMPrimRetPC, c.data, c.time + 1, c.queries, c.touched⟩
  have e1 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c1 := by
    simpa [c1, hpc] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) c
      (hpc ▸ hP32) (by rw [hRC, hZ]) (by omega)
  have e2 := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := [.copy regSrcB regOutLen]) (c := c1) hPM rfl trivial (by dsimp [c1]; omega)
  refine ⟨⟨L.advDispPC, _, c1.time + 2, c.queries, c.touched⟩, e1.trans e2, rfl, rfl, rfl, rfl, rfl,
    by simp [c1, straightData, RAMData.set],
    fun rg hrg => by simp [c1, straightData, RAMData.set, Function.update_of_ne hrg]⟩

private theorem hmInitExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (c : HMCfg r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.initExitPC →
    c.data.regs regOne = 1 →
    c.time + 2 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.advBasePC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 2 ∧
      c'.data.regs regKiSavePh = 1 ∧
      ∀ rg : HMReg r_B, rg ≠ regKiSavePh → c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hO hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hPI : ProgAt p L.initExitPC ([.copy regKiSavePh regOne] ++ [.jump L.advBasePC]) :=
    hParts.2.2.2.2.2.2.2.2.1
  have e := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := [.copy regKiSavePh regOne]) (c := c) hPI hpc trivial (by omega)
  refine ⟨⟨L.advBasePC, _, c.time + 2, c.queries, c.touched⟩, e, rfl, rfl, rfl, rfl, rfl,
    by simp [straightData, RAMData.set, hO],
    fun rg hrg => by simp [straightData, RAMData.set, Function.update_of_ne hrg]⟩

private theorem hmFinExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (outBits : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.finExitPC →
    HMGlobalInv w bankSize Q_L c →
    hmBankBase w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hmBankBase w + bankSize →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = outBits →
    c.time + 1 + bankSize ≤ maxTime →
    ∃ c_end : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c = pure (some (outBits, c_end)) ∧
      c_end.time ≤ c.time + 1 + bankSize ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) := by
  intro L p hpc hInv hPLo hPHi hUnp hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hP : p[L.finExitPC]? = some (.halt regAPtr regALen) := hParts.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by simp)
  have hBkLt := G.hBankLt; have hBP := G.bankPos
  have hWFLt : wordsFor w (c.data.regs regALen) ≤ bankSize := by omega
  have hFitEnd : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) :=
    G.fits_of_lt8 (by unfold hmBankBase at hPHi; omega)
  let c_end : HMCfg r_B := ⟨c.pc, c.data, c.time + 1 + wordsFor w (c.data.regs regALen),
    c.queries, c.touched ∪ Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen))⟩
  have eH : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c = pure (some (outBits, c_end)) := by
    refine ramExec_det_halt (hpc ▸ hP) (by dsimp [ramInstrPreCost]; omega) ?_ (by dsimp [c_end]; omega)
    unfold ramStep; rw [show p[c.pc]? = some (.halt regAPtr regALen) from hpc ▸ hP]
    simp only [hFitEnd, ↓reduceIte, hUnp]; rfl
  refine ⟨c_end, eH, by dsimp [c_end]; omega, rfl, fun a ha => ?_⟩
  rcases Finset.mem_union.1 ha with ha0 | haI
  · exact hInv.hTouched a ha0
  · rw [Finset.mem_Ico] at haI; unfold hmBankBase at hPHi; omega

private theorem ramStepWithin_query_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {gq : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T)
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (gq, rem))
    (a : spec.Range gq) (hSh : ShortAnsAt spec ansB gq a)
    (hFitP : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q')).length)
    (hFitOut : Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length))
    (hTime : c.time + 1 + wordsFor w (c.data.regs len) +
      (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length ≤ T) :
    let bBits := BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q')
    let c' : RAMCfg r :=
      { pc := c.pc + 1
        data := ⟨Function.update c.data.regs outLen bBits.length,
          writeWords c.data.mem (c.data.regs outR) (packBits w bBits)⟩
        time := c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bBits).length
        queries := c.queries + 1
        touched := c.touched ∪
          Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
          Finset.Ico (c.data.regs outR) (c.data.regs outR + (packBits w bBits).length) }
    RAMStep.next c' ∈ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  intro bBits c'
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hPreT, ↓reduceIte, hFitQ, hDec, bind_assoc,
    supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  refine ⟨a, ?_, ?_⟩
  · change a ∈ support (simulateQ (restrictAnsAt ansB)
      (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr gq))))
    rw [simulateQ_spec_query]; simp only [restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨a, hSh⟩, by simp, rfl⟩
  · simp only [hFitP, hFitOut, and_self, ↓reduceIte, simulateQ_pure,
      support_pure, Set.mem_singleton_iff, exists_eq_left]
    simp only [hTime, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    rfl

private theorem hmInv_pres_q {r_B w bankSize Q_L : ℕ} {c_L c_q : HMCfg r_B}
    (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hMemQ : c_q.data.mem = c_L.data.mem) (hqQ : c_q.queries = c_L.queries)
    (hTcQ : c_q.touched = c_L.touched)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg) :
    HMGlobalInv w bankSize Q_L c_q :=
  { hZ := (hFrQ _ hm_nm).trans hInv.hZ
    hO := (hFrQ _ hm_nm).trans hInv.hO
    hW := (hFrQ _ hm_nm).trans hInv.hW
    hBank := (hFrQ _ hm_nm).trans hInv.hBank
    hBankSz := (hFrQ _ hm_nm).trans hInv.hBankSz
    hMemFit := hMemQ ▸ hInv.hMemFit
    hTouched := hTcQ ▸ hInv.hTouched
    hCap0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap0Fit
    hCap1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap1Fit
    hCap2Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap2Fit
    hFuelFit := by rw [hFrQ _ hm_nm]; exact hInv.hFuelFit
    hRem0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem0Fit
    hRem1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem1Fit
    hQSum := by rw [hqQ, hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]; exact hInv.hQSum }

private theorem hmInv_pres_disp_adv {r_B w bankSize Q_L : ℕ} {outLen : Fin r_B}
    {c32 cDisp cNext : HMCfg r_B}
    (hInv32 : HMGlobalInv w bankSize Q_L c32)
    (hMemDisp : cDisp.data.mem = c32.data.mem) (hqDisp : cDisp.queries = c32.queries)
    (hTcDisp : cDisp.touched = c32.touched)
    (hFrDisp : ∀ rg : HMReg r_B, rg ≠ regSrcB → cDisp.data.regs rg = c32.data.regs rg)
    (hMemNext : cNext.data.mem = cDisp.data.mem) (hqNext : cNext.queries = cDisp.queries)
    (hTcNext : cNext.touched = cDisp.touched)
    (hFrNext : ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen →
      cNext.data.regs rg = cDisp.data.regs rg) :
    HMGlobalInv w bankSize Q_L cNext := by
  have hEq : ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ embA1 outLen →
      cNext.data.regs rg = c32.data.regs rg :=
    fun rg h1 h2 h3 => (hFrNext rg h1 h3).trans (hFrDisp rg h2)
  exact
    { hZ := (hEq _ hm_ne hm_ne hm_ne).trans hInv32.hZ
      hO := (hEq _ hm_ne hm_ne hm_ne).trans hInv32.hO
      hW := (hEq _ hm_ne hm_ne hm_ne).trans hInv32.hW
      hBank := (hEq _ hm_ne hm_ne hm_ne).trans hInv32.hBank
      hBankSz := (hEq _ hm_ne hm_ne hm_ne).trans hInv32.hBankSz
      hMemFit := hMemNext ▸ hMemDisp ▸ hInv32.hMemFit
      hTouched := hTcNext ▸ hTcDisp ▸ hInv32.hTouched
      hCap0Fit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hCap0Fit
      hCap1Fit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hCap1Fit
      hCap2Fit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hCap2Fit
      hFuelFit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hFuelFit
      hRem0Fit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hRem0Fit
      hRem1Fit := by rw [hEq _ hm_ne hm_ne hm_ne]; exact hInv32.hRem1Fit
      hQSum := by
        rw [hqNext, hqDisp, hEq _ hm_ne hm_ne hm_ne, hEq _ hm_ne hm_ne hm_ne,
          hEq _ hm_ne hm_ne hm_ne]
        exact hInv32.hQSum }

private theorem hmInv_pres_next {r_B w bankSize Q_L : ℕ} {outLen : Fin r_B}
    {cDisp cNext : HMCfg r_B}
    (hInvDisp : HMGlobalInv w bankSize Q_L cDisp)
    (hMemNext : cNext.data.mem = cDisp.data.mem) (hqNext : cNext.queries = cDisp.queries)
    (hTcNext : cNext.touched = cDisp.touched)
    (hFrNext : ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen →
      cNext.data.regs rg = cDisp.data.regs rg) :
    HMGlobalInv w bankSize Q_L cNext :=
  { hZ := (hFrNext _ hm_ne hm_ne).trans hInvDisp.hZ
    hO := (hFrNext _ hm_ne hm_ne).trans hInvDisp.hO
    hW := (hFrNext _ hm_ne hm_ne).trans hInvDisp.hW
    hBank := (hFrNext _ hm_ne hm_ne).trans hInvDisp.hBank
    hBankSz := (hFrNext _ hm_ne hm_ne).trans hInvDisp.hBankSz
    hMemFit := hMemNext ▸ hInvDisp.hMemFit
    hTouched := hTcNext ▸ hInvDisp.hTouched
    hCap0Fit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hCap0Fit
    hCap1Fit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hCap1Fit
    hCap2Fit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hCap2Fit
    hFuelFit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hFuelFit
    hRem0Fit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hRem0Fit
    hRem1Fit := by rw [hFrNext _ hm_ne hm_ne]; exact hInvDisp.hRem1Fit
    hQSum := by
      rw [hqNext, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne]
      exact hInvDisp.hQSum }

private theorem advLoop_halts_halt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntF : (advQuerySitesAux 0 R.finishP).length ≤ 256)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B, c_end.queries ≤ Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) → P_final (some ([false], c_end)))
    (hDone : ∀ (out : List Bool) (c_end : HMCfg r_B), c_end.queries ≤ Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) →
      (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) → P_final (some (out, c_end)))
    (c_B : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len : Fin r_B) (outBits : List Bool)
    (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hStg : c_L.data.regs regStage = hmStageBase w)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hUnpEq : unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) = outBits)
    (hPtr4 : ∀ x ∈ Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)),
      x < 4 * bankSz w)
    (hPost : ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
    (hExec : c_L.time + 4 ≤ maxTime → ∃ c_h : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_L =
      ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_h ∧
      c_h.pc = (({} : HndlMPrim1Layout r_B w bankSize R hr₀ p_B)).advHHandlerPC ∧
      c_h.data.mem = c_L.data.mem ∧ c_h.queries = c_L.queries ∧ c_h.touched = c_L.touched ∧
      c_h.time ≤ c_L.time + 4 ∧
      c_h.data.regs regAPtr = c_B.data.regs ptr ∧ c_h.data.regs regALen = c_B.data.regs len ∧
      ∀ rg ∉ [regAPtr, regALen], c_h.data.regs rg = c_L.data.regs rg) :
    ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
      (ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_L),
      P_final res := by
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  obtain ⟨bVal, rem, hDecB⟩ := hPost
  have hOutCons : outBits = bVal :: rem := bool_decode_eq_some_iff.1 hDecB
  have hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len) := by
    have h1 : 1 ≤ c_B.data.regs len := by
      have := congrArg List.length hUnpEq; rw [unpackWords_length hw0, hOutCons] at this; simp at this; omega
    rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]
    exact Nat.succ_pos _
  have hPtrLt4 : c_B.data.regs ptr < 4 * bankSz w :=
    hPtr4 (c_B.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  obtain ⟨c_h, eH, hpcH, hMemH, hqH, hTcH, htH, hPtrH, hLenH, hFrH⟩ := hExec (by omega)
  have hInvH : HMGlobalInv w bankSize Q_L c_h :=
    { hZ := (hFrH _ hm_nm).trans hInv.hZ
      hO := (hFrH _ hm_nm).trans hInv.hO
      hW := (hFrH _ hm_nm).trans hInv.hW
      hBank := (hFrH _ hm_nm).trans hInv.hBank
      hBankSz := (hFrH _ hm_nm).trans hInv.hBankSz
      hMemFit := hMemH ▸ hInv.hMemFit
      hTouched := hTcH ▸ hInv.hTouched
      hCap0Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hFrH _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hFrH _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hFrH _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [hqH, hFrH _ hm_nm, hFrH _ hm_nm, hFrH _ hm_nm]; exact hInv.hQSum }
  obtain ⟨c_f, eF, hpcF, hInvF, hPhF, hMemBkF, hqF, htF, hFrF⟩ :=
    hmAdvHHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_h bVal rem hpcH hInvH
      (hPtrH ▸ hPtrLt4) (by rw [hMemH, hPtrH, hLenH, hUnpEq, hOutCons]) (by omega)
  rw [eH, eF]
  have hLoadF : ∃ cR₀ : RAMCfg R.r, ramLoad w snap (BitCodec.encode bVal) = some cR₀ := by
    unfold ramLoad; dsimp only
    have hFit1 : Fits w 1 := G.fits_of_lt8 (by omega)
    have hFit2 : Fits w ((packBits w (BitCodec.encode bVal)).length + 1) :=
      G.fits_of_lt8 (by rw [packBits_length hw0, encode_bool_len]; have := wordsFor_le_self w 1; omega)
    rw [encode_bool_len]; simp [hFit1, hFit2]
  obtain ⟨cR₀, hLoadR⟩ := hLoadF
  have hHaltsF : ramRunHaltsAt (primSpec + C) w R.finishP R.tFin qFin bankSize
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
      (fun out σ => (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) ∧
        ∀ a ∈ σ.touched, a < bankSize) R.tFin cR₀ := by
    refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR
      (fun _ _ hp => hp.2) fun o ho => ?_)
    obtain ⟨out, c', rfl, ht', hq', hT', hDecOut⟩ := hFinH _ _ snap bVal hInvL o ho
    exact ⟨out, c', rfl, ht', hq', hDecOut, hT'⟩
  have hFitR0 : RAMDataFits w cR₀.data := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    refine ⟨hFitS.1, fun a => ?_⟩
    dsimp only
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode bVal)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
      rcases a with _ | a'
      · simp only [Nat.zero_sub, List.getElem_cons_zero, encode_bool_len]
        exact G.fits_of_lt8 (by omega)
      · exact packBits_mem_lt _ (List.getElem_mem _)
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hFitS.2 a
  have hMemR0 : ∀ a < bankSize, c_f.data.mem (hmBankBase w + a) = cR₀.data.mem a := fun a ha => by
    rw [hMemBkF a ha]
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    dsimp only
    rw [encode_bool_len]
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode bVal)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega),
        writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega)),
        writeWords_out _ 0 _ a (Or.inr (by simp; omega)), hMemH]
      exact hMemR a ha
  have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR
  have hqR0 : cR₀.queries = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  have hpcR0 : cR₀.pc = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  refine hmRPhase_halts (R := R) (T₀ := R.tFin) (Q₀ := qFin) (maxTime := maxTime)
    G (2 : Fin 3) hQCntF _ P_final hAbort R.tFin cR₀ c_f hHaltsF hFitR0
    (by rw [hpcF, hpcR0]; rfl) hInvF ((hFrF _ hm_nm).trans ((hFrH _ hm_nm).trans hStg)) hPhF
    (fun i => by
      have hR := (hFrF _ (by have := i.isLt; exact hm_nm)).trans
        ((hFrH _ (by have := i.isLt; exact hm_nm)).trans (hRegsR i))
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; exact hR)
    hMemR0 (by rw [htR0, hqR0]; omega) ?_
  intro out_F _ c_ex ⟨hDecOut, _⟩ _ hpcEx hInvEx _ _ hPLo hPHi hUnpEx _ _ _ _ htEx
  obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd⟩ :=
    hmFinExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_ex out_F hpcEx hInvEx hPLo hPHi hUnpEx
      (by rw [htR0, hqR0] at htEx; omega)
  rw [eEnd]
  intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
  exact hDone out_F c_end (hqEnd ▸ by have := hInvEx.hQSum; omega) hTcEnd hDecOut

private def AdvHaltsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget}
    {r_B w bankSize inWords n_ki Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} (ansC : C.Domain → ℕ)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (qKind : Fin 2 → ℕ) (qFin : ℕ) (stepMax : Fin 2 → ℕ) (useUnif : Bool)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (fuel : ℕ) (c_B : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r) : Prop :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  let maxAns := hndlKeyIndAnsBound S b 0
  let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  let ansB := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)
  let ansOut := ansBudgetSum (mprimAnsBudget ℓ) ansC
  let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
    match bs with
    | false :: _ => True
    | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq
  let remR (f r0 r1 : ℕ) : ℕ :=
    if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
    else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
  ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B ansB
    (fun s => ∀ a ∈ s, a < 4 * bankSz w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B →
  MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B →
  RAMDataFits w c_B.data →
  RAMDataFits w snap.data →
  Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
  c_L.pc = L.advBasePC + c_B.pc →
  HMGlobalInv w bankSize Q_L c_L →
  c_L.data.regs regStage = hmStageBase w →
  c_L.data.regs regKiSavePh = 1 →
  (∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j) →
  (∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a) →
  (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i) →
  (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a) →
  c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
    c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) +
    remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
    (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime →
  ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) ansOut
    (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L), P_final res

private theorem advLoop_halts_mprim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget}
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B, c_end.queries ≤ Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) → P_final (some ([false], c_end)))
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvHaltsAt (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) (b := b) (r_B := r_B) (w := w)
        (bankSize := bankSize) (inWords := inWords)
        (n_ki := n_ki) (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC qKind qFin stepMax useUnif Inv_loop P_final fuel c_B c_L snap)
    (c_B : RAMCfg r_B) (c_L c_q : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + (1 + wordsFor w (c_B.data.regs len)) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inl mpq, rem))
    (hAns : ∀ (a : (MPrimGA ℓ Pt).Range mpq),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inl mpq) a →
      let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data) (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = 1)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hpcQ : c_q.pc = (({} : HndlMPrim1Layout r_B w bankSize R hr₀ p_B)).advQHandlerPC)
    (hInvQ : HMGlobalInv w bankSize Q_L c_q)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (htQ : c_q.time ≤ c_L.time + 6)
    (hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w)
    (hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) :
    ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
      (ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_q),
      P_final res := by
  have hParts := hndlMPrim1Prog_parts w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK
    qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hAbP := hParts.2.2.2.1; have hD3P := hParts.2.1
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  obtain ⟨c_d, eD, hpcD, hInvD, hT1D, hT2D, hSBD, hRCD, hMemD, _, htD, hFrD⟩ :=
    hmAdvQHandler_mprim_exec (C := C) (maxTime := maxTime) G c_q mpq rem hpcQ hInvQ (by rw [hPtrQ]; omega)
      (by rw [hUnpQ, ← hUnpB]; exact hDec) (by omega)
  rw [eD]
  have hDecC : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regSrcB)) =
      some (.inl mpq, rem) :=
    decode_sum_inl_transfer (by rw [hMemD, hT1D, hSBD, hUnpQ, ← hUnpB]; exact hDec)
  have hD3 := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hD3P c_d hpcD hInvD
    (by rw [hT1D, hSBD, hPtrQ, hLenQ]; omega) (by rw [hT1D, hPtrQ]; omega) hDecC
    (by rw [hSBD, hLenQ]; omega)
  dsimp only at hD3
  split_ifs at hD3 with hCapZ
  · obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hD3
    obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd, _⟩ :=
      hmAbort_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) G hAbP c_ab hpcAb hInvAb (by omega)
    rw [eAb, eEnd]
    intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
    exact hAbort c_end (hqEnd ▸ by have := hInvAb.hQSum; omega) hTcEnd
  · obtain ⟨cont, cNext, eDisp, hCont⟩ := hD3
    rw [eDisp]
    intro res hRes
    simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
    obtain ⟨a', ha', hResA⟩ := hRes
    simp only [restrictAnsAt, support_map, Set.mem_image] at ha'
    obtain ⟨⟨a, hShOut⟩, -, rfl⟩ := ha'
    have hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inl mpq) a :=
      (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2
        ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) C _ _ mpq a).1 hShOut)
    obtain ⟨hFitP, hFitOut, htNextB, hOut4, hH'⟩ := hAns a hShB
    dsimp only at htNextB
    have hPairEq := decode_mprim_sum_pair_eq (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) mpq a
    let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
    have hWFP : wordsFor w bBits.length = (packBits w bBits).length := (packBits_length hw0 bBits).symm
    have hOutHi4 : c_B.data.regs outR + (packBits w bBits).length ≤ 4 * bankSz w :=
      ico_hi_le_of_pos (by
        rw [← hWFP]
        have : 1 ≤ bBits.length := by dsimp only [bBits]; simp [BitCodec.encode]
        rw [show bBits.length = (bBits.length - 1) + 1 by omega, wordsFor_succ hw0]
        exact Nat.succ_pos _) hOut4
    obtain ⟨eCont, hpc32, hInv32, hMem32, hOL32, _, _, ht32, hFr32⟩ :=
      hCont a (by rw [hPairEq]; exact hFitP)
        (by rw [hT2D, hOutQ, hPairEq]; dsimp only [bBits] at hWFP hOutHi4; omega)
        (by rw [hSBD, hLenQ, hPairEq]; dsimp only [bBits] at hWFP; omega)
    obtain ⟨cDisp, eRet, hpcDisp, hMemDisp, hqDisp, hTcDisp, htDisp, hSBDisp, hFrDisp⟩ :=
      hmDispatchRet_adv_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) (cNext a) hpc32 hInv32.hZ
        ((hFr32 _ (by rcases mpq with _ | _ <;> exact hm_nm)).trans hRCD)
        (by rw [hSBD, hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP; omega)
    obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
      hmAdvDisp_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hk hSiteEq hFitsBQ cDisp hpcDisp
        ((hFrDisp _ hm_ne).trans ((hFr32 _ (by rcases mpq with _ | _ <;> exact hm_nm)).trans
          ((hFrD _ hm_nm).trans hRetQ)))
        (by rw [hSBD, hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP; omega)
    rw [eCont, eRet, eDispB] at hResA
    let c_B' : RAMCfg r_B :=
      { pc := c_B.pc + 1
        data := ⟨Function.update c_B.data.regs outLen bBits.length,
          writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
        time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
        queries := c_B.queries + 1
        touched := c_B.touched ∪
          Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
          Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
    have hStepNext : RAMStep.next c_B' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
        (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) :=
      ramStepWithin_query_mem_supportAnsAt hpB (by omega) hFitQ hDec a hShB hFitP hFitOut htNextB
    have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
        (fun rawLen bs => match bs with
          | false :: _ => True
          | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
        p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) fuel c_B' :=
      hC.2 (.next c_B') hStepNext
    have hFitB' : RAMDataFits w c_B'.data :=
      ⟨fun j => by
        by_cases hj : j = outLen
        · subst hj; dsimp only [c_B', bBits]; rw [Function.update_self]; exact hFitP
        · dsimp only [c_B']; rw [Function.update_of_ne hj]; exact hFitB.1 j,
       memFit_writeWords_packBits hFitB.2 _ _⟩
    have hFrAll : ∀ rg : HMReg r_B,
        rg ∉ [regTmp1, regTmp2, regTmp3, regSrcB, regRCaller, regCur, regOutLen,
          regAPtr, regALen, regAOut, regRetIdx, regCap0, regCap1] →
        rg ≠ embA1 outLen → cNextB.data.regs rg = c_L.data.regs rg := by
      intro rg hNm hNeOut
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNm
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hNm
      exact (hFrNext rg h1 hNeOut).trans ((hFrDisp rg h4).trans
        ((hFr32 rg (by rcases mpq with _ | _ <;> simp [h6, h3, h12, h13, h7])).trans
          ((hFrD rg (by simp [h1, h2, h3, h4, h5])).trans (hFrQ rg (by simp [h8, h9, h10, h11])))))
    have hInvNext : HMGlobalInv w bankSize Q_L cNextB :=
      hmInv_pres_disp_adv hInv32 hMemDisp hqDisp hTcDisp hFrDisp hMemNext hqNext hTcNext hFrNext
    have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel := hFrAll _ hm_nm hm_ne
    have hRem0Eq : cNextB.data.regs regKiRem0 = c_L.data.regs regKiRem0 := hFrAll _ hm_nm hm_ne
    have hRem1Eq : cNextB.data.regs regKiRem1 = c_L.data.regs regKiRem1 := hFrAll _ hm_nm hm_ne
    exact ih c_B' cNextB snap hH' hC' hFitB' hFitS
      (by rw [hFuelEq, hRem0Eq, hRem1Eq]; exact hInvL) hpcNext hInvNext
      ((hFrAll _ hm_nm hm_ne).trans hStg)
      ((hFrAll _ hm_nm hm_ne).trans hPh)
      (fun j => by
        by_cases hj : j = outLen
        · subst hj; rw [hOLNext, hSBDisp, hOL32, hPairEq]; dsimp only [c_B', bBits]; rw [Function.update_self]
        · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
          have := j.isLt
          rw [hFrAll _ hm_nm hNe, hRegsB j]; dsimp only [c_B']; rw [Function.update_of_ne hj])
      (fun a ha4 => by
        rw [hMemNext, hMemDisp, hMem32, hT2D, hOutQ, hPairEq, hMemD, hMemQ]
        by_cases hIn : c_B.data.regs outR ≤ a ∧ a < c_B.data.regs outR + (packBits w bBits).length
        · dsimp only [c_B', bBits] at hIn ⊢
          rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
        · dsimp only [c_B', bBits] at hIn ⊢
          rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega)]
          exact hMemB a ha4)
      (fun i => by
        have := i.isLt
        exact (hFrAll _ hm_nm hm_ne).trans (hRegsR i))
      (fun a ha => by
        dsimp only [bBits] at hOutHi4
        rw [hMemNext, hMemDisp, hMem32, hT2D, hOutQ, hPairEq,
          writeWords_out _ _ _ (hmBankBase w + a) (Or.inr (by unfold hmBankBase; omega)),
          hMemD, hMemQ]
        exact hMemR a ha)
      (by
        rw [hFuelEq, hRem0Eq, hRem1Eq]
        rw [hSBD, hLenQ, hPairEq] at ht32
        dsimp only [c_B', bBits] at hWFP htNextB ⊢
        omega) res hResA

private theorem advLoop_halts_ki_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type}
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvHaltsAt (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) (b := b) (r_B := r_B) (w := w)
        (bankSize := bankSize) (inWords := inWords)
        (n_ki := n_ki) (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC qKind qFin stepMax useUnif Inv_loop P_final fuel c_B c_L snap)
    (c_B : RAMCfg r_B) (c_L c_q c_h c_ex : HMCfg r_B) (cR' : RAMCfg R.r)
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S) (rem out_R : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + 1 + wordsFor w (c_B.data.regs len) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inr kq, rem))
    (hkLen : (BitCodec.encode kq).length ≤ n_ki)
    (hAns : ∀ (a : KeyIndResponse),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) a →
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hBOutH : c_h.data.regs regBSaveOut = c_q.data.regs regAOut)
    (hBRetH : c_h.data.regs regBSaveRet = c_q.data.regs regRetIdx)
    (hBQLH : c_h.data.regs regBSaveQL = (BitCodec.encode kq).length)
    (hFuelH : c_h.data.regs regKiFuel = c_q.data.regs regKiFuel - 1)
    (hRem0H : c_h.data.regs regKiRem0 =
      if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 - 1 else c_q.data.regs regKiRem0)
    (hRem1H : c_h.data.regs regKiRem1 =
      if keyIndQueryKind kq = 1 then c_q.data.regs regKiRem1 - 1 else c_q.data.regs regKiRem1)
    (hUnpStgH : unpackWords w c_h.data.mem (hmStageBase w) (BitCodec.encode kq).length =
      BitCodec.encode kq)
    (hMem4H : ∀ a < 4 * bankSz w, c_h.data.mem a = c_q.data.mem a)
    (hFrH : ∀ rg ∉ [regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
        regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1],
      c_h.data.regs rg = c_q.data.regs rg)
    (hCanR : BitCodec.encode kq ++ out_R =
      BitCodec.encode (⟨kq, ws.game.decR kq out_R⟩ : Σ q', (keyIndSpec S).Range q'))
    (hInvNextL : Inv_loop (c_L.data.regs regKiFuel - 1)
      (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1))
      ⟨cR'.data, cR'.touched⟩)
    (hFitR' : RAMDataFits w cR'.data)
    (hpcEx : c_ex.pc = hmPhaseExitPC w bankSize R hr₀ p_B 1)
    (hInvEx : HMGlobalInv w bankSize Q_L c_ex)
    (hStgEx : c_ex.data.regs regStage = hmStageBase w)
    (hPhEx : c_ex.data.regs regKiSavePh = 1)
    (hPLo : hmBankBase w ≤ c_ex.data.regs regAPtr)
    (hPHi : c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ hmBankBase w + bankSize)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R)
    (hRegsEx : ∀ i : Fin R.r, c_ex.data.regs (fR (embHM hr₀ i)) = cR'.data.regs i)
    (hMemBkEx : ∀ a < bankSize, c_ex.data.mem (hmBankBase w + a) = cR'.data.mem a)
    (hMem4Ex : ∀ a, (a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w)) →
      c_ex.data.mem a = c_h.data.mem a)
    (hFrEx : ∀ rg ∉ hmRPhaseMutRegs, (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
      c_ex.data.regs rg = c_h.data.regs rg)
    (hTimeEx : c_ex.time + (T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      (c_L.data.regs regKiFuel - 1) * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_h.data.regs regKiFuel * R.tStep) + 96 * (c_h.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_h.data.regs regKiRem0 * stepMax 0 + c_h.data.regs regKiRem1 * stepMax 1) +
            96 * (c_h.data.regs regKiRem0 * qKind 0 + c_h.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100) +
      (32 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 100) ≤ maxTime) :
    ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
      (ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_ex),
      P_final res := by
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  let k : Fin 2 := keyIndQueryKind kq
  have hBOutEx : c_ex.data.regs regBSaveOut = c_B.data.regs outR :=
    (hFrEx _ hm_nm hm_ne_emb).trans (hBOutH.trans hOutQ)
  have hBRetEx : c_ex.data.regs regBSaveRet = kSite :=
    (hFrEx _ hm_nm hm_ne_emb).trans (hBRetH.trans hRetQ)
  have hBQLEx : c_ex.data.regs regBSaveQL = (BitCodec.encode kq).length :=
    (hFrEx _ hm_nm hm_ne_emb).trans hBQLH
  have hUnpStgEx : unpackWords w c_ex.data.mem (hmStageBase w) (BitCodec.encode kq).length =
      BitCodec.encode kq := by
    suffices unpackWords w c_ex.data.mem (hmStageBase w) (BitCodec.encode kq).length =
        unpackWords w c_h.data.mem (hmStageBase w) (BitCodec.encode kq).length by
      rw [this, hUnpStgH]
    refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
    rw [unpackWords_length hw0] at hi
    rw [unpackWords_getElem hw0 _ _ _ i hi, unpackWords_getElem hw0 _ _ _ i hi]
    have hAddr : hmStageBase w ≤ hmStageBase w + i / w ∧
        hmStageBase w + i / w < hmStageBase w + bankSz w :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (lt_trans (div_lt_wordsFor hw0 hi) (by
        have := wordsFor_mono w hkLen; omega)) _⟩
    rw [hMem4Ex _ (Or.inr hAddr)]
  have hOutB4 : ∀ ans_eff : KeyIndResponse,
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff →
      c_ex.data.regs regBSaveOut + wordsFor w
        (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 4 * bankSz w := by
    intro ans_eff hShK
    have hShB := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) kq ans_eff).2 hShK
    obtain ⟨_, _, _, hOut4, _⟩ := hAns ans_eff hShB
    rw [hBOutEx, ← packBits_length hw0]
    exact ico_hi_le_of_pos (by
      rw [packBits_length hw0]
      have h1 : 1 ≤ (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length := by simp [BitCodec.encode]
      rw [show (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length =
        ((BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length - 1) + 1 by omega,
        wordsFor_succ hw0]
      exact Nat.succ_pos _) hOut4
  obtain ⟨c_disp, ans_eff, eHdlEx, hpcDisp, hInvDisp, _, hRetDisp, hSBDisp, hShAns,
    _, hMem4Disp, hMemBkDisp, _, htDisp, hFrDisp⟩ :=
    hmHdlExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_ex kq out_R ws.game.decR hpcEx hInvEx
      hStgEx hBQLEx hkLen hPLo hPHi hUnpStgEx hUnpEx hCanR hOutB4 (by omega)
  obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
    hmAdvDisp_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hk hSiteEq hFitsBQ c_disp hpcDisp
      (hRetDisp.trans hBRetEx) (by omega)
  rw [eHdlEx, eDispB]
  have hShB := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
    (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) kq ans_eff).2 hShAns
  obtain ⟨hFitP, hFitOut, htNextB, _, hH'⟩ := hAns ans_eff hShB
  let bBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  let c_B' : RAMCfg r_B :=
    { pc := c_B.pc + 1
      data := ⟨Function.update c_B.data.regs outLen bBits.length,
        writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
      time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
      queries := c_B.queries + 1
      touched := c_B.touched ∪
        Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
        Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
  have hStepNext : RAMStep.next c_B' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
      (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) :=
    ramStepWithin_query_mem_supportAnsAt hpB (by omega) hFitQ hDec ans_eff hShB hFitP hFitOut htNextB
  have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) fuel c_B' :=
    hC.2 (.next c_B') hStepNext
  have hFitB' : RAMDataFits w c_B'.data :=
    ⟨fun j => by
      by_cases hj : j = outLen
      · subst hj; dsimp only [c_B', bBits]; rw [Function.update_self]; exact hFitP
      · dsimp only [c_B']; rw [Function.update_of_ne hj]; exact hFitB.1 j,
     memFit_writeWords_packBits hFitB.2 _ _⟩
  have hInvNext : HMGlobalInv w bankSize Q_L cNextB :=
    hmInv_pres_next hInvDisp hMemNext hqNext hTcNext hFrNext
  have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel - 1 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans
      ((hFrEx _ hm_nm hm_ne_emb).trans (hFuelH.trans (congrArg (· - 1) (hFrQ _ hm_nm)))))
  have hRem0Eq : cNextB.data.regs regKiRem0 =
      (if k = 0 then c_L.data.regs regKiRem0 - 1 else c_L.data.regs regKiRem0) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hRem0H, hFrQ _ hm_nm]
  have hRem1Eq : cNextB.data.regs regKiRem1 =
      (if k = 1 then c_L.data.regs regKiRem1 - 1 else c_L.data.regs regKiRem1) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hRem1H, hFrQ _ hm_nm]
  have hRemVecEq : ![cNextB.data.regs regKiRem0, cNextB.data.regs regKiRem1] =
      Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1) := by
    funext j
    rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
    have h01 : kv = 0 ∨ kv = 1 := by omega
    rcases h01 with rfl | rfl
    · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk0] at hRem0Eq hRem1Eq ⊢; fin_cases j <;> simp [hRem0Eq, hRem1Eq]
    · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk1] at hRem0Eq hRem1Eq ⊢; fin_cases j <;> simp [hRem0Eq, hRem1Eq]
  have hFuelEqH : cNextB.data.regs regKiFuel = c_h.data.regs regKiFuel :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  have hRem0EqH : cNextB.data.regs regKiRem0 = c_h.data.regs regKiRem0 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  have hRem1EqH : cNextB.data.regs regKiRem1 = c_h.data.regs regKiRem1 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  exact ih c_B' cNextB ⟨cR'.data, cR'.touched⟩ hH' hC' hFitB' hFitR'
    (by rw [hFuelEq, hRemVecEq]; exact hInvNextL) hpcNext hInvNext
    ((hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans hStgEx))
    ((hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans hPhEx))
    (fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [hOLNext, hSBDisp]; dsimp only [c_B', bBits]; rw [Function.update_self]
      · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
        have := j.isLt
        rw [hFrNext _ hm_ne hNe, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hFrH _ hm_nm,
          hFrQ _ hm_nm, hRegsB j]
        dsimp only [c_B']; rw [Function.update_of_ne hj])
    (fun a ha4 => by
      rw [hMemNext, hMem4Disp a ha4, hBOutEx]
      by_cases hIn : c_B.data.regs outR ≤ a ∧ a < c_B.data.regs outR + (packBits w bBits).length
      · dsimp only [c_B', bBits] at hIn ⊢
        rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
      · dsimp only [c_B', bBits] at hIn ⊢
        rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega),
          hMem4Ex a (Or.inl ha4), hMem4H a ha4, hMemQ, hMemB a ha4])
    (fun i => by
      have := i.isLt
      exact (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hRegsEx i)))
    (fun a ha => by
      rw [hMemNext, hMemBkDisp (hmBankBase w + a) (by omega) (by omega), hMemBkEx a ha])
    (by
      dsimp only [c_B'] at htNextB ⊢
      rw [hFuelEqH, hRem0EqH, hRem1EqH, hFuelH, hFrQ _ hm_nm]
      rw [hFuelH, hFrQ _ hm_nm] at hTimeEx
      omega)

private theorem advLoop_halts_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type}
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntH : (advQuerySitesAux 0 R.handleP).length ≤ 256)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (hStepFuel : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
      stepFuel w R.tStep R.tStepK ws.game kq ≤ stepMax (keyIndQueryKind kq))
    (hUnifStep : useUnif = true → ∀ k : Fin 2, stepMax k = R.tStep)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R.tStep R.tStepK ws.game kq ∧
          c.queries ≤ qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < bankSize) ∧
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
            ⟨c.data, c.touched⟩)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B, c_end.queries ≤ Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) → P_final (some ([false], c_end)))
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvHaltsAt (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) (b := b) (r_B := r_B) (w := w)
        (bankSize := bankSize) (inWords := inWords)
        (n_ki := n_ki) (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC qKind qFin stepMax useUnif Inv_loop P_final fuel c_B c_L snap)
    (c_B : RAMCfg r_B) (c_L c_q : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S) (rem : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + 1 + wordsFor w (c_B.data.regs len) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inr kq, rem))
    (hAns : ∀ (a : KeyIndResponse),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) a →
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data) (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = 1)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hpcQ : c_q.pc = (({} : HndlMPrim1Layout r_B w bankSize R hr₀ p_B)).advQHandlerPC)
    (hInvQ : HMGlobalInv w bankSize Q_L c_q)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (htQ : c_q.time ≤ c_L.time + 6)
    (hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w)
    (hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) :
    ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
      (ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime c_q),
      P_final res := by
  have hParts := hndlMPrim1Prog_parts w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK
    qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hAbP := hParts.2.2.2.1
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  let maxAns := hndlKeyIndAnsBound S b 0
  let remR (f r0 r1 : ℕ) : ℕ :=
    if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
    else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
  have hOKCur := hC.1
  rw [hpB] at hOKCur
  obtain ⟨hLenEq, hkLen, hUnpEq⟩ := qBufOK_keyInd_extract hw0 hDec (hOKCur (by omega))
  rw [hUnpB] at hUnpEq
  have hInBank : wordsFor w (BitCodec.encode kq).length + 1 ≤ bankSize := by
    have := wordsFor_mono w hkLen; omega
  have hKi := hmAdvQHandler_ki_exec (ℓ := ℓ) (Pt := Pt) (C := C)
    (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
    (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
    G c_q kq hpcQ hInvQ
    ((hFrQ _ hm_nm).trans hStg) (by rw [hPtrQ, hLenQ]; exact hPtrHi4)
    (by rw [hLenQ]; exact hLenEq) hkLen hInBank (by rw [hUnpQ]; exact hUnpEq) (by omega)
  dsimp only at hKi
  by_cases hZero : c_q.data.regs regKiFuel = 0 ∨
      (if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 else c_q.data.regs regKiRem1) = 0
  · simp only [hZero, ↓reduceIte] at hKi
    obtain ⟨c_ab, eAb, hpcAb, hInvAb, htAb⟩ := hKi
    obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd, _⟩ :=
      hmAbort_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) G hAbP c_ab hpcAb hInvAb (by omega)
    rw [eAb, eEnd]
    intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
    exact hAbort c_end (hqEnd ▸ by have := hInvAb.hQSum; omega) hTcEnd
  · simp only [hZero, ↓reduceIte] at hKi
    push Not at hZero
    obtain ⟨hFuelPos, hCurPos⟩ := hZero
    have hFuelLPos : 0 < c_L.data.regs regKiFuel := by rw [hFrQ _ hm_nm] at hFuelPos; omega
    let k : Fin 2 := keyIndQueryKind kq
    have hCurLPos : 0 < (![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k := by
      rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
      have h01 : kv = 0 ∨ kv = 1 := by omega
      rcases h01 with rfl | rfl
      · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
        rw [hk0]; simp only [Matrix.cons_val_zero]
        have hc : c_q.data.regs regKiRem0 ≠ 0 := by
          simpa [hKEq, show (⟨0, hkv⟩ : Fin 2) = 0 from rfl] using hCurPos
        rw [hFrQ _ hm_nm] at hc; omega
      · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
        rw [hk1]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hc : c_q.data.regs regKiRem1 ≠ 0 := by
          simpa [hKEq, show (⟨1, hkv⟩ : Fin 2) ≠ 0 from fun h => Nat.one_ne_zero (congrArg Fin.val h)] using hCurPos
        rw [hFrQ _ hm_nm] at hc; omega
    obtain ⟨c_h, eH, hpcH, hInvH, hStgH, hBOutH, hBRetH, hBQLH, hFuelH, hRem0H, hRem1H,
      hUnpStgH, hMem4H, hMemBkH, _, htH, hFrH⟩ := hKi
    rw [eH]
    let tFuel := stepFuel w R.tStep R.tStepK ws.game kq
    have htFuelLe : tFuel ≤ stepMax k := hStepFuel kq hkLen
    have hLoadH : ∃ cR₀ : RAMCfg R.r, ramLoad w snap (BitCodec.encode kq) = some cR₀ := by
      unfold ramLoad; dsimp only
      have hFitKL : Fits w (BitCodec.encode kq).length := G.fits_of_lt8 (by have := G.hnLeIO; have := G.hIOLt; omega)
      have hFitW1 : Fits w ((packBits w (BitCodec.encode kq)).length + 1) :=
        G.fits_of_lt8 (by rw [packBits_length hw0]; omega)
      simp [hFitKL, hFitW1]
    obtain ⟨cR₀, hLoadR⟩ := hLoadH
    have hHaltsR : ramRunHaltsAt (primSpec + C) w R.handleP tFuel (qKind k) bankSize
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
        (fun out σ =>
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop (c_L.data.regs regKiFuel - 1)
            (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
              ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1)) σ ∧
          ∀ a ∈ σ.touched, a < bankSize) tFuel cR₀ := by
      refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR
        (fun _ _ hp => hp.2.2) fun o ho => ?_)
      have hInvS : Inv_loop ((c_L.data.regs regKiFuel - 1) + 1)
          ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap := by
        rw [Nat.sub_add_cancel hFuelLPos]; exact hInvL
      obtain ⟨out, c', rfl, ht', hq', hT', hCan', hNext'⟩ :=
        hStepH (c_L.data.regs regKiFuel - 1) _ snap kq hInvS hCurLPos hkLen o ho
      exact ⟨out, c', rfl, ht', hq', hCan', hNext', hT'⟩
    have hFitR0 : RAMDataFits w cR₀.data := by
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
      refine ⟨hFitS.1, fun a => ?_⟩
      dsimp only
      by_cases hIn : a < 1 + (packBits w (BitCodec.encode kq)).length
      · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
        rcases a with _ | a'
        · simp only [Nat.zero_sub, List.getElem_cons_zero]
          exact G.fits_of_lt8 (by have := G.hnLeIO; have := G.hIOLt; omega)
        · exact packBits_mem_lt _ (List.getElem_mem _)
      · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hFitS.2 a
    have hMemR0 : ∀ a < bankSize, c_h.data.mem (hmBankBase w + a) = cR₀.data.mem a := fun a ha => by
      rw [hMemBkH a ha]
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
      dsimp only
      by_cases hIn : a < 1 + (packBits w (BitCodec.encode kq)).length
      · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega),
          writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
      · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega)),
          writeWords_out _ 0 _ a (Or.inr (by simp; omega)), hMemQ]
        exact hMemR a ha
    have hRemDrop : 12 * tFuel + 96 * qKind k +
        remR (c_h.data.regs regKiFuel) (c_h.data.regs regKiRem0) (c_h.data.regs regKiRem1) ≤
        remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) := by
      rw [hFuelH, hRem0H, hRem1H, hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]
      dsimp only [remR]
      cases hU : useUnif
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
        have h01 : kv = 0 ∨ kv = 1 := by omega
        rcases h01 with rfl | rfl
        · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
          rw [hk0] at hCurLPos htFuelLe ⊢
          simp only [Matrix.cons_val_zero] at hCurLPos
          simp only [show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, Fin.reduceEq, ↓reduceIte]
          have h0 : (c_L.data.regs regKiRem0 - 1) * stepMax 0 + stepMax 0 =
              c_L.data.regs regKiRem0 * stepMax 0 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
          have hq0 : (c_L.data.regs regKiRem0 - 1) * qKind 0 + qKind 0 =
              c_L.data.regs regKiRem0 * qKind 0 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
          omega
        · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
          rw [hk1] at hCurLPos htFuelLe ⊢
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hCurLPos
          simp only [show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, Fin.reduceEq, ↓reduceIte]
          have h1 : (c_L.data.regs regKiRem1 - 1) * stepMax 1 + stepMax 1 =
              c_L.data.regs regKiRem1 * stepMax 1 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
          have hq1 : (c_L.data.regs regKiRem1 - 1) * qKind 1 + qKind 1 =
              c_L.data.regs regKiRem1 * qKind 1 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
          omega
      · simp only [↓reduceIte]
        have htR : tFuel ≤ R.tStep := by rw [← hUnifStep hU k]; exact htFuelLe
        have hqR : qKind k ≤ max (qKind 0) (qKind 1) := by
          rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
          have h01 : kv = 0 ∨ kv = 1 := by omega
          rcases h01 with rfl | rfl
          · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
            rw [hk0]; exact Nat.le_max_left _ _
          · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
            rw [hk1]; exact Nat.le_max_right _ _
        have hf1 : (c_L.data.regs regKiFuel - 1) * R.tStep + R.tStep =
            c_L.data.regs regKiFuel * R.tStep := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
        have hf2 : (c_L.data.regs regKiFuel - 1) * max (qKind 0) (qKind 1) + max (qKind 0) (qKind 1) =
            c_L.data.regs regKiFuel * max (qKind 0) (qKind 1) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
        omega
    have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR
    have hqR0 : cR₀.queries = 0 := by
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
    have hpcR0 : cR₀.pc = 0 := by
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
    have hFuelSub : (c_L.data.regs regKiFuel - 1) * (64 * n_ki + 21 * maxAns + 200) +
        (64 * n_ki + 21 * maxAns + 200) =
        c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
    dsimp only [maxAns, remR] at hRemDrop hFuelSub
    refine hmRPhase_halts (R := R) (T₀ := tFuel) (Q₀ := qKind k) (maxTime := maxTime)
      G (1 : Fin 3) hQCntH _ P_final hAbort tFuel cR₀ c_h hHaltsR hFitR0
      (by rw [hpcH, hpcR0]; rfl) hInvH hStgH
      ((hFrH _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
      (fun i => by
        have hR := (hFrH _ (by have := i.isLt; exact hm_nm)).trans
          ((hFrQ _ (by have := i.isLt; exact hm_nm)).trans (hRegsR i))
        unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; exact hR)
      hMemR0 (by rw [htR0, hqR0]; omega) ?_
    intro out_R cR' c_ex ⟨hCanR, hInvNextL, _⟩ hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi hUnpEx
      hRegsEx hMemBkEx hMem4Ex hFrEx htEx
    exact advLoop_halts_ki_step (b := b) (ws := ws) (qKind := qKind) (qFin := qFin)
      (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
      G hDispB hFitsBQ hWordsKi Inv_loop P_final fuel ih c_B c_L c_q c_h c_ex cR' ptr len outR outLen
      kSite kq rem out_R hpB hk hSiteEq hQB hPreTB hFitQ hDec hkLen hAns hC hFitB hRegsB hMemB
      hMemQ hOutQ hRetQ hFrQ hBOutH hBRetH hBQLH hFuelH hRem0H hRem1H hUnpStgH hMem4H hFrH
      hCanR hInvNextL hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi hUnpEx hRegsEx hMemBkEx
      hMem4Ex hFrEx (by rw [htR0, hqR0] at htEx; omega)

private theorem advLoop_halts {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntH : (advQuerySitesAux 0 R.handleP).length ≤ 256)
    (hQCntF : (advQuerySitesAux 0 R.finishP).length ≤ 256)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (hStepFuel : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
      stepFuel w R.tStep R.tStepK ws.game kq ≤ stepMax (keyIndQueryKind kq))
    (hUnifStep : useUnif = true → ∀ k : Fin 2, stepMax k = R.tStep)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R.tStep R.tStepK ws.game kq ∧
          c.queries ≤ qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < bankSize) ∧
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
            ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B, c_end.queries ≤ Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) → P_final (some ([false], c_end)))
    (hDone : ∀ (out : List Bool) (c_end : HMCfg r_B),
      c_end.queries ≤ Q_L → (∀ a ∈ c_end.touched, a < 8 * bankSz w) →
      (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) → P_final (some (out, c_end))) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let ansB := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)
    let ansOut := ansBudgetSum (mprimAnsBudget ℓ) ansC
    let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq
    let remR (f r0 r1 : ℕ) : ℕ :=
      if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
      else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
    ∀ (fuel : ℕ) (c_B : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r),
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B ansB
        (fun s => ∀ a ∈ s, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B →
      MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B →
      RAMDataFits w c_B.data →
      RAMDataFits w snap.data →
      Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
      c_L.pc = L.advBasePC + c_B.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = 1 →
      (∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a) →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a) →
      c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
        c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) +
        remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
        (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime →
      ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) ansOut
        (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L), P_final res := by
  intro L maxAns p ansB ansOut qBufOK remR
  suffices hAll : ∀ fuel c_B c_L snap,
      AdvHaltsAt (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) (b := b) (r_B := r_B) (w := w)
        (bankSize := bankSize) (inWords := inWords)
        (n_ki := n_ki) (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC qKind qFin stepMax useUnif Inv_loop P_final fuel c_B c_L snap from hAll
  intro fuel
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  have hNodup : List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hm_ne, hm_ne, hm_ne⟩, ⟨hm_ne, hm_ne⟩, hm_ne⟩
  have hDisjA : ∀ j : Fin r_B, embA1 (r_R := rChain) j ∉
      ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := fun j => by
    have := j.isLt; exact hm_nm
  induction fuel with
  | zero => intro _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
    intro c_B c_L snap hH hC hFitB hFitS hInvL hpcL hInv hStg hPh hRegsB hMemB hRegsR hMemR hTime
    have hCls := adv_step_classify_at (MPrimGA ℓ Pt + keyIndSpec S) (MPrimGA ℓ Pt + C)
      (embA1 (r_R := rChain) (r_A := r_B)) embA1_injective
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB hNodup hDisjA (maxTime_L := maxTime)
      hAdvU hH hpcL hRegsB hMemB
    cases hCls with
    | detStep c_B' hStep hH' htB' hqB' hExec =>
      have hFitB' : RAMDataFits w c_B'.data :=
        (ramDataFits_ramStepWithin hFitB (by rw [hStep]; simp)).1 c_B' rfl
      have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B' :=
        hC.2 (.next c_B') (by rw [hStep, supportAnsAt_pure]; rfl)
      have hT_lt : c_B.time < T_B := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => have := hH'.1; omega
      obtain ⟨c_L', eL, hpc', hRegsB', hFr', hMem4', hMemHi', htL', hqL', hTc'⟩ := hExec (by omega)
      rw [eL]
      have hInv' := advStep_det_preserves_hmInv hFitB' hInv hFr' hMem4' hMemHi' hqL' hTc'
      refine ih c_B' c_L' snap hH' hC' hFitB' hFitS ?_ hpc' hInv'
        ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh) hRegsB' hMem4'
        (fun i => (hFr' _ hm_ne_emb).trans (hRegsR i))
        (fun a ha => (hMemHi' (hmBankBase w + a) (by unfold hmBankBase; omega)).trans (hMemR a ha))
        (by rw [htL', htB', hqB', hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; omega)
      rw [hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; exact hInvL
    | randStep d s c_B_next hpR htLe hStep hH' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      rw [eL]
      intro res hRes
      simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
      obtain ⟨v, _, hResV⟩ := hRes
      have hStepV : RAMStep.next (c_B_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
          (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
        rw [hStep]
        simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff,
          simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨v, by simp [restrictAnsAt], rfl⟩
      have hMemB_next : (c_B_next v).data.mem = c_B.data.mem := by
        have hMem : RAMStep.next (c_B_next v) ∈
            support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
          rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        unfold ramStepWithin ramStep at hMem
        simp only [hpR, ramInstrPreCost, htLe, ↓reduceIte, mem_support_bind_iff] at hMem
        obtain ⟨w', hw', hEq⟩ := hMem
        simp only [support_pure, Set.mem_singleton_iff] at hw'
        obtain ⟨v', _, rfl⟩ := hw'
        split_ifs at hEq
        · simp only [htLe, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hEq
          injection hEq with hCfg; rw [hCfg]; rfl
        · simp only [support_pure, Set.mem_singleton_iff] at hEq; cases hEq
      have hFitB' : RAMDataFits w (c_B_next v).data :=
        (ramDataFits_ramStepWithin hFitB (by
          rw [hStep]; exact (mem_support_bind_iff ..).2 ⟨v, by simp, by simp⟩)).1 (c_B_next v) rfl
      have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB
          fuel (c_B_next v) := hC.2 (.next (c_B_next v)) hStepV
      obtain ⟨hpc', hRegsB', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      have hInv' := advStep_det_preserves_hmInv hFitB' hInv hFr'
        (fun a ha => (congrFun hMem' a).trans (hMemB_next ▸ hMemB a ha)) (fun a _ => congrFun hMem' a) hqL'
        (by rw [hTc']; exact Finset.subset_union_left)
      refine ih (c_B_next v) (c_L_next v) snap (hH' v) hC' hFitB' hFitS ?_ hpc' hInv'
        ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh) hRegsB'
        (fun a ha => (congrFun hMem' a).trans (hMemB_next ▸ hMemB a ha))
        (fun i => (hFr' _ hm_ne_emb).trans (hRegsR i))
        (fun a ha => (congrFun hMem' _).trans (hMemR a ha))
        (by
          obtain ⟨htN, hqN⟩ := hNextProps v
          rw [htL', htN, hqN, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; omega) res hResV
      rw [hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; exact hInvL
    | querySite ptr len outR outLen kSite gq rem hpB hSite hQB hPreTB hFitQ hPtr4 _ hDec hAns hExec =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      have hFitsK : Fits w kSite := lt_trans hk hFitsBQ
      obtain ⟨c_q, eQ, hpcQ, hMemQ, hqQ, hTcQ, htQ, hPtrQ, hLenQ, hOutQ, hRetQ, hFrQ⟩ :=
        hExec hFitsK (by omega)
      have hInvQ : HMGlobalInv w bankSize Q_L c_q := hmInv_pres_q hInv hMemQ hqQ hTcQ hFrQ
      have hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) := by
        rw [hMemQ, hPtrQ, hLenQ]
      have hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len) := by
        have h1 : 1 ≤ c_B.data.regs len := by
          cases hU : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) with
          | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
          | cons _ _ =>
            have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
        rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]
        exact Nat.succ_pos _
      have hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w :=
        ico_hi_le_of_pos hPtrWFPos hPtr4
      have hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
          unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) := by
        refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
        rw [unpackWords_length hw0] at hi
        rw [unpackWords_getElem hw0 _ _ _ i hi,
          unpackWords_getElem hw0 _ _ _ i hi]
        exact congrArg (fun v => Nat.testBit v (i % w))
          (hMemB (c_B.data.regs ptr + i / w) (by have := div_lt_wordsFor hw0 hi; omega)).symm
      rw [eQ]
      rcases gq with mpq | kq
      · exact advLoop_halts_mprim (b := b) (qKind := qKind) (qFin := qFin) (stepMax := stepMax)
          (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
          G hDispB hFitsBQ Inv_loop P_final hAbort fuel ih c_B c_L c_q snap ptr len outR outLen
          kSite mpq rem hpB hk hSiteEq hQB (by omega) hFitQ hPtrWFPos hDec hAns hC hFitB hFitS
          hInvL hStg hPh hRegsB hMemB hRegsR hMemR hTime hpcQ hInvQ hMemQ (by omega) hPtrQ
          hLenQ hOutQ hRetQ hFrQ hUnpQ hPtrHi4 hUnpB
      · exact advLoop_halts_ki (b := b) (ws := ws) (qKind := qKind) (qFin := qFin)
          (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
          G hQCntH hDispB hFitsBQ hNE_W hWordsKi hStepFuel hUnifStep Inv_loop hStepH P_final
          hAbort fuel ih c_B c_L c_q snap ptr len outR outLen kSite kq rem hpB hk hSiteEq hQB
          hPreTB hFitQ hDec hAns hC hFitB hFitS hInvL hStg hPh hRegsB hMemB hRegsR hMemR hTime
          hpcQ hInvQ hMemQ (by omega) hPtrQ hLenQ hOutQ hRetQ hFrQ hUnpQ hPtrHi4 hUnpB
    | haltSite ptr len outBits _ _ _ _ hUnpEq _ _ hPtr4 hPost hExec =>
      exact advLoop_halts_halt (ℓ := ℓ) (Pt := Pt) (C := C) (Out := Out)
        (qKind := qKind) (qFin := qFin) (stepMax := stepMax) (useUnif := useUnif)
        (T_B := T_B) (Q_B := Q_B) G hQCntF hNE_W Inv_loop hFinH P_final hAbort hDone
        c_B c_L snap ptr len outBits hFitS hInvL hInv hStg hRegsR hMemR hTime
        hUnpEq hPtr4 hPost hExec

private theorem advLoop_obs_halt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntF : (advQuerySitesAux 0 R.finishP).length ≤ 256)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (fuel : ℕ) (c_B c_B' : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len : Fin r_B) (outBits : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let remR (f r0 r1 : ℕ) : ℕ :=
      if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
      else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    RAMDataFits w snap.data →
    Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
    HMGlobalInv w bankSize Q_L c_L →
    c_L.data.regs regStage = hmStageBase w →
    (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i) →
    (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a) →
    c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) +
      remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime →
    ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B =
      pure (.halt outBits c_B') →
    unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) = outBits →
    c_B.time + 1 + wordsFor w (c_B.data.regs len) ≤ T_B →
    (∀ a ∈ Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)),
      a < 4 * bankSz w) →
    (∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem)) →
    (c_L.time + 4 ≤ maxTime →
      ∃ c_h : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_h ∧
        c_h.pc = L.advHHandlerPC ∧ c_h.data.mem = c_L.data.mem ∧
        c_h.queries = c_L.queries ∧ c_h.touched = c_L.touched ∧ c_h.time ≤ c_L.time + 4 ∧
        c_h.data.regs regAPtr = c_B.data.regs ptr ∧ c_h.data.regs regALen = c_B.data.regs len ∧
        ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_h.data.regs rg = c_L.data.regs rg) →
    let rhs := simulateQ (restrictHonest H)
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))
    IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0) →
    IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1) →
    IsQueryBoundP rhs (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2) →
    fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L) = rhs := by
  intro L maxAns p H remR fOut fB hFitS hInvL hInv hStg hRegsR hMemR hTime hStep hUnpEq hPreT
    hPtr4 hPost hExec rhs hQB0 hQB1 hQB2
  have hw0 := G.hw0; have hBkLt := G.hBankLt; have hBP := G.bankPos
  obtain ⟨bVal, rem, hDecB⟩ := hPost
  have hOutCons : outBits = bVal :: rem := bool_decode_eq_some_iff.1 hDecB
  have hDecVal : decodeOrDefault dOut_B outBits = bVal := by
    unfold decodeOrDefault; rw [hDecB]
  have hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len) := by
    have h1 : 1 ≤ c_B.data.regs len := by
      have := congrArg List.length hUnpEq; rw [unpackWords_length hw0, hOutCons] at this; simp at this; omega
    rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]
    exact Nat.succ_pos _
  have hPtrLt4 : c_B.data.regs ptr < 4 * bankSz w :=
    hPtr4 (c_B.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  obtain ⟨c_h, eH, hpcH, hMemH, hqH, hTcH, htH, hPtrH, hLenH, hFrH⟩ := hExec (by omega)
  have hInvH : HMGlobalInv w bankSize Q_L c_h :=
    { hZ := (hFrH _ hm_nm).trans hInv.hZ
      hO := (hFrH _ hm_nm).trans hInv.hO
      hW := (hFrH _ hm_nm).trans hInv.hW
      hBank := (hFrH _ hm_nm).trans hInv.hBank
      hBankSz := (hFrH _ hm_nm).trans hInv.hBankSz
      hMemFit := hMemH ▸ hInv.hMemFit
      hTouched := hTcH ▸ hInv.hTouched
      hCap0Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hFrH _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hFrH _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hFrH _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hFrH _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [hqH, hFrH _ hm_nm, hFrH _ hm_nm, hFrH _ hm_nm]; exact hInv.hQSum }
  obtain ⟨c_f, eF, hpcF, hInvF, hPhF, hMemBkF, hqF, htF, hFrF⟩ :=
    hmAdvHHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_h bVal rem hpcH hInvH
      (hPtrH ▸ hPtrLt4) (by rw [hMemH, hPtrH, hLenH, hUnpEq, hOutCons]) (by omega)
  rw [eH, eF]
  have hLoadF : ∃ cR₀ : RAMCfg R.r, ramLoad w snap (BitCodec.encode bVal) = some cR₀ := by
    unfold ramLoad; dsimp only
    have hFit1 : Fits w 1 := G.fits_of_lt8 (by omega)
    have hFit2 : Fits w ((packBits w (BitCodec.encode bVal)).length + 1) :=
      G.fits_of_lt8 (by rw [packBits_length hw0, encode_bool_len]; have := wordsFor_le_self w 1; omega)
    rw [encode_bool_len]; simp [hFit1, hFit2]
  obtain ⟨cR₀, hLoadR⟩ := hLoadF
  have hHaltsF : ramRunHaltsAt (primSpec + C) w R.finishP R.tFin qFin bankSize
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
      (fun out σ => (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) ∧
        ∀ a ∈ σ.touched, a < bankSize) R.tFin cR₀ := by
    refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR
      (fun _ _ hp => hp.2) fun o ho => ?_)
    obtain ⟨out, c', rfl, ht', hq', hT', hDecOut⟩ := hFinH _ _ snap bVal hInvL o ho
    exact ⟨out, c', rfl, ht', hq', hDecOut, hT'⟩
  have hFitR0 : RAMDataFits w cR₀.data := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    refine ⟨hFitS.1, fun a => ?_⟩
    dsimp only
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode bVal)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
      rcases a with _ | a'
      · simp only [Nat.zero_sub, List.getElem_cons_zero, encode_bool_len]
        exact G.fits_of_lt8 (by omega)
      · exact packBits_mem_lt _ (List.getElem_mem _)
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hFitS.2 a
  have hMemR0 : ∀ a < bankSize, c_f.data.mem (hmBankBase w + a) = cR₀.data.mem a := fun a ha => by
    rw [hMemBkF a ha]
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    dsimp only; rw [encode_bool_len]
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode bVal)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega),
        writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega)),
        writeWords_out _ 0 _ a (Or.inr (by simp; omega)), hMemH]
      exact hMemR a ha
  have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR
  have hqR0 : cR₀.queries = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  have hpcR0 : cR₀.pc = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  have hRunB : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
      pure (some (outBits, c_B')) := by
    rw [ramRunWithin, hStep]; simp
  have hRhsFin : rhs =
      simulateQ (restrictHonest H)
        (simulateQ (embedChalHndl ℓ Pt C)
          (ramRunWithin (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin R.tFin cR₀) >>=
          fun res => match res with | some (out_F, _) => pure (ws.cOut.decodeOut out_F) | none => pure (ws.cOut.decodeOut [])) := by
    dsimp only [rhs]; rw [hRunB, map_pure]
    change simulateQ (restrictHonest H)
      (pure (decodeOrDefault dOut_B outBits, snap) >>= _) = _
    rw [pure_bind, hDecVal, hWireAOut]
    have hEvEq : evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
        (BitCodec.encode bVal) =
        (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty R.r)) <$>
          ramRunWithin (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin R.tFin cR₀ := by
      unfold evalRAMPhase
      rw [ramRunPhase_eq_ramExec, hLoadR]; dsimp only
      rw [← ramRunWithin_eq_ramExec w R.finishP R.tFin R.tFin cR₀ (by omega), map_eq_bind_pure_comp]
      refine bind_congr fun o => by cases o <;> rfl
    rw [hEvEq, simulateQ_map, bind_map_left]
    congr 2; funext o; cases o <;> rfl
  rw [hRhsFin] at hQB0 hQB1 hQB2 ⊢
  refine hmRPhase_obs (R := R) (T₀ := R.tFin) (Q₀ := qFin) (maxTime := maxTime) MP G (2 : Fin 3) hQCntF _ fOut
    (fun out_F _ => pure (ws.cOut.decodeOut out_F)) (pure (ws.cOut.decodeOut []))
    R.tFin cR₀ c_f hHaltsF hFitR0 (by rw [hpcF, hpcR0]; rfl) hInvF
    ((hFrF _ hm_nm).trans ((hFrH _ hm_nm).trans hStg)) hPhF
    (fun i => by
      have hR := (hFrF _ (by have := i.isLt; exact hm_nm)).trans
        ((hFrH _ (by have := i.isLt; exact hm_nm)).trans (hRegsR i))
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; exact hR)
    hMemR0 (by rw [htR0, hqR0]; omega)
    (by rw [hFrF _ hm_nm, hFrH _ hm_nm]; exact hQB0)
    (by rw [hFrF _ hm_nm, hFrH _ hm_nm]; exact hQB1)
    (by rw [hFrF _ hm_nm, hFrH _ hm_nm]; exact hQB2) ?_
  intro out_F _ c_ex _ _ _ hpcEx hInvEx _ _ hPLo hPHi hUnpEx _ _ _ _ htEx _ _ _
  obtain ⟨c_end, eEnd, _, _, _⟩ :=
    hmFinExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_ex out_F hpcEx hInvEx hPLo hPHi hUnpEx
      (by rw [htR0, hqR0] at htEx; omega)
  rw [eEnd, simulateQ_pure, simulateQ_pure, map_pure, hWireOut]

private theorem mprimHandleLoopHndl_query_bind_mprim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιC : Type} {G : OracleSpec ιG} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {aOut : Type} {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (mpq : (MPrimGA ℓ Pt).Domain)
    (k : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq))) :
            OracleComp _ _) >>= k) fuel snap =
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl mpq))) :
          OracleComp _ _) >>= fun a =>
        mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut (k a) fuel snap := by
  dsimp only [mprimHandleLoopHndl]
  rw [OracleComp.construct_query_bind]

private theorem mprimHandleLoopHndl_query_bind_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιC : Type} {G : OracleSpec ιG} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {aOut : Type} {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (kq : G.Domain)
    (k : G.Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq))) :
            OracleComp _ _) >>= k) (fuel + 1) snap =
      simulateQ (embedChalHndl ℓ Pt C)
          (evalRAMPhase (spec := primSpec + C) w RAMMacros.none handleP (tStep kq) snap (game.encQ kq)) >>=
        fun p => mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut (k (game.decR kq p.1)) fuel p.2 := by
  dsimp only [mprimHandleLoopHndl]
  rw [OracleComp.construct_query_bind]

private def AdvObsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (MP : ModelPrimBundle ℓ Pt)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out)
    (qKind : Fin 2 → ℕ) (qFin : ℕ) (stepMax : Fin 2 → ℕ) (useUnif : Bool)
    (dOut_B : Bool) (dOut : Out)
    (Inv_loop Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (fuel : ℕ) (c_B : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r) : Prop :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  let maxAns := hndlKeyIndAnsBound S b 0
  let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  let ansB := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)
  let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
  let H_in := MPrimKeyIndInHonest ℓ Pt S b MP
  let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
    match bs with
    | false :: _ => True
    | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq
  let remR (f r0 r1 : ℕ) : ℕ :=
    if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
    else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
  let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
    match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
  let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
    match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
  ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B ansB
    (fun s => ∀ a ∈ s, a < 4 * bankSz w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B →
  MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B →
  RAMDataFits w c_B.data →
  RAMDataFits w snap.data →
  Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
  Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
  c_L.pc = L.advBasePC + c_B.pc →
  HMGlobalInv w bankSize Q_L c_L →
  c_L.data.regs regStage = hmStageBase w →
  c_L.data.regs regKiSavePh = 1 →
  (∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j) →
  (∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a) →
  (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i) →
  (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a) →
  c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
    c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) +
    remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
    (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime →
  let X_cur := fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B
  let rhs := simulateQ (restrictHonest H)
    (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
      ws.game ws.cAOut X_cur (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
      simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
        R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))
  IsQueryBoundP (simulateQ (restrictHonest H_in)
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
    (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel) →
  IsQueryBoundP (simulateQ (restrictHonest H_in)
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
    (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
    (c_L.data.regs regKiRem0) →
  IsQueryBoundP (simulateQ (restrictHonest H_in)
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
    (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
    (c_L.data.regs regKiRem1) →
  IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0) →
  IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1) →
  IsQueryBoundP rhs (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2) →
  fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L) = rhs

private theorem advLoop_obs_mprim_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (Inv_loop Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvObsAt (b := b) (r_B := r_B) (w := w) (bankSize := bankSize) (inWords := inWords) (n_ki := n_ki)
        (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC honestChal MP ws qKind qFin stepMax useUnif dOut_B dOut Inv_loop Inv_hon
        fuel c_B c_L snap)
    (c_B c_B' : RAMCfg r_B) (c_L c_q c_d : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len outR outLen : Fin r_B) (k : ℕ) (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (a : (MPrimGA ℓ Pt).Range mpq)
    (cont : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)))
    (cNext : (MPrimGA ℓ Pt).Range mpq → HMCfg r_B)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : k < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[k]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + (1 + wordsFor w (c_B.data.regs len)) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inl mpq, rem))
    (hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inl mpq) a)
    (hc_B' : c_B' =
      let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let wL := packBits w bBits
      { pc := c_B.pc + 1
        data := ⟨Function.update c_B.data.regs outLen bBits.length,
          writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
        time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
        queries := c_B.queries + 1
        touched := c_B.touched ∪
          Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
          Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) })
    (hFitP : Fits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length)
    (hFitOut : Fits w (c_B.data.regs outR +
      (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length))
    (htNextB : c_B'.time ≤ T_B)
    (hOut4 : ∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR +
      (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length),
      x < 4 * bankSz w)
    (hH' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data) (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hInvHon : Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = 1)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (htQ : c_q.time ≤ c_L.time + 6)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hT2D : c_d.data.regs regTmp2 = c_q.data.regs regAOut)
    (hSBD : c_d.data.regs regSrcB = c_q.data.regs regALen)
    (hRCD : c_d.data.regs regRCaller = 0)
    (hMemD : c_d.data.mem = c_q.data.mem)
    (htD : c_d.time ≤ c_q.time + 8)
    (hFrD : ∀ rg ∉ [regTmp1, regTmp2, regTmp3, regSrcB, regRCaller], c_d.data.regs rg = c_q.data.regs rg)
    (hCont : ∀ (a : (MPrimGA ℓ Pt).Range mpq),
      let ansBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
      Fits w ansBits.length →
      c_d.data.regs regTmp2 + wordsFor w ansBits.length ≤ 8 * bankSz w →
      c_d.time + 10 + wordsFor w (c_d.data.regs regSrcB) + wordsFor w ansBits.length ≤ maxTime →
      cont a = ramExec (spec := MPrimGA ℓ Pt + C) w
        (hndlMPrim1Prog w bankSize inWords (hndlKeyIndAnsBound S b 0) qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        maxTime (cNext a) ∧
      (cNext a).pc = 32 ∧
      HMGlobalInv w bankSize Q_L (cNext a) ∧
      (cNext a).data.mem = writeWords c_d.data.mem (c_d.data.regs regTmp2) (packBits w ansBits) ∧
      (cNext a).data.regs regOutLen = ansBits.length ∧
      (cNext a).data.regs (match mpq with | .inl _ => regCap0 | .inr _ => regCap1) =
        c_d.data.regs (match mpq with | .inl _ => regCap0 | .inr _ => regCap1) - 1 ∧
      (cNext a).queries = c_d.queries + 1 ∧
      (cNext a).time ≤ c_d.time + 10 + wordsFor w (c_d.data.regs regSrcB) + wordsFor w ansBits.length ∧
      ∀ rg ∉ [regCur, regTmp3, (match mpq with | .inl _ => regCap0 | .inr _ => regCap1), regOutLen],
        (cNext a).data.regs rg = c_d.data.regs rg)
    (hQFa : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel))
    (hQR0a : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
      (c_L.data.regs regKiRem0))
    (hQR1a : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
      (c_L.data.regs regKiRem1))
    (hQB0a : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inl _)))
      (match mpq with | .inl _ => c_L.data.regs regCap0 - 1 | .inr _ => c_L.data.regs regCap0))
    (hQB1a : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inr _)))
      (match mpq with | .inl _ => c_L.data.regs regCap1 | .inr _ => c_L.data.regs regCap1 - 1))
    (hQB2a : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2)) :
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    fOut <$> simulateQ (restrictHonest H) (cont a) =
      simulateQ (restrictHonest H)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
          (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
          simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) := by
  intro H fOut fB
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  have hPairEq := decode_mprim_sum_pair_eq (ℓ := ℓ) (Pt := Pt) (C := C) (S := S) mpq a
  let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  have hWFP : wordsFor w bBits.length = (packBits w bBits).length := (packBits_length hw0 bBits).symm
  have hOutHi4 : c_B.data.regs outR + (packBits w bBits).length ≤ 4 * bankSz w :=
    ico_hi_le_of_pos (by
      rw [← hWFP]
      have : 1 ≤ bBits.length := by dsimp only [bBits]; simp [BitCodec.encode]
      rw [show bBits.length = (bBits.length - 1) + 1 by omega, wordsFor_succ hw0]
      exact Nat.succ_pos _) hOut4
  have htNextB' : c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length ≤ T_B := by
    rw [hc_B'] at htNextB; exact htNextB
  obtain ⟨eCont, hpc32, hInv32, hMem32, hOL32, hCap32, _, ht32, hFr32⟩ :=
    hCont a (by rw [hPairEq]; exact hFitP)
      (by rw [hT2D, hOutQ, hPairEq]; dsimp only [bBits] at hWFP hOutHi4; omega)
      (by rw [hSBD, hLenQ, hPairEq]; dsimp only [bBits] at hWFP htNextB'; omega)
  obtain ⟨cDisp, eRet, hpcDisp, hMemDisp, hqDisp, hTcDisp, htDisp, hSBDisp, hFrDisp⟩ :=
    hmDispatchRet_adv_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) (cNext a) hpc32 hInv32.hZ
      ((hFr32 _ (by rcases mpq with _ | _ <;> exact hm_nm)).trans hRCD)
      (by rw [hSBD, hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP htNextB'; omega)
  obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
    hmAdvDisp_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hk hSiteEq hFitsBQ cDisp hpcDisp
      ((hFrDisp _ hm_ne).trans ((hFr32 _ (by rcases mpq with _ | _ <;> exact hm_nm)).trans
        ((hFrD _ hm_nm).trans hRetQ)))
      (by rw [hSBD, hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP htNextB'; omega)
  rw [eCont, eRet, eDispB]
  have hStepNext : RAMStep.next c_B' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
      (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
    rw [hc_B']
    exact ramStepWithin_query_mem_supportAnsAt hpB (by omega) hFitQ hDec a hShB hFitP hFitOut htNextB'
  have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) fuel c_B' :=
    hC.2 (.next c_B') hStepNext
  have hFitB' : RAMDataFits w c_B'.data := by
    rw [hc_B']
    exact ⟨fun j => by
      by_cases hj : j = outLen
      · subst hj; dsimp only; rw [Function.update_self]; exact hFitP
      · dsimp only; rw [Function.update_of_ne hj]; exact hFitB.1 j,
     memFit_writeWords_packBits hFitB.2 _ _⟩
  have hFrAll : ∀ rg : HMReg r_B,
      rg ∉ [regTmp1, regTmp2, regTmp3, regSrcB, regRCaller, regCur, regOutLen,
        regAPtr, regALen, regAOut, regRetIdx, regCap0, regCap1] →
      rg ≠ embA1 outLen → cNextB.data.regs rg = c_L.data.regs rg := by
    intro rg hNm hNeOut
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hNm
    exact (hFrNext rg h1 hNeOut).trans ((hFrDisp rg h4).trans
      ((hFr32 rg (by rcases mpq with _ | _ <;> simp [h6, h3, h12, h13, h7])).trans
        ((hFrD rg (by simp [h1, h2, h3, h4, h5])).trans (hFrQ rg (by simp [h8, h9, h10, h11])))))
  have hInvNext : HMGlobalInv w bankSize Q_L cNextB :=
    hmInv_pres_disp_adv hInv32 hMemDisp hqDisp hTcDisp hFrDisp hMemNext hqNext hTcNext hFrNext
  have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel := hFrAll _ hm_nm hm_ne
  have hRem0Eq : cNextB.data.regs regKiRem0 = c_L.data.regs regKiRem0 := hFrAll _ hm_nm hm_ne
  have hRem1Eq : cNextB.data.regs regKiRem1 = c_L.data.regs regKiRem1 := hFrAll _ hm_nm hm_ne
  have hCap0Next : cNextB.data.regs regCap0 =
      (match mpq with | .inl _ => c_L.data.regs regCap0 - 1 | .inr _ => c_L.data.regs regCap0) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_ne]
    rcases mpq with _ | _
    · rw [hCap32, hFrD _ hm_nm, hFrQ _ hm_nm]
    · rw [hFr32 _ hm_nm, hFrD _ hm_nm, hFrQ _ hm_nm]
  have hCap1Next : cNextB.data.regs regCap1 =
      (match mpq with | .inl _ => c_L.data.regs regCap1 | .inr _ => c_L.data.regs regCap1 - 1) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_ne]
    rcases mpq with _ | _
    · rw [hFr32 _ hm_nm, hFrD _ hm_nm, hFrQ _ hm_nm]
    · rw [hCap32, hFrD _ hm_nm, hFrQ _ hm_nm]
  have hCap2Next : cNextB.data.regs regCap2 = c_L.data.regs regCap2 := hFrAll _ hm_nm hm_ne
  rw [← hFuelEq]
  exact ih c_B' cNextB snap hH' hC' hFitB' hFitS
    (by rw [hFuelEq, hRem0Eq, hRem1Eq]; exact hInvL)
    (by rw [hFuelEq, hRem0Eq, hRem1Eq]; exact hInvHon) (by rw [hc_B']; exact hpcNext) hInvNext
    ((hFrAll _ hm_nm hm_ne).trans hStg)
    ((hFrAll _ hm_nm hm_ne).trans hPh)
    (fun j => by
      rw [hc_B']
      by_cases hj : j = outLen
      · subst hj; rw [hOLNext, hSBDisp, hOL32, hPairEq]; dsimp only; rw [Function.update_self]
      · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
        have := j.isLt
        rw [hFrAll _ hm_nm hNe, hRegsB j]; dsimp only; rw [Function.update_of_ne hj])
    (fun a' ha4 => by
      rw [hc_B', hMemNext, hMemDisp, hMem32, hT2D, hOutQ, hPairEq, hMemD, hMemQ]
      by_cases hIn : c_B.data.regs outR ≤ a' ∧ a' < c_B.data.regs outR + (packBits w bBits).length
      · dsimp only [bBits] at hIn ⊢
        rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
      · dsimp only [bBits] at hIn ⊢
        rw [writeWords_out _ _ _ a' (by omega), writeWords_out _ _ _ a' (by omega)]
        exact hMemB a' ha4)
    (fun i => by
      have := i.isLt
      exact (hFrAll _ hm_nm hm_ne).trans (hRegsR i))
    (fun a' ha => by
      dsimp only [bBits] at hOutHi4
      rw [hMemNext, hMemDisp, hMem32, hT2D, hOutQ, hPairEq,
        writeWords_out _ _ _ (hmBankBase w + a') (Or.inr (by unfold hmBankBase; omega)),
        hMemD, hMemQ]
      exact hMemR a' ha)
    (by
      rw [hFuelEq, hRem0Eq, hRem1Eq, hc_B']
      rw [hSBD, hLenQ, hPairEq] at ht32
      dsimp only [bBits] at hWFP htNextB' ⊢
      omega)
    (by rw [hFuelEq]; exact hQFa)
    (by rw [hRem0Eq]; exact hQR0a)
    (by rw [hRem1Eq]; exact hQR1a)
    (by rw [hCap0Next, hFuelEq]; rcases mpq with _ | _ <;> exact hQB0a)
    (by rw [hCap1Next, hFuelEq]; rcases mpq with _ | _ <;> exact hQB1a)
    (by rw [hCap2Next, hFuelEq]; exact hQB2a)

private theorem advLoop_obs_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (Inv_loop Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvObsAt (b := b) (r_B := r_B) (w := w) (bankSize := bankSize) (inWords := inWords) (n_ki := n_ki)
        (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC honestChal MP ws qKind qFin stepMax useUnif dOut_B dOut Inv_loop Inv_hon
        fuel c_B c_L snap)
    (c_B : RAMCfg r_B) (c_L c_q : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len outR outLen : Fin r_B) (k : ℕ) (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : k < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[k]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + (1 + wordsFor w (c_B.data.regs len)) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inl mpq, rem))
    (hAns : ∀ (a : (MPrimGA ℓ Pt).Range mpq),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inl mpq) a →
      let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data) (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hInvHon : Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = 1)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hpcQ : c_q.pc = (({} : HndlMPrim1Layout r_B w bankSize R hr₀ p_B)).advQHandlerPC)
    (hInvQ : HMGlobalInv w bankSize Q_L c_q)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (htQ : c_q.time ≤ c_L.time + 6)
    (hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w)
    (hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hRunQ : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) :
          OracleComp _ ((MPrimGA ℓ Pt + keyIndSpec S).Range (.inl mpq))) >>= fun a =>
        let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
          if c_B'.time ≤ T_B then
            ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
          else pure none
        else pure none))
    (hQF : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inl mpq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inl mpq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel))
    (hQR0 : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inl mpq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inl mpq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
      (c_L.data.regs regKiRem0))
    (hQR1 : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inl mpq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inl mpq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
      (c_L.data.regs regKiRem1))
    (hQB0 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0))
    (hQB1 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1))
    (hQB2 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2)) :
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_q) =
      simulateQ (restrictHonest H)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
          (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
          simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) := by
  intro maxAns p H fOut fB
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hD3P := hParts.2.1
  have hBkLt := G.hBankLt
  have hRhsQ : simulateQ (restrictHonest H)
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) =
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inr (.inl mpq))) :
          OracleComp _ { a // H (.inl mpq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest H)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
            ws.game ws.cAOut (fB <$> if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
              if c_B'.time ≤ T_B then
                ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
              else pure none else pure none)
            (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
            simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
              R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))) := by
    rw [hRunQ, map_bind, mprimHandleLoopHndl_query_bind_mprim, bind_assoc,
      simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictHonest]; rw [bind_map_left]
  rw [hRhsQ] at hQB0 hQB1 hQB2 ⊢
  obtain ⟨c_d, eD, hpcD, hInvD, hT1D, hT2D, hSBD, hRCD, hMemD, _, htD, hFrD⟩ :=
    hmAdvQHandler_mprim_exec (C := C) (maxTime := maxTime) G c_q mpq rem hpcQ hInvQ (by rw [hPtrQ]; omega)
      (by rw [hUnpQ, ← hUnpB]; exact hDec) (by omega)
  rw [eD]
  have hDecC : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regSrcB)) =
      some (.inl mpq, rem) :=
    decode_sum_inl_transfer (by rw [hMemD, hT1D, hSBD, hUnpQ, ← hUnpB]; exact hDec)
  have hD3 := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hD3P c_d hpcD hInvD
    (by rw [hT1D, hSBD, hPtrQ, hLenQ]; omega) (by rw [hT1D, hPtrQ]; omega) hDecC
    (by rw [hSBD, hLenQ]; omega)
  have hCapNe : c_d.data.regs (match mpq with
      | .inl _ => regCap0
      | .inr _ => regCap1) ≠ 0 := by
    rcases mpq with pq | spq
    · have hPos : 0 < c_L.data.regs regCap0 :=
        ((isQueryBoundP_query_bind_iff ..).1 hQB0).1.resolve_left (by simp)
      dsimp only; rw [hFrD _ hm_nm, hFrQ _ hm_nm]; omega
    · have hPos : 0 < c_L.data.regs regCap1 :=
        ((isQueryBoundP_query_bind_iff ..).1 hQB1).1.resolve_left (by simp)
      dsimp only; rw [hFrD _ hm_nm, hFrQ _ hm_nm]; omega
  dsimp only at hD3
  split_ifs at hD3 with hCapZ
  · exfalso; exact hCapNe (by rcases mpq with _ | _ <;> exact hCapZ)
  obtain ⟨cont, cNext, eDisp, hCont⟩ := hD3
  rw [eDisp, simulateQ_bind, simulateQ_spec_query, map_bind]
  dsimp only [restrictHonest]; rw [bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a, ha⟩ _ => ?_
  have hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inl mpq) a :=
    (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2
      (mprimAnsHonest_shortAnsAt mpq a ha)
  obtain ⟨hFitP, hFitOut, htNextB, hOut4, hH'⟩ := hAns a hShB
  have hQFa := ((isQueryBoundP_query_bind_iff ..).1 hQF).2 ⟨a, ha⟩
  have hQR0a := ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 ⟨a, ha⟩
  have hQR1a := ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 ⟨a, ha⟩
  have hQB0a := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 ⟨a, ha⟩
  have hQB1a := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 ⟨a, ha⟩
  have hQB2a := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 ⟨a, ha⟩
  simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNextB, Bool.false_eq_true] at hQFa hQR0a hQR1a hQB0a hQB1a hQB2a ⊢
  exact advLoop_obs_mprim_step (b := b) (ws := ws) (qKind := qKind) (qFin := qFin)
    (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
    dOut_B dOut G hDispB hFitsBQ Inv_loop Inv_hon fuel ih c_B _ c_L c_q c_d snap
    ptr len outR outLen k mpq rem a cont cNext hpB hk hSiteEq hQB hPreTB hFitQ hDec hShB
    rfl hFitP hFitOut htNextB hOut4 hH' hC hFitB hFitS hInvL hInvHon hStg hPh hRegsB hMemB
    hRegsR hMemR hTime hMemQ htQ hLenQ hOutQ hRetQ hFrQ hT2D hSBD hRCD hMemD htD hFrD
    (by rcases mpq with _ | _ <;> exact hCont)
    hQFa hQR0a hQR1a
    (by rcases mpq with _ | _ <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hQB0a)
    (by rcases mpq with _ | _ <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hQB1a)
    hQB2a

private theorem advLoop_obs_ki_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (Inv_loop Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvObsAt (b := b) (r_B := r_B) (w := w) (bankSize := bankSize) (inWords := inWords) (n_ki := n_ki)
        (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC honestChal MP ws qKind qFin stepMax useUnif dOut_B dOut Inv_loop Inv_hon
        fuel c_B c_L snap)
    (c_B c_B' : RAMCfg r_B) (c_L c_q c_h c_ex : HMCfg r_B) (cR' : RAMCfg R.r)
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S) (rem out_R : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + 1 + wordsFor w (c_B.data.regs len) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inr kq, rem))
    (hkLen : (BitCodec.encode kq).length ≤ n_ki)
    (hAns : ∀ (a : KeyIndResponse),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) a →
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hOutLenLe : out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq)
    (hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) (ws.game.decR kq out_R))
    (hc_B' : c_B' =
      let bBits := BitCodec.encode (⟨.inr kq, ws.game.decR kq out_R⟩ :
        Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let wL := packBits w bBits
      { pc := c_B.pc + 1
        data := ⟨Function.update c_B.data.regs outLen bBits.length,
          writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
        time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
        queries := c_B.queries + 1
        touched := c_B.touched ∪
          Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
          Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) })
    (hFitP : Fits w (BitCodec.encode (⟨.inr kq, ws.game.decR kq out_R⟩ :
      Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length)
    (hFitOut : Fits w (c_B.data.regs outR + (packBits w (BitCodec.encode (⟨.inr kq, ws.game.decR kq out_R⟩ :
      Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length))
    (htNextB : c_B'.time ≤ T_B)
    (hH' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hBOutH : c_h.data.regs regBSaveOut = c_q.data.regs regAOut)
    (hBRetH : c_h.data.regs regBSaveRet = c_q.data.regs regRetIdx)
    (hBQLH : c_h.data.regs regBSaveQL = (BitCodec.encode kq).length)
    (hFuelH : c_h.data.regs regKiFuel = c_q.data.regs regKiFuel - 1)
    (hRem0H : c_h.data.regs regKiRem0 =
      if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 - 1 else c_q.data.regs regKiRem0)
    (hRem1H : c_h.data.regs regKiRem1 =
      if keyIndQueryKind kq = 1 then c_q.data.regs regKiRem1 - 1 else c_q.data.regs regKiRem1)
    (hUnpStgH : unpackWords w c_h.data.mem (hmStageBase w) (BitCodec.encode kq).length =
      BitCodec.encode kq)
    (hMem4H : ∀ a < 4 * bankSz w, c_h.data.mem a = c_q.data.mem a)
    (hFrH : ∀ rg ∉ [regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
        regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1],
      c_h.data.regs rg = c_q.data.regs rg)
    (hCanR : BitCodec.encode kq ++ out_R =
      BitCodec.encode (⟨kq, ws.game.decR kq out_R⟩ : Σ q', (keyIndSpec S).Range q'))
    (hInvNextL : Inv_loop (c_L.data.regs regKiFuel - 1)
      (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1))
      ⟨cR'.data, cR'.touched⟩)
    (hInvHonNext : Inv_hon (c_L.data.regs regKiFuel - 1)
      (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1))
      ⟨cR'.data, cR'.touched⟩)
    (hFitR' : RAMDataFits w cR'.data)
    (hpcEx : c_ex.pc = hmPhaseExitPC w bankSize R hr₀ p_B 1)
    (hInvEx : HMGlobalInv w bankSize Q_L c_ex)
    (hStgEx : c_ex.data.regs regStage = hmStageBase w)
    (hPhEx : c_ex.data.regs regKiSavePh = 1)
    (hPLo : hmBankBase w ≤ c_ex.data.regs regAPtr)
    (hPHi : c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ hmBankBase w + bankSize)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R)
    (hRegsEx : ∀ i : Fin R.r, c_ex.data.regs (fR (embHM hr₀ i)) = cR'.data.regs i)
    (hMemBkEx : ∀ a < bankSize, c_ex.data.mem (hmBankBase w + a) = cR'.data.mem a)
    (hMem4Ex : ∀ a, (a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w)) →
      c_ex.data.mem a = c_h.data.mem a)
    (hFrEx : ∀ rg ∉ hmRPhaseMutRegs, (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
      c_ex.data.regs rg = c_h.data.regs rg)
    (hTimeEx : c_ex.time + (T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      (c_L.data.regs regKiFuel - 1) * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_h.data.regs regKiFuel * R.tStep) + 96 * (c_h.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_h.data.regs regKiRem0 * stepMax 0 + c_h.data.regs regKiRem1 * stepMax 1) +
            96 * (c_h.data.regs regKiRem0 * qKind 0 + c_h.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100) +
      (32 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 100) ≤ maxTime)
    (hQFa : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel - 1))
    (hQR0a : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
      (if keyIndQueryKind kq = 0 then c_L.data.regs regKiRem0 - 1 else c_L.data.regs regKiRem0))
    (hQR1a : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
      (if keyIndQueryKind kq = 1 then c_L.data.regs regKiRem1 - 1 else c_L.data.regs regKiRem1))
    (hQB0Ex : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel - 1) ⟨cR'.data, cR'.touched⟩ >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inl _))) (c_ex.data.regs regCap0))
    (hQB1Ex : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel - 1) ⟨cR'.data, cR'.touched⟩ >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inr _))) (c_ex.data.regs regCap1))
    (hQB2Ex : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
        (c_L.data.regs regKiFuel - 1) ⟨cR'.data, cR'.touched⟩ >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inr _)) (c_ex.data.regs regCap2)) :
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ex) =
      simulateQ (restrictHonest H)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B')
          (c_L.data.regs regKiFuel - 1) ⟨cR'.data, cR'.touched⟩ >>= fun p₁ =>
          simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) := by
  intro maxAns p H fOut fB
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  let k : Fin 2 := keyIndQueryKind kq
  let bBits := BitCodec.encode (⟨.inr kq, ws.game.decR kq out_R⟩ :
    Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  have htNextB' : c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length ≤ T_B := by
    rw [hc_B'] at htNextB; exact htNextB
  have hBOutEx : c_ex.data.regs regBSaveOut = c_B.data.regs outR :=
    (hFrEx _ hm_nm hm_ne_emb).trans (hBOutH.trans hOutQ)
  have hBRetEx : c_ex.data.regs regBSaveRet = kSite :=
    (hFrEx _ hm_nm hm_ne_emb).trans (hBRetH.trans hRetQ)
  have hBQLEx : c_ex.data.regs regBSaveQL = (BitCodec.encode kq).length :=
    (hFrEx _ hm_nm hm_ne_emb).trans hBQLH
  have hUnpStgEx : unpackWords w c_ex.data.mem (hmStageBase w) (BitCodec.encode kq).length =
      BitCodec.encode kq := by
    suffices unpackWords w c_ex.data.mem (hmStageBase w) (BitCodec.encode kq).length =
        unpackWords w c_h.data.mem (hmStageBase w) (BitCodec.encode kq).length by
      rw [this, hUnpStgH]
    refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
    rw [unpackWords_length hw0] at hi
    rw [unpackWords_getElem hw0 _ _ _ i hi, unpackWords_getElem hw0 _ _ _ i hi]
    have hAddr : hmStageBase w ≤ hmStageBase w + i / w ∧
        hmStageBase w + i / w < hmStageBase w + bankSz w :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (lt_trans (div_lt_wordsFor hw0 hi) (by
        have := wordsFor_mono w hkLen; omega)) _⟩
    rw [hMem4Ex _ (Or.inr hAddr)]
  have hOutB4 : ∀ ans_eff : KeyIndResponse,
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff →
      c_ex.data.regs regBSaveOut + wordsFor w
        (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 4 * bankSz w := by
    intro ans_eff hShK
    have hShB' := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) kq ans_eff).2 hShK
    obtain ⟨_, _, _, hOut4, _⟩ := hAns ans_eff hShB'
    rw [hBOutEx, ← packBits_length hw0]
    exact ico_hi_le_of_pos (by
      rw [packBits_length hw0]
      have h1 : 1 ≤ (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length := by simp [BitCodec.encode]
      rw [show (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length =
        ((BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length - 1) + 1 by omega,
        wordsFor_succ hw0]
      exact Nat.succ_pos _) hOut4
  obtain ⟨c_disp, ans_eff, eHdlEx, hpcDisp, hInvDisp, _, hRetDisp, hSBDisp, _,
    hHonEq, hMem4Disp, hMemBkDisp, _, htDisp, hFrDisp⟩ :=
    hmHdlExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G c_ex kq out_R ws.game.decR hpcEx hInvEx
      hStgEx hBQLEx hkLen hPLo hPHi hUnpStgEx hUnpEx hCanR hOutB4 (by omega)
  have hAnsEq : ans_eff = ws.game.decR kq out_R := hHonEq hOutLenLe
  subst hAnsEq
  obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
    hmAdvDisp_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hk hSiteEq hFitsBQ c_disp hpcDisp
      (hRetDisp.trans hBRetEx) (by omega)
  rw [eHdlEx, eDispB]
  have hStepNext : RAMStep.next c_B' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
      (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
    rw [hc_B']
    exact ramStepWithin_query_mem_supportAnsAt hpB (by omega) hFitQ hDec (ws.game.decR kq out_R) hShB hFitP hFitOut htNextB'
  have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) fuel c_B' :=
    hC.2 (.next c_B') hStepNext
  have hFitB' : RAMDataFits w c_B'.data := by
    rw [hc_B']
    exact ⟨fun j => by
      by_cases hj : j = outLen
      · subst hj; dsimp only; rw [Function.update_self]; exact hFitP
      · dsimp only; rw [Function.update_of_ne hj]; exact hFitB.1 j,
     memFit_writeWords_packBits hFitB.2 _ _⟩
  have hInvNext : HMGlobalInv w bankSize Q_L cNextB :=
    hmInv_pres_next hInvDisp hMemNext hqNext hTcNext hFrNext
  have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel - 1 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans
      ((hFrEx _ hm_nm hm_ne_emb).trans (hFuelH.trans (congrArg (· - 1) (hFrQ _ hm_nm)))))
  have hRem0Eq : cNextB.data.regs regKiRem0 =
      (if k = 0 then c_L.data.regs regKiRem0 - 1 else c_L.data.regs regKiRem0) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hRem0H, hFrQ _ hm_nm]
  have hRem1Eq : cNextB.data.regs regKiRem1 =
      (if k = 1 then c_L.data.regs regKiRem1 - 1 else c_L.data.regs regKiRem1) := by
    rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hRem1H, hFrQ _ hm_nm]
  have hRemVecEq : ![cNextB.data.regs regKiRem0, cNextB.data.regs regKiRem1] =
      Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1) := by
    funext j
    rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
    have h01 : kv = 0 ∨ kv = 1 := by omega
    rcases h01 with rfl | rfl
    · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk0] at hRem0Eq hRem1Eq ⊢; fin_cases j <;> simp [hRem0Eq, hRem1Eq]
    · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk1] at hRem0Eq hRem1Eq ⊢; fin_cases j <;> simp [hRem0Eq, hRem1Eq]
  have hFuelEqH : cNextB.data.regs regKiFuel = c_h.data.regs regKiFuel :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  have hRem0EqH : cNextB.data.regs regKiRem0 = c_h.data.regs regKiRem0 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  have hRem1EqH : cNextB.data.regs regKiRem1 = c_h.data.regs regKiRem1 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hFrEx _ hm_nm hm_ne_emb))
  have hC0Next : cNextB.data.regs regCap0 = c_ex.data.regs regCap0 :=
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm)
  have hC1Next : cNextB.data.regs regCap1 = c_ex.data.regs regCap1 :=
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm)
  have hC2Next : cNextB.data.regs regCap2 = c_ex.data.regs regCap2 :=
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm)
  rw [← hFuelEq]
  exact ih c_B' cNextB ⟨cR'.data, cR'.touched⟩ hH' hC' hFitB' hFitR'
    (by rw [hFuelEq, hRemVecEq]; exact hInvNextL)
    (by rw [hFuelEq, hRemVecEq]; exact hInvHonNext)
    (by rw [hc_B']; exact hpcNext) hInvNext
    ((hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans hStgEx))
    ((hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans hPhEx))
    (fun j => by
      rw [hc_B']
      by_cases hj : j = outLen
      · subst hj; rw [hOLNext, hSBDisp]; dsimp only; rw [Function.update_self]
      · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
        have := j.isLt
        rw [hFrNext _ hm_ne hNe, hFrDisp _ hm_nm, hFrEx _ hm_nm hm_ne_emb, hFrH _ hm_nm,
          hFrQ _ hm_nm, hRegsB j]
        dsimp only; rw [Function.update_of_ne hj])
    (fun a ha4 => by
      rw [hc_B', hMemNext, hMem4Disp a ha4, hBOutEx]
      by_cases hIn : c_B.data.regs outR ≤ a ∧ a < c_B.data.regs outR + (packBits w bBits).length
      · dsimp only [bBits] at hIn ⊢
        rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
      · dsimp only [bBits] at hIn ⊢
        rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega),
          hMem4Ex a (Or.inl ha4), hMem4H a ha4, hMemQ, hMemB a ha4])
    (fun i => by
      have := i.isLt
      exact (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (hRegsEx i)))
    (fun a ha => by
      rw [hMemNext, hMemBkDisp (hmBankBase w + a) (by omega) (by omega), hMemBkEx a ha])
    (by
      rw [hc_B', hFuelEqH, hRem0EqH, hRem1EqH, hFuelH, hFrQ _ hm_nm]
      rw [hFuelH, hFrQ _ hm_nm] at hTimeEx
      dsimp only [bBits] at htNextB' ⊢
      omega)
    (by rw [hFuelEq]; exact hQFa)
    (by rw [hRem0Eq]; exact hQR0a)
    (by rw [hRem1Eq]; exact hQR1a)
    (by rw [hC0Next, hFuelEq]; exact hQB0Ex)
    (by rw [hC1Next, hFuelEq]; exact hQB1Ex)
    (by rw [hC2Next, hFuelEq]; exact hQB2Ex)

private theorem advLoop_obs_ki {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntH : (advQuerySitesAux 0 R.handleP).length ≤ 256)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hStepFuel : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
      stepFuel w R.tStep R.tStepK ws.game kq ≤ stepMax (keyIndQueryKind kq))
    (hUnifStep : useUnif = true → ∀ k : Fin 2, stepMax k = R.tStep)
    (Inv_loop Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R.tStep R.tStepK ws.game kq ∧
          c.queries ≤ qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < bankSize) ∧
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
            ⟨c.data, c.touched⟩)
    (hStepHon : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_hon (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ p ∈ supportHonest honestChal (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.handleP (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        p.1.length ≤ hndlKeyIndAnsBudget S b 0 kq ∧
        Inv_hon qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) p.2)
    (fuel : ℕ)
    (ih : ∀ c_B c_L snap,
      AdvObsAt (b := b) (r_B := r_B) (w := w) (bankSize := bankSize) (inWords := inWords) (n_ki := n_ki)
        (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC honestChal MP ws qKind qFin stepMax useUnif dOut_B dOut Inv_loop Inv_hon
        fuel c_B c_L snap)
    (c_B : RAMCfg r_B) (c_L c_q : HMCfg r_B) (snap : RAMSnapshot R.r)
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S) (rem : List Bool)
    (hpB : p_B[c_B.pc]? = some (.query ptr len outR outLen))
    (hk : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen))
    (hQB : c_B.queries < Q_B)
    (hPreTB : c_B.time + 1 + wordsFor w (c_B.data.regs len) ≤ T_B)
    (hFitQ : Fits w (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (.inr kq, rem))
    (hAns : ∀ (a : KeyIndResponse),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) a →
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }
      Fits w bBits.length ∧ Fits w (c_B.data.regs outR + (packBits w bBits).length) ∧
        c_B'.time ≤ T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length),
          x < 4 * bankSz w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_B (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (fuel + 1) c_B)
    (hFitB : RAMDataFits w c_B.data) (hFitS : RAMDataFits w snap.data)
    (hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hInvHon : Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = 1)
    (hRegsB : ∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j)
    (hMemB : ∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i)
    (hMemR : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a)
    (hTime : c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * hndlKeyIndAnsBound S b 0 + 200) +
      (if useUnif then 12 * (c_L.data.regs regKiFuel * R.tStep) + 96 * (c_L.data.regs regKiFuel * max (qKind 0) (qKind 1))
       else 12 * (c_L.data.regs regKiRem0 * stepMax 0 + c_L.data.regs regKiRem1 * stepMax 1) +
            96 * (c_L.data.regs regKiRem0 * qKind 0 + c_L.data.regs regKiRem1 * qKind 1)) +
      (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime)
    (hpcQ : c_q.pc = (({} : HndlMPrim1Layout r_B w bankSize R hr₀ p_B)).advQHandlerPC)
    (hInvQ : HMGlobalInv w bankSize Q_L c_q)
    (hMemQ : c_q.data.mem = c_L.data.mem)
    (htQ : c_q.time ≤ c_L.time + 6)
    (hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w)
    (hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len))
    (hRunQ : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) :
          OracleComp _ ((MPrimGA ℓ Pt + keyIndSpec S).Range (.inr kq))) >>= fun a =>
        let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
          if c_B'.time ≤ T_B then
            ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
          else pure none
        else pure none))
    (hQF : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inr kq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inr kq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel))
    (hQR0 : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inr kq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inr kq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
      (c_L.data.regs regKiRem0))
    (hQR1 : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S)
          (MPrimKeyIndInHonest ℓ Pt S b MP)) (.inr (.inr kq))) :
          OracleComp _ { a // MPrimKeyIndInHonest ℓ Pt S b MP (.inr kq) a }) >>= fun ⟨a, _⟩ =>
        let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let wL := packBits w bBits
        let c_B' : RAMCfg r_B :=
          { pc := c_B.pc + 1
            data := ⟨Function.update c_B.data.regs outLen bBits.length,
              writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
            time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
            queries := c_B.queries + 1
            touched := c_B.touched ∪
              Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
              Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
        simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP))
          (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
            if c_B'.time ≤ T_B then
              ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
            else pure none
          else pure none))
      (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
      (c_L.data.regs regKiRem1))
    (hQB0 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0))
    (hQB1 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1))
    (hQB2 : IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut ((fun o => match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B) <$>
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)))
      (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2)) :
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_q) =
      simulateQ (restrictHonest H)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
          (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
          simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) := by
  intro maxAns p H fOut fB
  let remR (f r0 r1 : ℕ) : ℕ :=
    if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
    else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
  have hw0 := G.hw0; have hBkLt := G.hBankLt
  have hOKCur := hC.1
  rw [hpB] at hOKCur
  obtain ⟨hLenEq, hkLen, hUnpEq⟩ := qBufOK_keyInd_extract hw0 hDec (hOKCur hPreTB)
  rw [hUnpB] at hUnpEq
  have hInBank : wordsFor w (BitCodec.encode kq).length + 1 ≤ bankSize := by
    have := wordsFor_mono w hkLen; omega
  have hFuelLPos : 0 < c_L.data.regs regKiFuel :=
    ((isQueryBoundP_query_bind_iff ..).1 hQF).1.resolve_left (by simp)
  let k : Fin 2 := keyIndQueryKind kq
  have hCurLPos : 0 < (![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k := by
    rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
    have h01 : kv = 0 ∨ kv = 1 := by omega
    rcases h01 with rfl | rfl
    · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk0]; exact ((isQueryBoundP_query_bind_iff ..).1 hQR0).1.resolve_left (by simp [hKEq])
    · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
      rw [hk1]; exact ((isQueryBoundP_query_bind_iff ..).1 hQR1).1.resolve_left (by simp [hKEq])
  have hKi := hmAdvQHandler_ki_exec (ℓ := ℓ) (Pt := Pt) (C := C)
    (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
    (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
    G c_q kq hpcQ hInvQ
    ((hFrQ _ hm_nm).trans hStg) (by rw [hPtrQ, hLenQ]; exact hPtrHi4)
    (by rw [hLenQ]; exact hLenEq) hkLen hInBank (by rw [hUnpQ]; exact hUnpEq) (by omega)
  have hNotZero : ¬ (c_q.data.regs regKiFuel = 0 ∨
      (if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 else c_q.data.regs regKiRem1) = 0) := by
    rw [hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]
    push Not; refine ⟨by omega, ?_⟩
    split_ifs with hk0
    · have h : k = 0 := hk0; rw [h] at hCurLPos; simp at hCurLPos; omega
    · have h : k = 1 := by
        rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
        have : kv ≠ 0 := fun hv => hk0 (Fin.ext (by rw [hKEq]; exact hv))
        exact Fin.ext (by dsimp only [k]; rw [hKEq]; omega)
      rw [h] at hCurLPos; simp at hCurLPos; omega
  dsimp only at hKi; simp only [hNotZero, ↓reduceIte] at hKi
  obtain ⟨c_h, eH, hpcH, hInvH, hStgH, hBOutH, hBRetH, hBQLH, hFuelH, hRem0H, hRem1H,
    hUnpStgH, hMem4H, hMemBkH, hqH, htH, hFrH⟩ := hKi
  rw [eH]
  let tFuel := stepFuel w R.tStep R.tStepK ws.game kq
  have htFuelLe : tFuel ≤ stepMax k := hStepFuel kq hkLen
  have hLoadH : ∃ cR₀ : RAMCfg R.r, ramLoad w snap (BitCodec.encode kq) = some cR₀ := by
    unfold ramLoad; dsimp only
    have hFitKL : Fits w (BitCodec.encode kq).length := G.fits_of_lt8 (by have := G.hnLeIO; have := G.hIOLt; omega)
    have hFitW1 : Fits w ((packBits w (BitCodec.encode kq)).length + 1) :=
      G.fits_of_lt8 (by rw [packBits_length hw0]; omega)
    simp [hFitKL, hFitW1]
  obtain ⟨cR₀, hLoadR⟩ := hLoadH
  have hHaltsR : ramRunHaltsAt (primSpec + C) w R.handleP tFuel (qKind k) bankSize
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
      (fun out σ =>
        BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
          Σ q', (keyIndSpec S).Range q') ∧
        Inv_loop (c_L.data.regs regKiFuel - 1)
          (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
            ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1)) σ ∧
        ∀ a ∈ σ.touched, a < bankSize) tFuel cR₀ := by
    refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR
      (fun _ _ hp => hp.2.2) fun o ho => ?_)
    have hInvS : Inv_loop ((c_L.data.regs regKiFuel - 1) + 1)
        ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap := by
      rw [Nat.sub_add_cancel hFuelLPos]; exact hInvL
    obtain ⟨out, c', rfl, ht', hq', hT', hCan', hNext'⟩ :=
      hStepH (c_L.data.regs regKiFuel - 1) _ snap kq hInvS hCurLPos hkLen o ho
    exact ⟨out, c', rfl, ht', hq', hCan', hNext', hT'⟩
  have hFitR0 : RAMDataFits w cR₀.data := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    refine ⟨hFitS.1, fun a => ?_⟩
    dsimp only
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode kq)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
      rcases a with _ | a'
      · simp only [Nat.zero_sub, List.getElem_cons_zero]
        exact G.fits_of_lt8 (by have := G.hnLeIO; have := G.hIOLt; omega)
      · exact packBits_mem_lt _ (List.getElem_mem _)
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hFitS.2 a
  have hMemR0 : ∀ a < bankSize, c_h.data.mem (hmBankBase w + a) = cR₀.data.mem a := fun a ha => by
    rw [hMemBkH a ha]
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR
    dsimp only
    by_cases hIn : a < 1 + (packBits w (BitCodec.encode kq)).length
    · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega),
        writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
    · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega)),
        writeWords_out _ 0 _ a (Or.inr (by simp; omega)), hMemQ]
      exact hMemR a ha
  have hRemDrop : 12 * tFuel + 96 * qKind k +
      remR (c_h.data.regs regKiFuel) (c_h.data.regs regKiRem0) (c_h.data.regs regKiRem1) ≤
      remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) := by
    rw [hFuelH, hRem0H, hRem1H, hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]
    dsimp only [remR]
    cases hU : useUnif
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
      have h01 : kv = 0 ∨ kv = 1 := by omega
      rcases h01 with rfl | rfl
      · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
        rw [hk0] at hCurLPos htFuelLe ⊢
        simp only [Matrix.cons_val_zero] at hCurLPos
        simp only [show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, Fin.reduceEq, ↓reduceIte]
        have h0 : (c_L.data.regs regKiRem0 - 1) * stepMax 0 + stepMax 0 =
            c_L.data.regs regKiRem0 * stepMax 0 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
        have hq0 : (c_L.data.regs regKiRem0 - 1) * qKind 0 + qKind 0 =
            c_L.data.regs regKiRem0 * qKind 0 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
        omega
      · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
        rw [hk1] at hCurLPos htFuelLe ⊢
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hCurLPos
        simp only [show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, Fin.reduceEq, ↓reduceIte]
        have h1 : (c_L.data.regs regKiRem1 - 1) * stepMax 1 + stepMax 1 =
            c_L.data.regs regKiRem1 * stepMax 1 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
        have hq1 : (c_L.data.regs regKiRem1 - 1) * qKind 1 + qKind 1 =
            c_L.data.regs regKiRem1 * qKind 1 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hCurLPos]
        omega
    · simp only [↓reduceIte]
      have htR : tFuel ≤ R.tStep := by rw [← hUnifStep hU k]; exact htFuelLe
      have hqR : qKind k ≤ max (qKind 0) (qKind 1) := by
        rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
        have h01 : kv = 0 ∨ kv = 1 := by omega
        rcases h01 with rfl | rfl
        · have hk0 : k = 0 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
          rw [hk0]; exact Nat.le_max_left _ _
        · have hk1 : k = 1 := Fin.ext (by dsimp only [k]; rw [hKEq]; rfl)
          rw [hk1]; exact Nat.le_max_right _ _
      have hf1 : (c_L.data.regs regKiFuel - 1) * R.tStep + R.tStep =
          c_L.data.regs regKiFuel * R.tStep := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
      have hf2 : (c_L.data.regs regKiFuel - 1) * max (qKind 0) (qKind 1) + max (qKind 0) (qKind 1) =
          c_L.data.regs regKiFuel * max (qKind 0) (qKind 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
      omega
  have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR
  have hqR0 : cR₀.queries = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  have hpcR0 : cR₀.pc = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  have hFuelSub : (c_L.data.regs regKiFuel - 1) * (64 * n_ki + 21 * maxAns + 200) +
      (64 * n_ki + 21 * maxAns + 200) =
      c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hFuelLPos]
  dsimp only [maxAns, remR] at hRemDrop hFuelSub
  let nextM : KeyIndResponse → RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
    fun a snap' =>
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let wL := packBits w bBits
      let c_B' : RAMCfg r_B :=
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bBits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
          time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
      mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut (fB <$> if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
          if c_B'.time ≤ T_B then
            ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
          else pure none else pure none)
        (c_L.data.regs regKiFuel - 1) snap' >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)
  let contM : List Bool → RAMCfg R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
    fun out_R cR' => nextM (ws.game.decR kq out_R) ⟨cR'.data, cR'.touched⟩
  let dfltM : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
    nextM (ws.game.decR kq []) (RAMSnapshot.empty R.r)
  have hRhsEq : simulateQ (restrictHonest H)
      (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
        (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) =
      simulateQ (restrictHonest H)
        (simulateQ (embedChalHndl ℓ Pt C)
          (ramRunWithin (spec := primSpec + C) w RAMMacros.none R.handleP tFuel tFuel cR₀) >>=
          fun res => match res with | some (out_R, cR') => contM out_R cR' | none => dfltM) := by
    rw [hRunQ, map_bind, ← Nat.sub_add_cancel hFuelLPos, mprimHandleLoopHndl_query_bind_ki, bind_assoc]
    have hEvEq : evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.handleP tFuel snap
        (ws.game.encQ kq) =
        (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty R.r)) <$>
          ramRunWithin (spec := primSpec + C) w RAMMacros.none R.handleP tFuel tFuel cR₀ := by
      rw [hGameEnc]
      unfold evalRAMPhase
      rw [ramRunPhase_eq_ramExec, hLoadR]; dsimp only
      rw [← ramRunWithin_eq_ramExec w R.handleP tFuel tFuel cR₀ (by omega), map_eq_bind_pure_comp]
      refine bind_congr fun o => by cases o <;> rfl
    rw [hEvEq, simulateQ_map, bind_map_left]
    congr 2; funext o; cases o <;> rfl
  rw [hRhsEq] at hQB0 hQB1 hQB2 ⊢
  refine hmRPhase_obs (R := R) (T₀ := tFuel) (Q₀ := qKind k) (maxTime := maxTime) MP G (1 : Fin 3) hQCntH _ fOut contM dfltM tFuel cR₀ c_h hHaltsR hFitR0
    (by rw [hpcH, hpcR0]; rfl) hInvH hStgH
    ((hFrH _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
    (fun i => by
      have hR := (hFrH _ (by have := i.isLt; exact hm_nm)).trans
        ((hFrQ _ (by have := i.isLt; exact hm_nm)).trans (hRegsR i))
      unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; exact hR)
    hMemR0 (by rw [htR0, hqR0]; omega)
    (by rw [hFrH _ hm_nm, hFrQ _ hm_nm]; exact hQB0)
    (by rw [hFrH _ hm_nm, hFrQ _ hm_nm]; exact hQB1)
    (by rw [hFrH _ hm_nm, hFrQ _ hm_nm]; exact hQB2) ?_
  intro out_R cR' c_ex ⟨hCanR, hInvNextL, _⟩ hMemS hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi
    hUnpEx hRegsEx hMemBkEx hMem4Ex hFrEx htEx hQB0Ex hQB1Ex hQB2Ex
  have hMemEv : (out_R, ⟨cR'.data, cR'.touched⟩) ∈ supportHonest honestChal
      (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.handleP tFuel snap
        (BitCodec.encode kq)) := by
    have hEvEq : evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.handleP tFuel snap
        (BitCodec.encode kq) =
        (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty R.r)) <$>
          ramRunWithin (spec := primSpec + C) w RAMMacros.none R.handleP tFuel tFuel cR₀ := by
      unfold evalRAMPhase
      rw [ramRunPhase_eq_ramExec, hLoadR]; dsimp only
      rw [← ramRunWithin_eq_ramExec w R.handleP tFuel tFuel cR₀ (by omega), map_eq_bind_pure_comp]
      refine bind_congr fun o => by cases o <;> rfl
    rw [hEvEq]
    have hMapMem : (out_R, ⟨cR'.data, cR'.touched⟩) ∈ support (simulateQ (restrictHonest H)
        (simulateQ (embedChalHndl ℓ Pt C)
          ((fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty R.r)) <$>
            ramRunWithin (spec := primSpec + C) w RAMMacros.none R.handleP tFuel tFuel cR₀))) := by
      rw [simulateQ_map, simulateQ_map, support_map, Set.mem_image]
      exact ⟨some (out_R, cR'), hMemS, rfl⟩
    exact support_embedChalHndl_restrictHonest_l1 (ansC := ansC) hPrimHon _ hMapMem
  have hInvHonS : Inv_hon ((c_L.data.regs regKiFuel - 1) + 1)
      ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap := by
    rw [Nat.sub_add_cancel hFuelLPos]; exact hInvHon
  obtain ⟨hOutLenLe, hInvHonNext⟩ :=
    hStepHon (c_L.data.regs regKiFuel - 1) _ snap kq hInvHonS hCurLPos hkLen _ hMemEv
  have hShAns : ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq (ws.game.decR kq out_R) := by
    change (BitCodec.encode (⟨kq, ws.game.decR kq out_R⟩ : Σ q', (keyIndSpec S).Range q')).length ≤
      (BitCodec.encode kq).length + hndlKeyIndAnsBudget S b 0 kq
    rw [← hCanR, List.length_append]
    exact Nat.add_le_add_left hOutLenLe _
  have hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) (.inr kq) (ws.game.decR kq out_R) :=
    (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) kq (ws.game.decR kq out_R)).2 hShAns
  obtain ⟨hFitP, hFitOut, htNextB, _, hH'⟩ := hAns (ws.game.decR kq out_R) hShB
  have hQFa := ((isQueryBoundP_query_bind_iff ..).1 hQF).2 ⟨ws.game.decR kq out_R, hShAns⟩
  have hQR0a := ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 ⟨ws.game.decR kq out_R, hShAns⟩
  have hQR1a := ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 ⟨ws.game.decR kq out_R, hShAns⟩
  simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNextB, contM, nextM] at hQFa hQR0a hQR1a hQB0Ex hQB1Ex hQB2Ex ⊢
  exact advLoop_obs_ki_step (b := b) (ws := ws) (qKind := qKind) (qFin := qFin)
    (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
    dOut_B dOut G hDispB hFitsBQ hWordsKi Inv_loop Inv_hon fuel ih c_B _ c_L c_q c_h c_ex cR'
    ptr len outR outLen kSite kq rem out_R hpB hk hSiteEq hQB hPreTB hFitQ hDec hkLen hAns
    hOutLenLe hShB rfl hFitP hFitOut htNextB hH' hC hFitB hRegsB hMemB hMemQ hOutQ hRetQ hFrQ
    hBOutH hBRetH hBQLH hFuelH hRem0H hRem1H hUnpStgH hMem4H hFrH hCanR hInvNextL hInvHonNext
    hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi hUnpEx hRegsEx hMemBkEx hMem4Ex hFrEx
    (by rw [htR0, hqR0] at htEx; omega)
    (by simpa only [↓reduceIte] using hQFa)
    (by
      rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
      have h01 : kv = 0 ∨ kv = 1 := by omega
      rcases h01 with rfl | rfl
      · simpa only [hKEq, show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, decide_true, ↓reduceIte] using hQR0a
      · simpa only [hKEq, show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, Fin.reduceEq, decide_false,
          Bool.false_eq_true, ↓reduceIte] using hQR0a)
    (by
      rcases hKEq : keyIndQueryKind kq with ⟨kv, hkv⟩
      have h01 : kv = 0 ∨ kv = 1 := by omega
      rcases h01 with rfl | rfl
      · simpa only [hKEq, show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, Fin.reduceEq, decide_false,
          Bool.false_eq_true, ↓reduceIte] using hQR1a
      · simpa only [hKEq, show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, decide_true, ↓reduceIte] using hQR1a)
    hQB0Ex hQB1Ex hQB2Ex

private theorem advLoop_obs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget} {In Out : Type} [BitCodec Out]
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T_B Q_B Sp_B : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    {qKind : Fin 2 → ℕ} {qFin : ℕ} {stepMax : Fin 2 → ℕ} {useUnif : Bool}
    (dOut_B : Bool) (dOut : Out)
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (hQCntH : (advQuerySitesAux 0 R.handleP).length ≤ 256)
    (hQCntF : (advQuerySitesAux 0 R.finishP).length ≤ 256)
    (hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192)
    (hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hWordsKi : wordsFor w n_ki + 1 ≤ bankSize)
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (hStepFuel : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
      stepFuel w R.tStep R.tStepK ws.game kq ≤ stepMax (keyIndQueryKind kq))
    (hUnifStep : useUnif = true → ∀ k : Fin 2, stepMax k = R.tStep)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R.tStep R.tStepK ws.game kq ∧
          c.queries ≤ qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < bankSize) ∧
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
            ⟨c.data, c.touched⟩)
    (hStepHon : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_hon (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ p ∈ supportHonest honestChal (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.handleP (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        p.1.length ≤ hndlKeyIndAnsBudget S b 0 kq ∧
        Inv_hon qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) p.2)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let ansB := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let H_in := MPrimKeyIndInHonest ℓ Pt S b MP
    let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq
    let remR (f r0 r1 : ℕ) : ℕ :=
      if useUnif then 12 * (f * R.tStep) + 96 * (f * max (qKind 0) (qKind 1))
      else 12 * (r0 * stepMax 0 + r1 * stepMax 1) + 96 * (r0 * qKind 0 + r1 * qKind 1)
    let fOut : Option (List Bool × HMCfg r_B) → Out := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    ∀ (fuel : ℕ) (c_B : RAMCfg r_B) (c_L : HMCfg r_B) (snap : RAMSnapshot R.r),
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_B Q_B Sp_B ansB
        (fun s => ∀ a ∈ s, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B →
      MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B →
      RAMDataFits w c_B.data →
      RAMDataFits w snap.data →
      Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
      Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap →
      c_L.pc = L.advBasePC + c_B.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = 1 →
      (∀ j : Fin r_B, c_L.data.regs (embA1 j) = c_B.data.regs j) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_B.data.mem a) →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = snap.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = snap.data.mem a) →
      c_L.time + ((T_B - c_B.time) + (Q_B - c_B.queries) * 512 +
        c_L.data.regs regKiFuel * (64 * n_ki + 21 * maxAns + 200) +
        remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
        (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ maxTime →
      let X_cur := fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B
      let rhs := simulateQ (restrictHonest H)
        (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
          ws.game ws.cAOut X_cur (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
          simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))
      IsQueryBoundP (simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
        (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel) →
      IsQueryBoundP (simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
        (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
        (c_L.data.regs regKiRem0) →
      IsQueryBoundP (simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B))
        (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
        (c_L.data.regs regKiRem1) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2) →
      fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L) =
        rhs := by
  intro L maxAns p ansB H H_in qBufOK remR fOut fB
  suffices hAll : ∀ fuel c_B c_L snap,
      AdvObsAt (b := b) (r_B := r_B) (w := w) (bankSize := bankSize) (inWords := inWords) (n_ki := n_ki)
        (Q_L := Q_L) (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
        (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime)
        (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B) (R := R) (hr₀ := hr₀) (p_B := p_B)
        ansC honestChal MP ws qKind qFin stepMax useUnif dOut_B dOut Inv_loop Inv_hon
        fuel c_B c_L snap from hAll
  intro fuel
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt
  have hNodup : List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hm_ne, hm_ne, hm_ne⟩, ⟨hm_ne, hm_ne⟩, hm_ne⟩
  have hDisjA : ∀ j : Fin r_B, embA1 (r_R := rChain) j ∉
      ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := fun j => by
    have := j.isLt; exact hm_nm
  induction fuel with
  | zero => intro _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
    intro c_B c_L snap hH hC hFitB hFitS hInvL hInvHon hpcL hInv hStg hPh hRegsB hMemB hRegsR
      hMemR hTime X_cur rhs hQF hQR0 hQR1 hQB0 hQB1 hQB2
    dsimp only [rhs, X_cur] at hQB0 hQB1 hQB2 ⊢
    have hCls := adv_step_classify_at (MPrimGA ℓ Pt + keyIndSpec S) (MPrimGA ℓ Pt + C)
      (embA1 (r_R := rChain) (r_A := r_B)) embA1_injective
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB hNodup hDisjA (maxTime_L := maxTime)
      hAdvU hH hpcL hRegsB hMemB
    cases hCls with
    | detStep c_B' hStep hH' htB' hqB' hExec =>
      have hFitB' : RAMDataFits w c_B'.data :=
        (ramDataFits_ramStepWithin hFitB (by rw [hStep]; simp)).1 c_B' rfl
      have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB fuel c_B' :=
        hC.2 (.next c_B') (by rw [hStep, supportAnsAt_pure]; rfl)
      have hT_lt : c_B.time < T_B := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => have := hH'.1; omega
      obtain ⟨c_L', eL, hpc', hRegsB', hFr', hMem4', hMemHi', htL', hqL', hTc'⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B' := by
        rw [ramRunWithin, hStep]; simp
      rw [hRunEq] at hQF hQR0 hQR1 hQB0 hQB1 hQB2 ⊢
      rw [eL]
      have hInv' := advStep_det_preserves_hmInv hFitB' hInv hFr' hMem4' hMemHi' hqL' hTc'
      have hFuelE : c_L'.data.regs regKiFuel = c_L.data.regs regKiFuel := hFr' _ hm_ne_emb
      have hR0E : c_L'.data.regs regKiRem0 = c_L.data.regs regKiRem0 := hFr' _ hm_ne_emb
      have hR1E : c_L'.data.regs regKiRem1 = c_L.data.regs regKiRem1 := hFr' _ hm_ne_emb
      have hC0E : c_L'.data.regs regCap0 = c_L.data.regs regCap0 := hFr' _ hm_ne_emb
      have hC1E : c_L'.data.regs regCap1 = c_L.data.regs regCap1 := hFr' _ hm_ne_emb
      have hC2E : c_L'.data.regs regCap2 = c_L.data.regs regCap2 := hFr' _ hm_ne_emb
      rw [← hFuelE] at hQB0 hQB1 hQB2 ⊢
      exact ih c_B' c_L' snap hH' hC' hFitB' hFitS
        (by rw [hFuelE, hR0E, hR1E]; exact hInvL) (by rw [hFuelE, hR0E, hR1E]; exact hInvHon)
        hpc' hInv' ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh) hRegsB' hMem4'
        (fun i => (hFr' _ hm_ne_emb).trans (hRegsR i))
        (fun a ha => (hMemHi' (hmBankBase w + a) (by unfold hmBankBase; omega)).trans (hMemR a ha))
        (by rw [htL', htB', hqB', hFuelE, hR0E, hR1E]; omega)
        (hFuelE ▸ hQF) (hR0E ▸ hQR0) (hR1E ▸ hQR1) (hC0E ▸ hQB0) (hC1E ▸ hQB1) (hC2E ▸ hQB2)
    | randStep d s c_B_next hpR htLe hStep hH' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
          ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c_B.data.regs s))) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (Fin (c_B.data.regs s + 1))) >>=
            fun v => ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel (c_B_next v)) := by
        rw [ramRunWithin, hStep]; simp
      have hMapEq : fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
          ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c_B.data.regs s))) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (Fin (c_B.data.regs s + 1))) >>=
            fun v => fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel (c_B_next v)) := by
        rw [hRunEq, map_bind]
      have hInEq : simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S) H_in) (.inl (c_B.data.regs s))) :
              OracleComp _ (Fin (c_B.data.regs s + 1))) >>=
            fun v => simulateQ (restrictHonest H_in)
              (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel (c_B_next v))) := by
        rw [hRunEq, simulateQ_bind, simulateQ_spec_query]; rfl
      have hRhsEq : simulateQ (restrictHonest H)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
            ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B)
            (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
            simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
              R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inl (c_B.data.regs s))) :
              OracleComp _ (Fin (c_B.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictHonest H)
              (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
                ws.game ws.cAOut (fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel (c_B_next v))
                (c_L.data.regs regKiFuel) snap >>= fun p₁ =>
                simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
                  R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))) := by
        rw [hMapEq]
        change simulateQ (restrictHonest H)
          (((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl (c_B.data.regs s))) : OracleComp _ _) >>= _) >>= _) = _
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; rfl
      rw [hInEq] at hQF hQR0 hQR1
      rw [hRhsEq] at hQB0 hQB1 hQB2 ⊢
      rw [eL, simulateQ_bind, simulateQ_spec_query, map_bind]
      change ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inl (c_B.data.regs s))) :
          OracleComp _ _) >>= _) = _
      refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
      have hStepV : RAMStep.next (c_B_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
          (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
        rw [hStep]
        simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff,
          simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨v, by simp [restrictAnsAt], rfl⟩
      have hMemB_next : (c_B_next v).data.mem = c_B.data.mem := by
        have hMem : RAMStep.next (c_B_next v) ∈
            support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none T_B p_B c_B) := by
          rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        unfold ramStepWithin ramStep at hMem
        simp only [hpR, ramInstrPreCost, htLe, ↓reduceIte, mem_support_bind_iff] at hMem
        obtain ⟨w', hw', hEq⟩ := hMem
        simp only [support_pure, Set.mem_singleton_iff] at hw'
        obtain ⟨v', _, rfl⟩ := hw'
        split_ifs at hEq
        · simp only [htLe, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hEq
          injection hEq with hCfg; rw [hCfg]; rfl
        · simp only [support_pure, Set.mem_singleton_iff] at hEq; cases hEq
      have hFitB' : RAMDataFits w (c_B_next v).data :=
        (ramDataFits_ramStepWithin hFitB (by
          rw [hStep]; exact (mem_support_bind_iff ..).2 ⟨v, by simp, by simp⟩)).1 (c_B_next v) rfl
      have hC' : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p_B T_B ansB
          fuel (c_B_next v) := hC.2 (.next (c_B_next v)) hStepV
      obtain ⟨hpc', hRegsB', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      have hInv' := advStep_det_preserves_hmInv hFitB' hInv hFr'
        (fun a ha => (congrFun hMem' a).trans (hMemB_next ▸ hMemB a ha)) (fun a _ => congrFun hMem' a) hqL'
        (by rw [hTc']; exact Finset.subset_union_left)
      have hFuelE : (c_L_next v).data.regs regKiFuel = c_L.data.regs regKiFuel := hFr' _ hm_ne_emb
      have hR0E : (c_L_next v).data.regs regKiRem0 = c_L.data.regs regKiRem0 := hFr' _ hm_ne_emb
      have hR1E : (c_L_next v).data.regs regKiRem1 = c_L.data.regs regKiRem1 := hFr' _ hm_ne_emb
      have hC0E : (c_L_next v).data.regs regCap0 = c_L.data.regs regCap0 := hFr' _ hm_ne_emb
      have hC1E : (c_L_next v).data.regs regCap1 = c_L.data.regs regCap1 := hFr' _ hm_ne_emb
      have hC2E : (c_L_next v).data.regs regCap2 = c_L.data.regs regCap2 := hFr' _ hm_ne_emb
      rw [← hFuelE]
      exact ih (c_B_next v) (c_L_next v) snap (hH' v) hC' hFitB' hFitS
        (by rw [hFuelE, hR0E, hR1E]; exact hInvL) (by rw [hFuelE, hR0E, hR1E]; exact hInvHon)
        hpc' hInv' ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh) hRegsB'
        (fun a ha => (congrFun hMem' a).trans (hMemB_next ▸ hMemB a ha))
        (fun i => (hFr' _ hm_ne_emb).trans (hRegsR i))
        (fun a ha => (congrFun hMem' _).trans (hMemR a ha))
        (by obtain ⟨htN, hqN⟩ := hNextProps v; rw [htL', htN, hqN, hFuelE, hR0E, hR1E]; omega)
        (by rw [hFuelE]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQF).2 v)
        (by rw [hR0E]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 v)
        (by rw [hR1E]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 v)
        (by rw [hC0E, hFuelE]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 v)
        (by rw [hC1E, hFuelE]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 v)
        (by rw [hC2E, hFuelE]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 v)
    | querySite ptr len outR outLen kSite gq rem hpB hSite hQB hPreTB hFitQ hPtr4 _ hDec hAns hExec =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      have hFitsK : Fits w kSite := lt_trans hk hFitsBQ
      obtain ⟨c_q, eQ, hpcQ, hMemQ, hqQ, hTcQ, htQ, hPtrQ, hLenQ, hOutQ, hRetQ, hFrQ⟩ :=
        hExec hFitsK (by omega)
      have hInvQ : HMGlobalInv w bankSize Q_L c_q := hmInv_pres_q hInv hMemQ hqQ hTcQ hFrQ
      have hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) := by
        rw [hMemQ, hPtrQ, hLenQ]
      have hPtrWFPos : 1 ≤ wordsFor w (c_B.data.regs len) := by
        have h1 : 1 ≤ c_B.data.regs len := by
          cases hU : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) with
          | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
          | cons _ _ =>
            have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
        rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]
        exact Nat.succ_pos _
      have hPtrHi4 : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz w :=
        ico_hi_le_of_pos hPtrWFPos hPtr4
      have hUnpB : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
          unpackWords w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) := by
        refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
        rw [unpackWords_length hw0] at hi
        rw [unpackWords_getElem hw0 _ _ _ i hi,
          unpackWords_getElem hw0 _ _ _ i hi]
        exact congrArg (fun v => Nat.testBit v (i % w))
          (hMemB (c_B.data.regs ptr + i / w) (by have := div_lt_wordsFor hw0 hi; omega)).symm
      have hRunQ : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B =
          ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr gq)) :
              OracleComp _ ((MPrimGA ℓ Pt + keyIndSpec S).Range gq)) >>= fun a =>
            let bBits := BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
            let wL := packBits w bBits
            let c_B' : RAMCfg r_B :=
              { pc := c_B.pc + 1
                data := ⟨Function.update c_B.data.regs outLen bBits.length,
                  writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
                time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
                queries := c_B.queries + 1
                touched := c_B.touched ∪
                  Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
                  Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
            if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
              if c_B'.time ≤ T_B then
                ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
              else pure none
            else pure none) := by
        have hPreT' : c_B.time + (1 + wordsFor w (c_B.data.regs len)) ≤ T_B := by omega
        rw [ramRunWithin]; unfold ramStepWithin ramStep
        simp only [hpB, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
        by_cases hF : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ∧
            Fits w (c_B.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length)
        · by_cases hT : c_B.time + 1 + wordsFor w (c_B.data.regs len) +
              (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ T_B <;>
            simp [hF, hT, Finset.union_assoc]
        · simp [hF]
      have hInQ : simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B (fuel + 1) c_B) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec S) H_in) (.inr gq)) :
              OracleComp _ { a // H_in gq a }) >>= fun ⟨a, _⟩ =>
            let bBits := BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
            let wL := packBits w bBits
            let c_B' : RAMCfg r_B :=
              { pc := c_B.pc + 1
                data := ⟨Function.update c_B.data.regs outLen bBits.length,
                  writeWords c_B.data.mem (c_B.data.regs outR) wL⟩
                time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + wL.length
                queries := c_B.queries + 1
                touched := c_B.touched ∪
                  Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
                  Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + wL.length) }
            simulateQ (restrictHonest H_in)
              (if Fits w bBits.length ∧ Fits w (c_B.data.regs outR + wL.length) then
                if c_B'.time ≤ T_B then
                  ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B fuel c_B'
                else pure none
              else pure none)) := by
        rw [hRunQ, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]; rw [bind_map_left]
      rw [hInQ] at hQF hQR0 hQR1
      rw [eQ]
      rcases gq with mpq | kq
      · exact advLoop_obs_mprim (ℓ := ℓ) (Pt := Pt) (C := C) (ws := ws) (qKind := qKind) (qFin := qFin)
          (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
          dOut_B dOut G hDispB hFitsBQ Inv_loop Inv_hon fuel ih c_B c_L c_q snap
          ptr len outR outLen kSite mpq rem hpB hk hSiteEq hQB (by omega) hFitQ hPtrWFPos hDec hAns hC
          hFitB hFitS hInvL hInvHon hStg hPh hRegsB hMemB hRegsR hMemR hTime
          hpcQ hInvQ hMemQ htQ hPtrQ hLenQ hOutQ hRetQ hFrQ hUnpQ hPtrHi4 hUnpB hRunQ
          hQF hQR0 hQR1 hQB0 hQB1 hQB2
      · exact advLoop_obs_ki (ℓ := ℓ) (Pt := Pt) (C := C) (ws := ws) (qKind := qKind) (qFin := qFin)
          (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) (Sp_B := Sp_B)
          dOut_B dOut G hQCntH hDispB hFitsBQ hNE_W hWordsKi hPrimHon hGameEnc hStepFuel hUnifStep
          Inv_loop Inv_hon hStepH hStepHon fuel ih c_B c_L c_q snap
          ptr len outR outLen kSite kq rem hpB hk hSiteEq hQB hPreTB hFitQ hDec hAns hC
          hFitB hFitS hInvL hInvHon hStg hPh hRegsB hMemB hRegsR hMemR hTime
          hpcQ hInvQ hMemQ htQ hPtrQ hLenQ hOutQ hRetQ hFrQ hUnpQ hPtrHi4 hUnpB hRunQ
          hQF hQR0 hQR1 hQB0 hQB1 hQB2
    | haltSite ptr len outBits c_B' _ hStep _ hUnpEq hPreT _ hPtr4 hPost hExec =>
      exact advLoop_obs_halt (ℓ := ℓ) (Pt := Pt) (C := C) (ws := ws) (qKind := qKind) (qFin := qFin)
        (stepMax := stepMax) (useUnif := useUnif) (T_B := T_B) (Q_B := Q_B) dOut_B dOut G hQCntF hNE_W
        hWireAOut hWireOut Inv_loop hFinH fuel c_B c_B' c_L snap ptr len outBits
        hFitS hInvL hInv hStg hRegsR hMemR hTime hStep hUnpEq hPreT hPtr4 hPost hExec hQB0 hQB1 hQB2

end AdvLoop

/-! ## §3. Unified 1-Stage `MPrim` Core & Concrete `KemIndCca` / `HkdfPrf` Linkers -/

section CoreAndConcreteLinkers

private theorem ramRunWithin_halt_time_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.time ≤ maxTime
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
    rw [ramRunWithin, mem_support_bind_iff] at h
    obtain ⟨st, hst, hcont⟩ := h
    cases st with
    | fault => simp at hcont
    | next c' => exact ramRunWithin_halt_time_le hcont
    | halt out' c' =>
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
      obtain ⟨rfl, rfl⟩ := hcont
      unfold ramStepWithin at hst
      cases hP : p[c.pc]? with
      | none => rw [hP] at hst; simp at hst
      | some instr =>
        rw [hP] at hst; dsimp only at hst
        split_ifs at hst with hPre
        · rw [mem_support_bind_iff] at hst
          obtain ⟨s, _, hs⟩ := hst
          cases s with
          | fault => simp at hs
          | next _ => dsimp only at hs; split_ifs at hs <;> simp at hs
          | halt _ _ =>
            dsimp only at hs
            split_ifs at hs with ht
            · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs
              exact hs.2 ▸ ht
            · simp at hs
        · simp at hst

private theorem p_length_lt_pow_of_bits_l1 {r_B w D_B : ℕ} (p_B : RAMProgram r_B)
    (hDB : Fits w D_B) (hBits : ramProgramBits p_B ≤ D_B) : p_B.length < 2 ^ w := by
  have hSum : ∀ xs : RAMProgram r_B, xs.length ≤ (xs.map MainSecurity.ramInstrBits).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons hd tl ih =>
      have := ramInstrBits_ge_six hd
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := hSum p_B; unfold Fits at hDB; unfold ramProgramBits at hBits; omega

private theorem advQuerySites_eq_countQuery_l1 {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = countQuery p
  | _, [] => rfl
  | pc, instr :: rest => by
    cases instr <;> simp [advQuerySitesAux, countQuery, advQuerySites_eq_countQuery_l1 (pc + 1) rest]

private theorem hndlLink1MPrim_time_le
    {S : Setup} {b : QueryBudget} {inWords n_ki maxAns nIO T_B cAdvK : ℕ}
    {T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1 : ℕ}
    (hInW : inWords ≤ nIO) (hnKi : n_ki ≤ nIO) (hMaxA : maxAns ≤ nIO)
    (hTu : 2 * T_unif + 16 * (qInit + b.q_total * max qk0 qk1 + qFin) + 64 ≤ pqxdhRAMTime S b nIO)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro nIO)
    (hTimeU : tInit + b.q_total * tStep + tFin ≤ T_unif)
    (hTimeS : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split) :
    let useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
    let bankSize := min T_unif T_split + nIO + 2
    (10 * (inWords + 1) + 22) + (12 * tInit + 96 * qInit + 16) + 2 +
      (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
        (if useUnif then 12 * (b.q_total * tStep) + 96 * (b.q_total * max qk0 qk1)
         else 12 * (c0 * sk0 + c1 * sk1) + 96 * (c0 * qk0 + c1 * qk1)) +
        (12 * tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤
      2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK := by
  intro useUnif bankSize
  have hTH : T_B + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b b.q_ro nIO) +
      1024 * ((b.q_total + 1) * (nIO + 1)) ≤ pqxdhTimeH S b b.q_ro T_B nIO := by
    unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit MainSecurity.linkOverhead; dsimp only
    split_ifs with hC
    · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
    · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
  have hPerQ : b.q_total * (64 * n_ki + 21 * maxAns + 712) ≤ 800 * ((b.q_total + 1) * (nIO + 1)) := by
    have h1 : 64 * n_ki + 21 * maxAns + 712 ≤ 800 * (nIO + 1) := by
      clear * - hnKi hMaxA; omega
    calc b.q_total * (64 * n_ki + 21 * maxAns + 712)
        ≤ b.q_total * (800 * (nIO + 1)) := Nat.mul_le_mul_left _ h1
      _ = 800 * (b.q_total * (nIO + 1)) := by ring
      _ ≤ 800 * ((b.q_total + 1) * (nIO + 1)) :=
          Nat.mul_le_mul_left 800 (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hSplit : b.q_total * (64 * n_ki + 21 * maxAns + 200) + (b.q_total + cAdvK) * 512 =
      b.q_total * (64 * n_ki + 21 * maxAns + 712) + 512 * cAdvK := by ring
  have hFix : 43 * nIO + 154 ≤ 200 * ((b.q_total + 1) * (nIO + 1)) := by
    have : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  dsimp only [useUnif, bankSize]
  by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro
  · simp only [hC, decide_true, ↓reduceIte] at hTH ⊢
    have := Nat.min_le_left T_unif T_split
    omega
  · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte] at hTH ⊢
    have := Nat.min_le_right T_unif T_split
    omega

/-- **Unified 1-stage `MPrimGA ℓ Pt` passthrough Word-RAM linker (`hndlLink1MPrim_core`).** -/
theorem hndlLink1MPrim_core {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In : Type} [BitCodec In]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_in n_ki nIO T_B D_B cAdvK qChalR qPrimR : ℕ}
    {ansC : C.Domain → ℕ}
    {honestIn : In → Prop}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {chalPreds : Fin 2 → (primSpec + C).Domain → Bool}
    (hWin : RAMWordWindow w)
    (hDB : Fits w D_B)
    (hnIn : n_in ≤ ramWireMin) (hnKiMin : ramWireMin ≤ n_ki)
    (hnKiIO : n_ki ≤ nIO) (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hNE_Out : ShortAnsNonemptyAt (MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC))
    (hPred0 : ∀ q, chalPreds 0 q = match q with | .inl _ => false | .inr _ => true)
    (hPred1 : ∀ q, chalPreds 1 q = match q with | .inl _ => true | .inr _ => false)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Bool)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault false)
    (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEq : ws.game = keyIndGame S)
    (R : OracleRAMTransducer)
    (hCert : HndlMPrimCert1 D_tight R)
    (hQCnt : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget ansC) honestIn honestChal chalPreds ![qChalR, qPrimR] ws R
      (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    ∃ (g_B X_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (g_nat : In → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) X_B g_B ∧
      B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B ∧
      TargetRAMWithin (MPrimGA ℓ Pt + C) w n_in (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        ((qPrimR + cAdvK) + cAdvK + qChalR) (pqxdhDescH D_tight D_B) g_nat ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inl (.inl _))) (qPrimR + cAdvK)) ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inl (.inr _))) cAdvK) ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inr _)) qChalR) ∧
      (∀ x : In, honestIn x → (BitCodec.encode x).length ≤ n_in →
        simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP)) (g_nat x) =
          simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
            (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total)) := by
  obtain ⟨⟨g_B_fn, hGB_ki, hGB_mp, ⟨Sp_B, r_B, p_B, dOut_B, hBitsB, hRunB0⟩, hSimB⟩, hFitB⟩ := hB
  obtain ⟨hHaltsB_wrap, hCanonB_wrap, hEqB_wrap⟩ := hRunB0 () (by decide)
  obtain ⟨c_B0, hLoadB0, hRunB_wrap⟩ := hHaltsB_wrap
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) q ≤
        ansBudgetSum (mprimAnsBudget ℓ) (HndlHop1Wrap.hndlKeyIndAnsBudget S b) q := fun q => by
    rcases q with mpq | kq
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_zero_le_wrap S b kq
  have hRunB := ramRunHaltsAt_mono_ans hAnsLe hRunB_wrap
  have hCanonB := ramCanonQueriesWhere_mono_ans hAnsLe (hCanonB_wrap c_B0 hLoadB0)
  have hEqB := eqOnAnsAt_mono_ans hAnsLe hEqB_wrap
  obtain ⟨T_unif, T_split, qInit, qFin, qKind, hTu, hTs, _, hTimeU, ⟨htStepKLen, hKindSum⟩, hChainH⟩ :=
    hRes.budgetAndChain
  have hr₀ : R.r ≤ 20 := by
    obtain ⟨_, _, _, _, _, _, _, _, hRaw, -⟩ := hCert
    have hEq := hRaw.r_eq; unfold numRegs at hEq; omega
  let bankSize := min T_unif T_split + nIO + 2
  let inWords := wordsFor w n_in
  let maxAns := hndlKeyIndAnsBound S b 0
  let qPrimEff := min qPrimR (min T_unif T_split)
  let qChalEff := min qChalR (min T_unif T_split)
  let Q_L := (qPrimEff + cAdvK) + cAdvK + qChalEff
  let T_out := 2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK
  let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimEff cAdvK qChalEff
    b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) R hr₀ p_B
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hw0 : 0 < w := by have := hWin.1; omega
  have hPowSub : 16 * bankSz w = 2 ^ w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by have := hWin.1; omega]
  have hBankLeMin : bankSize ≤ min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2 := by
    dsimp only [bankSize]; omega
  have hQLFit : Fits w Q_L := by
    unfold Fits; dsimp only [Q_L, qPrimEff, qChalEff]; omega
  have hInWLeKi : inWords ≤ n_ki :=
    (wordsFor_le_self w n_in).trans (hnIn.trans hnKiMin)
  have G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L :=
    { hw := hWin
      hBankGe := by dsimp only [bankSize]; omega
      hBank16 := by omega
      hInWords := by dsimp only [bankSize]; omega
      hnLeIO := hnKiIO
      hAnsLeIO := hnAnsIO
      hIOLt := hIOLt
      hQLFit := hQLFit }
  have hWordsKi : wordsFor w n_ki + 1 ≤ bankSize := by
    have := wordsFor_le_self w n_ki; dsimp only [bankSize]; omega
  have hQCntI : (advQuerySitesAux 0 R.initP).length ≤ 256 := by
    rw [advQuerySites_eq_countQuery_l1]; omega
  have hQCntH : (advQuerySitesAux 0 R.handleP).length ≤ 256 := by
    rw [advQuerySites_eq_countQuery_l1]; omega
  have hQCntF : (advQuerySitesAux 0 R.finishP).length ≤ 256 := by
    rw [advQuerySites_eq_countQuery_l1]; omega
  have hLenB_lt : p_B.length < 2 ^ w :=
    p_length_lt_pow_of_bits_l1 p_B hDB (le_trans (Nat.le_add_right _ _) hBitsB)
  have hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length :=
    lt_of_le_of_lt (advQuerySitesAux_len_le 0 p_B) hLenB_lt
  have hDispB : advDispFuel (advQuerySitesAux 0 p_B).length ≤ 192 :=
    advDispFuel_le_of_lt_pow (by decide : 1 ≤ 192)
      (lt_of_lt_of_le hFitsBQ (Nat.pow_le_pow_right (by decide) hWin.2))
  have hBitsL : ramProgramBits p + (BitCodec.encode false).length ≤ pqxdhDescH D_tight D_B := by
    rw [encode_bool_len]
    exact hndlMPrim1Prog_ramProgramBits_le hWin (G.fits_of_lt8 (by have := G.hBankLt; omega))
      (G.fits_of_lt8 (by have := G.hBankLt; have := G.hInWords; omega))
      (G.fits_of_lt8 (by omega)) hDB R hr₀ hCert p_B (le_trans (Nat.le_add_right _ _) hBitsB)
  let useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n_ki
  have hStepFuel : ∀ kq : KeyIndQuery S, (BitCodec.encode kq).length ≤ n_ki →
      stepFuel w R.tStep R.tStepK ws.game kq ≤ stepMax (keyIndQueryKind kq) := by
    intro kq hLen; dsimp only [stepMax]; unfold stepFuel
    split_ifs
    · rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
    · rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
      · rw [hKeq] at htStepKLen; simp at htStepKLen
      · refine le_trans (Nat.min_le_right _ _) ?_
        have hKVal : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
        have hLtLen : (keyIndQueryKind kq).val < (hd :: tl).length := by
          rw [← hKeq, htStepKLen]; exact (keyIndQueryKind kq).isLt
        have hGetD : (hd :: tl).getD (ws.game.kind kq) R.tStep =
            (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
          simp [List.getD, hKVal, List.getElem?_eq_getElem hLtLen]
        have hMulLe : MainSecurity.runnerIOK * ((ws.game.encQ kq).length / w + 1) ≤ ramKindIO w n_ki := by
          unfold ramKindIO; rw [hGameEq]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
        rw [hGetD]; exact Nat.add_le_add_left hMulLe _
  have hUnifStep : useUnif = true → ∀ k : Fin 2, stepMax k = R.tStep := by
    intro hU k; dsimp only [useUnif] at hU; rw [decide_eq_true_eq] at hU
    dsimp only [stepMax]; simp [hU]
  have hTimeTot :
      (10 * (inWords + 1) + 22) + (12 * R.tInit + 96 * qInit + 16) + 2 +
        (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
          (if useUnif then 12 * (b.q_total * R.tStep) + 96 * (b.q_total * max (qKind 0) (qKind 1))
           else 12 * (keyIndKindCounts b 0 * stepMax 0 + keyIndKindCounts b 1 * stepMax 1) +
             96 * (keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1)) +
          (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ T_out := by
    rw [Fin.sum_univ_two] at hKindSum
    have h0 := hndlLink1MPrim_time_le (S := S) (b := b) (inWords := inWords) (n_ki := n_ki)
      (maxAns := maxAns) (nIO := nIO) (T_B := T_B) (cAdvK := cAdvK)
      (T_unif := T_unif) (T_split := T_split) (qInit := qInit) (qFin := qFin)
      (qk0 := qKind 0) (qk1 := qKind 1) (c0 := keyIndKindCounts b 0) (c1 := keyIndKindCounts b 1)
      (tInit := R.tInit) (tStep := R.tStep) (tFin := R.tFin)
      (sk0 := R.tStepK.getD 0 0 + ramKindIO w n_ki) (sk1 := R.tStepK.getD 1 0 + ramKindIO w n_ki)
      (hInWLeKi.trans hnKiIO) hnKiIO hnAnsIO hTu hTs hTimeU hKindSum
    dsimp only [useUnif, stepMax] at h0 ⊢
    by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro <;>
      simp only [hC, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h0 ⊢ <;>
      exact h0
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n_ki bankSize
    (ansBudgetSum primAnsBudget ansC)
  let Inv_hon := HndlRAMHandleLoopHonestResp ws R w RAMMacros.none 2 n_ki
    (hndlKeyIndAnsBudget S b 0) honestChal
  have hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R.tStep R.tStepK ws.game kq ∧
          c.queries ≤ qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < bankSize) ∧
          BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
            Σ q', (keyIndSpec S).Range q') ∧
          Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
            ⟨c.data, c.touched⟩ := by
    intro qRem' rem snap kq hInvL hPos hLen o ho
    have hK : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
    have hEnc : ws.game.encQ kq = BitCodec.encode kq := by rw [hGameEq]; rfl
    obtain ⟨out, c, rfl, ht, hq, _, hT, hCan, hNext⟩ :=
      hInvL.2 kq (keyIndQueryKind kq) hK hPos (by rw [hEnc]; exact hLen) o (by rw [hEnc]; exact ho)
    exact ⟨out, c, rfl, ht, hq, hT, congrArg (BitCodec.encode kq ++ ·) hCan, hNext⟩
  have hStepHon : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (kq : KeyIndQuery S),
      Inv_hon (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ n_ki →
      ∀ p' ∈ supportHonest honestChal (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
            R.handleP (stepFuel w R.tStep R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        p'.1.length ≤ hndlKeyIndAnsBudget S b 0 kq ∧
        Inv_hon qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) p'.2 := by
    intro qRem' rem snap kq hIH hPos hLen p' hp'
    have hK : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
    have hEnc : ws.game.encQ kq = BitCodec.encode kq := by rw [hGameEq]; rfl
    obtain ⟨_, hLenLe, hNext⟩ :=
      hIH kq (keyIndQueryKind kq) hK hPos (by rw [hEnc]; exact hLen) p' (by rw [hEnc]; exact hp')
    exact ⟨hLenLe, hNext⟩
  have hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
          (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail) := by
    intro qRem rem snap bOut hInvL o ho
    have hbLen : (ws.cAOut.encode bOut).length ≤ n_ki := by
      rw [hWireAOut, encode_bool_len]; unfold ramWireMin at hnKiMin; omega
    have hFP := match qRem, hInvL with | 0, h => h bOut hbLen | _ + 1, h => h.1 bOut hbLen
    rw [hWireAOut] at hFP
    obtain ⟨out, c, rfl, ht, hq, _, hT, y, tail, hDec⟩ := hFP o ho
    rw [hWireOutDec] at hDec
    exact ⟨out, c, rfl, ht, hq, hT, y, tail, hDec⟩
  have hCap0Fit : Fits w (qPrimEff + cAdvK) := lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit
  have hCap1Fit : Fits w cAdvK := lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit
  have hCap2Fit : Fits w qChalEff := lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit
  have hCnt0Fit : Fits w (keyIndKindCounts b 0) :=
    lt_of_le_of_lt (Nat.min_le_right _ _) hFuelFit
  have hCnt1Fit : Fits w (keyIndKindCounts b 1) :=
    lt_of_le_of_lt (Nat.min_le_right _ _) hFuelFit
  have hFitB0 : RAMDataFits w c_B0.data := by
    refine ⟨fun j => ?_, fun a => ?_⟩
    · rw [ramLoad_regs_zero hLoadB0]; exact Nat.two_pow_pos w
    · exact ramLoad_mem_lt hLoadB0 (fun _ => Nat.two_pow_pos w) a
  have htB0 : c_B0.time = 0 := ramLoad_time_zero hLoadB0
  have hqB0 : c_B0.queries = 0 := by
    unfold ramLoad at hLoadB0; dsimp only at hLoadB0; split_ifs at hLoadB0; cases hLoadB0; rfl
  have hpcB0 : c_B0.pc = 0 := by
    unfold ramLoad at hLoadB0; dsimp only at hLoadB0; split_ifs at hLoadB0; cases hLoadB0; rfl
  have hMemB0 : ∀ a < 4 * bankSz w, (0 : ℕ) = c_B0.data.mem a := fun a _ => by
    unfold ramLoad at hLoadB0; dsimp only at hLoadB0; split_ifs at hLoadB0; cases hLoadB0
    have hEncU : (BitCodec.encode () : List Bool) = [] := rfl
    have hW0 : wordsFor w 0 = 0 := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
    have hPk0 : packBits w [] = [] := by unfold packBits; simp only [List.length_nil, hW0]; rfl
    dsimp only; rw [hEncU, hPk0]
    rcases a with _ | _ <;> simp [writeWords, RAMSnapshot.empty, RAMData.zero]
  have hRegsB0 : ∀ j : Fin r_B, (0 : ℕ) = c_B0.data.regs j := fun j =>
    (ramLoad_regs_zero hLoadB0 j).symm
  let g_nat : In → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool := fun x =>
    evalOracleRAM (spec := MPrimGA ℓ Pt + C) w RAMMacros.none p false T_out x
  let X_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B dOut_B T_B ()
  refine ⟨g_B_fn (), X_B, g_nat, hEqB, hSimB,
    ⟨8 * bankSz w, _, p, false, hBitsL, fun x hx => ⟨?_, rfl⟩⟩,
    fun x => by
      have h0 := hndlMPrim1Prog_queryBound (ℓ := ℓ) (Pt := Pt) (C := C) (r_B := r_B)
        w bankSize inWords maxAns qPrimEff cAdvK qChalEff
        b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) T_out
        (by have := hWin.1; omega) R hr₀ p_B ⟨0, by decide⟩ false x
      change IsQueryBoundP (g_nat x) _ (qPrimEff + cAdvK) at h0
      refine (isQueryBoundP_mono_pred _ (fun q hq => ?_) h0).mono (by dsimp only [qPrimEff]; omega)
      rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl,
    fun x => by
      have h1 := hndlMPrim1Prog_queryBound (ℓ := ℓ) (Pt := Pt) (C := C) (r_B := r_B)
        w bankSize inWords maxAns qPrimEff cAdvK qChalEff
        b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) T_out
        (by have := hWin.1; omega) R hr₀ p_B ⟨1, by decide⟩ false x
      change IsQueryBoundP (g_nat x) _ cAdvK at h1
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) h1
      rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl,
    fun x => by
      have h2 := hndlMPrim1Prog_queryBound (ℓ := ℓ) (Pt := Pt) (C := C) (r_B := r_B)
        w bankSize inWords maxAns qPrimEff cAdvK qChalEff
        b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) T_out
        (by have := hWin.1; omega) R hr₀ p_B ⟨2, by decide⟩ false x
      change IsQueryBoundP (g_nat x) _ qChalEff at h2
      refine (isQueryBoundP_mono_pred _ (fun q hq => ?_) h2).mono (by dsimp only [qChalEff]; omega)
      rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl,
    fun x hHonX hx => ?_⟩
  · -- TargetRAMWithin halting at `x`
    have hWFx : wordsFor w (BitCodec.encode x).length ≤ inWords := wordsFor_mono w hx
    have hLoadEx : ∃ c₀ : HMCfg r_B, ramLoad w (RAMSnapshot.empty _) (BitCodec.encode x) = some c₀ := by
      unfold ramLoad; dsimp only
      have h1 : Fits w (BitCodec.encode x).length := G.fits_of_lt8 (by have := G.hIOLt; omega)
      have h2 : Fits w ((packBits w (BitCodec.encode x)).length + 1) :=
        G.fits_of_lt8 (by rw [packBits_length hw0]; have := G.hBankLt; have := G.hInWords; omega)
      simp [h1, h2]
    have hLoadREx : ∃ cR₀ : RAMCfg R.r, ramLoad w (RAMSnapshot.empty R.r) (BitCodec.encode x) = some cR₀ := by
      unfold ramLoad; dsimp only
      have h1 : Fits w (BitCodec.encode x).length := G.fits_of_lt8 (by have := G.hIOLt; omega)
      have h2 : Fits w ((packBits w (BitCodec.encode x)).length + 1) :=
        G.fits_of_lt8 (by rw [packBits_length hw0]; have := G.hBankLt; have := G.hInWords; omega)
      simp [h1, h2]
    obtain ⟨c₀, hLoad0⟩ := hLoadEx
    obtain ⟨cR₀, hLoadR0⟩ := hLoadREx
    have hExecHalt : ∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (ramExec (spec := MPrimGA ℓ Pt + C) w p T_out c₀),
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_out ∧
          c_end.queries ≤ (qPrimR + cAdvK) + cAdvK + qChalR ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
          ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) := by
      obtain ⟨c_init, eBoot, hpcI, hInvI, hCap0I, hCap1I, hCap2I, hFuelI, hRem0I, hRem1I, hPhI,
        hStgI, hRegsRI, hRegsBI, hMemRI, hMem4I, _, htI⟩ :=
        hmBoot_exec (spec := MPrimGA ℓ Pt + C) (maxTime := T_out) G le_rfl hCap0Fit hCap1Fit hCap2Fit
          hFuelFit hCnt0Fit hCnt1Fit hWFx hLoad0 hLoadR0 (by omega)
      rw [eBoot]
      have hHaltsInit : ramRunHaltsAt (primSpec + C) w R.initP R.tInit qInit bankSize
          (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
          (fun _ σ => Inv_loop b.q_total (keyIndKindCounts b) σ ∧ ∀ a ∈ σ.touched, a < bankSize)
          R.tInit cR₀ := by
        refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR0
          (fun _ _ hp => hp.2) fun o ho => ?_)
        obtain ⟨out, c', rfl, ht', hq', _, hT', _, hLoop'⟩ :=
          hChainH x (by rw [hWireIn]; omega) o (by rw [hWireIn]; exact ho)
        exact ⟨out, c', rfl, ht', hq', hLoop', hT'⟩
      have hFitR0 : RAMDataFits w cR₀.data :=
        ⟨fun i => by rw [ramLoad_regs_zero hLoadR0]; exact Nat.two_pow_pos w,
         fun a => ramLoad_mem_lt hLoadR0 (fun _ => Nat.two_pow_pos w) a⟩
      have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR0
      have hqR0 : cR₀.queries = 0 := by
        unfold ramLoad at hLoadR0; dsimp only at hLoadR0; split_ifs at hLoadR0; cases hLoadR0; rfl
      have hpcR0 : cR₀.pc = 0 := by
        unfold ramLoad at hLoadR0; dsimp only at hLoadR0; split_ifs at hLoadR0; cases hLoadR0; rfl
      have hTimeLe : ∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
          (ramExec (spec := MPrimGA ℓ Pt + C) w p T_out c_init),
          ∀ out c_end, o = some (out, c_end) → c_end.time ≤ T_out := by
        intro o ho out c_end rfl
        have hS := supportAnsAt_subset_support _ _ ho
        rw [← ramRunWithin_eq_ramExec w p T_out T_out c_init (by omega)] at hS
        exact ramRunWithin_halt_time_le hS
      intro o ho
      suffices hNoT : ∃ out c_end, o = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
          ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) by
        obtain ⟨out, c_end, hEq, hq, hTc, hDec⟩ := hNoT
        exact ⟨out, c_end, hEq, hTimeLe o ho out c_end hEq,
          Nat.le_trans hq (by dsimp only [Q_L, qPrimEff, qChalEff]; omega), hTc, hDec⟩
      refine hmRPhase_halts (R := R) (T₀ := R.tInit) (Q₀ := qInit) (maxTime := T_out) G (0 : Fin 3) hQCntI _
        (fun res => ∃ out c_end, res = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
          ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (fun c_end hq hTc => ⟨[false], c_end, rfl, hq, hTc, false, [], rfl⟩)
        R.tInit cR₀ c_init hHaltsInit hFitR0 (by rw [hpcI, hpcR0]; rfl) hInvI hStgI hPhI
        (fun i => by rw [ramLoad_regs_zero hLoadR0]; exact hRegsRI i) hMemRI
        (by rw [htR0, hqR0]; omega) ?_ o ho
      intro _ cR1 c_ix ⟨hInvL0, _⟩ hFitR1 hpcIx hInvIx hStgIx _ _ _ _ hRegsRIx hMemRIx hMem4Ix
        hFrIx htIx
      obtain ⟨c_adv0, eIx, hpcAdv0, hMemAdv0, hqAdv0, hTcAdv0, htAdv0, hPhAdv0, hFrAdv0⟩ :=
        hmInitExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := T_out) c_ix hpcIx hInvIx.hO
          (by rw [htR0, hqR0] at htIx; omega)
      rw [eIx]
      have hInvAdv0 : HMGlobalInv w bankSize Q_L c_adv0 :=
        { hZ := (hFrAdv0 _ hm_ne).trans hInvIx.hZ
          hO := (hFrAdv0 _ hm_ne).trans hInvIx.hO
          hW := (hFrAdv0 _ hm_ne).trans hInvIx.hW
          hBank := (hFrAdv0 _ hm_ne).trans hInvIx.hBank
          hBankSz := (hFrAdv0 _ hm_ne).trans hInvIx.hBankSz
          hMemFit := hMemAdv0 ▸ hInvIx.hMemFit
          hTouched := hTcAdv0 ▸ hInvIx.hTouched
          hCap0Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap0Fit
          hCap1Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap1Fit
          hCap2Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap2Fit
          hFuelFit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hFuelFit
          hRem0Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hRem0Fit
          hRem1Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hRem1Fit
          hQSum := by
            rw [hqAdv0, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne]; exact hInvIx.hQSum }
      have hFuelA0 : c_adv0.data.regs regKiFuel = b.q_total :=
        (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hFuelI)
      have hRem0A0 : c_adv0.data.regs regKiRem0 = keyIndKindCounts b 0 :=
        (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem0I)
      have hRem1A0 : c_adv0.data.regs regKiRem1 = keyIndKindCounts b 1 :=
        (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem1I)
      have hRemVecA0 : ![c_adv0.data.regs regKiRem0, c_adv0.data.regs regKiRem1] = keyIndKindCounts b := by
        funext j; fin_cases j <;> simp [hRem0A0, hRem1A0]
      exact advLoop_halts (ℓ := ℓ) (Pt := Pt) (C := C) (ws := ws) (qKind := qKind) (qFin := qFin)
        (stepMax := stepMax) (useUnif := useUnif) G hQCntH hQCntF hDispB hFitsBQ hNE_W hWordsKi
        hStepFuel hUnifStep Inv_loop hStepH hFinH
        (fun res => ∃ out c_end, res = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
          ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (fun c_end hq hTc => ⟨[false], c_end, rfl, hq, hTc, false, [], rfl⟩)
        (fun out c_end hq hTc hDec => ⟨out, c_end, rfl, hq, hTc, hDec⟩)
        T_B c_B0 c_adv0 ⟨cR1.data, cR1.touched⟩ hRunB hCanonB hFitB0 hFitR1
        (by rw [hFuelA0, hRemVecA0]; exact hInvL0)
        (by rw [hpcAdv0, hpcB0, Nat.add_zero]) hInvAdv0
        ((hFrAdv0 _ hm_ne).trans hStgIx) hPhAdv0
        (fun j => by
          have := j.isLt
          rw [hFrAdv0 _ hm_ne, hFrIx _ hm_nm hm_ne_emb, hRegsBI j, hRegsB0 j])
        (fun a ha4 => by rw [hMemAdv0, hMem4Ix a (Or.inl ha4), hMem4I a ha4, hMemB0 a ha4])
        (fun i => by have := i.isLt; rw [hFrAdv0 _ hm_ne, hRegsRIx i])
        (fun a ha => by rw [hMemAdv0, hMemRIx a ha])
        (by
          rw [hFuelA0, hRem0A0, hRem1A0, htB0, hqB0, Nat.sub_zero, Nat.sub_zero]
          rw [htR0, hqR0] at htIx
          dsimp only [maxAns] at hTimeTot; dsimp only
          omega)
    obtain ⟨c₀', hL', hR'⟩ := ramPhaseHaltsStepAt_of_ramExec hNE_Out hLoad0 (S := 8 * bankSz w)
      (Q := (qPrimR + cAdvK) + cAdvK + qChalR)
      (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) hExecHalt
    exact ⟨c₀', hL', ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hR'⟩
  · -- Honest observational equivalence at `x`
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let H_in := MPrimKeyIndInHonest ℓ Pt S b MP
    let fOut : Option (List Bool × HMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault false bs | none => false
    let fB : Option (List Bool × RAMCfg r_B) → Bool := fun o =>
      match o with | some (bs, _) => decodeOrDefault dOut_B bs | none => dOut_B
    have hWFx : wordsFor w (BitCodec.encode x).length ≤ inWords := wordsFor_mono w hx
    have hLoadEx : ∃ c₀ : HMCfg r_B, ramLoad w (RAMSnapshot.empty _) (BitCodec.encode x) = some c₀ := by
      unfold ramLoad; dsimp only
      have h1 : Fits w (BitCodec.encode x).length := G.fits_of_lt8 (by have := G.hIOLt; omega)
      have h2 : Fits w ((packBits w (BitCodec.encode x)).length + 1) :=
        G.fits_of_lt8 (by rw [packBits_length hw0]; have := G.hBankLt; have := G.hInWords; omega)
      simp [h1, h2]
    have hLoadREx : ∃ cR₀ : RAMCfg R.r, ramLoad w (RAMSnapshot.empty R.r) (BitCodec.encode x) = some cR₀ := by
      unfold ramLoad; dsimp only
      have h1 : Fits w (BitCodec.encode x).length := G.fits_of_lt8 (by have := G.hIOLt; omega)
      have h2 : Fits w ((packBits w (BitCodec.encode x)).length + 1) :=
        G.fits_of_lt8 (by rw [packBits_length hw0]; have := G.hBankLt; have := G.hInWords; omega)
      simp [h1, h2]
    obtain ⟨c₀, hLoad0⟩ := hLoadEx
    obtain ⟨cR₀, hLoadR0⟩ := hLoadREx
    have hXBEq : X_B = fB <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0 := by
      dsimp only [X_B, evalOracleRAM, fB]
      rw [ramRunPhase_eq_ramExec, hLoadB0]; dsimp only
      rw [← ramRunWithin_eq_ramExec w p_B T_B T_B c_B0 (by omega), map_eq_bind_pure_comp]
      refine bind_congr fun o => by
        cases o with
        | none => rfl
        | some p =>
          dsimp only [Function.comp_def, decodeOrDefault]
          cases BitCodec.decode (α := Bool) p.1 <;> rfl
    have hGnatEq : simulateQ (restrictHonest H) (g_nat x) =
        fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p T_out c₀) := by
      dsimp only [g_nat, evalOracleRAM, fOut]
      rw [ramRunPhase_eq_ramExec, hLoad0]; dsimp only
      rw [simulateQ_bind, map_eq_bind_pure_comp]
      refine bind_congr fun o => by
        cases o with
        | none => rfl
        | some p =>
          dsimp only [Function.comp_def, decodeOrDefault]
          cases BitCodec.decode (α := Bool) p.1 <;> rfl
    -- Pull `AdvGameBounded` from `B.1.run` to `simulateQ (restrictHonest H_in) (ramRunWithin ... c_B0)`
    have hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n_ki B.1.run := by
      rw [hGameEq]; exact keyIndBoundedAdv_advGameBounded B hFitB
    have hSimHInEq : simulateQ (restrictHonest H_in) X_B = simulateQ (restrictHonest H_in) (g_B_fn ()) :=
      restrictHonest_eq_of_eqOnAnsAt mprimKeyIndInHonest_shortAnsAt hEqB
    have hQF : IsQueryBoundP (simulateQ (restrictHonest H_in)
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0))
        (fun q => q matches .inr (.inr _)) b.q_total := by
      have h1 := isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv (S := S) (b := b) (MP := MP)
        (fun q => q.isRight) (fun _ => by simp) (g_B_fn ()) (hSimB ▸ hAdvBnd.1)
      rw [← hSimHInEq, hXBEq, simulateQ_map, isQueryBoundP_map_iff] at h1
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) h1
    have hQR0 : IsQueryBoundP (simulateQ (restrictHonest H_in)
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0))
        (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
        (keyIndKindCounts b 0) := by
      have h1 := isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv (S := S) (b := b) (MP := MP)
        (isGameKind ws.game 0) (fun _ => by simp [isGameKind]) (g_B_fn ())
        (hSimB ▸ hAdvBnd.2.1 0)
      rw [← hSimHInEq, hXBEq, simulateQ_map, isQueryBoundP_map_iff] at h1
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) h1
      rcases q with _ | (_ | kq)
      · simp at hq
      · simp at hq
      · simp only [isGameKind, hGameEq, keyIndGame, decide_eq_true_eq] at hq ⊢
        exact congrArg Fin.val hq
    have hQR1 : IsQueryBoundP (simulateQ (restrictHonest H_in)
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0))
        (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
        (keyIndKindCounts b 1) := by
      have h1 := isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv (S := S) (b := b) (MP := MP)
        (isGameKind ws.game 1) (fun _ => by simp [isGameKind]) (g_B_fn ())
        (hSimB ▸ hAdvBnd.2.1 1)
      rw [← hSimHInEq, hXBEq, simulateQ_map, isQueryBoundP_map_iff] at h1
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) h1
      rcases q with _ | (_ | kq)
      · simp at hq
      · simp at hq
      · simp only [isGameKind, hGameEq, keyIndGame, decide_eq_true_eq] at hq ⊢
        exact congrArg Fin.val hq
    -- Obtain all 3 class `IsQueryBoundP` bounds on `simulateQ (restrictHonest H) (mprimEval1Hndl ... X_B ...)`
    have hCongrG : simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total) =
        simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws (g_B_fn ()) x b.q_total) :=
      mprimEval1Hndl_honest_congr_adv MP hPrimHon R w n_ki b.q_total (keyIndKindCounts b)
        (hndlKeyIndAnsBudget S b 0) ws (by rw [hGameEq]; rfl) (by rw [hGameEq]; rfl)
        hRes.honestResp hEqB (hSimB ▸ hAdvBnd) hHonX
    have hKindSum2 : R.tInit +
        (keyIndKindCounts b 0 * (R.tStepK.getD 0 0 + ramKindIO w n_ki) +
         keyIndKindCounts b 1 * (R.tStepK.getD 1 0 + ramKindIO w n_ki)) + R.tFin ≤ T_split := by
      simpa [Fin.sum_univ_two] using hKindSum
    have hQB0_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inl (.inl _))) (qPrimEff + cAdvK) := by
      rw [hCongrG]
      have hK1 : IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
            (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (g_B_fn ())) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            (chalPreds 1) q = true) qPrimEff := by
        dsimp only [qPrimEff]
        by_cases hLe : qPrimR ≤ min T_unif T_split
        · rw [min_eq_left hLe]
          have h := hRes.queryCaps x hHonX (by rw [hWireIn]; omega) B.1.run hAdvBnd B.2 1
          rwa [hSimB] at h
        · rw [min_eq_right (le_of_not_ge hLe)]
          have h := isQueryBoundP_evalKernel_min_fuel_l1 (S := S) (b := b) (w := w) (n_ki := n_ki)
            ansC (chalPreds 1) ws hGameEq R hTimeU htStepKLen hKindSum2 B.1.run hAdvBnd x
          rwa [hSimB] at h
      have h1 := isQueryBoundP_mprimEval1Hndl_prim_or_chal MP ansC honestChal R w ws (g_B_fn ())
        x b.q_total qPrimEff cAdvK (chalPreds 1) true (fun h => by cases h)
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp) hK1
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) h1
      rcases q with _ | ((pq | _) | _) <;> simp [hPred1] at hq ⊢
    have hQB1_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inl (.inr _))) cAdvK := by
      rw [hCongrG]
      have h1 := isQueryBoundP_restrictHonest_of (H := H) (m := cAdvK)
        (fun q => match q with | .inr (.inl (.inr _)) => true | _ => false)
        (mprimEval1Hndl ℓ Pt R w ws (g_B_fn ()) x b.q_total)
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢)
          (isQueryBoundP_mprimEval1Hndl_sess R w ws (g_B_fn ()) x b.q_total cAdvK
            (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp)))
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) h1
    have hQB2_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inr _)) qChalEff := by
      rw [hCongrG]
      have hK0 : IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
            (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (g_B_fn ())) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            (chalPreds 0) q = true) qChalEff := by
        dsimp only [qChalEff]
        by_cases hLe : qChalR ≤ min T_unif T_split
        · rw [min_eq_left hLe]
          have h := hRes.queryCaps x hHonX (by rw [hWireIn]; omega) B.1.run hAdvBnd B.2 0
          rwa [hSimB] at h
        · rw [min_eq_right (le_of_not_ge hLe)]
          have h := isQueryBoundP_evalKernel_min_fuel_l1 (S := S) (b := b) (w := w) (n_ki := n_ki)
            ansC (chalPreds 0) ws hGameEq R hTimeU htStepKLen hKindSum2 B.1.run hAdvBnd x
          rwa [hSimB] at h
      have h1 := isQueryBoundP_mprimEval1Hndl_prim_or_chal MP ansC honestChal R w ws (g_B_fn ())
        x b.q_total qChalEff cAdvK (chalPreds 0) false (fun _ pq => hPred0 (.inl pq))
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp) hK0
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) (h1.mono (by simp))
      rcases q with _ | ((_ | _) | cq) <;> simp [hPred0] at hq ⊢
    -- Step 1: boot + `initP` (`hmRPhase_obs`) + `initExit` + `advLoop_obs`
    rw [hGnatEq]
    obtain ⟨c_init, eBoot, hpcI, hInvI, hCap0I, hCap1I, hCap2I, hFuelI, hRem0I, hRem1I, hPhI,
      hStgI, hRegsRI, hRegsBI, hMemRI, hMem4I, _, htI⟩ :=
      hmBoot_exec (spec := MPrimGA ℓ Pt + C) (maxTime := T_out) G le_rfl hCap0Fit hCap1Fit hCap2Fit
        hFuelFit hCnt0Fit hCnt1Fit hWFx hLoad0 hLoadR0 (by omega)
    rw [eBoot]
    have hHaltsInit : ramRunHaltsAt (primSpec + C) w R.initP R.tInit qInit bankSize
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
        (fun _ σ => Inv_loop b.q_total (keyIndKindCounts b) σ ∧ ∀ a ∈ σ.touched, a < bankSize)
        R.tInit cR₀ := by
      refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR0
        (fun _ _ hp => hp.2) fun o ho => ?_)
      obtain ⟨out, c', rfl, ht', hq', _, hT', _, hLoop'⟩ :=
        hChainH x (by rw [hWireIn]; omega) o (by rw [hWireIn]; exact ho)
      exact ⟨out, c', rfl, ht', hq', hLoop', hT'⟩
    have hFitR0 : RAMDataFits w cR₀.data :=
      ⟨fun i => by rw [ramLoad_regs_zero hLoadR0]; exact Nat.two_pow_pos w,
       fun a => ramLoad_mem_lt hLoadR0 (fun _ => Nat.two_pow_pos w) a⟩
    have htR0 : cR₀.time = 0 := ramLoad_time_zero hLoadR0
    have hqR0 : cR₀.queries = 0 := by
      unfold ramLoad at hLoadR0; dsimp only at hLoadR0; split_ifs at hLoadR0; cases hLoadR0; rfl
    have hpcR0 : cR₀.pc = 0 := by
      unfold ramLoad at hLoadR0; dsimp only at hLoadR0; split_ifs at hLoadR0; cases hLoadR0; rfl
    let loopCont : RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool := fun snap =>
      mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut X_B b.q_total snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)
    have hTopEq : simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total) =
        simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C)
            (ramRunWithin (spec := primSpec + C) w RAMMacros.none R.initP R.tInit R.tInit cR₀) >>=
            fun res => match res with
              | some (_, cR') => loopCont ⟨cR'.data, cR'.touched⟩
              | none => loopCont (RAMSnapshot.empty R.r)) := by
      unfold mprimEval1Hndl
      rw [hWireIn]
      have hEvEq : evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (BitCodec.encode x) =
          (fun o => Option.rec ([], RAMSnapshot.empty R.r)
            (fun (p : List Bool × RAMCfg R.r) => (p.1, ⟨p.2.data, p.2.touched⟩)) o) <$>
            ramRunWithin (spec := primSpec + C) w RAMMacros.none R.initP R.tInit R.tInit cR₀ := by
        unfold evalRAMPhase
        rw [ramRunPhase_eq_ramExec, hLoadR0]; dsimp only
        rw [← ramRunWithin_eq_ramExec w R.initP R.tInit R.tInit cR₀ (by omega), map_eq_bind_pure_comp]
        refine bind_congr fun o => by cases o <;> rfl
      rw [hEvEq, simulateQ_map, bind_map_left]
      congr 2; funext o; cases o <;> rfl
    rw [hTopEq] at hQB0_top hQB1_top hQB2_top ⊢
    refine hmRPhase_obs (R := R) (T₀ := R.tInit) (Q₀ := qInit) (maxTime := T_out) MP G (0 : Fin 3) hQCntI _ fOut
      (fun _ cR' => loopCont ⟨cR'.data, cR'.touched⟩) (loopCont (RAMSnapshot.empty R.r))
      R.tInit cR₀ c_init hHaltsInit hFitR0 (by rw [hpcI, hpcR0]; rfl) hInvI hStgI hPhI
      (fun i => by rw [ramLoad_regs_zero hLoadR0]; exact hRegsRI i) hMemRI
      (by rw [htR0, hqR0]; omega)
      (by rw [hCap0I]; exact hQB0_top) (by rw [hCap1I]; exact hQB1_top) (by rw [hCap2I]; exact hQB2_top) ?_
    intro out₀ cR1 c_ix ⟨hInvL0, _⟩ hMemS0 hFitR1 hpcIx hInvIx hStgIx _ _ _ _ hRegsRIx hMemRIx
      hMem4Ix hFrIx htIx hQB0Ix hQB1Ix hQB2Ix
    have hInvHon0 : Inv_hon b.q_total (keyIndKindCounts b) ⟨cR1.data, cR1.touched⟩ := by
      have hEvEq : evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x) =
          (fun o => Option.rec ([], RAMSnapshot.empty R.r)
            (fun (p : List Bool × RAMCfg R.r) => (p.1, ⟨p.2.data, p.2.touched⟩)) o) <$>
            ramRunWithin (spec := primSpec + C) w RAMMacros.none R.initP R.tInit R.tInit cR₀ := by
        unfold evalRAMPhase
        rw [hWireIn, ramRunPhase_eq_ramExec, hLoadR0]; dsimp only
        rw [← ramRunWithin_eq_ramExec w R.initP R.tInit R.tInit cR₀ (by omega), map_eq_bind_pure_comp]
        refine bind_congr fun o => by cases o <;> rfl
      have hMemEv : (out₀, ⟨cR1.data, cR1.touched⟩) ∈ supportHonest honestChal
          (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)) := by
        rw [hEvEq]
        refine support_embedChalHndl_restrictHonest_l1 (ansC := ansC) hPrimHon _ ?_
        rw [simulateQ_map, simulateQ_map, support_map, Set.mem_image]
        exact ⟨some (out₀, cR1), hMemS0, rfl⟩
      exact hRes.honestResp x hHonX _ hMemEv
    obtain ⟨c_adv0, eIx, hpcAdv0, hMemAdv0, hqAdv0, hTcAdv0, htAdv0, hPhAdv0, hFrAdv0⟩ :=
      hmInitExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := T_out) c_ix hpcIx hInvIx.hO
        (by rw [htR0, hqR0] at htIx; omega)
    rw [eIx]
    have hInvAdv0 : HMGlobalInv w bankSize Q_L c_adv0 :=
      { hZ := (hFrAdv0 _ hm_ne).trans hInvIx.hZ
        hO := (hFrAdv0 _ hm_ne).trans hInvIx.hO
        hW := (hFrAdv0 _ hm_ne).trans hInvIx.hW
        hBank := (hFrAdv0 _ hm_ne).trans hInvIx.hBank
        hBankSz := (hFrAdv0 _ hm_ne).trans hInvIx.hBankSz
        hMemFit := hMemAdv0 ▸ hInvIx.hMemFit
        hTouched := hTcAdv0 ▸ hInvIx.hTouched
        hCap0Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap0Fit
        hCap1Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap1Fit
        hCap2Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hCap2Fit
        hFuelFit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hFuelFit
        hRem0Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hRem0Fit
        hRem1Fit := by rw [hFrAdv0 _ hm_ne]; exact hInvIx.hRem1Fit
        hQSum := by
          rw [hqAdv0, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne]; exact hInvIx.hQSum }
    have hFuelA0 : c_adv0.data.regs regKiFuel = b.q_total :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hFuelI)
    have hRem0A0 : c_adv0.data.regs regKiRem0 = keyIndKindCounts b 0 :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem0I)
    have hRem1A0 : c_adv0.data.regs regKiRem1 = keyIndKindCounts b 1 :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem1I)
    have hRemVecA0 : ![c_adv0.data.regs regKiRem0, c_adv0.data.regs regKiRem1] = keyIndKindCounts b := by
      funext j; fin_cases j <;> simp [hRem0A0, hRem1A0]
    dsimp only [loopCont] at hQB0Ix hQB1Ix hQB2Ix ⊢
    rw [hXBEq, ← hFuelA0] at hQB0Ix hQB1Ix hQB2Ix ⊢
    exact advLoop_obs (ℓ := ℓ) (Pt := Pt) (C := C) (ws := ws) (qKind := qKind) (qFin := qFin)
      (stepMax := stepMax) (useUnif := useUnif) dOut_B false G hQCntH hQCntF hDispB hFitsBQ
      hNE_W hWordsKi hPrimHon (by rw [hGameEq]; rfl) hWireAOut hWireOut hStepFuel hUnifStep
      Inv_loop Inv_hon hStepH hStepHon hFinH T_B c_B0 c_adv0 ⟨cR1.data, cR1.touched⟩
      hRunB hCanonB hFitB0 hFitR1
      (by rw [hFuelA0, hRemVecA0]; exact hInvL0)
      (by rw [hFuelA0, hRemVecA0]; exact hInvHon0)
      (by rw [hpcAdv0, hpcB0, Nat.add_zero]) hInvAdv0
      ((hFrAdv0 _ hm_ne).trans hStgIx) hPhAdv0
      (fun j => by
        have := j.isLt
        rw [hFrAdv0 _ hm_ne, hFrIx _ hm_nm hm_ne_emb, hRegsBI j, hRegsB0 j])
      (fun a ha4 => by rw [hMemAdv0, hMem4Ix a (Or.inl ha4), hMem4I a ha4, hMemB0 a ha4])
      (fun i => by have := i.isLt; rw [hFrAdv0 _ hm_ne, hRegsRIx i])
      (fun a ha => by rw [hMemAdv0, hMemRIx a ha])
      (by
        rw [hFuelA0, hRem0A0, hRem1A0, htB0, hqB0, Nat.sub_zero, Nat.sub_zero]
        rw [htR0, hqR0] at htIx
        dsimp only [maxAns] at hTimeTot; dsimp only
        omega)
      (hFuelA0.symm ▸ hQF) (hRem0A0.symm ▸ hQR0) (hRem1A0.symm ▸ hQR1)
      (by rw [hFrAdv0 regCap0 hm_ne]; exact hQB0Ix)
      (by rw [hFrAdv0 regCap1 hm_ne]; exact hQB1Ix)
      (by rw [hFrAdv0 regCap2 hm_ne]; exact hQB2Ix)

/-- **Concrete `KemIndCca` `MPrim` Word-RAM linker (`hndlLink1MPrim_kemCca`).** -/
theorem hndlLink1MPrim_kemCca {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_ki nIO T_B D_B cAdvK q_dec q_prim : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO) (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (R_cca : OracleRAMTransducer) (hCert : HndlMPrimCert1 D_tight R_cca)
    (hQCnt : countQuery R_cca.initP + countQuery R_cca.handleP + countQuery R_cca.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds ![q_dec, q_prim]
      (hndlKemCcaWire (keyIndGame S)) R_cca (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    KemIndCca MP.P (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) ≤
      InSecKemIndCcaMPrim ℓ Pt MP w (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH D_tight D_B) q_dec (q_prim + cAdvK) cAdvK := by
  have hRes' : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget kemCcaAnsBudget) KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds
      ![q_dec, q_prim] (hndlKemCcaWire (keyIndGame S)) R_cca (KeyIndAdvOK S b) := by
    rwa [← pqChalAnsBudget_eq_kemCca]
  obtain ⟨g_B, X_B, g_nat, hEqB, hSimB, hTarget, hQPrim, hQSess, hQChal, hObs⟩ :=
    hndlLink1MPrim_core (ℓ := ℓ) (Pt := Pt) (C := kemCcaSpec) (n_in := ramWireMin)
      hWin hDB le_rfl hnKiMin hnKiIO hnAnsIO hIOLt hBank16 hcAdvK hFuelFit
      (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
      (Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
        Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec
        Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.shortAnsNonemptyAt_kemCcaSpec)
      (mprimKemCca_shortAns_nonempty hPt MP hP hSpqr)
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl)
      (hndlKemCcaWire (keyIndGame S)) rfl rfl rfl rfl rfl R_cca hCert hQCnt hRes' B hB
  let ccaNat : KemIndCcaAdv :=
    { run := fun pk ct ss => simulateQ (routeMPrimToKemCca ℓ Pt MP.sP) (g_nat (pk, ct, ss))
      q_dec := q_dec
      q_prim := q_prim + cAdvK }
  have hAdvLe : KemIndCca MP.P (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) ≤
      KemIndCca MP.P ccaNat :=
    kemIndCca_adv_le_of_mprimEval1Hndl ℓ Pt hPt hP hSpqr (hnKiMin.trans hnKiIO) B hB.2 hEqB hSimB
      hRes (fun _ _ _ _ => rfl) hObs
  have hBnd : ccaNat.Bounded ∧ ccaNat.q_dec ≤ q_dec ∧ ccaNat.q_prim ≤ q_prim + cAdvK :=
    ⟨⟨fun pk ct ss => isQueryBoundP_routeMPrimToChal_chal_of MP.sP (g_nat (pk, ct, ss)) (hQChal (pk, ct, ss)),
      fun pk ct ss => isQueryBoundP_routeMPrimToChal_prim_of MP.sP (g_nat (pk, ct, ss)) (hQPrim (pk, ct, ss))⟩,
     le_rfl, le_rfl⟩
  have hTargetEq : TargetRAMWithin (MPrimGA ℓ Pt + kemCcaSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget)
      (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
      (ccaNat.q_dec + ccaNat.q_prim + cAdvK) (pqxdhDescH D_tight D_B) g_nat := by
    have hQEq : ccaNat.q_dec + ccaNat.q_prim + cAdvK = (q_prim + cAdvK) + cAdvK + q_dec := by
      dsimp only [ccaNat]; omega
    rw [hQEq]; exact hTarget
  exact hAdvLe.trans (le_inSecKemIndCcaMPrim ℓ Pt hBnd
    ⟨g_nat, fun x => isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) (hQSess x),
      hTargetEq, fun _ _ _ _ => rfl⟩)

/-- **Concrete `HkdfPrf` `MPrim` Word-RAM linker (`hndlLink1MPrim_hkdfPrf`).** -/
theorem hndlLink1MPrim_hkdfPrf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_ki nIO T_B D_B cAdvK q_prf q_prim : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO) (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (R_prf : OracleRAMTransducer) (hCert : HndlMPrimCert1 D_tight R_prf)
    (hQCnt : countQuery R_prf.initP + countQuery R_prf.handleP + countQuery R_prf.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds ![q_prf, q_prim]
      (hndlHkdfPrfWire (keyIndGame S)) R_prf (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    HkdfPrf MP.P (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) ≤
      InSecHkdfPrfMPrim ℓ Pt MP w (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH D_tight D_B) q_prf (q_prim + cAdvK) cAdvK := by
  have hRes' : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) (fun _ => True) HkdfPrfAnsHonest hkdfPrfChalPreds
      ![q_prf, q_prim] (hndlHkdfPrfWire (keyIndGame S)) R_prf (KeyIndAdvOK S b) := by
    rwa [← pqChalAnsBudget_eq_hkdfPrf]
  obtain ⟨g_B, X_B, g_nat, hEqB, hSimB, hTarget, hQPrim, hQSess, hQChal, hObs⟩ :=
    hndlLink1MPrim_core (ℓ := ℓ) (Pt := Pt) (C := hkdfPrfSpec) (n_in := 0)
      hWin hDB (Nat.zero_le _) hnKiMin hnKiIO hnAnsIO hIOLt hBank16 hcAdvK hFuelFit
      (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
      (Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
        Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec
        Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.shortAnsNonemptyAt_hkdfPrfSpec)
      (mprimHkdfPrf_shortAns_nonempty hPt MP hP hSpqr)
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl)
      (hndlHkdfPrfWire (keyIndGame S)) rfl rfl rfl rfl rfl R_prf hCert hQCnt hRes' B hB
  let prfNat : HkdfPrfAdv :=
    { run := simulateQ (routeMPrimToHkdfPrf ℓ Pt MP.sP) (g_nat ())
      q_prf := q_prf
      q_prim := q_prim + cAdvK }
  have hAdvLe : HkdfPrf MP.P (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) ≤
      HkdfPrf MP.P prfNat :=
    hkdfPrf_adv_le_of_mprimEval1Hndl ℓ Pt hPt hP hSpqr B hB.2 hEqB hSimB hRes rfl
      (hObs () trivial (by decide))
  have hBnd : prfNat.Bounded ∧ prfNat.q_prf ≤ q_prf ∧ prfNat.q_prim ≤ q_prim + cAdvK :=
    ⟨⟨isQueryBoundP_routeMPrimToChal_chal_of MP.sP (g_nat ()) (hQChal ()),
      isQueryBoundP_routeMPrimToChal_prim_of MP.sP (g_nat ()) (hQPrim ())⟩,
     le_rfl, le_rfl⟩
  have hTargetEq : TargetRAMWithin (MPrimGA ℓ Pt + hkdfPrfSpec) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget)
      (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
      (prfNat.q_prf + prfNat.q_prim + cAdvK) (pqxdhDescH D_tight D_B) g_nat := by
    have hQEq : prfNat.q_prf + prfNat.q_prim + cAdvK = (q_prim + cAdvK) + cAdvK + q_prf := by
      dsimp only [prfNat]; omega
    rw [hQEq]; exact hTarget
  exact hAdvLe.trans (le_inSecHkdfPrfMPrim ℓ Pt hBnd
    ⟨g_nat, isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) (hQSess ()),
      hTargetEq, rfl⟩)

end CoreAndConcreteLinkers

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim
