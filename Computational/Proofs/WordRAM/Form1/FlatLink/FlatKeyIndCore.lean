/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import BankGeom, rChain, relocTransducer1BitsTight, step1MkCode, stageInCodeLen, passAInCodeLen appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import MPrimGA, mprimAnsBudget, sigAndDdhSpec, sigAndDdhAnsBudget appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere, PhaseQSpec, SplitQWithin, StageInSmall, StagePhaseQBound, stagePhaseCost, stageQBufOKWhere appear in public definitions and signatures
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Multi-Stage KeyInd Coroutine Core (`FlatKeyIndCore`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the 4-class query-bounded CPS engine and resumable inner banked coroutine stack
(`depth ≤ 6`, covering both Model `d = 1` (`A → R_kind`) and CLI `d = 2` (`A → R_adapt → R_kind`))
shared by all three PQXDH primitive closers in `FlatKeyIndClose`:

1. **§1. Four-Class `CoupPureQB4` & Syntactic Single-Hub Query Bounds:**
   `singleHub_isQueryBoundP_fourSum2` (`CapMode.fourSum2` for `GapSig`/`GapDh` on
   `(primSpec + sessPrimSpec) + (sigOracleSpec + gapDhOracleSpec)`) and
   `singleHub_isQueryBoundP_twoSum_clamped` (`CapMode.twoSum` with `clampBootHeader` for `KemShCr`
   Stage 2 from arbitrary `RAMSnapshot`).
2. **§2. Continuation-Passing `kiFold` & Two-Class `MPrimGA` Hub Environments (`KiPrimEnv`):**
   `kiPrimEnv_sigDdh` (routes `MPrimGA` through `hubPassEntryPC` on classes `0`/`1`, preserving
   classes `2`/`3`) and `kiPrimEnv_shcr` (routes `MPrimGA` through `hubStripFalseEntryPC` on
   classes `0`/`1`).
3. **§3. Four-Class `relocCallUnit2` Engines:**
   `relocCallUnit2_exec_foldQB4` (for inner stages over `MPrimGA + G` with continuation passing)
   and `relocCallUnit2_exec_directQB4` (for outer `R_sig` / `R_gdh` / `R_shcr` phases over arbitrary
   `spec_src`).
4. **§4. Resumable Banked Inner Stack (`KiInnerSub`, `kiInner_of_adv`, `kiInner_step1`):**
   reuses `BankedChainStages.step1MkCode` and `RelocTight.step1MkCode_instrBits_tight` verbatim,
   supporting both straight-through execution (`execStart`) and cross-program Stage-1→Stage-2
   pause/resume (`PausedCtx`, `pausedInv`, `execResume`) with zero PCs stored in `RAMSnapshot`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore

open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec
  ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma
  natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open _root_.SignalPqxdh (gapDhOracleSpec primSpec sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget sigAndDdhAnsBudget)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget sessPrimAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  isQueryBoundP_mono_nat liftPred ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (BootPrefixOK CapMode ClampBootInv
  ConstBootInv ModeSpec RAMDataFits ValidCapTarget WellFormedCapProg WellFormedDispatchProg
  bootPrefixOK_clamp bootPrefixOK_const boot_step_pc_clamp boot_step_pc_const capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys clampBootHeader clampBootHeader_length clsPredFourSum2
  clsPredTwoSum constBootHeader constBootHeader_length exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_const exec_jump fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg isQueryBoundP_evalOracleRAM_of_wellFormed
  isQueryBoundP_evalRAMPhase_of_wellFormed linkRegs modeNumClasses modeSpec_fourSum2
  modeSpec_twoSum not_isProtectedCapReg_fA not_isProtectedCapReg_fR packBits_length
  packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep ramDataFits_ramStepWithin regALen
  regAOut regAPtr regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono
  writeWords_bank_eq writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt CoupPure InstrAllowed
  ProgAllowed ProgAt.instrAllowed_of_range advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  allQueriesFitShortAt_of_allQueriesFit capInertInstr_of_instrAllowed compileAdvBodyAux
  compileAdvBodyAux_length compileAdvUnit compileAdvUnit_length_le compileAdvUnit_progAllowed
  compileHaltStubs compileHaltStubs_length compileQueryStubsAux compileQueryStubsAux_length
  exec_advHaltStub exec_advQueryStub le_two_pow_advDispFuel np_ramRunHaltsAt_iff
  progAllowed_append ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed hubPassEntryPC
  hubStripFalseEntryPC liftEval1 liftHandleLoop regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_pass hubExec_stripFalse isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove ProgSmallC advQBridgeAndRetCode advQBridgeAndRetCode_length
  advQBridgeAndRetCode_progAllowed advQBridgeAndRetCode_progSmallC advQSaveSlot
  allGameQueriesShortAt_liftGameToPrim bankSz embStage embStage_injective hrChain hubBuf1Addr
  hubBuf2Addr immCapC isHubSavedReg_of_isSavedAbove isSavedAbove_mono isSavedAbove_ne_embStage
  isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work isSavedMemAbove_mono
  isSavedMemAbove_not_hub liftGameToPrim rChain ramInstrBits_sum_le_of_progSmallC regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet regSmall_fR_chain sBit sFuel1 sFuel2 sMode sRawQSlot sSaveOut
  sSavePh sSaveQLen sSaveRet slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow PassAInMode
  StageInFits StageInMode advQBridge_exec advQRet_exec compileAdvUnit_instrSum_le_chain
  isHubSavedReg_of_isSavedBelow isSavedBelow_mono isSavedBelow_ne_cap
  isSavedBelow_ne_embStage isSavedBelow_ne_high_fR isSavedBelow_ne_sys isSavedMemBelow_mono
  isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank passAInCode
  passAInCode_exec passAInCode_progAllowed passAInStepBound stageInBits stageInCode
  stageInCode_exec stageInCode_progAllowed stageInStepBound stageScratchSlot upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCall2_step_classify
  relocCallDisp2_exec relocCallDispPC2 relocCallUnit2 relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere PhaseQSpec
  SplitQWithin StageInSmall StagePhaseQBound allGameQueriesShortWhere_bind
  allGameQueriesShortWhere_evalRAMPhase_of_halts_canon allGameQueriesShortWhere_mono
  allGameQueriesShortWhere_true_iff decode_inl_of_stageQBufOKWhere decode_inr_of_stageQBufOKWhere
  fits_succ_and_wordsFor_succ_of_wordsFor_lt loadBoolForStageCode loadBoolForStageCode_exec
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadGQWordsAtStageBankCode
  loadGQWordsAtStageBankCode_exec loadGQWordsAtStageBankCode_length
  loadGQWordsAtStageBankCode_progAllowed passAInCodeLen passAInCode_length primCallWords
  primCallWords_ge_req_and_ans relocCallDispPC2_stage_bounds relocCallUnit2_stage_length sBank
  shortAnsAt_of_pair_encode_append splitQWithin_of_bind_pure stageGameQueryGlue stageInCodeLen
  stageInCode_length stagePhaseCost stagePhaseRouterCode stagePhaseRouterCode_exec
  stagePhaseRouterCode_length stagePhaseRouterCode_progAllowed stagePrimQueryGlue stageQBufOKWhere
  stageRawQBridgeAndRetCode stageRawQBridgeAndRetCode_progAllowed stageRawQBridge_exec
  stageRawQRet_exec stageUnitLen2 step1CodeLen step1MkCode step1MkCode_length
  step1PhaseDispPCs step1PhaseDispPCs_bounds step1PhaseDispPCs_length step1RawBridgeOff
  stepFuel_le_tStep support_restrictAnsAt_evalRAMPhase_of_halts
  support_restrictAnsAt_ramExec_of_halts)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight
  step1MkCode_instrBits_tight)

/-! ## §1. Four-Class `CoupPureQB4` & Syntactic Single-Hub Query Bounds -/

section FourClassQB

/-- Four-class query-bounded `CoupPure`: couples `x` and `y` under semantic 4-class query bounds
`caps : Fin 4 → ℕ` on `y`. -/
@[expose] def CoupPureQB4 {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (P : Fin 4 → (unifSpec + spec).Domain → Bool)
    (Rel : α → β → Prop) (caps : Fin 4 → ℕ)
    (x : OracleComp (unifSpec + spec) α) (y : OracleComp (unifSpec + spec) β) : Prop :=
  (∀ cls : Fin 4, IsQueryBoundP y (fun q => P cls q = true) (caps cls)) →
  CoupPure Rel x y

theorem CoupPureQB4.of_coupPure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Fin 4 → (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {caps : Fin 4 → ℕ}
    {x : OracleComp (unifSpec + spec) α} {y : OracleComp (unifSpec + spec) β}
    (h : CoupPure Rel x y) :
    CoupPureQB4 P Rel caps x y :=
  fun _ => h

theorem CoupPureQB4.pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Fin 4 → (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {caps : Fin 4 → ℕ}
    {a : α} {b : β} (h : Rel a b) :
    CoupPureQB4 (spec := spec) P Rel caps (Pure.pure a) (Pure.pure b) :=
  fun _ => CoupPure.pure h

theorem CoupPureQB4.query_inl {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Fin 4 → (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {caps : Fin 4 → ℕ}
    (u : ℕ) (hP : ∀ cls : Fin 4, P cls (.inl u) = false)
    (k₁ : unifSpec.Range u → OracleComp (unifSpec + spec) α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + spec) β)
    (hk : ∀ r, CoupPureQB4 P Rel caps (k₁ r) (k₂ r)) :
    CoupPureQB4 P Rel caps
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₂) := by
  intro hB
  refine CoupPure.query_inl u k₁ k₂ fun r => hk r fun cls => ?_
  have h := (isQueryBoundP_query_bind_iff _ _ _ _).1 (hB cls)
  simp only [hP cls, Bool.false_eq_true, ↓reduceIte] at h
  exact h.2 r

theorem isQueryBoundP_inr_step4 {ι : Type} {spec : OracleSpec.{0, 0} ι} {β : Type}
    (P : Fin 4 → (unifSpec + spec).Domain → Bool) (wq : spec.Domain)
    (k : spec.Range wq → OracleComp (unifSpec + spec) β) (caps : Fin 4 → ℕ)
    (clsL : Fin 4)
    (hT : P clsL (.inr wq) = true)
    (hF : ∀ cls : Fin 4, cls ≠ clsL → P cls (.inr wq) = false)
    (hB : ∀ cls : Fin 4,
      IsQueryBoundP
        ((OracleSpec.query (spec := unifSpec + spec) (.inr wq) :
          OracleComp (unifSpec + spec) (spec.Range wq)) >>= k)
        (fun q => P cls q = true) (caps cls)) :
    0 < caps clsL ∧
    ∀ (a : spec.Range wq) (cls : Fin 4),
      IsQueryBoundP (k a) (fun q => P cls q = true)
        (Function.update caps clsL (caps clsL - 1) cls) := by
  have hStep : ∀ (cls : Fin 4),
      (P cls (.inr wq) = true → 0 < caps cls) ∧
      ∀ a, IsQueryBoundP (k a) (fun q => P cls q = true)
        (if P cls (.inr wq) = true then caps cls - 1 else caps cls) := fun cls => by
    have h := hB cls
    change IsQueryBoundP (liftM ((unifSpec + spec).query (.inr wq)) >>= k)
      (fun q => P cls q = true) (caps cls) at h
    rw [isQueryBoundP_query_bind_iff] at h
    exact ⟨fun ht => by simpa [ht] using h.1, fun a => h.2 a⟩
  refine ⟨(hStep clsL).1 hT, fun a cls => ?_⟩
  by_cases hEq : cls = clsL
  · subst hEq
    simpa only [Function.update_self, hT, ↓reduceIte] using (hStep cls).2 a
  · simpa only [Function.update_of_ne hEq, hF cls hEq, Bool.false_eq_true, ↓reduceIte] using
      (hStep cls).2 a

end FourClassQB

/-! ## §2. Continuation-Passing `kiFold` & Two-Class `MPrimGA` Hub Environments (`KiPrimEnv`) -/

section KiFoldAndPrimEnv

/-- Continuation-passing folder over `unifSpec + (MPrimGA ℓ Pt + G)`: like `foldSub`, but also passes
the raw continuation `cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α` into
`stepGame` so Stage-1 `KemShCr` can pause and capture `cont` inside `RAMTransducerMid.paused`. -/
@[expose] def kiFold {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) →
      σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) :
    σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
  OracleComp.construct
    (C := fun _ => σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (fun x st => K_halt x st)
    (fun q cont rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
          fun r => rec r st
      | .inr (.inl mpq) =>
          simMPrim mpq >>= fun ans => rec ans.1 st
      | .inr (.inr gq) =>
          stepGame gq cont st fun ans st' => rec ans.1 st')
    oa

@[simp] theorem kiFold_pure {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) →
      σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : α) (st : σ) :
    kiFold simMPrim stepGame K_halt (pure x) st = K_halt x st := rfl

theorem kiFold_bind {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α₁ α₂ σ β : Type}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α₂) →
      σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α₂ → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (t₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α₁)
    (t₂ : α₁ → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α₂)
    (st : σ) :
    kiFold simMPrim stepGame K_halt (t₁ >>= t₂) st =
      kiFold simMPrim
        (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= t₂) s K)
        (fun x st' => kiFold simMPrim stepGame K_halt (t₂ x) st')
        t₁ st := by
  induction t₁ using OracleComp.inductionOn generalizing st with
  | pure x => simp [kiFold]
  | query_bind q mx ih =>
      rw [bind_assoc]
      rcases q with u | (mpq | gq)
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun r => kiFold simMPrim stepGame K_halt (mx r >>= t₂) st) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun r => kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= t₂) s K)
              (fun x st' => kiFold simMPrim stepGame K_halt (t₂ x) st') (mx r) st)
        exact bind_congr fun r => ih r st
      · change (simMPrim mpq >>= fun ans =>
            kiFold simMPrim stepGame K_halt (mx ans.1 >>= t₂) st) =
          (simMPrim mpq >>= fun ans =>
            kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= t₂) s K)
              (fun x st' => kiFold simMPrim stepGame K_halt (t₂ x) st') (mx ans.1) st)
        exact bind_congr fun ans => ih ans.1 st
      · change stepGame gq (fun a => mx a >>= t₂) st (fun ans st' =>
            kiFold simMPrim stepGame K_halt (mx ans.1 >>= t₂) st') =
          stepGame gq (fun a => mx a >>= t₂) st (fun ans st' =>
            kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= t₂) s K)
              (fun x st'' => kiFold simMPrim stepGame K_halt (t₂ x) st'') (mx ans.1) st')
        exact congrArg (stepGame gq (fun a => mx a >>= t₂) st)
          (funext fun ans => funext fun st' => ih ans.1 st')

/-- Support congruence for `kiFold`: if `K₁` and `K₂` agree on `support (simulateQ (restrictAnsAt ...) oa)`,
then `kiFold` agrees on `K₁` and `K₂`. -/
theorem kiFold_congr_support {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) →
      σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K₁ K₂ : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α)
    (hK : ∀ x ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)) oa), ∀ st, K₁ x st = K₂ x st)
    (st : σ) :
    kiFold simMPrim stepGame K₁ oa st = kiFold simMPrim stepGame K₂ oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
      exact hK x (by simp) st
  | query_bind q mx ih =>
      rcases q with u | (mpq | gq)
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun v => kiFold simMPrim stepGame K₁ (mx v) st) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun v => kiFold simMPrim stepGame K₂ (mx v) st)
        refine bind_congr fun v => ih v (fun x hx st' => hK x ?_ st') st
        rw [simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], hx⟩
      · change (simMPrim mpq >>= fun ans => kiFold simMPrim stepGame K₁ (mx ans.1) st) =
          (simMPrim mpq >>= fun ans => kiFold simMPrim stepGame K₂ (mx ans.1) st)
        refine bind_congr fun ans => ih ans.1 (fun x hx st' => hK x ?_ st') st
        rw [simulateQ_bind, mem_support_bind_iff]
        refine ⟨ans.1, ?_, hx⟩
        change ans.1 ∈ support (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG) (.inr (.inl mpq)))
        simp only [restrictAnsAt, support_map, Set.mem_image]
        exact ⟨⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG mpq ans.1).2 ans.2⟩,
          by simp, rfl⟩
      · change stepGame gq mx st (fun ans st' => kiFold simMPrim stepGame K₁ (mx ans.1) st') =
          stepGame gq mx st (fun ans st' => kiFold simMPrim stepGame K₂ (mx ans.1) st')
        refine congrArg (stepGame gq mx st) (funext fun ans => funext fun st' =>
          ih ans.1 (fun x hx st'' => hK x ?_ st'') st')
        rw [simulateQ_bind, mem_support_bind_iff]
        refine ⟨ans.1, ?_, hx⟩
        change ans.1 ∈ support (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG) (.inr (.inr gq)))
        simp only [restrictAnsAt, support_map, Set.mem_image]
        exact ⟨⟨ans.1, (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG gq ans.1).2 ans.2⟩,
          by simp, rfl⟩

/-- Class index of an `MPrimGA ℓ Pt` query: `0` for `.inl` (`primSpec`), `1` for `.inr`
(`sessPrimSpec ℓ Pt`). -/
@[expose] def mprimCls {ℓ : ℕ} {Pt : Type} : (MPrimGA ℓ Pt).Domain → Fin 4
  | .inl _ => 0
  | .inr _ => 1

/-- Two-class `MPrimGA ℓ Pt` hub environment shared by `GapSig`/`GapDh` (`CapMode.fourSum2`) and
`KemShCr` (`CapMode.twoSum`): dispatches `.inl pq` to class `0` and `.inr spq` to class `1`,
preserving classes `2` and `3`. -/
structure KiPrimEnv (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιOut : Type} (spec_out : OracleSpec ιOut) (ansOut : spec_out.Domain → ℕ)
    (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)] where
  midPrimHubPC : ℕ → ℕ
  hMidHubOff : ∀ afterDPC, afterDPC ≤ midPrimHubPC afterDPC ∧ midPrimHubPC afterDPC ≤ afterDPC + 447
  simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a }
  hSimQB : ∀ {β : Type} (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (caps : Fin 4 → ℕ),
    (∀ cls : Fin 4,
      IsQueryBoundP (simMPrim mpq >>= K) (fun q => liftPred (clsP cls) q = true) (caps cls)) →
    0 < caps (mprimCls mpq) ∧
    ∀ a (cls : Fin 4),
      IsQueryBoundP (K a) (fun q => liftPred (clsP cls) q = true)
        (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1) cls)
  exec_midMPrim : ∀ {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    {rem : List Bool}
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (mpq : (MPrimGA ℓ Pt).Domain)
    (c : RAMCfg (linkRegs rChain r_A))
    (hGInv : GlobalStateInv w c)
    (hpc : c.pc = midPrimHubPC (dPC + queryDispatchLen mode))
    (hHC : c.data.regs (regHubCaller hrChain) = callerID)
    (hCapPos : 0 < c.data.regs (capReg (mprimCls mpq)))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl mpq, rem))
    (_hAnsFit : ∀ a : (MPrimGA ℓ Pt).Range mpq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a →
      let callerAns := BitCodec.encode
        (⟨.inl mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt + G).Domain, (MPrimGA ℓ Pt + G).Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w callerAns).length ≤ 12 * bankSz w ∧
      c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
        34 * (packBits w callerAns).length ≤ maxTime)
    (_hPreTime : c.time + 85 + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime),
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range mpq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c) =
        (simMPrim mpq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range mpq //
          ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a },
        let bits := BitCodec.encode
          (⟨.inl mpq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G).Domain, (MPrimGA ℓ Pt + G).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg (mprimCls mpq)) =
          c.data.regs (capReg (mprimCls mpq)) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain (mprimCls mpq) rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 150 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length

theorem decode_inl_retag_ki {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    BitCodec.decode (α := α ⊕ γ) bs = some (.inl a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h
      cases heq
      exact ⟨(a', r'), ha, rfl⟩
    · simp [BitCodec.decode] at h

/-- Shared `GlobalStateInv` constructor after `hubExec_pass` / `hubExec_stripFalse`. -/
private theorem kiPrim_mkGInv {r_A w slotWords aOut wsLen : ℕ} {cls0 : Fin 4}
    {c c' : RAMCfg (linkRegs rChain r_A)} (G_geom : BankGeom w slotWords) (hGInv : GlobalStateInv w c)
    (hSav : ∀ rg, IsHubSavedReg hrChain cls0 rg → c'.data.regs rg = c.data.regs rg)
    (hCap : c'.data.regs (capReg cls0) = c.data.regs (capReg cls0) - 1)
    (hFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico aOut (aOut + wsLen) ∪ Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hOutB : aOut + wsLen ≤ 12 * bankSz w) :
    GlobalStateInv w c' :=
  { hZero := (hSav regZero (isHubSavedReg_regZero hrChain _)).trans hGInv.hZero
    hOne := (hSav regOne (isHubSavedReg_regOne hrChain _)).trans hGInv.hOne
    hW := (hSav regW (isHubSavedReg_regW hrChain _)).trans hGInv.hW
    hMemFits := hFits
    hTouched := fun a ha => by
      have ha' := hTc ha; have hPow := G_geom.pow_eq; have hB := G_geom.bank_ge_four
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
      rcases ha' with (((rfl | haC) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, hLt⟩
      · omega
      · exact hGInv.hTouched a haC
      · omega
      · omega
      · unfold hubBuf2Addr at hLt; omega
    hCapsFit := fun cls => by
      by_cases hEq : cls = cls0
      · subst hEq; rw [hCap]; have := hGInv.hCapsFit cls; unfold Fits at this ⊢; omega
      · rw [hSav (capReg cls) (isHubSavedReg_otherCap hrChain hEq)]; exact hGInv.hCapsFit cls }

/-- Bank output end bound from a bank-relative `Finset.Ico` range hypothesis. -/
theorem bankOut_end_le_of_ico {bankBase bankSize outR len : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + len), x < bankSize) :
    (if outR < bankSize then outR + bankBase else bankBase) + len ≤ bankBase + bankSize := by
  by_cases h0 : len = 0
  · rw [h0]; split_ifs <;> omega
  · have h1 := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have h2 := hIco (outR + len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    simp only [h1, ↓reduceIte]; omega

/-- 4-class `KiPrimEnv` for `GapSig` & `GapDh` (`spec_out = MPrimGA ℓ Pt + sigAndDdhSpec`,
`CapMode.fourSum2`, `midPrimHubPC = hubPassEntryPC`). -/
@[expose] def kiPrimEnv_sigDdh (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    KiPrimEnv ℓ Pt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) .fourSum2 clsPredFourSum2 where
  midPrimHubPC := hubPassEntryPC
  hMidHubOff _ := by unfold hubPassEntryPC; omega
  simMPrim mpq :=
    (fun a : { x : (MPrimGA ℓ Pt + sigAndDdhSpec).Range (.inl mpq) //
        ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inl mpq) x } =>
      ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).1 a.2⟩) <$>
    (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inl mpq)) :
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) _)
  hSimQB mpq K caps hB := by
    have hB' : ∀ cls : Fin 4,
        IsQueryBoundP
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inl mpq)) :
            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
              (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) _) >>= fun a =>
            K ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).1 a.2⟩)
          (fun q => liftPred (clsPredFourSum2 cls) q = true) (caps cls) := fun cls => by
      have h := hB cls; rw [map_eq_bind_pure_comp, bind_assoc] at h
      simp only [Function.comp_apply, pure_bind] at h; exact h
    have hT : liftPred (clsPredFourSum2 (mprimCls mpq))
        (.inr (.inl mpq : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain)) = true := by cases mpq <;> rfl
    have hF : ∀ cls : Fin 4, cls ≠ mprimCls mpq →
        liftPred (clsPredFourSum2 cls)
          (.inr (.inl mpq : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain)) = false := fun cls hne => by
      cases mpq <;> fin_cases cls <;> first | exact absurd rfl hne | rfl
    obtain ⟨hPos, hNext⟩ := isQueryBoundP_inr_step4 (fun cls => liftPred (clsPredFourSum2 cls))
      (.inl mpq) _ caps (mprimCls mpq) hT hF hB'
    exact ⟨hPos, fun a cls =>
      hNext ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).2 a.2⟩ cls⟩
  exec_midMPrim := fun {ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p rem}
      G_geom hMode hCaller H mpq c hGInv hpc hHC hCapPos hInBank hLenFit1 _ hDec hAnsFit hPreTime => by
    have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hClsLt : (mprimCls mpq).val < modeNumClasses .fourSum2 := by cases mpq <;> (dsimp [mprimCls, modeNumClasses]; omega)
    have hPred : clsPredFourSum2 (mprimCls mpq) (.inl mpq : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain) = true := by cases mpq <;> rfl
    obtain ⟨nextC0, hSim0, hOut0⟩ :=
      hubExec_pass hMode hCaller H hClsLt hPred
        (ansBudget := ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) c hpc
        hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit _)
        (by unfold Fits at hLenFit1 ⊢; omega) (by unfold Fits; omega) hGInv.hMemFits (decode_inl_retag_ki hDec)
        (fun ans => by
          obtain ⟨hF1, _, hOutB, hTm⟩ :=
            hAnsFit ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq ans.1).1 ans.2)
          exact ⟨by unfold Fits at hF1 ⊢; exact Nat.lt_of_succ_lt hF1, by unfold Fits; omega, by omega⟩)
        (by omega)
    let wrap : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
        { a : (MPrimGA ℓ Pt + sigAndDdhSpec).Range (.inl mpq) //
          ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inl mpq) a } :=
      fun ans => ⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq ans.1).2 ans.2⟩
    refine ⟨fun ans => nextC0 (wrap ans), ?_, fun ans => ?_⟩
    · rw [hSim0, map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr fun ⟨_, _⟩ => by simp only [Function.comp_apply, pure_bind, wrap]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hFitsN, hqN, hTcN, htN⟩ := hOut0 (wrap ans)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2
      exact ⟨kiPrim_mkGInv G_geom hGInv hSavN hCapN hFitsN hTcN hInBank hOutB,
        hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hqN, by dsimp only [wrap] at htN ⊢; omega⟩

/-- 2-class `KiPrimEnv` for `KemShCr` (`spec_out = MPrimGA ℓ Pt`, `CapMode.twoSum`,
`midPrimHubPC = hubStripFalseEntryPC`). -/
@[expose] def kiPrimEnv_shcr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    KiPrimEnv ℓ Pt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) .twoSum clsPredTwoSum where
  midPrimHubPC := hubStripFalseEntryPC
  hMidHubOff _ := by unfold hubStripFalseEntryPC; omega
  simMPrim mpq :=
    (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inr mpq) :
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) _)
  hSimQB mpq K caps hB := by
    have hT : liftPred (clsPredTwoSum (mprimCls mpq))
        (.inr mpq : (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) = true := by cases mpq <;> rfl
    have hF : ∀ cls : Fin 4, cls ≠ mprimCls mpq →
        liftPred (clsPredTwoSum cls)
          (.inr mpq : (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) = false := fun cls hne => by
      cases mpq <;> fin_cases cls <;> first | exact absurd rfl hne | rfl
    exact isQueryBoundP_inr_step4 (spec := specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (fun cls => liftPred (clsPredTwoSum cls)) mpq K caps (mprimCls mpq) hT hF hB
  exec_midMPrim := fun {ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p rem}
      G_geom hMode hCaller H mpq c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec hAnsFit hPreTime => by
    have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hClsLt : (mprimCls mpq).val < modeNumClasses .twoSum := by cases mpq <;> (dsimp [mprimCls, modeNumClasses]; omega)
    have hPred : clsPredTwoSum (mprimCls mpq) mpq = true := by cases mpq <;> rfl
    have hPackLe : ∀ a : (MPrimGA ℓ Pt).Range mpq,
        (packBits w (BitCodec.encode (⟨mpq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q'))).length ≤
        (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q'))).length := fun a => by
      rw [packBits_length hw0, packBits_length hw0]
      exact wordsFor_mono w (by simp [BitCodec.encode])
    obtain ⟨nextC, hSim, hOut⟩ :=
      hubExec_stripFalse hMode hCaller H hClsLt hPred (ansBudget := mprimAnsBudget ℓ) c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit _)
        (by unfold Fits at hLenFit1 ⊢; omega) (by unfold Fits; omega)
        (le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1) (Or.inl (by unfold hubBuf1Addr; exact hInBank))
        hGInv.hMemFits hDec
        (fun ans => by
          obtain ⟨hF1, hBuf1, hOutB, hTm⟩ := hAnsFit ans.1 ans.2
          have hPBL : (packBits w (BitCodec.encode (⟨.inl mpq, ans.1⟩ :
              Σ q', (MPrimGA ℓ Pt + G).Range q'))).length ≤ bankSz w := by
            rw [packBits_length hw0]; exact le_trans (wordsFor_mono w (Nat.le_succ _)) hBuf1
          have := hPackLe ans.1
          exact ⟨by unfold Fits at hF1 ⊢; omega, hPBL, by unfold Fits; omega,
            Or.inl (by unfold hubBuf1Addr; omega), by omega⟩)
        (by omega)
    refine ⟨nextC, hSim, fun ans => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hFitsN, hqN, hTcN, htN⟩ := hOut ans
    obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2; have := hPackLe ans.1
    exact ⟨kiPrim_mkGInv G_geom hGInv hSavN hCapN hFitsN hTcN hInBank hOutB,
      hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hqN, by omega⟩

end KiFoldAndPrimEnv

/-! ## §3. Four-Class `relocCallUnit2` Engines (`kiFold` and Direct) -/

section RelocCall4Engines

theorem ramDataFits_of_stepWithin_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data :=
  (ramDataFits_ramStepWithin hFits hMem).1 c' rfl

/-- **4-class split-query `kiFold` phase engine (`relocCallUnit2_exec_kiFoldQB4`):**
couples `relocCallUnit2` on `p₀` (over `MPrimGA ℓ Pt + G`) against `kiFold` on `ramExec p₀`,
tracking `(qPrim, wExtra, qGame)` via `SplitQWithin` and passing the raw continuation
`cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) _` at every outgoing `G` query
so Stage-1 `KemShCr` can pause mid-phase and capture `cont`. -/
theorem relocCallUnit2_exec_kiFoldQB4 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {r₀ r_A : ℕ} {σ_ext β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w bPrimWords T₀ Q₀ Sp₀ maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Option (List Bool × RAMCfg r₀))) →
      σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℕ) → σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_cont : List Bool → RAMCfg r₀ → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvStep : ∀ {tRem₁ tRem₂ qPrim wExtra qGame : ℕ} {caps : Fin 4 → ℕ} {st : σ_ext}
        {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qPrim wExtra qGame caps st c₁ →
      tRem₂ + 1 ≤ tRem₁ →
      c₂.time ≤ c₁.time + 2 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) →
        c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext tRem₂ qPrim wExtra qGame caps st c₂)
    (hInvBank : ∀ {tRem qPrim wExtra qGame : ℕ} {caps : Fin 4 → ℕ} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qPrim wExtra qGame caps st c_L → c_L.data.regs bankReg = bankBase)
    (hTimeBudget : ∀ {tRem qPrim wExtra qGame : ℕ} {caps : Fin 4 → ℕ} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qPrim wExtra qGame caps st c_L → c_L.time + 16 ≤ maxTime)
    (hQueryPrim : ∀ (qPrim wExtra qGame : ℕ) (caps : Fin 4 → ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
        (K_after : { a : (MPrimGA ℓ Pt).Range mpq //
            ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      let cw := primCallWords w (mprimAnsBudget ℓ) mpq
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      1 ≤ qPrim →
      cw ≤ bPrimWords + wExtra →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inl mpq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : (MPrimGA ℓ Pt).Range mpq //
          ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a },
        let bits := BitCodec.encode
          (⟨.inl mpq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) qPrim wExtra qGame caps st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : (MPrimGA ℓ Pt).Range mpq //
            ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
         (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode
          (⟨.inl mpq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize, c_d.data.mem (bankBase + u) =
          writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u) →
        c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) (qPrim - 1) (wExtra - (cw - bPrimWords)) qGame
            (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1)) st c_L') →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final
          (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1))
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simMPrim mpq >>= K_after))
    (hQueryGame : ∀ (qPrim wExtra qGame : ℕ) (caps : Fin 4 → ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (gq : G.Domain) (rem : List Bool)
        (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Option (List Bool × RAMCfg r₀)))
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      1 ≤ qGame →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inr gq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode
          (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
        let cNext : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
                     writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits)⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length) }
        cNext.time ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize) ∧
        (∃ fuelNext : ℕ,
          RAMDataFits w cNext.data ∧
          ramRunHaltsAt (MPrimGA ℓ Pt + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum (mprimAnsBudget ℓ) ansG)
            (fun s => ∀ x ∈ s, x < bankSize) post₀ fuelNext cNext ∧
          ramCanonQueriesWhere (MPrimGA ℓ Pt + G) w qBufOK p₀ T₀
            (ansBudgetSum (mprimAnsBudget ℓ) ansG) fuelNext cNext ∧
          SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ cNext))
            qPrim wExtra (qGame - 1)) ∧
        cont ans.1 = ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ cNext) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) qPrim wExtra qGame caps st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (st₁ : σ_ext)
         (caps' : Fin 4 → ℕ) (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode
          (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize, c_d.data.mem (bankBase + u) =
          writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u) →
        c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) qPrim wExtra (qGame - 1) caps' st₁ c_L') →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans st₁)) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (stepGame gq cont st K_after))
    (hExit : ∀ (qPrim wExtra qGame : ℕ) (caps : Fin 4 → ℕ) (st : σ_ext)
        (out₀ : List Bool) (c₀_end : RAMCfg r₀)
        (c_pre c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀_end.data →
      c₀_end.time ≤ T₀ →
      post₀ out₀ ⟨c₀_end.data, c₀_end.touched⟩ →
      (∃ tPre, Inv_ext tPre qPrim wExtra qGame caps st c_pre ∧ T₀ - c₀_end.time ≤ tPre) →
      c_ex.pc = exitPC →
      c_ex.data.regs regZero = 0 →
      c_ex.data.regs regALen = out₀.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀_end.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀_end.data.mem u) →
      c_ex.time ≤ c_pre.time + 6 →
      c_ex.queries = c_pre.queries →
      c_ex.touched = c_pre.touched →
      c_ex.data.mem = c_pre.data.mem →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont out₀ c₀_end st)) :
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
      {qPrim wExtra qGame : ℕ} {caps : Fin 4 → ℕ} {st₀ : σ_ext},
      RAMDataFits w c₀.data →
      ramRunHaltsAt (MPrimGA ℓ Pt + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum (mprimAnsBudget ℓ) ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G) w qBufOK p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG) fuel c₀ →
      SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
          (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀))
        qPrim wExtra qGame →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) qPrim wExtra qGame caps st₀ c_L →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (kiFold simMPrim stepGame
          (fun o₀ st' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
            | none => K_none st')
          (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀)
          st₀) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c₀ c_L qPrim wExtra qGame caps st₀ hFits₀ hH hCanon hSplit hpcL hZero hRegs hMem hInv
      have hc₀T : c₀.time ≤ T₀ := hH.1
      have hc₀Q : c₀.queries ≤ Q₀ := hH.2.1
      have hTB := hTimeBudget hInv
      obtain ⟨hCanonHere, hCanonNext⟩ := hCanon
      rcases relocCall2_step_classify (MPrimGA ℓ Pt + G) spec_out emb hInj (maxTime_L := maxTime)
          (by omega) hEndBank hBankFit hBankSzFit hProg hH hpcL hZero hRegs hMem
          (hInvBank hInv) with
        ⟨c₀', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c₀_next, hp₀, hPre0, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, hp₀, ⟨hk, hSite⟩, hPreQ, hPreT, hFitIn₀,
          hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
      · -- `detStep`
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ :=
          hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by
          cases fuel with
          | zero => exact False.elim hH'
          | succ _ => have := hH'.1; omega
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀ =
            ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀' := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind]
        have hSplit' : SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀'))
            qPrim wExtra qGame := by
          rwa [← hEx₀]
        have hCN : ramCanonQueriesWhere (MPrimGA ℓ Pt + G) w qBufOK p₀ T₀
            (ansBudgetSum (mprimAnsBudget ℓ) ansG) fuel c₀' :=
          hCanonNext (.next c₀') (by rw [hSW]; simp [supportAnsAt])
        have hFits' : RAMDataFits w c₀'.data :=
          ramDataFits_of_stepWithin_ki hFits₀ (by rw [hSW]; simp)
        have hZ' : c_L'.data.regs regZero = 0 :=
          (hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero
        have hInv' : Inv_ext (T₀ - c₀'.time) qPrim wExtra qGame caps st₀ c_L' :=
          hInvStep hInv (by omega) htL' hqL' hTcL' hFrR hMemO
        rw [hExL, hEx₀]
        exact ih hFits' hH' hCN hSplit' hpcL' hZ' hRegs' hMem' hInv'
      · -- `randStep`
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_L) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut)
              (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]
          change (restrictAnsAt (spec := spec_out) ansOut (.inl (c₀.data.regs s)) >>= _) = _
          simp [restrictAnsAt]
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next v)) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, bind_assoc]
          simp only [pure_bind]
        have hSplitR : ∀ v, SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next v)))
            qPrim wExtra qGame := by
          rw [hEx₀, simulateQ_bind] at hSplit
          change SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query
              (.inl (c₀.data.regs s))) >>= _) qPrim wExtra qGame at hSplit
          simp only [SplitQWithin, construct_query_bind] at hSplit
          exact hSplit
        rw [hSimL, hEx₀]
        change CoupPureQB4 _ Rel_final caps _
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut)
              (Fin (c₀.data.regs s + 1))) >>= fun v =>
            kiFold simMPrim stepGame _ (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next v)) st₀)
        refine CoupPureQB4.query_inl (c₀.data.regs s) (fun _ => rfl) _ _ fun v => ?_
        obtain ⟨htv, hqv, hMem₀v⟩ := hTQv v
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
        have hMemSv : RAMStep.next (c₀_next v) ∈
            supportAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)
              (ramStepWithin (spec := MPrimGA ℓ Pt + G) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hSW, supportAnsAt, simulateQ_bind]
          change _ ∈ support
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (.inl (c₀.data.regs s))) >>= _)
          rw [mem_support_bind_iff]
          exact ⟨v, by simp, by simp⟩
        have hFitsv : RAMDataFits w (c₀_next v).data :=
          ramDataFits_of_stepWithin_ki hFits₀ (supportAnsAt_subset_support _ _ hMemSv)
        have hCNv := hCanonNext (.next (c₀_next v)) hMemSv
        have hZv : (c_L_next v).data.regs regZero = 0 :=
          (hFrv regZero (fun _ => sysReg_ne_fR 0 (by decide) _)).trans hZero
        have hInvV : Inv_ext (T₀ - (c₀_next v).time) qPrim wExtra qGame caps st₀ (c_L_next v) :=
          hInvStep hInv (by omega) (by omega) hqLv (by rw [hTcLv]; exact Finset.subset_union_left)
            (fun rg _ hNE => hFrv rg hNE) (fun a _ => by rw [hMemv])
        exact ih hFitsv (hHv v) hCNv (hSplitR v) hpcLv hZv hRegsv
          (fun u hu => by rw [hMemv, hMem₀v]; exact hMem u hu) hInvV
      · -- `querySite`
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ,
          hRIQ, hFrQ⟩ := hStubL (by unfold Fits; omega) (by omega)
        have hQB : qBufOK (c₀.data.regs len)
            (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
          rw [hp₀] at hCanonHere
          exact hCanonHere hPreT
        have hc₀T_lt : c₀.time < T₀ := by omega
        let c₀_next : (a : (MPrimGA ℓ Pt + G).Range q_src) → RAMCfg r₀ := fun a =>
          let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
                     writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits)⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length) }
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr q_src) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) ((MPrimGA ℓ Pt + G).Range q_src)) >>=
            fun a =>
              let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
              let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
              if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
                  tNext ≤ T₀ then
                ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next a)
              else pure none) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt]
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          unfold ramStepWithin MainSecurity.ramStep
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn₀, hDec, ↓reduceIte,
            bind_assoc]
          refine bind_congr fun a => ?_
          by_cases h1 : Fits w (BitCodec.encode (⟨q_src, a⟩ :
              Σ q', (MPrimGA ℓ Pt + G).Range q')).length
          · by_cases h2 : Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q_src, a⟩ :
                Σ q', (MPrimGA ℓ Pt + G).Range q'))).length)
            · by_cases h3 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q_src, a⟩ :
                    Σ q', (MPrimGA ℓ Pt + G).Range q'))).length ≤ T₀
              · simp only [h1, h2, h3, and_self, ↓reduceIte, pure_bind, c₀_next]
              · simp only [h1, h2, h3, and_false, and_true, ↓reduceIte, pure_bind]
            · simp only [h1, h2, and_false, false_and, ↓reduceIte, pure_bind]
          · simp only [h1, false_and, ↓reduceIte, pure_bind]
        have hStepQ₀ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG))
            (ramStepWithin (spec := MPrimGA ℓ Pt + G) w RAMMacros.none T₀ p₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (.inr q_src) :
            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              { a : (MPrimGA ℓ Pt + G).Range q_src //
                ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) q_src a }) >>=
            fun a => pure (RAMStep.next (c₀_next a.1))) := by
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          unfold ramStepWithin MainSecurity.ramStep
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn₀, hDec, ↓reduceIte,
            bind_assoc, simulateQ_bind]
          change (Subtype.val <$>
              (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
                (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (.inr q_src) :
                OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansG)) _)) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          refine bind_congr fun ans => ?_
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAns₀ ans.1 ans.2
          have hTA' : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
              (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ :
                Σ q', (MPrimGA ℓ Pt + G).Range q'))).length ≤ T₀ := hTA
          simp only [hFB, hFO, hTA', and_self, ↓reduceIte, pure_bind, simulateQ_pure, c₀_next]
        have hSimQ₀ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG))
            (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (.inr q_src) :
            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
              (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              { a : (MPrimGA ℓ Pt + G).Range q_src //
                ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) q_src a }) >>=
            fun ans =>
              simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
                (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next ans.1))) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, simulateQ_bind, hStepQ₀, bind_assoc]
          simp only [pure_bind]
        have hCondShort : ∀ (a : (MPrimGA ℓ Pt + G).Range q_src),
            ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) q_src a →
            (let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
             let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
             if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
                 tNext ≤ T₀ then
               ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next a)
             else pure none) =
            ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next a) := by
          intro a ha
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAns₀ a ha
          simp only [hFB, hFO, hTA, and_self, ↓reduceIte]
        have hZQ : c_q.data.regs regZero = 0 :=
          (hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i := fun i =>
          (hFrQ (fR (emb i)) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm⟩)).trans (hRegs i)
        have hContDisp : ∀ (ans : { a : (MPrimGA ℓ Pt + G).Range q_src //
              ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) q_src a })
            (qPrim' wExtra' qGame' : ℕ) (st₁ : σ_ext) (caps' : Fin 4 → ℕ)
            (c_d : RAMCfg (linkRegs rChain r_A)),
          SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next ans.1)))
            qPrim' wExtra' qGame' →
          c_d.pc = relocCallDispPC2 basePC p₀ →
          c_d.data.regs regZero = 0 →
          c_d.data.regs regOutLen = (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')).length →
          c_d.data.regs regRetIdx = k →
          (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
          (∀ u < bankSize,
            c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR)
              (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')))) u) →
          c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
          (∀ c_L' : RAMCfg (linkRegs rChain r_A),
            c_L'.time ≤ c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
            c_L'.queries = c_d.queries →
            c_L'.touched = c_d.touched →
            c_L'.data.mem = c_d.data.mem →
            (∀ rg : Fin (linkRegs rChain r_A),
              rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
            Inv_ext (T₀ - (c₀.time + 1 + wordsFor w (c₀.data.regs len) +
              (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q'))).length))
              qPrim' wExtra' qGame' caps' st₁ c_L') →
          CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
            (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime c_d))
            (kiFold simMPrim stepGame
              (fun o₀ st' => match o₀ with
                | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
                | none => K_none st')
              (ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next ans.1))
              st₁) := by
          intro ans qPrim' wExtra' qGame' st₁ caps' c_d hSpN hpcD hZD hOLD hRID hRegsD hMemD hTD hMkInv
          have hMemAns : RAMStep.next (c₀_next ans.1) ∈
              supportAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)
                (ramStepWithin (spec := MPrimGA ℓ Pt + G) w RAMMacros.none T₀ p₀ c₀) := by
            rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]
            exact ⟨ans, by simp, by simp⟩
          have hFitsAns : RAMDataFits w (c₀_next ans.1).data := by
            obtain ⟨hFBAns, _, _, _, _⟩ := hAns₀ ans.1 ans.2
            refine ⟨fun i => ?_, fun a => ?_⟩
            · dsimp [c₀_next]
              by_cases hi : i = outLen
              · subst hi; simpa [Fits] using hFBAns
              · simp [Function.update_of_ne hi, hFits₀.1 i]
            · dsimp [c₀_next]
              unfold writeWords
              split_ifs with hRange
              · have hlt : a - c₀.data.regs outR <
                    (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ :
                      Σ q', (MPrimGA ℓ Pt + G).Range q'))).length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                exact packBits_mem_lt _ (List.getElem_mem hlt)
              · exact hFits₀.2 a
          have hHAns := (hAns₀ ans.1 ans.2).2.2.2.2
          have hCNAns := hCanonNext (.next (c₀_next ans.1)) hMemAns
          obtain ⟨c_L', hExD, hpcD', hmemD', hqD', htcD', htD', hOLSet, hFrD⟩ :=
            relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) emb bankReg bankBase bankSize
              basePC qCallPC exitPC faultPC p₀ hProg hk hSite (by unfold Fits; exact hSitesLt) c_d hpcD
              hRID (by omega)
          have hZ' : c_L'.data.regs regZero = 0 :=
            (hFrD regZero (sysReg_ne (by decide)) (sysReg_ne_fR 0 (by decide) _)).trans hZD
          have hRegs' : ∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = (c₀_next ans.1).data.regs i := by
            intro i
            by_cases hi : i = outLen
            · subst hi; rw [hOLSet, hOLD]; simp [c₀_next]
            · have hne : fR (r_A := r_A) (emb i) ≠ fR (emb outLen) :=
                (fR_injective.comp hInj).ne hi
              rw [hFrD (fR (emb i)) (sysReg_ne_fR 16 (by decide) _).symm hne, hRegsD i]
              simp [c₀_next, Function.update_of_ne hi]
          have hMem' : ∀ u < bankSize, c_L'.data.mem (bankBase + u) = (c₀_next ans.1).data.mem u := by
            intro u hu; rw [hmemD']; exact hMemD u hu
          have hInv' : Inv_ext (T₀ - (c₀_next ans.1).time) qPrim' wExtra' qGame' caps' st₁ c_L' := by
            dsimp [c₀_next]
            exact hMkInv c_L' (by omega) hqD' htcD' hmemD' hFrD
          rw [hExD]
          exact ih hFitsAns hHAns hCNAns hSpN hpcD' hZ' hRegs' hMem' hInv'
        rw [hSimQ₀] at hSplit
        rw [hExQ, hEx₀]
        rcases q_src with mpq | gq
        · change SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query
              (.inr (.inl mpq))) >>= _) qPrim wExtra qGame at hSplit
          simp only [SplitQWithin, construct_query_bind] at hSplit
          obtain ⟨hqPPos, hCwLe, hSpP⟩ := hSplit
          change CoupPureQB4 _ Rel_final caps _
            (simMPrim mpq >>= fun ans =>
              kiFold simMPrim stepGame _
                (let bits := BitCodec.encode (⟨.inl mpq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
                 let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
                 if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
                     tNext ≤ T₀ then
                   ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next ans.1)
                 else pure none)
                st₀)
          exact hQueryPrim qPrim wExtra qGame caps st₀ c₀ c_q ptr len outR outLen k hk
            mpq rem _ hFits₀ hSite hp₀ hPreT hqPPos hCwLe hQB hDec hIcoIn
            (fun ans => by
              have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG mpq ans.1).2 ans.2
              obtain ⟨hFB, _, hTA, hIco, _⟩ := hAns₀ ans.1 hS
              exact ⟨hTA, hFB, hIco⟩)
            hpcQ hZQ hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ hRegsQ
            (fun u hu => by rw [hmemQ]; exact hMem u hu)
            ⟨c_L, hInv, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
            (fun ans c_d h1 h2 h3 h4 h5 h6 h7 h8 => by
              have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG mpq ans.1).2 ans.2
              rw [hCondShort ans.1 hS]
              exact hContDisp ⟨ans.1, hS⟩ (qPrim - 1)
                (wExtra - (primCallWords w (mprimAnsBudget ℓ) mpq - bPrimWords)) qGame st₀
                (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1)) c_d
                (hSpP ⟨ans.1, hS⟩) h1 h2 h3 h4 h5 h6 h7 h8)
        · change SplitQWithin w (mprimAnsBudget ℓ) ansG bPrimWords
            (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query
              (.inr (.inr gq))) >>= _) qPrim wExtra qGame at hSplit
          simp only [SplitQWithin, construct_query_bind] at hSplit
          obtain ⟨hqGPos, hSpG⟩ := hSplit
          change CoupPureQB4 _ Rel_final caps _
            (stepGame gq
              (fun a =>
                let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
                let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
                if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
                    tNext ≤ T₀ then
                  ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next a)
                else pure none)
              st₀ fun ans st₁ =>
                kiFold simMPrim stepGame _
                  (let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q')
                   let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
                   if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
                       tNext ≤ T₀ then
                     ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ (c₀_next ans.1)
                   else pure none)
                  st₁)
          exact hQueryGame qPrim wExtra qGame caps st₀ c₀ c_q ptr len outR outLen k hk
            gq rem _ _ hFits₀ hSite hp₀ hPreT hqGPos hQB hDec hIcoIn
            (fun ans => by
              dsimp only
              have hS : ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) (.inr gq) ans.1 :=
                (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG gq ans.1).2 ans.2
              obtain ⟨hFB, _, hTA, hIco, hHAns⟩ := hAns₀ ans.1 hS
              have hMemAns : RAMStep.next (c₀_next ans.1) ∈
                  supportAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)
                    (ramStepWithin (spec := MPrimGA ℓ Pt + G) w RAMMacros.none T₀ p₀ c₀) := by
                rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]
                exact ⟨⟨ans.1, hS⟩, by simp, by simp⟩
              have hFitsAns : RAMDataFits w (c₀_next ans.1).data := by
                refine ⟨fun i => ?_, fun a => ?_⟩
                · dsimp [c₀_next]
                  by_cases hi : i = outLen
                  · subst hi; simpa [Fits] using hFB
                  · simp [Function.update_of_ne hi, hFits₀.1 i]
                · dsimp [c₀_next]
                  unfold writeWords
                  split_ifs with hRange
                  · have hlt : a - c₀.data.regs outR <
                        (packBits w (BitCodec.encode (⟨.inr gq, ans.1⟩ :
                          Σ q', (MPrimGA ℓ Pt + G).Range q'))).length := by omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                    exact packBits_mem_lt _ (List.getElem_mem hlt)
                  · exact hFits₀.2 a
              exact ⟨hTA, hFB, hIco,
                ⟨fuel, hFitsAns, hHAns, hCanonNext (.next (c₀_next ans.1)) hMemAns, hSpG ⟨ans.1, hS⟩⟩,
                hCondShort ans.1 hS⟩)
            hpcQ hZQ hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ hRegsQ
            (fun u hu => by rw [hmemQ]; exact hMem u hu)
            ⟨c_L, hInv, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
            (fun ans st₁ caps' c_d => by
              dsimp only
              intro h1 h2 h3 h4 h5 h6 h7 h8
              have hS : ShortAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG) (.inr gq) ans.1 :=
                (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG gq ans.1).2 ans.2
              have hCS := hCondShort ans.1 hS
              dsimp only at hCS
              rw [hCS]
              exact hContDisp ⟨ans.1, hS⟩ qPrim wExtra (qGame - 1) st₁ caps' c_d
                (hSpG ⟨ans.1, hS⟩) h1 h2 h3 h4 h5 h6 h7 h8)
      · -- `haltSite`
        obtain ⟨c_ex, hExH, hpcEx, hmemEx, hqEx, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi,
          hUnpEx, hFrEx⟩ := hStubL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimH : ramExec (spec := MPrimGA ℓ Pt + G) w p₀ T₀ c₀ = pure (some (outBits, c₀')) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW]; simp
        rw [hExH, hSimH, kiFold_pure]
        have hZEx : c_ex.data.regs regZero = 0 :=
          (hFrEx regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hOutLen : c_ex.data.regs regALen = outBits.length := by
          rw [hALEx, hts, unpackWords_length (by omega)]
        have hc₀'_eq : c₀' = RAMCfg.mk c₀.pc c₀.data
            (c₀.time + 1 + wordsFor w (c₀.data.regs len))
            c₀.queries
            (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr)
              (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) := by
          unfold ramStepWithin MainSecurity.ramStep at hSW
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', ↓reduceIte, hFitH, pure_bind,
            hPreT] at hSW
          injection hSW with hStepEq
          cases hStepEq
          rfl
        have hc₀_data : c₀'.data = c₀.data := by rw [hc₀'_eq]
        have hc₀_regs : c₀'.data.regs = c₀.data.regs := by rw [hc₀'_eq]
        have hRegsEx : ∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀'.data.regs i := fun i => by
          rw [hc₀_regs]
          exact (hFrEx (fR (emb i)) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(sysReg_ne_fR 10 (by decide) _).symm,
              (sysReg_ne_fR 11 (by decide) _).symm⟩)).trans (hRegs i)
        have hc₀'_time_eq : c₀'.time = c₀.time + 1 + wordsFor w (c₀.data.regs len) := by rw [hc₀'_eq]
        have hc₀'_time : c₀'.time ≤ T₀ := by omega
        exact hExit qPrim wExtra qGame caps st₀ outBits c₀' c_L c_ex
          (hc₀_data ▸ hFits₀) hc₀'_time hPost
          ⟨T₀ - c₀.time, hInv, by omega⟩
          hpcEx hZEx hOutLen hAPEx_lo hAPEx_hi hUnpEx hRegsEx
          (fun u hu => by rw [hmemEx, hc₀_data]; exact hMem u hu)
          htEx hqEx htcEx hmemEx hFrEx

end RelocCall4Engines

/-! ## §4. Resumable Banked Inner Stack (`KiInnerSub`, `kiInner_of_adv`, `kiInner_step1`) -/

section KiInnerStack

/-- Registers preserved by inner `KeyInd` stages strictly below `depth`: identical to
`IsSavedAbove 0 depth` except `capReg 1` (`sessPrimSpec` cap) may also be decremented by `MPrimGA`. -/
@[expose] def KiSavedAbove {r_A : ℕ} (depth : ℕ) (rg : Fin (linkRegs rChain r_A)) : Prop :=
  IsSavedAbove 0 depth rg ∧ rg ≠ capReg 1

theorem kiSavedAbove_mono {r_A d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {rg : Fin (linkRegs rChain r_A)} (h : KiSavedAbove d₂ rg) :
    KiSavedAbove d₁ rg :=
  ⟨isSavedAbove_mono hle h.1, h.2⟩

theorem isHubSavedReg_of_kiSavedAbove {ℓ : ℕ} {Pt : Type} {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : KiSavedAbove depth rg) (mpq : (MPrimGA ℓ Pt).Domain) :
    IsHubSavedReg hrChain (mprimCls mpq) rg := by
  rcases h.1 with rfl | rfl | rfl | ⟨cls, hne0, rfl⟩ | ⟨i, hi, rfl⟩
  · exact isHubSavedReg_regZero hrChain _
  · exact isHubSavedReg_regOne hrChain _
  · exact isHubSavedReg_regW hrChain _
  · refine isHubSavedReg_otherCap hrChain ?_
    intro hEq
    cases mpq with
    | inl _ => exact hne0 hEq
    | inr _ => exact h.2 (by rw [hEq]; rfl)
  · exact isHubSavedReg_fR hrChain (mprimCls mpq) i (by omega) (by omega)

/-- Resumable banked inner coroutine stack at `depth` (`depth = 0` for `p_A`, `depth = 1` for Model
`A → R_kind`, `depth = 2` for CLI `A → R_adapt → R_kind`) over any `KiPrimEnv`.
Stores zero PCs in `RAMSnapshot`, so `execResume` can resume a Stage-1 paused `PausedCtx` in a
completely different Stage-2 `RAMProgram` (`KemShCr`). -/
structure KiInnerSub {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn]
    (r_A w slotWords : ℕ)
    (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (depth : ℕ) where
  aInLen : ℕ
  comp : aIn → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool
  hShort : ∀ a : aIn,
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n_G qPred (comp a)
  numCallers : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  entryOff : ℕ
  qRetOff : ℕ
  hEntryOff : entryOff ≤ codeLen
  hQRetOff : qRetOff ≤ codeLen
  mkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A)
  hCodeLen : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    (mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC qUpPC hDonePC midPrimPC faultPC : ℕ),
    tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
    (∀ t, basePC ≤ t → tgtOK t) →
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  PausedCtx : Type
  pausedInv : (gq : G.Domain) →
    (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
    (bRem : ℕ) → PausedCtx → RAMCfg (linkRegs rChain r_A) → Prop
  pausedInv_ext : ∀ {gq cont bRem ctx c₁ c₂},
    pausedInv gq cont bRem ctx c₁ →
    (∀ rg, IsSavedBelow depth rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
    pausedInv gq cont bRem ctx c₂
  pausedBRem_le : ∀ {gq cont bRem ctx c},
    pausedInv gq cont bRem ctx c → bRem ≤ timeBudget
  pausedContShort : ∀ {gq cont bRem ctx c},
    pausedInv gq cont bRem ctx c →
    ∀ a : G.Range gq, ShortAnsAt G ansG gq a →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n_G qPred (cont a)
  execStart : ∀ {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC
      (mkCode basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove depth rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (_hStepGame : ∀ (gq : G.Domain)
      (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
      (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (ctx : PausedCtx)
      (c_up : RAMCfg (linkRegs rChain r_A))
      (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      qPred gq →
      (BitCodec.encode gq).length ≤ n_G →
      GlobalStateInv w c_up →
      parentInv st c_up →
      pausedInv gq cont bRem ctx c_up →
      (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords depth →
      c_up.data.regs regOutLen = (BitCodec.encode gq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords depth) (BitCodec.encode gq).length =
        BitCodec.encode gq →
      c_up.time + bRem + parentReserve st ≤ maxTime →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
        (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
        (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
        ansBits.length ≤ ansG gq →
        GlobalStateInv w cRet →
        parentInv st' cRet →
        (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
        cRet.pc = basePC + qRetOff →
        cRet.data.regs regALen = ansBits.length →
        unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
        (4 + depth) * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords (4 + 3 * depth) ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow depth rg → cRet.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords depth addr → cRet.data.mem addr = c_up.data.mem addr) →
        cRet.time + bRem + parentReserve st' ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime cRet))
          (K_after ans st')) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up))
        (stepGame gq cont st K_after))
    (_hExit : ∀ (b : Bool) (st : σ_ext) (caps : Fin 4 → ℕ)
      (c_done : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_done →
      parentInv st c_done →
      (∀ cls : Fin 4, c_done.data.regs (capReg cls) = caps cls) →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
        x < (4 + depth) * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_done))
        (K_halt b st))
    (a : aIn) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (c_in : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c_in →
    InitBelow w initP0 depth c_in →
    parentInv st₀ c_in →
    (∀ cls : Fin 4, c_in.data.regs (capReg cls) = caps cls) →
    c_in.pc = basePC + entryOff →
    unpackWords w c_in.data.mem (upGQSlot w slotWords depth) aInLen = BitCodec.encode a →
    c_in.time + timeBudget + parentReserve st₀ ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_in))
      (kiFold PE.simMPrim stepGame K_halt (comp a) st₀)
  execResume : ∀ {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC
      (mkCode basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove depth rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (_hStepGame : ∀ (gq : G.Domain)
      (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
      (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (ctx : PausedCtx)
      (c_up : RAMCfg (linkRegs rChain r_A))
      (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      qPred gq →
      (BitCodec.encode gq).length ≤ n_G →
      GlobalStateInv w c_up →
      parentInv st c_up →
      pausedInv gq cont bRem ctx c_up →
      (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords depth →
      c_up.data.regs regOutLen = (BitCodec.encode gq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords depth) (BitCodec.encode gq).length =
        BitCodec.encode gq →
      c_up.time + bRem + parentReserve st ≤ maxTime →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
        (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
        (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
        ansBits.length ≤ ansG gq →
        GlobalStateInv w cRet →
        parentInv st' cRet →
        (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
        cRet.pc = basePC + qRetOff →
        cRet.data.regs regALen = ansBits.length →
        unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
        (4 + depth) * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords (4 + 3 * depth) ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow depth rg → cRet.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords depth addr → cRet.data.mem addr = c_up.data.mem addr) →
        cRet.time + bRem + parentReserve st' ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime cRet))
          (K_after ans st')) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up))
        (stepGame gq cont st K_after))
    (_hExit : ∀ (b : Bool) (st : σ_ext) (caps : Fin 4 → ℕ)
      (c_done : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_done →
      parentInv st c_done →
      (∀ cls : Fin 4, c_done.data.regs (capReg cls) = caps cls) →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
        x < (4 + depth) * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_done))
        (K_halt b st))
    (gq : G.Domain)
    (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
    (bRem : ℕ) (ctx : PausedCtx)
    (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
    (ansBits : List Bool) (st₀ : σ_ext) (caps : Fin 4 → ℕ)
    (cRet : RAMCfg (linkRegs rChain r_A)),
    BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
    ansBits.length ≤ ansG gq →
    GlobalStateInv w cRet →
    parentInv st₀ cRet →
    pausedInv gq cont bRem ctx cRet →
    (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps cls) →
    cRet.pc = basePC + qRetOff →
    cRet.data.regs regALen = ansBits.length →
    unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
    (4 + depth) * bankSz w ≤ cRet.data.regs regAPtr →
    (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * depth) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
    cRet.time + bRem + parentReserve st₀ ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime cRet))
      (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀)

/-! ### Depth-0 Base Case (`kiInner_of_adv`): Bank-0 Resumable Adversary Wrapper -/

/-- Program-independent paused context for a Bank-0 external adversary `p_A`. -/
structure AdvPausedCtx (r_A : ℕ) where
  c_A : RAMCfg r_A
  ptr : Fin r_A
  len : Fin r_A
  outR : Fin r_A
  outLen : Fin r_A
  k : ℕ
  fuelNext : ℕ

private theorem compileAdvUnit_length_eq_zero_ki {r_A : ℕ}
    (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
        regSrcB basePC qB hD flt p_A).length =
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
        regSrcB 0 0 0 0 p_A).length := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  dsimp only [compileAdvUnit]
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length]
  have hBT := Computational.Proofs.WordRAM.Link.BankedChainStages.binTreeAux_length_of_eq_len
    (r := linkRegs rChain r_A) regRetIdx regTmp1 regSrcB
    (advDispFuel (advQuerySitesAux 0 p_A).length)
    0 (basePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
        3 * (advHaltSitesAux 0 p_A).length)
    0 (0 + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
        3 * (advHaltSitesAux 0 p_A).length)
    (advDispLeaves embA basePC (advQuerySitesAux 0 p_A))
    (advDispLeaves embA 0 (advQuerySitesAux 0 p_A))
    (by simp [advDispLeaves])
  dsimp only [embA] at hBT ⊢
  omega

theorem advRamExec_short_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawG : LawfulBitCodec G.Domain)
    {r_A w addrBound n T_A Q_A Sp_A : ℕ} {ansG : G.Domain → ℕ}
    (p_A : RAMProgram r_A)
    (hw0 : 0 < w) :
    ∀ (fuel : ℕ) (c : RAMCfg r_A),
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG
        (fun s => ∀ a ∈ s, a < addrBound)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ansG fuel c →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
        (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c)) := by
  intro fuel
  induction fuel with
  | zero => intro _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c hH hC
      obtain ⟨hCT, hCQ, _, _, _, hStep⟩ := hH
      obtain ⟨hCHere, hCNext⟩ := hC
      cases hp : p_A[c.pc]? with
      | none =>
          have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
              (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
            simp [ramStepWithin, hp, supportAnsAt]
          exact False.elim (hStep .fault hFault)
      | some instr =>
          have hPreT : c.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T_A := by
            by_contra hGt
            have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
                (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
              simp [ramStepWithin, hp, hGt, supportAnsAt]
            exact hStep .fault hFault
          have hPrePos : 1 ≤ MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs := by
            cases instr <;> simp [MainSecurity.ramInstrPreCost]
            omega
          have hcTLt : c.time < T_A := by omega
          rw [ramExec_step w p_A T_A c hcTLt]
          cases instr with
          | query ptr len outR outLen =>
              rw [hp] at hCHere
              have hPreQ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A := by
                simp [MainSecurity.ramInstrPreCost] at hPreT; omega
              have hPreQ' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T_A := by omega
              obtain ⟨hLenLe, q₀, hBsEq⟩ := hCHere hPreQ
              have hFitIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hNF
                have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
                    (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                  simp [ramStepWithin, MainSecurity.ramStep, hp, MainSecurity.ramInstrPreCost,
                    hPreQ', hNF, supportAnsAt]
                exact hStep .fault hFault
              have hDec : BitCodec.decode (α := G.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q₀, []) := by
                rw [hBsEq]; simpa using hLawG q₀ []
              have hLenEq : (BitCodec.encode q₀).length = c.data.regs len := by
                rw [← hBsEq, unpackWords_length hw0]
              have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c =
                  ((OracleSpec.query (spec := unifSpec + G) (.inr q₀) :
                    OracleComp (unifSpec + G) (G.Range q₀)) >>= fun a =>
                    let bits := BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')
                    let ws := packBits w bits
                    let tNext := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                    if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ tNext ≤ T_A then
                      pure (.next { pc := c.pc + 1
                                    data := ⟨Function.update c.data.regs outLen bits.length,
                                      writeWords c.data.mem (c.data.regs outR) ws⟩
                                    time := tNext
                                    queries := c.queries + 1
                                    touched := c.touched ∪
                                      Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) })
                    else pure .fault) := by
                unfold ramStepWithin MainSecurity.ramStep
                simp only [hp, MainSecurity.ramInstrPreCost, hPreQ', hFitIn, hDec, ↓reduceIte,
                  bind_assoc]
                refine bind_congr fun a => ?_
                by_cases h1 : Fits w (BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')).length
                · by_cases h2 : Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q₀, a⟩ :
                      Σ q', G.Range q'))).length)
                  · by_cases h3 : c.time + 1 + wordsFor w (c.data.regs len) +
                        (packBits w (BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q'))).length ≤ T_A
                    · simp only [h1, h2, h3, and_self, ↓reduceIte, pure_bind]
                    · simp only [h1, h2, h3, and_false, and_true, ↓reduceIte, pure_bind]
                  · simp only [h1, h2, and_false, false_and, ↓reduceIte, pure_bind]
                · simp only [h1, false_and, ↓reduceIte, pure_bind]
              have hGoalEq :
                  simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                    (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c >>= fun st =>
                      match st with
                      | .next c' => ramExec (spec := G) w p_A T_A c'
                      | .halt out c' => pure (some (out, c'))
                      | .fault => pure none) =
                  ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr q₀)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (G.Range q₀)) >>= fun a =>
                    let bits := BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')
                    let ws := packBits w bits
                    let tNext := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                    if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ tNext ≤ T_A then
                      simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                        (ramExec (spec := G) w p_A T_A
                          { pc := c.pc + 1
                            data := ⟨Function.update c.data.regs outLen bits.length,
                              writeWords c.data.mem (c.data.regs outR) ws⟩
                            time := tNext
                            queries := c.queries + 1
                            touched := c.touched ∪
                              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) })
                    else pure none) := by
                rw [hStepEq, bind_assoc, simulateQ_bind, simulateQ_spec_query]
                dsimp only [liftGameToPrim]
                refine bind_congr fun a => ?_
                split_ifs <;> simp only [pure_bind, simulateQ_pure]
              refine hGoalEq ▸ allGameQueriesShortWhere_bind
                ⟨trivial, by omega, fun _ _ => trivial⟩ fun a haSupp => ?_
              have ha : ShortAnsAt G ansG q₀ a := by
                rw [simulateQ_spec_query] at haSupp
                simp only [restrictAnsAt, support_map, Set.mem_image] at haSupp
                obtain ⟨⟨a', ha'⟩, -, rfl⟩ := haSupp
                exact (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG q₀ a').1 ha'
              let bits := BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')
              let ws := packBits w bits
              let tNext := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
              let cNext : RAMCfg r_A :=
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits.length,
                    writeWords c.data.mem (c.data.regs outR) ws⟩
                  time := tNext
                  queries := c.queries + 1
                  touched := c.touched ∪
                    Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                    Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
              have hCond : Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ tNext ≤ T_A := by
                by_contra hBad
                have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
                    (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                  rw [hStepEq, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                  refine ⟨a, ?_, ?_⟩
                  · change a ∈ support (restrictAnsAt (spec := G) ansG (.inr q₀))
                    simp only [restrictAnsAt, support_map, Set.mem_image]
                    exact ⟨⟨a, ha⟩, by simp, rfl⟩
                  · simp [bits, ws, tNext, hBad]
                exact hStep .fault hFault
              have hMemN : RAMStep.next cNext ∈ supportAnsAt (spec := G) ansG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                rw [hStepEq, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                refine ⟨a, ?_, ?_⟩
                · change a ∈ support (restrictAnsAt (spec := G) ansG (.inr q₀))
                  simp only [restrictAnsAt, support_map, Set.mem_image]
                  exact ⟨⟨a, ha⟩, by simp, rfl⟩
                · simp [bits, ws, tNext, cNext, hCond]
              dsimp only [bits, ws, tNext, cNext] at hCond ⊢
              rw [ite_eq_left hCond]
              exact ih cNext (hStep (.next cNext) hMemN) (hCNext (.next cNext) hMemN)
          | rand d s =>
              have hT1 : c.time + 1 ≤ T_A := by simp [MainSecurity.ramInstrPreCost] at hPreT; omega
              have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c =
                  ((OracleSpec.query (spec := unifSpec + G) (.inl (c.data.regs s)) :
                    OracleComp (unifSpec + G) (Fin (c.data.regs s + 1))) >>= fun v =>
                    pure (.next { pc := c.pc + 1
                                  data := c.data.set d v.val
                                  time := c.time + 1
                                  queries := c.queries
                                  touched := c.touched })) := by
                unfold ramStepWithin MainSecurity.ramStep
                simp only [hp, MainSecurity.ramInstrPreCost, hT1, ↓reduceIte, bind_assoc]
                refine bind_congr fun v => ?_
                have hFv : Fits w v.val := by
                  by_contra hNF
                  have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
                      (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                    unfold supportAnsAt ramStepWithin MainSecurity.ramStep
                    simp only [hp, MainSecurity.ramInstrPreCost, hT1, ↓reduceIte, bind_assoc,
                      simulateQ_bind, mem_support_bind_iff]
                    exact ⟨v, by simp [restrictAnsAt], by simp [hNF]⟩
                  exact hStep .fault hFault
                simp only [hFv, hT1, ↓reduceIte, pure_bind]
              rw [hStepEq, bind_assoc, simulateQ_bind]
              change ∀ v, AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ)
                ansG n (fun _ => True) _
              intro v
              let cNext : RAMCfg r_A :=
                { pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1,
                  queries := c.queries, touched := c.touched }
              have hMemN : RAMStep.next cNext ∈ supportAnsAt (spec := G) ansG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                rw [hStepEq, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictAnsAt], by simp [cNext]⟩
              simp only [pure_bind]
              exact ih cNext (hStep (.next cNext) hMemN) (hCNext (.next cNext) hMemN)
          | halt ptr len =>
              have hPreH : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T_A := by
                simp [MainSecurity.ramInstrPreCost] at hPreT; omega
              have hFitH : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hNF
                have hFault : RAMStep.fault ∈ supportAnsAt (spec := G) ansG
                    (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                  simp [ramStepWithin, MainSecurity.ramStep, hp, MainSecurity.ramInstrPreCost,
                    hPreH, hNF, supportAnsAt]
                exact hStep .fault hFault
              have hStepEq : ∃ out c', ramStepWithin (spec := G) w RAMMacros.none T_A p_A c =
                  pure (.halt out c') := by
                unfold ramStepWithin MainSecurity.ramStep
                simp only [hp, MainSecurity.ramInstrPreCost, hPreH, hFitH, ↓reduceIte, pure_bind]
                have hPreH' : c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A := by omega
                simp only [hPreH', ↓reduceIte]
                exact ⟨_, _, rfl⟩
              obtain ⟨out, c', hSW⟩ := hStepEq
              rw [hSW, pure_bind, simulateQ_pure]
              trivial
          | _ =>
              have hDet : ∃ s, ramStepWithin (spec := G) w RAMMacros.none T_A p_A c = pure s := by
                unfold ramStepWithin MainSecurity.ramStep
                simp only [hp, RAMMacros.none]
                all_goals (try split_ifs)
                all_goals (try simp only [pure_bind])
                all_goals (try split_ifs)
                all_goals exact ⟨_, rfl⟩
              obtain ⟨s, hSW⟩ := hDet
              have hMemS : s ∈ supportAnsAt (spec := G) ansG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) := by
                rw [hSW]; simp [supportAnsAt]
              cases s with
              | fault => exact False.elim (hStep .fault hMemS)
              | halt out c' => rw [hSW, pure_bind, simulateQ_pure]; trivial
              | next c' =>
                  rw [hSW, pure_bind]
                  exact ih c' (hStep (.next c') hMemS) (hCNext (.next c') hMemS)

theorem advExec_short_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawG : LawfulBitCodec G.Domain)
    {r_A w addrBound n T_A Q_A Sp_A : ℕ} {ansG : G.Domain → ℕ}
    (p_A : RAMProgram r_A) (dOut : Bool)
    (hw0 : 0 < w)
    (hHalts : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ansG
      (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanon : RAMPhaseCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansG (RAMSnapshot.empty r_A) []) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
      (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (evalOracleRAM w RAMMacros.none p_A dOut T_A ())) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hC₀ := hCanon c₀ hLoad
  unfold evalOracleRAM
  change AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
    (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
      (ramRunPhase w RAMMacros.none p_A T_A (RAMSnapshot.empty r_A) [] >>= _))
  rw [ramRunPhase_eq_ramExec, hLoad, simulateQ_bind]
  refine allGameQueriesShortWhere_bind (advRamExec_short_ki hLawG p_A hw0 T_A c₀ hH₀ hC₀) fun o _ => ?_
  cases o with
  | none => simp [AllGameQueriesShortWhere]
  | some oc =>
      dsimp only
      cases BitCodec.decode (α := Bool) oc.1 <;> simp [AllGameQueriesShortWhere]

private theorem kiAdv_prog_parts {r_A w slotWords basePC qUpPC hDonePC faultPC : ℕ}
    (p_A : RAMProgram r_A) {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        basePC (basePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length)
        hDonePC faultPC p_A ++
       advQBridgeAndRetCode w slotWords
        (basePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length)
        qUpPC (advDispBasePC basePC p_A))) :
    let unitLen := (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length
    ProgAt p basePC (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        basePC (basePC + unitLen) hDonePC faultPC p_A) ∧
    ProgAt p (basePC + unitLen) (advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)) ∧
    ProgAt p (advDispBasePC basePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC basePC p_A) (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length
  have hUL : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      basePC (basePC + unitLen) hDonePC faultPC p_A).length = unitLen :=
    compileAdvUnit_length_eq_zero_ki basePC (basePC + unitLen) hDonePC faultPC p_A
  obtain ⟨hProgUnit, hProgBr0⟩ := ProgAt.split_append hProg
  refine ⟨hProgUnit, by rw [hUL] at hProgBr0; exact hProgBr0, ?_⟩
  dsimp only [compileAdvUnit] at hProgUnit
  obtain ⟨hP012, hP3⟩ := ProgAt.split_append hProgUnit
  convert hP3 using 1
  · simp [compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length, advDispBasePC]; omega
  · rfl

/-- Shared adversary query-return + binary-tree dispatch step for `kiInner_of_adv` (`querySite` & `execResume`). -/
private theorem kiAdv_retDisp_step {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {σ_ext : Type} {r_A w slotWords addrBound n nAns maxTime basePC qUpPC : ℕ}
    (p_A : RAMProgram r_A) (G_geom : BankGeom w slotWords)
    (hAddr : addrBound ≤ 4 * bankSz w) (hSlotG : wordsFor w (n + nAns + 1) ≤ slotWords)
    (hFitTot : Fits w (n + nAns + 1)) (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    {p : RAMProgram (linkRegs rChain r_A)}
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (hProgBr : ProgAt p (basePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length)
      (advQBridgeAndRetCode w slotWords
        (basePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length)
        qUpPC (advDispBasePC basePC p_A)))
    (hProgDisp : ProgAt p (advDispBasePC basePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC basePC p_A) (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))))
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {k : ℕ} (hk : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen))
    {gq : G.Domain} {ans : G.Range gq} {ansBits : List Bool} {st' : σ_ext} {caps' : Fin 4 → ℕ}
    {cRet : RAMCfg (linkRegs rChain r_A)}
    (hPairEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits)
    (hQLenN : (BitCodec.encode gq).length ≤ n) (hAnsLe : ansBits.length ≤ nAns)
    (hFO : Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length))
    (hIcoOut : ∀ x ∈ Finset.Ico (c_A.data.regs outR)
      (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length), x < addrBound)
    (hGRet : GlobalStateInv w cRet) (hPRet : parentInv st' cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls)
    (hpcRet : cRet.pc = basePC + ((compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 53))
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hAnsUnp : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAPGe : (4 + 0) * bankSz w ≤ cRet.data.regs regAPtr)
    (hAPLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * 0) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hSO : cRet.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSR : cRet.data.regs regAdvSaveRet = k)
    (hSL : cRet.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hSQ : unpackWords w cRet.data.mem (advQSaveSlot w slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hFARet : ∀ j : Fin r_A, cRet.data.regs (fA (r_R := rChain) j) = c_A.data.regs j)
    (hMARet : ∀ a < addrBound, cRet.data.mem a = c_A.data.mem a)
    (hTimeRet : cRet.time + (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) ≤ maxTime) :
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits w bits
    ∃ c_L' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_L' ∧
      GlobalStateInv w c_L' ∧ parentInv st' c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps' cls) ∧
      c_L'.pc = basePC + (c_A.pc + 1) ∧
      (∀ j : Fin r_A, c_L'.data.regs (fA (r_R := rChain) j) =
        Function.update c_A.data.regs outLen bits.length j) ∧
      (∀ a < addrBound, c_L'.data.mem a = writeWords c_A.data.mem (c_A.data.regs outR) ws a) ∧
      c_L'.time ≤ cRet.time + (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPackEq : (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length =
      wordsFor w ((BitCodec.encode gq).length + ansBits.length) := by
    rw [packBits_length hw0, hPairEnc, List.length_append]
  have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords := le_trans (wordsFor_mono w (by omega)) hSlotG
  have hFitTotRet : Fits w ((BitCodec.encode gq).length + ansBits.length) := by unfold Fits at hFitTot ⊢; omega
  obtain ⟨c_d, hExRet, hGD, hpcD, hSBD, _, hRID, hMemD, _, htD, hFAD, hSavD, hCapsD⟩ :=
    advQRet_exec (spec := spec_out) (maxTime := maxTime) (BitCodec.encode gq) ansBits G_geom
      hProgBr cRet (by omega) hGRet hSQ hSL hALRet hAnsUnp ⟨by simpa using hAPGe, by simpa using hAPLoc⟩
      (by rw [hSO, ← hPackEq]; exact hFO)
      (fun x hx => by rw [hSO, ← hPackEq] at hx; exact lt_of_lt_of_le (hIcoOut x hx) hAddr)
      hSlotQ hFitTotRet (by omega)
  have hLL : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A)).length =
      (advQuerySitesAux 0 p_A).length := by simp [advDispLeaves]
  have hkL : k < (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A)).length := hLL ▸ hk
  have hLeafEq : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))[k]'hkL =
      (fA (r_R := rChain) outLen, basePC + (c_A.pc + 1)) := by
    simp only [advDispLeaves, List.getElem_map, hSite, Nat.add_assoc]
  have hFuelLe : advDispFuel (advQuerySitesAux 0 p_A).length ≤ w := advDispFuel_le_of_lt_pow hw1 hSitesLt
  obtain ⟨c_L', hExDisp, hpcL', hMemL', _, hTcL', htL', hSetOL, hFrL'⟩ :=
    binTreeAux_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p_A).length) 0 (advDispBasePC basePC p_A)
      (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A)) k hkL
      (hLL ▸ le_two_pow_advDispFuel (advQuerySitesAux 0 p_A).length)
      (by unfold Fits; rw [hLL]; omega) hProgDisp c_d hpcD (by rw [hRID, hSR]; omega) (by omega)
  rw [hLeafEq] at hpcL' hSetOL hFrL'
  refine ⟨c_L', hExRet.trans hExDisp,
    { hZero := (hFrL' regZero (sysReg_ne (by decide)) (sysReg_ne_fA 0 (by decide) _)).trans hGD.hZero
      hOne := (hFrL' regOne (sysReg_ne (by decide)) (sysReg_ne_fA 1 (by decide) _)).trans hGD.hOne
      hW := (hFrL' regW (sysReg_ne (by decide)) (sysReg_ne_fA 2 (by decide) _)).trans hGD.hW
      hMemFits := by rw [hMemL']; exact hGD.hMemFits
      hTouched := by rw [hTcL']; exact hGD.hTouched
      hCapsFit := fun cls => by
        rw [hFrL' (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA cls _)]
        exact hGD.hCapsFit cls },
    hParentPres hPRet
      (fun rg hS => by
        rw [hFrL' rg (isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide)) (isSavedAbove_ne_fA hS.1 _), hSavD rg hS.1])
      (fun addr hM => by
        rw [hMemL', hMemD, writeWords_out _ _ _ addr]
        rw [hSO, ← hPairEnc]
        by_cases h0 : (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length = 0
        · by_cases hlt : addr < c_A.data.regs outR; exact Or.inl hlt; exact Or.inr (by omega)
        · have hEnd : c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ addrBound := by
            have := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length - 1)
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [right; (right; unfold slotBase at h1); (right; unfold slotBase at h1)] <;> omega),
    fun cls => by
      rw [hFrL' (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA cls _), hCapsD cls, hCapsRet cls],
    hpcL',
    fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [hSetOL, hSBD, ← hPairEnc]; simp
      · rw [hFrL' (fA j) (sysReg_ne_fA 16 (by decide) j).symm (fA_injective.ne hj), hFAD j, hFARet j, Function.update_of_ne hj],
    fun a ha => by
      rw [hMemL', hMemD, hSO, ← hPairEnc]; unfold writeWords; split_ifs; rfl; exact hMARet a ha,
    by omega⟩

/-- **Bank-0 resumable `KiInnerSub` base case (`kiInner_of_adv`):** wraps an external game adversary
`p_A` (with `addrBound ≤ 4 * bankSz w`) into a `depth = 0` `KiInnerSub` with `1 * T_A` non-query
slope, `512 * ramProgramBits p_A + 53456` description bits, and full cross-program `execResume`. -/
@[expose] def kiInner_of_advAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (hLawfulG : LawfulBitCodec G.Domain)
    {r_A w slotWords addrBound n nAns T_A Q_A Sp_A : ℕ}
    (ansG : G.Domain → ℕ) (hAnsGLe : ∀ q, ansG q ≤ nAns)
    (p_A : RAMProgram r_A) (dOut : Bool)
    (G_geom : BankGeom w slotWords)
    (hAddr : addrBound ≤ 4 * bankSz w)
    (hSlotG : wordsFor w (n + nAns + 1) ≤ slotWords)
    (hFitTot : Fits w (n + nAns + 1))
    (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hHalts0 : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ansG
      (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanon0 : RAMPhaseCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansG (RAMSnapshot.empty r_A) []) :
    KiInnerSub (G := G) PE ansG n (fun _ => True) Unit r_A w slotWords
      (fun mem regs => (∀ a < addrBound, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0) 0 :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p_A).length
  let perQueryGlue := 63 * n + 21 * nAns + 2 * w + 40
  let postDec : Option (List Bool × RAMCfg r_A) → OracleComp (unifSpec + G) Bool := fun res =>
    match res with
    | some (out, _) => pure (decodeOrDefault dOut out)
    | none => pure dOut
  let advPaused : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → AdvPausedCtx r_A → RAMCfg (linkRegs rChain r_A) → Prop :=
    fun gq cont bRem ctx c =>
      let qBits := BitCodec.encode gq
      ctx.k < (advQuerySitesAux 0 p_A).length ∧
      (advQuerySitesAux 0 p_A)[ctx.k]? = some (ctx.c_A.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
      p_A[ctx.c_A.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
      RAMDataFits w ctx.c_A.data ∧
      ctx.c_A.time + 1 + wordsFor w qBits.length ≤ T_A ∧
      ctx.c_A.queries + 1 ≤ Q_A ∧
      ctx.c_A.data.regs ctx.len = qBits.length ∧
      qBits.length ≤ n ∧
      unpackWords w ctx.c_A.data.mem (ctx.c_A.data.regs ctx.ptr) qBits.length = qBits ∧
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
        let ws := packBits w bits
        let cNext : RAMCfg r_A :=
          { pc := ctx.c_A.pc + 1
            data := ⟨Function.update ctx.c_A.data.regs ctx.outLen bits.length,
              writeWords ctx.c_A.data.mem (ctx.c_A.data.regs ctx.outR) ws⟩
            time := ctx.c_A.time + 1 + wordsFor w qBits.length + ws.length
            queries := ctx.c_A.queries + 1
            touched := ctx.c_A.touched ∪
              Finset.Ico (ctx.c_A.data.regs ctx.ptr)
                (ctx.c_A.data.regs ctx.ptr + wordsFor w qBits.length) ∪
              Finset.Ico (ctx.c_A.data.regs ctx.outR) (ctx.c_A.data.regs ctx.outR + ws.length) }
        Fits w bits.length ∧
        Fits w (ctx.c_A.data.regs ctx.outR + ws.length) ∧
        cNext.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (ctx.c_A.data.regs ctx.outR)
          (ctx.c_A.data.regs ctx.outR + ws.length), x < addrBound) ∧
        RAMDataFits w cNext.data ∧
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG
          (fun s => ∀ a ∈ s, a < addrBound)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          ctx.fuelNext cNext ∧
        ramCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A ansG ctx.fuelNext cNext ∧
        cont ans.1 = simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
          (ramExec (spec := G) w p_A T_A cNext >>= postDec)) ∧
      c.data.regs regAdvSaveOut = ctx.c_A.data.regs ctx.outR ∧
      c.data.regs regAdvSaveRet = ctx.k ∧
      c.data.regs regAdvSaveQLen = qBits.length ∧
      unpackWords w c.data.mem (advQSaveSlot w slotWords) qBits.length = qBits ∧
      (∀ j : Fin r_A, c.data.regs (embA j) = ctx.c_A.data.regs j) ∧
      (∀ a < addrBound, c.data.mem a = ctx.c_A.data.mem a) ∧
      bRem = (21 * (qBits.length + nAns) + 14) + (2 * w + 4) +
        ((T_A - (ctx.c_A.time + 1 + wordsFor w qBits.length)) +
          (Q_A - (ctx.c_A.queries + 1)) * perQueryGlue + 10)
  have hAdvLoop : ∀ {σ_ext β : Type}
      {maxTime basePC qUpPC hDonePC faultPC : ℕ}
      {p : RAMProgram (linkRegs rChain r_A)}
      (hProg : ProgAt p basePC
        (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          basePC (basePC + unitLen) hDonePC faultPC p_A ++
         advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)))
      (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
      (parentReserve : σ_ext → ℕ)
      (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
      (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
        parentInv st c₁ →
        (∀ rg, KiSavedAbove 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
        (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
        parentInv st c₂)
      (stepGame : (gq : G.Domain) →
        (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
        σ_ext →
        (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
            OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
      (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (hStepGame : ∀ (gq : G.Domain)
        (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
        (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (ctx : AdvPausedCtx r_A)
        (c_up : RAMCfg (linkRegs rChain r_A))
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
        True →
        (BitCodec.encode gq).length ≤ n →
        GlobalStateInv w c_up →
        parentInv st c_up →
        advPaused gq cont bRem ctx c_up →
        (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
        c_up.pc = qUpPC →
        c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
        c_up.data.regs regOutLen = (BitCodec.encode gq).length →
        unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode gq).length =
          BitCodec.encode gq →
        c_up.time + bRem + parentReserve st ≤ maxTime →
        (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
          (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
          (cRet : RAMCfg (linkRegs rChain r_A)),
          BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
          ansBits.length ≤ ansG gq →
          GlobalStateInv w cRet →
          parentInv st' cRet →
          (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
          cRet.pc = basePC + (unitLen + 53) →
          cRet.data.regs regALen = ansBits.length →
          unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
          (4 + 0) * bankSz w ≤ cRet.data.regs regAPtr →
          (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
            (slotBase w slotWords (4 + 3 * 0) ≤ cRet.data.regs regAPtr ∧
              cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
          (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
          (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
          cRet.time + bRem + parentReserve st' ≤ maxTime →
          CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
            (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime cRet))
            (K_after ans st')) →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_up))
          (stepGame gq cont st K_after))
      (hExit : ∀ (b : Bool) (st : σ_ext) (caps : Fin 4 → ℕ)
        (c_done : RAMCfg (linkRegs rChain r_A)),
        GlobalStateInv w c_done →
        parentInv st c_done →
        (∀ cls : Fin 4, c_done.data.regs (capReg cls) = caps cls) →
        c_done.pc = hDonePC →
        Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
        (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
          (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
          x < (4 + 0) * bankSz w) →
        decodeOrDefault false
          (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
        c_done.time + parentReserve st ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_done))
          (K_halt b st))
      (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs rChain r_A))
      (st : σ_ext) (caps : Fin 4 → ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG
        (fun s => ∀ a ∈ s, a < addrBound)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ansG fuel c_A →
      GlobalStateInv w c_L →
      parentInv st c_L →
      (∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls) →
      c_L.pc = basePC + c_A.pc →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ a < addrBound, c_L.data.mem a = c_A.data.mem a) →
      c_L.time + ((T_A - c_A.time) + (Q_A - c_A.queries) * perQueryGlue + 10) +
        parentReserve st ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (kiFold PE.simMPrim stepGame K_halt
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
            (ramExec (spec := G) w p_A T_A c_A >>= postDec)) st) := by
    intro σ_ext β maxTime basePC qUpPC hDonePC faultPC p hProg Rel_final parentReserve parentInv
      hParentPres stepGame K_halt hStepGame hExit
    have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
    have hw0 : 0 < w := by omega
    have hPow := G_geom.pow_eq
    let qBridgePC := basePC + unitLen
    let dispPC := advDispBasePC basePC p_A
    obtain ⟨hProgUnit, hProgBr, hProgDisp⟩ := kiAdv_prog_parts p_A hProg
    have hInjA : Function.Injective embA := fA_injective
    have hNodupSys : List.Nodup
        ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
        ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
    have hDisjSysA : ∀ j : Fin r_A,
        embA j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) := by
      intro j
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, embA]
      exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
        (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm⟩
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ hH; exact False.elim hH
    | succ fuel ih =>
        intro c_A c_L st caps hFitsA hH hC hGL hPL hCaps hpcL hRegs hMem hTime
        have hcAT : c_A.time ≤ T_A := hH.1
        have hcAQ : c_A.queries ≤ Q_A := hH.2.1
        rcases adv_step_classify_at G spec_out embA hInjA regAPtr regALen regAOut regRetIdx
            regTmp1 regSrcB hNodupSys hDisjSysA (maxTime_L := maxTime) (faultPC := faultPC)
            hProgUnit hH hpcL hRegs hMem with
          ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
          ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
          ⟨ptr, len, outR, outLen, k, gq, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
            hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
          ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, hPost, hStubL⟩
        · -- `detStep`
          have hcAT_lt : c_A.time < T_A := by
            cases fuel with
            | zero => exact False.elim hH'
            | succ _ => have := hH'.1; omega
          obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ := hStepL (by omega)
          have hExA : ramExec (spec := G) w p_A T_A c_A = ramExec (spec := G) w p_A T_A c_A' := by
            rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, pure_bind]
          have hFitsA' : RAMDataFits w c_A'.data :=
            ramDataFits_of_stepWithin_ki hFitsA (by rw [hSW]; simp)
          have hC' := ramCanonQueriesAt_of_det hC hSW
          have hGL' : GlobalStateInv w c_L' :=
            { hZero := (hFrR regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
              hOne := (hFrR regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
              hW := (hFrR regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
              hMemFits := fun a => by
                by_cases ha : a < addrBound
                · rw [hMem' a ha]; exact hFitsA'.2 a
                · rw [hMemO a (by omega)]; exact hGL.hMemFits a
              hTouched := fun a ha => by
                rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI
                · exact hGL.hTouched a ha0
                · simp only [Finset.mem_Ico] at haI; omega
              hCapsFit := fun cls => by
                rw [hFrR (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
          have hPL' : parentInv st c_L' :=
            hParentPres hPL
              (fun rg hS => hFrR rg fun j => isSavedAbove_ne_fA hS.1 j)
              (fun addr hM => hMemO addr (by
                rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · omega
                · unfold slotBase at h1; omega
                · unfold slotBase at h1; omega))
          rw [hExL, hExA]
          exact ih c_A' c_L' st caps hFitsA' hH' hC' hGL' hPL'
            (fun cls => (hFrR (capReg cls) fun j => capReg_ne_fA cls j).trans (hCaps cls))
            hpcL' hRegs' hMem' (by rw [hts, hqs, htL']; omega)
        · -- `randStep`
          have hcAT_lt : c_A.time < T_A := by omega
          obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
          have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime c_L) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
                (.inl (c_A.data.regs s)) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut)
                (Fin (c_A.data.regs s + 1))) >>= fun v =>
              simulateQ (restrictAnsAt (spec := spec_out) ansOut)
                (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
            rw [hExL, simulateQ_bind]
            change (restrictAnsAt (spec := spec_out) ansOut (.inl (c_A.data.regs s)) >>= _) = _
            simp [restrictAnsAt]
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
              (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl (c_A.data.regs s)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Fin (c_A.data.regs s + 1))) >>= fun v =>
              simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                (ramExec (spec := G) w p_A T_A (c_A_next v) >>= postDec)) := by
            rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, bind_assoc, bind_assoc, simulateQ_bind]
            simp only [pure_bind]
            rfl
          rw [hSimL, hExA]
          change CoupPureQB4 _ Rel_final caps _
            ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
                (.inl (c_A.data.regs s)) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut)
                (Fin (c_A.data.regs s + 1))) >>= fun v =>
              kiFold PE.simMPrim stepGame K_halt
                (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                  (ramExec (spec := G) w p_A T_A (c_A_next v) >>= postDec)) st)
          refine CoupPureQB4.query_inl (c_A.data.regs s) (fun _ => rfl) _ _ fun v => ?_
          obtain ⟨htv, hqv⟩ := hTQv v
          have hMemAv : (c_A_next v).data.mem = c_A.data.mem := by
            have hPre : c_A.time + 1 ≤ T_A := by omega
            have hMemV : RAMStep.next (c_A_next v) ∈
                support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
              rw [hSW, mem_support_bind_iff]
              exact ⟨v, by simp, by simp⟩
            unfold ramStepWithin MainSecurity.ramStep at hMemV
            simp only [hpA, MainSecurity.ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, pure_bind,
              mem_support_bind_iff] at hMemV
            obtain ⟨u, _, hu⟩ := hMemV
            split_ifs at hu with hFu
            · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hu
              rw [hu]; rfl
            · simp at hu
          obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, _, hTcLv⟩ := hBrL v
          have hFitsAv : RAMDataFits w (c_A_next v).data :=
            ramDataFits_of_stepWithin_ki hFitsA (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)
          have hMemSv : RAMStep.next (c_A_next v) ∈ supportAnsAt (spec := G) ansG
              (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
            rw [hSW, supportAnsAt, simulateQ_bind]
            change _ ∈ support
              (liftM (OracleSpec.query (spec := unifSpec + specAnsAt G ansG)
                (.inl (c_A.data.regs s))) >>= _)
            rw [mem_support_bind_iff]
            exact ⟨v, by simp, by simp⟩
          have hCv := hC.2 (.next (c_A_next v)) hMemSv
          have hGLv : GlobalStateInv w (c_L_next v) :=
            { hZero := (hFrv regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
              hOne := (hFrv regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
              hW := (hFrv regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
              hMemFits := by rw [hMemv]; exact hGL.hMemFits
              hTouched := by rw [hTcLv]; exact hGL.hTouched
              hCapsFit := fun cls => by
                rw [hFrv (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
          have hPLv : parentInv st (c_L_next v) :=
            hParentPres hPL
              (fun rg hS => hFrv rg fun j => isSavedAbove_ne_fA hS.1 j)
              (fun addr _ => by rw [hMemv])
          exact ih (c_A_next v) (c_L_next v) st caps hFitsAv (hHv v) hCv hGLv hPLv
            (fun cls => (hFrv (capReg cls) fun j => capReg_ne_fA cls j).trans (hCaps cls))
            hpcLv hRegsv (fun a ha => by rw [hMemv, hMemAv]; exact hMem a ha)
            (by rw [htv, hqv, htLv]; omega)
        · -- `querySite`
          have hCanonHere := hC.1
          rw [hpA] at hCanonHere
          obtain ⟨hLenLeN, q₀, hBsEq⟩ := hCanonHere hPreT
          have hDec0 : BitCodec.decode (α := G.Domain)
              (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (q₀, []) := by
            rw [hBsEq]; simpa using hLawfulG q₀ []
          rw [hDec] at hDec0
          injection hDec0 with hPair
          have hqEq : gq = q₀ := (Prod.mk.inj hPair).1
          subst hqEq
          have hQBitsLen : (BitCodec.encode gq).length = c_A.data.regs len := by
            rw [← hBsEq, unpackWords_length hw0]
          have hFitK : Fits w k := by unfold Fits; omega
          obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ :=
            hStubL hFitK (by omega)
          have hGLQ : GlobalStateInv w c_q :=
            { hZero := (hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
              hOne := (hFrQ regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
              hW := (hFrQ regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
              hMemFits := by rw [hmemQ]; exact hGL.hMemFits
              hTouched := by rw [htcQ]; exact hGL.hTouched
              hCapsFit := fun cls => by
                rw [hFrQ (capReg cls) (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                    capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                    capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                    capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
                exact hGL.hCapsFit cls }
          have hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (BitCodec.encode gq).length =
              BitCodec.encode gq := by
            rw [hmemQ, hAPQ, hQBitsLen, hUnpL]
            exact hBsEq
          have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords :=
            le_trans (wordsFor_mono w (by omega)) hSlotG
          have hFitQL : Fits w (BitCodec.encode gq).length := by unfold Fits at hFitTot ⊢; omega
          have hFitSrcQ : Fits w (c_q.data.regs regAPtr + wordsFor w (BitCodec.encode gq).length) := by
            rw [hAPQ, hQBitsLen]; exact hFitInA
          have hSrcBankQ : ∀ x ∈ Finset.Ico (c_q.data.regs regAPtr)
              (c_q.data.regs regAPtr + wordsFor w (BitCodec.encode gq).length), x < 4 * bankSz w := by
            intro x hx; rw [hAPQ, hQBitsLen] at hx; exact lt_of_lt_of_le (hIcoIn x hx) hAddr
          have hQRem : 1 ≤ Q_A - c_A.queries := by omega
          have hTimeBr : c_q.time + (42 * (BitCodec.encode gq).length + 14) ≤ maxTime := by
            have h1Mul : 1 * perQueryGlue ≤ (Q_A - c_A.queries) * perQueryGlue :=
              Nat.mul_le_mul_right _ hQRem
            dsimp only [perQueryGlue] at hTime h1Mul
            omega
          obtain ⟨c_up, hExBr, hGUp, hpcUp, hSO, hSR, hSL, hOP, hOL, hSaveQ, hUpQ, hMemUp,
            _, htUp, hFAUp, hSavUp, hCapsUp⟩ :=
            advQBridge_exec (spec := spec_out) (maxTime := maxTime) (BitCodec.encode gq) G_geom
              hProgBr c_q hpcQ hGLQ (by rw [hALQ, hQBitsLen]) hUnpQ hFitSrcQ hSrcBankQ hFitQL
              hSlotQ hTimeBr
          let c_A_next : (a : G.Range gq) → RAMCfg r_A := fun a =>
            let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let ws := packBits w bits
            { pc := c_A.pc + 1
              data := ⟨Function.update c_A.data.regs outLen bits.length,
                writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
              time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
              queries := c_A.queries + 1
              touched := c_A.touched ∪
                Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
          have hcAT_lt : c_A.time < T_A := by omega
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
              (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr gq)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (G.Range gq)) >>= fun a =>
              let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
              let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
              if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧
                  tNext ≤ T_A then
                simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                  (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
              else pure dOut) := by
            rw [ramExec_step w p_A T_A c_A hcAT_lt]
            have hPre' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
            unfold ramStepWithin MainSecurity.ramStep
            simp only [hpA, MainSecurity.ramInstrPreCost, hPre', hFitInA, hDec, ↓reduceIte,
              bind_assoc, simulateQ_bind]
            change ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr gq)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (G.Range gq)) >>= _) = _
            refine bind_congr fun a => ?_
            by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length
            · by_cases h2 : Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ :
                  Σ q', G.Range q'))).length)
              · by_cases h3 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                    (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
                · simp only [h1, h2, h3, and_self, ↓reduceIte, simulateQ_pure, pure_bind, c_A_next]
                · simp only [h1, h2, h3, and_false, and_true, ↓reduceIte, pure_bind, postDec,
                    simulateQ_pure]
              · simp only [h1, h2, and_false, false_and, ↓reduceIte, pure_bind, postDec,
                  simulateQ_pure]
            · simp only [h1, false_and, ↓reduceIte, pure_bind, postDec, simulateQ_pure]
          have hCondShort : ∀ (a : G.Range gq), ShortAnsAt G ansG gq a →
              (let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
               let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
               if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧
                   tNext ≤ T_A then
                 simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                   (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
               else pure dOut) =
              simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec) := by
            intro a ha
            obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a ha
            simp only [hFB, hFO, hTA, and_self, ↓reduceIte]
          have hPUp : parentInv st c_up :=
            hParentPres hPL
              (fun rg hS => by
                rw [hSavUp rg hS.1]
                exact hFrQ rg (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide),
                    isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide),
                    isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide),
                    isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide)⟩))
              (fun addr hM => by
                have hSF := G_geom.hSlot_fit
                have hSLo := G_geom.hSlot_lo
                rw [hMemUp addr _ _, hmemQ]
                · rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · left; unfold advQSaveSlot slotBase; omega
                  · right; unfold advQSaveSlot; unfold slotBase at h1 ⊢; omega
                  · right; unfold advQSaveSlot; unfold slotBase at h1 ⊢; omega
                · rcases hM with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · left; unfold upGQSlot slotBase; omega
                  · left; unfold upGQSlot; unfold slotBase at h2 ⊢; omega
                  · right; unfold upGQSlot; unfold slotBase at h1 ⊢; omega)
          have hCapsUp' : ∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls := fun cls => by
            rw [hCapsUp cls, hFrQ (capReg cls) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hCaps cls
          have hRegsUp : ∀ j : Fin r_A, c_up.data.regs (embA j) = c_A.data.regs j := fun j => by
            rw [hFAUp j, hFrQ (embA j) (hDisjSysA j)]; exact hRegs j
          have hMemUpA : ∀ a < addrBound, c_up.data.mem a = c_A.data.mem a := fun a ha => by
            rw [hMemUp a (Or.inl (by unfold advQSaveSlot slotBase; omega))
              (Or.inl (by unfold upGQSlot slotBase; omega)), hmemQ]
            exact hMem a ha
          let bRem := (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) +
            ((T_A - (c_A.time + 1 + wordsFor w (BitCodec.encode gq).length)) +
              (Q_A - (c_A.queries + 1)) * perQueryGlue + 10)
          let ctx : AdvPausedCtx r_A := ⟨c_A, ptr, len, outR, outLen, k, fuel⟩
          have hAnsStep : ∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
              RAMDataFits w (c_A_next ans.1).data ∧
              ramCanonQueriesWhere G w
                (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
                p_A T_A ansG fuel (c_A_next ans.1) := fun ans => by
            obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA ans.1 ans.2
            have hFitsAns : RAMDataFits w (c_A_next ans.1).data :=
              ⟨fun i => by
                dsimp [c_A_next]; by_cases hi : i = outLen
                · subst hi; simpa [Fits] using hFB
                · simp [Function.update_of_ne hi, hFitsA.1 i],
               fun a => by
                dsimp [c_A_next]; unfold writeWords; split_ifs with hRange
                · have hlt : a - c_A.data.regs outR <
                      (packBits w (BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q'))).length := by omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                  exact packBits_mem_lt _ (List.getElem_mem hlt)
                · exact hFitsA.2 a⟩
            have hMemAns : RAMStep.next (c_A_next ans.1) ∈
                supportAnsAt (spec := G) ansG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
              have hPre' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
              unfold supportAnsAt ramStepWithin MainSecurity.ramStep
              simp only [hpA, MainSecurity.ramInstrPreCost, hPre', hFitInA, hDec, ↓reduceIte,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans.1, by change ans.1 ∈ support (restrictAnsAt (spec := G) ansG (.inr gq))
                               simp only [restrictAnsAt, support_map, Set.mem_image]; exact ⟨ans, by simp, rfl⟩,
                by simp [hFB, hFO, hTA, c_A_next]⟩
            exact ⟨hFitsAns, hC.2 (.next (c_A_next ans.1)) hMemAns⟩
          have hPausedUp : advPaused gq
              (fun a =>
                let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
                let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
                if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧
                    tNext ≤ T_A then
                  simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                    (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
                else pure dOut)
              bRem ctx c_up := by
            refine ⟨hk, by rw [List.getElem?_eq_getElem hk, hSite], hpA, hFitsA,
              by rw [hQBitsLen]; exact hPreT, by omega, hQBitsLen.symm, by omega,
              by rw [hQBitsLen]; exact hBsEq, fun ans => ?_,
              by rw [hSO, hAOQ], by rw [hSR, hRIQ], hSL, hSaveQ, hRegsUp, hMemUpA, rfl⟩
            obtain ⟨hFB, hFO, hTA, hIco, hHAns⟩ := hAnsA ans.1 ans.2
            obtain ⟨hFitsAns, hCAns⟩ := hAnsStep ans
            have hNextEq :
                (let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
                 let ws := packBits w bits
                 RAMCfg.mk (c_A.pc + 1)
                   ⟨Function.update c_A.data.regs outLen bits.length,
                    writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
                   (c_A.time + 1 + wordsFor w (BitCodec.encode gq).length + ws.length)
                   (c_A.queries + 1)
                   (c_A.touched ∪ Finset.Ico (c_A.data.regs ptr)
                     (c_A.data.regs ptr + wordsFor w (BitCodec.encode gq).length) ∪
                    Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length))) =
                c_A_next ans.1 := by
              simp only [c_A_next, hQBitsLen]
            exact ⟨hFB, hFO, hNextEq.symm ▸ hTA, hIco, hNextEq.symm ▸ hFitsAns,
              hNextEq.symm ▸ hHAns, hNextEq.symm ▸ hCAns, hNextEq.symm ▸ hCondShort ans.1 ans.2⟩
          have hTimeUp : c_up.time + bRem + parentReserve st ≤ maxTime := by
            have hMul : (Q_A - c_A.queries) * perQueryGlue =
                (Q_A - (c_A.queries + 1)) * perQueryGlue + perQueryGlue := by
              have : Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]
            have hTLe : T_A - (c_A.time + 1 + wordsFor w (BitCodec.encode gq).length) ≤ T_A - c_A.time := by
              omega
            dsimp only [bRem, perQueryGlue] at hTime hMul ⊢
            omega
          let cont_q : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool := fun a =>
            let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
            if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧
                tNext ≤ T_A then
              simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
                (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
            else pure dOut
          rw [hExQ, hExBr, hExA]
          change CoupPureQB4 _ Rel_final caps _
            (stepGame gq cont_q st fun ans st' =>
              kiFold PE.simMPrim stepGame K_halt (cont_q ans.1) st')
          refine hStepGame gq cont_q st caps bRem ctx c_up _ trivial (by omega) hGUp hPUp hPausedUp
            hCapsUp' hpcUp hOP hOL hUpQ hTimeUp fun ans ansBits st' caps' cRet hPairEnc hAnsLe
              hGRet hPRet hCapsRet hpcRet hALRet hAnsUnp hAPGe hAPLoc hSavRet hMemRet hTimeRet => ?_
          dsimp only [cont_q]
          rw [hCondShort ans.1 ans.2]
          obtain ⟨_, hFO, _, hIcoOut, hHAns⟩ := hAnsA ans.1 ans.2
          obtain ⟨hFitsAns, hCAns⟩ := hAnsStep ans
          obtain ⟨c_L', hExRD, hGL', hPL', hCapsL', hpcL', hRegsL', hMemL'A, htRD⟩ :=
            kiAdv_retDisp_step (spec_out := spec_out) (maxTime := maxTime)
              p_A G_geom hAddr hSlotG hFitTot hSitesLt parentInv hParentPres hProgBr hProgDisp
              hk hSite hPairEnc (by omega) (hAnsLe.trans (hAnsGLe gq)) hFO hIcoOut hGRet hPRet hCapsRet hpcRet hALRet
              hAnsUnp hAPGe hAPLoc
              (by rw [hSavRet regAdvSaveOut (Or.inr ⟨⟨3, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSO, hAOQ])
              (by rw [hSavRet regAdvSaveRet (Or.inr ⟨⟨4, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSR, hRIQ])
              (by rw [hSavRet regAdvSaveQLen (Or.inr ⟨⟨5, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSL])
              (by rw [unpackWords_congr w (advQSaveSlot w slotWords) (BitCodec.encode gq).length
                    (fun j hj => hMemRet (advQSaveSlot w slotWords + j)
                      (Or.inr ⟨by unfold advQSaveSlot slotBase; omega, by unfold advQSaveSlot slotBase; omega⟩))]
                  exact hSaveQ)
              (fun j => by rw [hSavRet (embA j) (Or.inl ⟨j, rfl⟩)]; exact hRegsUp j)
              (fun a ha => by rw [hMemRet a (Or.inl (lt_of_lt_of_le ha hAddr))]; exact hMemUpA a ha)
              (by dsimp [bRem] at hTimeRet; omega)
          rw [hExRD]
          exact ih (c_A_next ans.1) c_L' st' caps' hFitsAns hHAns hCAns hGL' hPL' hCapsL'
            hpcL' hRegsL' hMemL'A (by dsimp [bRem, c_A_next] at hTimeRet ⊢; rw [hQBitsLen] at hTimeRet; omega)
        · -- `haltSite`
          have hcAT_lt : c_A.time < T_A := by omega
          obtain ⟨c_h, hExH, hpcH, hmemH, _, htcH, htH, hAPH, hALH, hFrH⟩ := hStubL (by omega)
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
              (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
              pure (decodeOrDefault dOut outBits) := by
            rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, pure_bind, pure_bind]
            simp [postDec]
          obtain ⟨y, rem, hDecB⟩ := hPost
          have hDecEq : decodeOrDefault false outBits = decodeOrDefault dOut outBits := by
            simp [decodeOrDefault, hDecB]
          have hGLH : GlobalStateInv w c_h :=
            { hZero := (hFrH regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
              hOne := (hFrH regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
              hW := (hFrH regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
              hMemFits := by rw [hmemH]; exact hGL.hMemFits
              hTouched := by rw [htcH]; exact hGL.hTouched
              hCapsFit := fun cls => by
                rw [hFrH (capReg cls) (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                    capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
                exact hGL.hCapsFit cls }
          have hPLH : parentInv st c_h :=
            hParentPres hPL
              (fun rg hS => hFrH rg (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide),
                  isSavedAbove_ne_sys_work hS.1 (by decide) (by decide) (by decide)⟩))
              (fun _ _ => by rw [hmemH])
          have hUnpH' : unpackWords w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) =
              outBits := by
            rw [hmemH, hAPH, hALH]; exact hUnpH
          rw [hExH, hExA, kiFold_pure]
          exact hExit (decodeOrDefault dOut outBits) st caps c_h hGLH hPLH
            (fun cls => (hFrH (capReg cls) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)).trans (hCaps cls))
            hpcH (by rw [hAPH, hALH]; exact hFitH)
            (fun x hx => by rw [hAPH, hALH] at hx; exact lt_of_lt_of_le (hIcoH x hx) (by simpa using hAddr))
            (by rw [hUnpH', hDecEq]) (by omega)
  { aInLen := 0
    comp := fun () =>
      simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (evalOracleRAM w RAMMacros.none p_A dOut T_A ())
    hShort := fun () => advExec_short_ki hLawfulG p_A dOut (by have := G_geom.hw_lo; omega) hHalts0 hCanon0
    numCallers := 0
    mkRetTargets := fun _ => []
    hRetLen := fun _ => rfl
    codeLen := unitLen + 106
    entryOff := 0
    qRetOff := unitLen + 53
    hEntryOff := Nat.zero_le _
    hQRetOff := by omega
    mkCode := fun basePC qUpPC hDonePC _ faultPC =>
      compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        basePC (basePC + unitLen) hDonePC faultPC p_A ++
      advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)
    hCodeLen := fun basePC qUpPC hDonePC _ faultPC => by
      dsimp only [embA, unitLen]
      simp only [List.length_append, compileAdvUnit_length_eq_zero_ki, advQBridgeAndRetCode_length]
    hRetBounds := fun _ _ ht => by simp at ht
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC _ faultPC hQUp hHD _ hFlt hGe => by
      refine progAllowed_append ?_ ?_
      · exact compileAdvUnit_progAllowed embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          basePC (basePC + unitLen) hDonePC faultPC p_A
          (fun k => by simp [embA, not_isProtectedCapReg_fA])
          rfl rfl rfl rfl rfl
          (hGe _ (by omega)) hHD hFlt hGe
      · exact advQBridgeAndRetCode_progAllowed w slotWords (basePC + unitLen) qUpPC
          (advDispBasePC basePC p_A) hQUp
          (hGe _ (by unfold advDispBasePC; omega))
          (fun t ht1 _ => hGe t (by omega))
    instrBitsBound := 512 * (p_A.map ramInstrBits).sum + 53456
    hInstrBits := fun basePC qUpPC hDonePC _ faultPC hEnd hQUp hHD _ hFlt => by
      have hUL : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          basePC (basePC + unitLen) hDonePC faultPC p_A).length = unitLen :=
        compileAdvUnit_length_eq_zero_ki basePC (basePC + unitLen) hDonePC faultPC p_A
      have h198 : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
      have hU := compileAdvUnit_instrSum_le_chain basePC (basePC + unitLen) hDonePC faultPC p_A
        (by dsimp only [embA] at hUL; rw [hUL]; omega) (by omega) (by omega) (by omega)
      have hDispLt : advDispBasePC basePC p_A < immCapC := by
        have hDispLe : advDispBasePC basePC p_A ≤ basePC + unitLen := by
          rw [← hUL]
          unfold advDispBasePC compileAdvUnit
          simp only [List.length_append, compileAdvBodyAux_length,
            compileQueryStubsAux_length, compileHaltStubs_length]
          omega
        omega
      have hB := ramInstrBits_sum_le_of_progSmallC
        (advQBridgeAndRetCode_progSmallC (r_A := r_A) (w := w) (slotWords := slotWords)
          (qBridgePC := basePC + unitLen) (qUpPC := qUpPC) (advDispPC := advDispBasePC basePC p_A)
          G_geom (by omega) hQUp hDispLt)
      rw [advQBridgeAndRetCode_length] at hB
      simp only [List.map_append, List.sum_append]
      dsimp only [embA] at hU ⊢
      omega
    timeBudget := T_A + Q_A * perQueryGlue + 10
    PausedCtx := AdvPausedCtx r_A
    pausedInv := advPaused
    pausedInv_ext := fun {gq _ _ _ _ _} hP hReg hMem => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hSO, hSR, hSL, hSQ, hFA, hMA, hBR⟩ := hP
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, ?_, ?_, ?_, ?_, hBR⟩
      · rw [hReg regAdvSaveOut (Or.inr ⟨⟨3, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSO]
      · rw [hReg regAdvSaveRet (Or.inr ⟨⟨4, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSR]
      · rw [hReg regAdvSaveQLen (Or.inr ⟨⟨5, by unfold rChain; omega⟩, Or.inl (by dsimp; omega), rfl⟩), hSL]
      · have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega)) hSlotG
        rw [unpackWords_congr w (advQSaveSlot w slotWords) (BitCodec.encode gq).length
          (fun j hj => hMem (advQSaveSlot w slotWords + j)
            (Or.inr ⟨by unfold advQSaveSlot slotBase; omega,
              by unfold advQSaveSlot slotBase; omega⟩))]
        exact hSQ
      · intro j; rw [hReg (embA j) (Or.inl ⟨j, rfl⟩), hFA j]
      · intro a ha; rw [hMem a (Or.inl (lt_of_lt_of_le ha hAddr)), hMA a ha]
    pausedBRem_le := fun {gq cont bRem ctx c} hP => by
      obtain ⟨_, _, _, _, _, hQ1, _, hQL, _, _, _, _, _, _, _, _, hBR⟩ := hP
      have hMul : (Q_A - (ctx.c_A.queries + 1)) * perQueryGlue + perQueryGlue ≤ Q_A * perQueryGlue := by
        have hLe : Q_A - (ctx.c_A.queries + 1) + 1 ≤ Q_A := by omega
        calc (Q_A - (ctx.c_A.queries + 1)) * perQueryGlue + perQueryGlue
            = (Q_A - (ctx.c_A.queries + 1) + 1) * perQueryGlue := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ Q_A * perQueryGlue := Nat.mul_le_mul_right _ hLe
      dsimp only [perQueryGlue] at hMul hBR ⊢
      omega
    pausedContShort := fun {gq cont bRem ctx c} hP a ha => by
      obtain ⟨_, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _⟩ := hP
      obtain ⟨_, _, _, _, _, hHAns, hCAns, hContEq⟩ := hAnsAll ⟨a, ha⟩
      rw [hContEq, simulateQ_bind]
      refine allGameQueriesShortWhere_bind
        (advRamExec_short_ki hLawfulG p_A (by have := G_geom.hw_lo; omega) ctx.fuelNext _ hHAns hCAns)
        fun o _ => ?_
      cases o with
      | none => simp [postDec, AllGameQueriesShortWhere]
      | some oc => simp [postDec, AllGameQueriesShortWhere]
    execStart := fun _hMode _H _hCallerFit hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit _a st₀ caps c_in hGIn hInit0 hPIn hCapsIn hpcIn _hAIn hTimeIn => by
      have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) =
          some { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0,
                 touched := Finset.range 1 } := by
        unfold ramLoad
        have hF0 : Fits w 0 := Nat.two_pow_pos w
        have hF1 : Fits w 1 := by
          unfold Fits; have := G_geom.hw_lo; have := Nat.lt_two_pow_self (n := w); omega
        have hWW : writeWords (fun _ => 0) 0 [0] = (fun _ => 0) := by
          funext addr
          by_cases ha : addr = 0
          · subst ha; rfl
          · exact writeWords_out _ 0 [0] addr (by simp; omega)
        simp only [RAMSnapshot.empty, RAMData.zero, List.length_nil, Nat.zero_add,
          packBits_nil, hF0, hF1, and_self, ↓reduceIte, Finset.empty_union]
        rw [hWW]
      let c_A₀ : RAMCfg r_A :=
        { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0,
          touched := Finset.range 1 }
      have hEvalEq : evalOracleRAM w RAMMacros.none p_A dOut T_A () =
          (ramExec (spec := G) w p_A T_A c_A₀ >>= postDec) := by
        unfold evalOracleRAM
        change (ramRunPhase w RAMMacros.none p_A T_A (RAMSnapshot.empty r_A) [] >>= _) = _
        rw [ramRunPhase_eq_ramExec, hLoad0]
        dsimp only
        refine bind_congr fun res => ?_
        cases res with
        | none => rfl
        | some oc =>
            dsimp only [postDec, decodeOrDefault]
            cases BitCodec.decode (α := Bool) oc.1 <;> rfl
      rw [hEvalEq]
      obtain ⟨c_A₀_raw, hLoadRaw, hH₀_raw⟩ := hHalts0
      have hcA0_eq : c_A₀_raw = c_A₀ := by rw [hLoad0] at hLoadRaw; injection hLoadRaw with hEq; exact hEq.symm
      subst hcA0_eq
      exact hAdvLoop hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
        T_A c_A₀ c_in st₀ caps (ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0)
        hH₀_raw (hCanon0 c_A₀ hLoad0) hGIn hPIn hCapsIn (by simpa [c_A₀] using hpcIn)
        (fun j => by simpa [c_A₀, embA] using hInit0.1.2 j)
        (fun a ha => by simpa [c_A₀] using hInit0.1.1 a ha)
        (by simpa [c_A₀] using hTimeIn)
    execResume := fun {σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p}
        _hMode _H _hCallerFit hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit gq cont bRem ctx ans ansBits st₀ caps cRet
        hPairEnc hAnsLe hGRet hPRet hPaused hCapsRet hpcRet hALRet hAnsUnp hAPGe hAPLoc hTimeRet => by
      obtain ⟨hk, hSite?, _, _, _, _, _, hQLenN, _, hAnsAll, hSO, hSR, hSL, hSQ,
        hFARet, hMARet, hBR⟩ := hPaused
      have hSite : (advQuerySitesAux 0 p_A)[ctx.k]'hk =
          (ctx.c_A.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) := by
        rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
      obtain ⟨_, hFO, _, hIcoOut, hFitsAns, hHAns, hCAns, hContEq⟩ := hAnsAll ans
      rw [hContEq]
      obtain ⟨_, hProgBr, hProgDisp⟩ := kiAdv_prog_parts p_A hProg
      obtain ⟨c_L', hExRD, hGL', hPL', hCapsL', hpcL', hRegsL', hMemL'A, htRD⟩ :=
        kiAdv_retDisp_step (spec_out := spec_out) (maxTime := maxTime)
          p_A G_geom hAddr hSlotG hFitTot hSitesLt parentInv hParentPres hProgBr hProgDisp
          hk hSite hPairEnc hQLenN (hAnsLe.trans (hAnsGLe gq)) hFO hIcoOut hGRet hPRet hCapsRet hpcRet hALRet
          hAnsUnp hAPGe hAPLoc hSO hSR hSL hSQ hFARet hMARet (by rw [hBR] at hTimeRet; omega)
      let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      let cNext : RAMCfg r_A :=
        { pc := ctx.c_A.pc + 1
          data := ⟨Function.update ctx.c_A.data.regs ctx.outLen bits.length,
            writeWords ctx.c_A.data.mem (ctx.c_A.data.regs ctx.outR) ws⟩
          time := ctx.c_A.time + 1 + wordsFor w (BitCodec.encode gq).length + ws.length
          queries := ctx.c_A.queries + 1
          touched := ctx.c_A.touched ∪
            Finset.Ico (ctx.c_A.data.regs ctx.ptr)
              (ctx.c_A.data.regs ctx.ptr + wordsFor w (BitCodec.encode gq).length) ∪
            Finset.Ico (ctx.c_A.data.regs ctx.outR) (ctx.c_A.data.regs ctx.outR + ws.length) }
      rw [hExRD]
      exact hAdvLoop hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
        ctx.fuelNext cNext c_L' st₀ caps hFitsAns hHAns hCAns hGL' hPL' hCapsL'
        hpcL' hRegsL' hMemL'A (by rw [hBR] at hTimeRet; dsimp [cNext] at ⊢; omega) }

/-- Uniform-budget specialization of `kiInner_of_advAt` (`ansG = fun _ => nAns`). -/
@[expose] def kiInner_of_adv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (hLawfulG : LawfulBitCodec G.Domain)
    {r_A w slotWords addrBound n nAns T_A Q_A Sp_A : ℕ}
    (p_A : RAMProgram r_A) (dOut : Bool)
    (G_geom : BankGeom w slotWords)
    (hAddr : addrBound ≤ 4 * bankSz w)
    (hSlotG : wordsFor w (n + nAns + 1) ≤ slotWords)
    (hFitTot : Fits w (n + nAns + 1))
    (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hHalts0 : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A (fun _ => nAns)
      (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanon0 : RAMPhaseCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => nAns) (RAMSnapshot.empty r_A) []) :
    KiInnerSub (G := G) PE (fun _ => nAns) n (fun _ => True) Unit r_A w slotWords
      (fun mem regs => (∀ a < addrBound, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0) 0 :=
  kiInner_of_advAt PE hLawfulG (fun _ => nAns) (fun _ => le_rfl) p_A dOut G_geom
    hAddr hSlotG hFitTot hSitesLt hHalts0 hCanon0

/-! ### Part B: Resumable 1-Stage Coroutine Wrapper (`kiInner_step1`) -/

theorem ki_halt_out_fits_of_ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c₁ : RAMCfg r} {out : List Bool}
    (hw0 : 0 < w) (hFits : RAMDataFits w c.data)
    (hst : RAMStep.halt out c₁ ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    Fits w out.length := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst
  · simp only [hp] at hst
    split_ifs at hst
    · rw [mem_support_bind_iff] at hst
      obtain ⟨s, hs0, hs1⟩ := hst
      cases s with
      | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
      | fault => simp at hs1
      | halt out' c' =>
          dsimp only at hs1
          split_ifs at hs1
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs1
            rcases hs1 with ⟨rfl, rfl⟩
            unfold MainSecurity.ramStep at hs0
            rw [hp] at hs0
            cases instr with
            | halt ptr len =>
                dsimp only at hs0
                split_ifs at hs0
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs0
                  rw [hs0.1, unpackWords_length hw0]
                  exact hFits.1 len
                · simp at hs0
            | query ptr len _ _ =>
                dsimp only at hs0
                split_ifs at hs0
                · cases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp [hDec] at hs0
                  | some qr =>
                      simp only [hDec, mem_support_bind_iff] at hs0
                      obtain ⟨_, _, h2⟩ := hs0
                      split_ifs at h2 <;> simp at h2
                · simp at hs0
            | rand _ _ =>
                simp only [mem_support_bind_iff] at hs0
                obtain ⟨_, _, h2⟩ := hs0
                split_ifs at h2 <;> simp at h2
            | _ =>
                all_goals (dsimp only [RAMMacros.none] at hs0; try split_ifs at hs0)
                all_goals simp at hs0
          · simp at hs1
    · simp at hst

theorem ki_ramRunHaltsAt_out_fits {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hw0 : 0 < w) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      RAMDataFits w c.data →
      ramRunHaltsAt spec w p T Q S ansB memOK post fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK
        (fun out snap => Fits w out.length ∧ post out snap) fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, hFits, ⟨hcT, hcQ, hcS, hTc, hUnif, hStep⟩ =>
      ⟨hcT, hcQ, hcS, hTc, hUnif, fun st hst => by
        have hSupp := supportAnsAt_subset_support ansB _ hst
        have hNext := hStep st hst
        cases st with
        | fault => exact False.elim hNext
        | halt out c_end =>
            exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1,
              ki_halt_out_fits_of_ramStepWithin hw0 hFits hSupp, hNext.2.2.2.2⟩
        | next c' =>
            exact ki_ramRunHaltsAt_out_fits hw0
              ((ramDataFits_ramStepWithin hFits hSupp).1 c' rfl) hNext⟩

private theorem ki_not_mem_sysWork_cap {r_A : ℕ} (cls : Fin 4) {xs : List (Fin (linkRegs rChain r_A))}
    (h : ∀ x ∈ xs, x.val ∉ ([6, 7, 8, 9] : List ℕ)) : capReg cls ∉ xs := fun hm => by
  have h1 := h _ hm; fin_cases cls <;> simp [capReg, sysReg] at h1

private theorem ki_not_mem_sysWork_abv {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove depth rg) {xs : List (Fin (linkRegs rChain r_A))}
    (h : ∀ x ∈ xs, x.val < 22 ∧ x.val ∉ ([0, 1, 2, 6, 7, 8, 9] : List ℕ)) : rg ∉ xs := fun hm => by
  obtain ⟨hlt, hnot⟩ := h _ hm
  exact isSavedAbove_ne_sys_work hS.1 hlt (by simp_all) (by simp_all) (Fin.ext rfl)

private theorem ki_not_mem_sys_bel {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow depth rg) {xs : List (Fin (linkRegs rChain r_A))}
    (h : ∀ x ∈ xs, x.val < 22) : rg ∉ xs := fun hm =>
  isSavedBelow_ne_sys hB (h _ hm) (Fin.ext rfl)

private theorem ki_not_mem_sys_fR {r_A : ℕ} (i : Fin rChain) {xs : List (Fin (linkRegs rChain r_A))}
    (h : ∀ x ∈ xs, x.val < 22) : fR (r_A := r_A) i ∉ xs := fun hm => by
  have hlt := h _ hm; simp [fR] at hlt

local macro "ki_sys_all" : tactic =>
  `(tactic| (simp [regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
    regOutPtr, regOutLen, regSrcB, regTmp1, regTmp2, regTmp3, regCur, regPaused, sysReg]))

theorem ki_capReg_not_mem_qRegs {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)

theorem ki_capReg_not_mem_upRegs {r_A : ℕ} (j : Fin 8) (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr,
        regOutLen, regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) := by
  intro hm; rcases List.mem_cons.1 hm with h | hm
  · exact capReg_ne_fR cls _ h
  · rcases List.mem_cons.1 hm with h | hm
    · exact capReg_ne_fR cls _ h
    · rcases List.mem_cons.1 hm with h | hm
      · exact capReg_ne_fR cls _ h
      · exact ki_not_mem_sysWork_cap cls (by ki_sys_all) hm

theorem ki_capReg_not_mem_retRegs {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)

theorem ki_savedAbove_not_mem_qRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove depth rg) :
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)

theorem ki_savedAbove_not_mem_upRegs {r_A : ℕ} {j : Fin 8}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove (j.val + 1) rg) :
    rg ∉ ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr,
      regOutLen, regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) := by
  intro hm; rcases List.mem_cons.1 hm with h | hm
  · exact isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega) h
  · rcases List.mem_cons.1 hm with h | hm
    · exact isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega) h
    · rcases List.mem_cons.1 hm with h | hm
      · exact isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega) h
      · exact ki_not_mem_sysWork_abv hS (by ki_sys_all) hm

theorem ki_savedAbove_not_mem_retRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove depth rg) :
    rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)

theorem ki_savedBelow_not_mem_qRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow depth rg) :
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  ki_not_mem_sys_bel hB (by ki_sys_all)

theorem ki_savedBelow_not_mem_upRegs {r_A : ℕ} {j : Fin 8}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow j.val rg) :
    rg ∉ ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr,
      regOutLen, regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) := by
  intro hm; rcases List.mem_cons.1 hm with h | hm
  · exact isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega) h
  · rcases List.mem_cons.1 hm with h | hm
    · exact isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega) h
    · rcases List.mem_cons.1 hm with h | hm
      · exact isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega) h
      · exact ki_not_mem_sys_bel hB (by ki_sys_all) hm

theorem ki_savedBelow_not_mem_retRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow depth rg) :
    rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_bel hB (by ki_sys_all)

theorem ki_fR_not_mem_qRegs {r_A : ℕ} (i : Fin rChain) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_fR_not_mem_retRegs {r_A : ℕ} (i : Fin rChain) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_fR_not_mem_upRegs {r_A : ℕ} (j : Fin 8) (i : Fin rChain)
    (h1 : fR (r_A := r_A) i ≠ sSaveOut j)
    (h2 : fR (r_A := r_A) i ≠ sSaveRet j)
    (h3 : fR (r_A := r_A) i ≠ sSaveQLen j) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr,
        regOutLen, regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) := by
  intro hm; rcases List.mem_cons.1 hm with h | hm
  · exact h1 h
  · rcases List.mem_cons.1 hm with h | hm
    · exact h2 h
    · rcases List.mem_cons.1 hm with h | hm
      · exact h3 h
      · exact ki_not_mem_sys_fR i (by ki_sys_all) hm

theorem ki_savedAbove_not_mem_stageInRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove depth rg) :
    rg ∉ ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)

theorem ki_savedBelow_not_mem_stageInRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow depth rg) :
    rg ∉ ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_bel hB (by ki_sys_all)

theorem ki_capReg_not_mem_stageInRegs {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)

theorem ki_fR_not_mem_stageInRegs {r_A : ℕ} (i : Fin rChain) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_savedAbove_not_mem_passARegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove depth rg) :
    rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)

theorem ki_savedBelow_not_mem_passARegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow depth rg) :
    rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_bel hB (by ki_sys_all)

theorem ki_capReg_not_mem_passARegs {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)

theorem ki_fR_not_mem_passARegs {r_A : ℕ} (i : Fin rChain) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_savedAbove_not_mem_loadGQRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : KiSavedAbove depth rg) :
    rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
      regTmp3] : List _) :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)

theorem ki_savedBelow_not_mem_loadGQRegs {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hB : IsSavedBelow depth rg) :
    rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
      regTmp3] : List _) :=
  ki_not_mem_sys_bel hB (by ki_sys_all)

theorem ki_capReg_not_mem_loadGQRegs {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain r_A)) ∉
      ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
        regTmp3] : List _) :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)

theorem ki_fR_not_mem_loadGQRegs {r_A : ℕ} (i : Fin rChain) :
    (fR i : Fin (linkRegs rChain r_A)) ∉
      ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
        regTmp3] : List _) :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem kiSavedAbove_sFuel1 {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sFuel1 (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp; omega,
    by have := j.isLt; dsimp; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_sBank {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sBank (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sBank]; omega,
    by have := j.isLt; dsimp [sBank]; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_embStage_self {r_A r₀ : ℕ} (j : Fin 8)
    (hr₀ : r₀ ≤ 256) (idx : Fin r₀) :
    KiSavedAbove j.val (fR (r_A := r_A) (embStage j hr₀ idx)) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ idx,
    Or.inr (by dsimp [embStage]; omega), rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedMemAbove_stageBank_self {w slotWords u : ℕ} (j : Fin 8)
    (hu : u < bankSz w) :
    IsSavedMemAbove w slotWords j.val (stageBank w j + u) := by
  left
  have hj8 := j.isLt
  have hEnd : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hEnd
  unfold stageBank
  exact ⟨by omega, by omega⟩

theorem ki_ramRunHaltsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {P P' : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, P out snap → P' out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q S ansB memOK P fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK P' fuel c
  | 0, _, hH => False.elim hH
  | fuel + 1, c, ⟨hcT, hcQ, hcS, hTc, hUnif, hStep⟩ =>
      ⟨hcT, hcQ, hcS, hTc, hUnif, fun st hst => by
        have hNext := hStep st hst
        cases st with
        | fault => exact False.elim hNext
        | halt out c_end =>
            exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, hImp out _ hNext.2.2.2.2⟩
        | next c' => exact ki_ramRunHaltsAt_mono hImp hNext⟩

/-- Paused mid-phase state for a single relocated stage phase `p₀` at bank `stageBank w j`.
Contains zero PCs (only site index `k`, `c₀ : RAMCfg r₀`, and remaining query budgets). -/
structure StagePhasePausedCtx (r₀ : ℕ) where
  c₀ : RAMCfg r₀
  ptr : Fin r₀
  len : Fin r₀
  outR : Fin r₀
  outLen : Fin r₀
  k : ℕ
  qPrim : ℕ
  wExtra : ℕ
  qGame : ℕ

/-- Invariant certifying that `c` is paused at a `G_out` query `gq` inside phase `p₀` of stage `j`. -/
@[expose] def stagePhasePaused {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ) (qPredOut : G_out.Domain → Prop)
    {r₀ r_A : ℕ} (w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ) (qs : PhaseQSpec)
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (postReserve : ℕ)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (gq : G_out.Domain)
    (cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (bRem : ℕ) (ctx : StagePhasePausedCtx r₀) (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  let qBits := BitCodec.encode gq
  ctx.k < (advQuerySitesAux 0 p₀).length ∧
  (advQuerySitesAux 0 p₀)[ctx.k]? = some (ctx.c₀.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
  p₀[ctx.c₀.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
  RAMDataFits w ctx.c₀.data ∧
  ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) ≤ T₀ ∧
  ctx.qPrim ≤ qs.qPrim ∧ ctx.wExtra ≤ qs.wPrimExtra ∧ ctx.qGame + 1 ≤ qs.qGame ∧
  qPredOut gq ∧ qBits.length ≤ n_out ∧
  stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out qPredOut (ctx.c₀.data.regs ctx.len)
    (unpackWords w ctx.c₀.data.mem (ctx.c₀.data.regs ctx.ptr) (ctx.c₀.data.regs ctx.len)) ∧
  BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain)
    (unpackWords w ctx.c₀.data.mem (ctx.c₀.data.regs ctx.ptr) (ctx.c₀.data.regs ctx.len)) =
    some (.inr gq, []) ∧
  (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.ptr)
    (ctx.c₀.data.regs ctx.ptr + wordsFor w (ctx.c₀.data.regs ctx.len)), x < bankSz w) ∧
  (∀ ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a },
    let bits := BitCodec.encode
      (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
    let ws := packBits w bits
    let cNext : RAMCfg r₀ :=
      { pc := ctx.c₀.pc + 1
        data := ⟨Function.update ctx.c₀.data.regs ctx.outLen bits.length,
          writeWords ctx.c₀.data.mem (ctx.c₀.data.regs ctx.outR) ws⟩
        time := ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) + ws.length
        queries := ctx.c₀.queries + 1
        touched := ctx.c₀.touched ∪
          Finset.Ico (ctx.c₀.data.regs ctx.ptr)
            (ctx.c₀.data.regs ctx.ptr + wordsFor w (ctx.c₀.data.regs ctx.len)) ∪
          Finset.Ico (ctx.c₀.data.regs ctx.outR) (ctx.c₀.data.regs ctx.outR + ws.length) }
    cNext.time ≤ T₀ ∧
    Fits w bits.length ∧
    (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.outR)
      (ctx.c₀.data.regs ctx.outR + ws.length), x < bankSz w) ∧
    (∃ fuelNext : ℕ,
      RAMDataFits w cNext.data ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out)
        (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuelNext cNext ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
        (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out qPredOut) p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) fuelNext cNext ∧
      SplitQWithin w (mprimAnsBudget ℓ) ansG_out qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
            (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
          (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ cNext))
        ctx.qPrim ctx.wExtra ctx.qGame) ∧
    cont ans.1 = (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ cNext >>= tail)) ∧
  c.data.regs (sBank j) = stageBank w j ∧
  c.data.regs (sSavePh j) = phIdx ∧
  c.data.regs (sSaveQLen j) = qBits.length ∧
  c.data.regs (sSaveOut j) =
    (if ctx.c₀.data.regs ctx.outR < bankSz w then ctx.c₀.data.regs ctx.outR + stageBank w j
     else stageBank w j) ∧
  c.data.regs (sSaveRet j) = ctx.k ∧
  unpackWords w c.data.mem (sRawQSlot w slotWords j) qBits.length = qBits ∧
  (∀ idx : Fin r₀, c.data.regs (fR (embStage j hr₀ idx)) = ctx.c₀.data.regs idx) ∧
  (∀ u < bankSz w, c.data.mem (stageBank w j + u) = ctx.c₀.data.mem u) ∧
  localInv c ∧
  bRem = (2 * (T₀ - ctx.c₀.time) + ctx.qPrim * stagePrimQueryGlue w subNumCallers qs.bPrimWords +
      36 * ctx.wExtra + ctx.qGame * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
    (2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4)) + postReserve

theorem stagePhasePaused_ext {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {r₀ r_A w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ} {qs : PhaseQSpec}
    {j : Fin 8} {hr₀ : r₀ ≤ 256} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {postReserve : ℕ} {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    {tail gq cont bRem ctx c₁ c₂}
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv tail
      gq cont bRem ctx c₁)
    (hReg : ∀ rg, IsSavedBelow (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) :
    stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv tail
      gq cont bRem ctx c₂ := by
  have hj8 := j.isLt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQL, h10, h11, h12, h13,
    hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQL, h10, h11, h12, h13,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBR⟩
  · rw [hReg (sBank j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sBank]; omega, by dsimp [sBank]; omega⟩, rfl⟩), hBk]
  · rw [hReg (sSavePh j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSavePh]; omega, by dsimp [sSavePh]; omega⟩, rfl⟩), hPh]
  · rw [hReg (sSaveQLen j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveQLen]; omega, by dsimp [sSaveQLen]; omega⟩, rfl⟩), hSL]
  · rw [hReg (sSaveOut j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveOut]; omega, by dsimp [sSaveOut]; omega⟩, rfl⟩), hSO]
  · rw [hReg (sSaveRet j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveRet]; omega, by dsimp [sSaveRet]; omega⟩, rfl⟩), hSR]
  · have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords :=
      le_trans (wordsFor_mono w hQL) hSlotOut
    refine (unpackWords_congr w (sRawQSlot w slotWords j) (BitCodec.encode gq).length fun idx hidx => ?_).trans hRaw
    exact hMem _ (Or.inr ⟨by unfold sRawQSlot slotBase; omega, by
      unfold sRawQSlot slotBase
      have h1' : idx < slotWords := lt_of_lt_of_le hidx hSlotQ
      have h2' : (4 + 3 * j.val + 1) * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2'
      omega⟩)
  · intro idx
    have hi := idx.isLt
    rw [hReg (fR (embStage j hr₀ idx)) (Or.inr ⟨embStage j hr₀ idx,
      Or.inr ⟨by dsimp [embStage]; omega, by dsimp [embStage]; omega⟩, rfl⟩), hEmb idx]
  · intro u hu
    have hBelow1 : IsSavedMemBelow w slotWords (j.val + 1) (stageBank w j + u) := by
      left; unfold stageBank
      have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
      omega
    rw [hMem _ hBelow1, hBm u hu]
  · exact hLocalPres hLoc
      (fun rg hB => hReg rg (isSavedBelow_mono (Nat.le_succ _) hB))
      (fun addr hM => hMem addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
      (hReg (sFuel1 j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sFuel1]; omega, by dsimp [sFuel1]; omega⟩, rfl⟩))
      (hReg (sFuel2 j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sFuel2]; omega, by dsimp [sFuel2]; omega⟩, rfl⟩))
      (hReg (sMode j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sMode]; omega, by dsimp [sMode]; omega⟩, rfl⟩))
      (hReg (sBit j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sBit]; omega, by dsimp [sBit]; omega⟩, rfl⟩))

theorem stagePhasePaused_bRem_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {r₀ r_A w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ} {qs : PhaseQSpec}
    {j : Fin 8} {hr₀ : r₀ ≤ 256} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {postReserve : ℕ} {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    {tail gq cont bRem ctx c}
    (hPhLt6 : phIdx < 6)
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv tail
      gq cont bRem ctx c) :
    bRem ≤ stagePhaseCost w subNumCallers n_out nAns_out T₀ qs + postReserve := by
  obtain ⟨_, _, _, _, _, hQP, hWE, hQG, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBR⟩ := hP
  have h1 : ctx.qPrim * stagePrimQueryGlue w subNumCallers qs.bPrimWords ≤
      qs.qPrim * stagePrimQueryGlue w subNumCallers qs.bPrimWords :=
    Nat.mul_le_mul_right _ hQP
  have h2 : (ctx.qGame + 1) * stageGameQueryGlue w subNumCallers n_out nAns_out ≤
      qs.qGame * stageGameQueryGlue w subNumCallers n_out nAns_out :=
    Nat.mul_le_mul_right _ hQG
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hG : 2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4) ≤
      stageGameQueryGlue w subNumCallers n_out nAns_out := by
    unfold stageGameQueryGlue; omega
  unfold stagePhaseCost
  omega

@[expose] def kiStagePhaseInvExt {r_A : ℕ} (w : ℕ) (j : Fin 8)
    {σ_ext : Type}
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (qs : PhaseQSpec)
    (maxTime postReserve primGlue gameGlue : ℕ) :
    ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℕ) → σ_ext → RAMCfg (linkRegs rChain r_A) → Prop :=
  fun tRem qPrim wExtra qGame caps st c =>
    c.data.regs regZero = 0 ∧
    c.data.regs regOne = 1 ∧
    c.data.regs regW = w ∧
    (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → Fits w (c.data.mem addr)) ∧
    (∀ addr ∈ c.touched, addr < 15 * bankSz w) ∧
    (∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))) ∧
    parentInv st c ∧
    localInv c ∧
    (∀ cls : Fin 4, c.data.regs (capReg cls) = caps cls) ∧
    c.data.regs (sBank j) = stageBank w j ∧
    qPrim ≤ qs.qPrim ∧ wExtra ≤ qs.wPrimExtra ∧ qGame ≤ qs.qGame ∧
    c.time + (2 * tRem + qPrim * primGlue + 36 * wExtra + qGame * gameGlue + 20) +
      postReserve + parentReserve st ≤ maxTime

theorem kiStagePhase_mkGInv {r₀ r_A w bankBase : ℕ}
    {c_L : RAMCfg (linkRegs rChain r_A)} {d₀ : RAMData r₀}
    (hFits₀ : RAMDataFits w d₀)
    (hMemBank : ∀ u < bankSz w, c_L.data.mem (bankBase + u) = d₀.mem u)
    (hZ : c_L.data.regs regZero = 0) (hO : c_L.data.regs regOne = 1) (hW : c_L.data.regs regW = w)
    (hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → Fits w (c_L.data.mem addr))
    (hTc : ∀ addr ∈ c_L.touched, addr < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) :
    GlobalStateInv w c_L :=
  { hZero := hZ, hOne := hO, hW := hW
    hMemFits := fun addr => by
      by_cases hIn : bankBase ≤ addr ∧ addr < bankBase + bankSz w
      · have hu : addr - bankBase < bankSz w := by omega
        have hEq : addr = bankBase + (addr - bankBase) := by omega
        rw [hEq, hMemBank _ hu]; exact hFits₀.2 _
      · exact hMemOut addr (by omega)
    hTouched := hTc, hCapsFit := hCF }

/-- Pair conversion matching `evalRAMPhase` on `Option (List Bool × RAMCfg r₀)`. -/
@[expose] def ramPhaseToPair {r₀ : ℕ} :
    Option (List Bool × RAMCfg r₀) → (List Bool × RAMSnapshot r₀)
  | some (out, c) => (out, ⟨c.data, c.touched⟩)
  | none => ([], RAMSnapshot.empty r₀)

abbrev KiStageStepGameH {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (ansOut : spec_out.Domain → ℕ)
    (clsP : Fin 4 → spec_out.Domain → Bool)
    {r₀ r_A : ℕ} (w slotWords maxTime rawBridgePC qUpPC subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ : ℕ)
    (qPredOut : G_out.Domain → Prop) (qs : PhaseQSpec)
    (p : RAMProgram (linkRegs rChain r_A)) (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop) {σ_ext β : Type}
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) → σ_ext →
      (({ a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)) : Prop :=
  ∀ (gq : G_out.Domain)
    (cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (pCtx : StagePhasePausedCtx r₀)
    (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
    qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
    GlobalStateInv w c_up → parentInv st c_up →
    stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv tail
      gq cont bRem pCtx c_up →
    (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
    c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) (BitCodec.encode gq).length =
      BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a })
       (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
       (cRet : RAMCfg (linkRegs rChain r_A)),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_out gq →
      GlobalStateInv w cRet → parentInv st' cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
      cRet.pc = rawBridgePC + 58 →
      cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame gq cont st K_after)

abbrev KiStageExitH {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r₀ r_A : ℕ} (w maxTime exitPC : ℕ) (p : RAMProgram (linkRegs rChain r_A))
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (post₀ : List Bool → RAMSnapshot r₀ → Prop) {σ_ext β : Type}
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop) (postReserve : ℕ)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) : Prop :=
  ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (st : σ_ext) (caps' : Fin 4 → ℕ)
    (c_ex : RAMCfg (linkRegs rChain r_A)),
    RAMDataFits w snap'.data → post₀ out₀ snap' →
    GlobalStateInv w c_ex → parentInv st c_ex → localInv c_ex →
    (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
    c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
    (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
    stageBank w j ≤ c_ex.data.regs regAPtr →
    c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
    unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
    (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
    (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
    c_ex.time + postReserve + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
      (K_exit (out₀, snap') st)

private theorem kiStagePhase_disp_pres {r₀ r_A w slotWords : ℕ} {σ_ext : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (outLen : Fin r₀)
    {parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop}
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_d c_L' : RAMCfg (linkRegs rChain r_A)}
    (hGD : GlobalStateInv w c_d) (hPD : parentInv st c_d) (hLD : localInv c_d)
    (hCapsD : ∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps cls)
    (hBkD : c_d.data.regs (sBank j) = stageBank w j)
    (htcL' : c_L'.touched = c_d.touched) (hmemL' : c_L'.data.mem = c_d.data.mem)
    (hFrL' : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) →
      c_L'.data.regs rg = c_d.data.regs rg) :
    GlobalStateInv w c_L' ∧ parentInv st c_L' ∧ localInv c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps cls) ∧
      c_L'.data.regs (sBank j) = stageBank w j := by
  have hCapEq : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = c_d.data.regs (capReg cls) := fun cls =>
    hFrL' (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fR cls _)
  have hCtrlEq : ∀ (r : Fin rChain), r.val < 128 → c_L'.data.regs (fR r) = c_d.data.regs (fR r) := fun r hr =>
    hFrL' (fR r) (sysReg_ne_fR 16 (by decide) _).symm
      (fun h => by have := congrArg Fin.val (fR_injective h); unfold embStage at this; dsimp at this; omega)
  exact ⟨⟨(hFrL' regZero (sysReg_ne (by decide)) (sysReg_ne_fR 0 (by decide) _)).trans hGD.hZero,
          (hFrL' regOne (sysReg_ne (by decide)) (sysReg_ne_fR 1 (by decide) _)).trans hGD.hOne,
          (hFrL' regW (sysReg_ne (by decide)) (sysReg_ne_fR 2 (by decide) _)).trans hGD.hW,
          by rw [hmemL']; exact hGD.hMemFits, by rw [htcL']; exact hGD.hTouched,
          fun cls => by rw [hCapEq cls]; exact hGD.hCapsFit cls⟩,
    hParentPres hPD
      (fun rg hS => hFrL' rg
        (isSavedAbove_ne_sys_work hS.1 (by decide) ⟨by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide⟩)
        (isSavedAbove_ne_embStage hS.1 j (Nat.lt_succ_self _) hr₀ outLen))
      (fun _ _ => by rw [hmemL']),
    hLocalPres hLD
      (fun rg hB => hFrL' rg (isSavedBelow_ne_sys hB (by decide))
        (isSavedBelow_ne_embStage hB j le_rfl hr₀ outLen))
      (fun _ _ => by rw [hmemL'])
      (hCtrlEq _ (by dsimp; omega)) (hCtrlEq _ (by dsimp; omega))
      (hCtrlEq _ (by dsimp; omega)) (hCtrlEq _ (by dsimp; omega)),
    fun cls => (hCapEq cls).trans (hCapsD cls), (hCtrlEq _ (by dsimp; omega)).trans hBkD⟩

private theorem kiStagePhase_ret_step {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime rawBridgePC phIdx : ℕ} {phaseDispPCs : List ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (qBits ansBits bits : List Bool) {qUpPC faultPC : ℕ}
    (G_geom : BankGeom w slotWords) (hPhLt : phIdx < phaseDispPCs.length) (hFitPh : Fits w phIdx)
    (hProgRawBr : ProgAt p rawBridgePC
      (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    {σ_ext : Type}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop}
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    {outR : ℕ} {mem₀ : ℕ → ℕ} {st' : σ_ext} {caps' : Fin 4 → ℕ}
    {cRet c_loc : RAMCfg (linkRegs rChain r_A)}
    (hBitsEq : bits = true :: (qBits ++ ansBits))
    (hpcRet : cRet.pc = rawBridgePC + 58) (hGRet : GlobalStateInv w cRet)
    (hPRet : parentInv st' cRet) (hLLoc : localInv c_loc)
    (hLocR : ∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_loc.data.regs rg)
    (hLocM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_loc.data.mem addr)
    (hLocCtrl : cRet.data.regs (sFuel1 j) = c_loc.data.regs (sFuel1 j) ∧
      cRet.data.regs (sFuel2 j) = c_loc.data.regs (sFuel2 j) ∧
      cRet.data.regs (sMode j) = c_loc.data.regs (sMode j) ∧
      cRet.data.regs (sBit j) = c_loc.data.regs (sBit j))
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls)
    (hBkRet : cRet.data.regs (sBank j) = stageBank w j)
    (hPhRet : cRet.data.regs (sSavePh j) = phIdx)
    (hRawSaveRet : unpackWords w cRet.data.mem (sRawQSlot w slotWords j) qBits.length = qBits)
    (hSLRet : cRet.data.regs (sSaveQLen j) = qBits.length)
    (hSORet : cRet.data.regs (sSaveOut j) = if outR < bankSz w then outR + stageBank w j else stageBank w j)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hBankMemRet : ∀ u < bankSz w, cRet.data.mem (stageBank w j + u) = mem₀ u)
    (hIcoAns : ∀ x ∈ Finset.Ico outR (outR + (packBits w bits).length), x < bankSz w)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hFitTot : Fits w (qBits.length + ansBits.length + 1))
    (hBufTot : wordsFor w (qBits.length + ansBits.length) ≤ bankSz w)
    (hTimeRet : cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = phaseDispPCs[phIdx]'hPhLt ∧
      c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = cRet.data.regs (sSaveRet j) ∧
      (∀ u < bankSz w, c_d.data.mem (stageBank w j + u) = (writeWords mem₀ outR (packBits w bits)) u) ∧
      parentInv st' c_d ∧ localInv c_d ∧
      (∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps' cls) ∧
      c_d.data.regs (sBank j) = stageBank w j ∧
      c_d.time ≤ cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ∧
      (∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut,
          regRetIdx, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_d.data.regs rg = cRet.data.regs rg) := by
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    unfold stageBank; have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hOutBankRet : cRet.data.regs (sSaveOut j) + (packBits w (true :: (qBits ++ ansBits))).length ≤
      stageBank w j + bankSz w := by
    rw [hSORet, ← hBitsEq]; exact bankOut_end_le_of_ico hIcoAns
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemWD, _, htD, hFrD⟩ :=
    stageRawQRet_exec (spec := spec_out) (maxTime := maxTime) j qBits ansBits G_geom
      hPhLt hFitPh hProgRawBr cRet hpcRet hGRet hPhRet hRawSaveRet hSLRet hALRet hUnpRet
      hAnsLoc (le_trans hOutBankRet hBankEnd12) hSlotQ hFitTot hBufTot hTimeRet
  have hBankEq := writeWords_bank_eq (bankBase := stageBank w j) (bankSize := bankSz w)
    (outR := outR) (mem_R := mem₀) (mem_L := cRet.data.mem) (ws := packBits w bits) hBankMemRet hIcoAns
  dsimp only at hBankEq; rw [← hSORet] at hBankEq
  refine ⟨c_d, hExRet, hGD, hpcD, by rw [hOLD, ← hBitsEq], hRID, ?_, ?_, ?_,
    fun cls => (hFrD (capReg cls) (ki_capReg_not_mem_retRegs cls)).trans (hCapsRet cls),
    (hFrD (sBank j) (ki_fR_not_mem_retRegs _)).trans hBkRet, htD, hFrD⟩
  · intro u hu; rw [hMemWD (stageBank w j + u) (Or.inl (by unfold hubBuf1Addr; omega)), ← hBitsEq]
    exact hBankEq.1 u hu
  · refine hParentPres hPRet (fun rg hS => hFrD rg (ki_savedAbove_not_mem_retRegs hS)) fun addr hM => ?_
    rw [hMemWD addr (by have := isSavedMemAbove_not_hub G_geom hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; omega), ← hBitsEq]
    exact hBankEq.2 addr (by
      rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · unfold stageBank; right
        have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
        omega
      · unfold slotBase at h1; right; omega
      · unfold slotBase at h1; right; omega)
  · refine hLocalPres hLLoc
      (fun rg hB => (hFrD rg (ki_savedBelow_not_mem_retRegs hB)).trans (hLocR rg hB))
      (fun addr hM => by
        rw [hMemWD addr (by have := isSavedMemBelow_not_hub (by omega) hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; omega),
          ← hBitsEq, hBankEq.2 addr (isSavedMemBelow_not_stageBank j le_rfl hM)]
        exact hLocM addr hM)
      ((hFrD (sFuel1 j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.1)
      ((hFrD (sFuel2 j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.1)
      ((hFrD (sMode j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.2.1)
      ((hFrD (sBit j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.2.2)

section KiStagePhaseExec

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansG_out : G_out.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {r₀ r_A w slotWords maxTime abortPC dPC faultPC : ℕ}
  {unitPC routerPC rawBridgePC qUpPC exitPC subNumCallers phIdx : ℕ}
  {n_out nAns_out T₀ Q₀ Sp₀ : ℕ} {qPredOut : G_out.Domain → Prop} {qs : PhaseQSpec}
  {phaseDispPCs subRets extraRets : List ℕ}
  {p : RAMProgram (linkRegs rChain r_A)}
  {post₀ : List Bool → RAMSnapshot r₀ → Prop}
  {σ_ext β : Type}

set_option maxHeartbeats 1200000 in
/-- Resumable 4-class banked stage-phase runner from ANY configuration `c₀ : RAMCfg r₀`
(used directly by `kiStagePhase_exec`, `kiStagePhase_resume`, and `kiStep1SubStepGame`). -/
theorem kiStagePhase_exec_from
    (hLawPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawOut : LawfulBitCodec G_out.Domain)
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP) (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hSubRetsLen : subRets.length = subNumCallers) (hPhLt : phIdx < phaseDispPCs.length)
    (hPhLe6 : phaseDispPCs.length ≤ 6) (hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p)
    (hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length))
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w) (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1)) (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hProgUnit : ProgAt p unitPC (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀))
    (hProgRouter : ProgAt p routerPC (stagePhaseRouterCode j phIdx (subNumCallers + phIdx) (PE.midPrimHubPC (dPC + queryDispatchLen mode)) rawBridgePC))
    (hProgRawBr : ProgAt p rawBridgePC (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) → parentInv st c₂)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → localInv c₂)
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ qPredOut qs p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv tail postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve K_exit)
    {fuel qPrim₀ wExtra₀ qGame₀ : ℕ} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c₀ : RAMCfg r₀} {c_start : RAMCfg (linkRegs rChain r_A)}
    (hFits₀ : RAMDataFits w c₀.data)
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out)
      (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuel c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
      (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out qPredOut) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) fuel c₀)
    (hSQ₀ : SplitQWithin w (mprimAnsBudget ℓ) ansG_out qs.bPrimWords
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀))
      qPrim₀ wExtra₀ qGame₀)
    (hQP0Le : qPrim₀ ≤ qs.qPrim) (hWE0Le : wExtra₀ ≤ qs.wPrimExtra) (hQG0Le : qGame₀ ≤ qs.qGame)
    (hGStart : GlobalStateInv w c_start)
    (hPStart : parentInv st₀ c_start)
    (hLStart : localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hBankStart : c_start.data.regs (sBank j) = stageBank w j)
    (hpcStart : c_start.pc = unitPC + callOff2 p₀ c₀.pc)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) = c₀.data.mem u)
    (hTimeStart : c_start.time +
      (2 * (T₀ - c₀.time) + qPrim₀ * stagePrimQueryGlue w subNumCallers qs.bPrimWords +
        36 * wExtra₀ + qGame₀ * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      postReserve + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_start))
      (kiFold PE.simMPrim
        (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tail) s K)
        (fun o₀ st' => K_exit (ramPhaseToPair o₀) st')
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀) st₀) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt
  have hPow := G_geom.pow_eq
  have hSF := G_geom.hSlot_fit
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := by
    unfold bankBase stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hEndBank : bankBase + bankSz w ≤ 2 ^ w := by omega
  have hFitBank : Fits w bankBase := by unfold Fits; omega
  have hFitBankSz : Fits w (bankSz w) := by unfold Fits; omega
  let primGlue := stagePrimQueryGlue w subNumCallers qs.bPrimWords
  let gameGlue := stageGameQueryGlue w subNumCallers n_out nAns_out
  let Inv_ext := kiStagePhaseInvExt w j parentReserve parentInv localInv qs
    maxTime postReserve primGlue gameGlue
  have hCallerLt : subNumCallers + phIdx < ((subRets ++ phaseDispPCs) ++ extraRets).length := by
    simp only [List.length_append, hSubRetsLen]; omega
  have hCallerTgt : ((subRets ++ phaseDispPCs) ++ extraRets)[subNumCallers + phIdx]'hCallerLt =
      relocCallDispPC2 unitPC p₀ := by
    rw [List.getElem_append_left (by simp [hSubRetsLen]; omega),
      List.getElem_append_right (by rw [hSubRetsLen]; omega)]
    simpa [hSubRetsLen, Nat.add_sub_cancel_left] using hPhDisp
  have hFitCaller : Fits w (subNumCallers + phIdx) := by unfold Fits at hCallerFit ⊢; omega
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; omega
  have hCtrlNeStage : ∀ rC : Fin (linkRegs rChain r_A),
      (rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) →
      rC ≠ sSavePh j ∧ rC ≠ sSaveOut j ∧ rC ≠ sSaveRet j ∧ rC ≠ sSaveQLen j ∧
        rC ≠ regHubCaller hrChain := by
    intro rC hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, sFuel2, sMode, sBit, sBank, sSavePh] at this; omega,
        fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, sFuel2, sMode, sBit, sBank, sSaveOut] at this; omega,
        fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, sFuel2, sMode, sBit, sBank, sSaveRet] at this; omega,
        fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, sFuel2, sMode, sBit, sBank, sSaveQLen] at this; omega,
        fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, sFuel2, sMode, sBit, sBank, regHubCaller] at this; omega⟩
  have hGoalEq :
      (fun o₀ st' => K_exit (ramPhaseToPair o₀) st') =
      (fun o₀ st' => match o₀ with
        | some (out₀, c₀_end) => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩) st'
        | none => K_exit ([], RAMSnapshot.empty r₀) st') := by
    funext o₀ st'; cases o₀ <;> rfl
  rw [hGoalEq]
  refine relocCallUnit2_exec_kiFoldQB4 (G := G_out) (clsP := clsP) (bPrimWords := qs.bPrimWords)
    (maxTime := maxTime) (embStage j hr₀) (embStage_injective j hr₀) (sBank j)
    bankBase (bankSz w) unitPC routerPC exitPC faultPC p₀
    PE.simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tail) s K) Inv_ext Rel_final
    (fun out₀ c₀_end st' => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩) st')
    (fun st' => K_exit ([], RAMSnapshot.empty r₀) st')
    hw1 hEndBank hFitBank hFitBankSz hSitesLt hProgUnit
    (?_) (?_) (?_) (?_) (?_) (?_)
    hFits₀ (ki_ramRunHaltsAt_out_fits hw0 hFits₀ hHalts) hCanon hSQ₀
    hpcStart hGStart.hZero hRegsStart hMemStart
    ⟨hGStart.hZero, hGStart.hOne, hGStart.hW,
      fun addr _ => hGStart.hMemFits addr, hGStart.hTouched, hGStart.hCapsFit,
      hPStart, hLStart, hCapsStart, hBankStart, hQP0Le, hWE0Le, hQG0Le, hTimeStart⟩
  · -- 1. `hInvStep`:
    intro tRem₁ tRem₂ qPrim wExtra qGame caps st c₁ c₂
      ⟨hZ1, hO1, hW1, hMO1, hTc1, hCF1, hP1, hL1, hCaps1, hBk1, hQP1, hWE1, hQG1, hT1⟩
      hTR ht2 _ hTc2 hFrR hMemO
    have hCtrlStep : ∀ (r : Fin rChain), r.val < 128 → c₂.data.regs (fR r) = c₁.data.regs (fR r) := fun r hr =>
      hFrR (fR r) (sysReg_ne_fR 16 (by decide) _).symm fun idx h => by
        have := congrArg Fin.val (fR_injective h); unfold embStage at this; dsimp at this; omega
    refine ⟨(hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZ1,
      (hFrR regOne (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 1 (by decide) _).trans hO1,
      (hFrR regW (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 2 (by decide) _).trans hW1,
      fun addr hOut => by rw [hMemO addr hOut]; exact hMO1 addr hOut,
      fun addr ha => by
        rcases Finset.mem_union.1 (hTc2 ha) with ha0 | haI
        · exact hTc1 addr ha0
        · simp only [Finset.mem_Ico] at haI; omega,
      fun cls => by
        rw [hFrR (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
          fun _ => capReg_ne_fR cls _]
        exact hCF1 cls,
      hParentPres hP1
        (fun rg hS => hFrR rg
          (isSavedAbove_ne_sys_work hS.1 (by decide) ⟨by decide, by decide, by decide⟩
            ⟨by decide, by decide, by decide, by decide⟩)
          (fun idx => isSavedAbove_ne_embStage hS.1 j (Nat.lt_succ_self _) hr₀ idx))
        (fun addr hM => hMemO addr (by
          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · dsimp [bankBase, stageBank]; right
            have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
            omega
          · unfold slotBase at h1; right; omega
          · unfold slotBase at h1; right; omega)),
      hLocalPres hL1
        (fun rg hB => hFrR rg (isSavedBelow_ne_sys hB (by decide))
          (fun idx => isSavedBelow_ne_embStage hB j le_rfl hr₀ idx))
        (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM))
        (hCtrlStep _ (by dsimp; omega)) (hCtrlStep _ (by dsimp; omega))
        (hCtrlStep _ (by dsimp; omega)) (hCtrlStep _ (by dsimp; omega)),
      fun cls => (hFrR (capReg cls)
        (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
        fun _ => capReg_ne_fR cls _).trans (hCaps1 cls),
      (hCtrlStep _ (by dsimp; omega)).trans hBk1,
      hQP1, hWE1, hQG1, by omega⟩
  · -- 2. `hInvBank`:
    intro _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hBk, _, _, _, _⟩; exact hBk
  · -- 3. `hTimeBudget`:
    intro _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; omega
  · -- 4. `hQueryPrim` (`.inl mpq`):
    clear hHalts hCanon hSQ₀ hFits₀ hGStart hPStart hLStart hCapsStart hBankStart hpcStart
      hRegsStart hMemStart hTimeStart hProgUnit hProgRawBr hStepGame hExit hQP0Le hWE0Le hQG0Le
    intro qPrim wExtra qGame caps st c₀_q c_q ptr len outR outLen k hk mpq rem K_after
      _ _ hFitsQ _ _ hPreTQ hQP1 hCW hQBQ hDecQ _ hAnsQ
      hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ hRegsQ hMemBankQ
      ⟨c_pre, hInvPre, htQ, _, htcQ, hmemQ, hFrQ⟩
      hCont
    obtain ⟨hZPre, hOPre, hWPre, hMOPre, hTcPre, hCFPre, hPPre, hLPre, hCapsPre, hBkPre,
      hQPLePre, hWELePre, hQGLePre, hTPre⟩ := hInvPre
    have hGQ : GlobalStateInv w c_q :=
      kiStagePhase_mkGInv hFitsQ hMemBankQ
        ((hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZPre)
        ((hFrQ regOne (by simp [sysReg, Fin.ext_iff])).trans hOPre)
        ((hFrQ regW (by simp [sysReg, Fin.ext_iff])).trans hWPre)
        (fun addr hOut => by rw [hmemQ]; exact hMOPre addr hOut)
        (fun addr ha => by rw [htcQ] at ha; exact hTcPre addr ha)
        (fun cls => by rw [hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]; exact hCFPre cls)
    have hRawLenP :
        (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)).length =
          c₀_q.data.regs len := unpackWords_length hw0 _ _ _
    obtain ⟨hBsFalseEq, _, hLenEqP⟩ := decode_inl_of_stageQBufOKWhere hLawPrim hRawLenP hQBQ hDecQ
    have hBsEq : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        false :: BitCodec.encode mpq := hUnpQ.trans hBsFalseEq
    have hWFPosP : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    let cw := primCallWords w (mprimAnsBudget ℓ) mpq
    have hReqWordsLeCW : wordsFor w (c₀_q.data.regs len) ≤ cw := by
      rw [hLenEqP]; dsimp [cw, primCallWords]; exact Nat.le_add_right _ _
    let usedExtra := cw - qs.bPrimWords
    have hPrimSplit : qPrim * primGlue = (qPrim - 1) * primGlue + primGlue := by
      cases qPrim with | zero => omega | succ m => simp [Nat.succ_mul]
    have hExtraSplit : 36 * wExtra = 36 * (wExtra - usedExtra) + 36 * usedExtra := by
      dsimp only [usedExtra]; omega
    have hGlueCW : 36 * cw + 2 * w + 2 * (subNumCallers + 6) + 200 ≤
        primGlue + 36 * usedExtra := by
      dsimp only [primGlue, stagePrimQueryGlue, usedExtra]; omega
    obtain ⟨c_rt, hExRt, hGRt, hpcRt, _, hHCRt, hFrRt, hmemRt, _, htRt⟩ :=
      stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom hFitPh hFitCaller
        hProgRouter c_q hpcQ hGQ (by omega) hBsEq (by
          clear * - hTPre htQ hPrimSplit hExtraSplit hGlueCW; omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpcRt
    have hAPRt : c_rt.data.regs regAPtr = c_q.data.regs regAPtr :=
      hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
    have hALRt : c_rt.data.regs regALen = c_q.data.regs regALen :=
      hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))
    have hAORt : c_rt.data.regs regAOut = c_q.data.regs regAOut :=
      hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
    have hRIRt : c_rt.data.regs regRetIdx = c_q.data.regs regRetIdx :=
      hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
    have hCapsRt : ∀ cls : Fin 4, c_rt.data.regs (capReg cls) = caps cls := fun cls => by
      rw [hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _)
          (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)),
        hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]
      exact hCapsPre cls
    obtain ⟨hFitLen1, hWLen1⟩ :=
      fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀_q.data.regs len) hw2 hT₀Bank hwT₀ (by omega)
    intro hQB
    obtain ⟨hCapPos, hNextQB⟩ := PE.hSimQB mpq K_after caps hQB
    have hCapPrimPos : 0 < c_rt.data.regs (capReg (mprimCls mpq)) := by
      rw [hCapsRt]; exact hCapPos
    obtain ⟨nextC, hSimP, hPropsP⟩ :=
      PE.exec_midMPrim (G := G_out) G_geom hMode hCallerLt H mpq c_rt hGRt hpcRt hHCRt hCapPrimPos
        (by rw [hAPRt, hALRt]; omega)
        (by rw [hALRt, hALQ]; exact hFitLen1)
        (by rw [hALRt, hALQ]; exact hWLen1)
        (by rw [hmemRt, hAPRt, hALRt, hUnpQ]; exact hDecQ)
        (fun a ha => by
          obtain ⟨hTAns, _, hIcoAns⟩ := hAnsQ ⟨a, ha⟩
          dsimp only at hTAns hIcoAns ⊢
          let callerAns := BitCodec.encode
            (⟨.inl mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q')
          have hPBL : (packBits w callerAns).length = wordsFor w callerAns.length :=
            packBits_length hw0 callerAns
          have hTotCW : wordsFor w (c₀_q.data.regs len) + (packBits w callerAns).length ≤ cw := by
            rw [hLenEqP]
            exact primCallWords_ge_req_and_ans (G := G_out) hw0 mpq ha
          obtain ⟨hFA1, hWA1⟩ :=
            fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := callerAns.length) hw2 hT₀Bank hwT₀
              (by rw [← hPBL]; dsimp only [callerAns]; omega)
          have hOutBankAns : c_rt.data.regs regAOut + (packBits w callerAns).length ≤ bankBase + bankSz w := by
            rw [hAORt, hAOQ]; exact bankOut_end_le_of_ico hIcoAns
          refine ⟨hFA1, hWA1, le_trans hOutBankAns hBankEnd12, ?_⟩
          rw [hALRt, hALQ]
          dsimp only [callerAns] at hTotCW
          clear * - hTPre htQ htRt hTotCW hPrimSplit hExtraSplit hGlueCW hPhLt hPhLe6
          omega)
        (by
          rw [hALRt, hALQ]
          clear * - hTPre htQ htRt hReqWordsLeCW hPrimSplit hExtraSplit hGlueCW
          omega)
    rw [hExRt, hSimP]
    refine CoupPure.bind (CoupPure.refl (PE.simMPrim mpq)) fun ans₁ ans₂ hEqAns => ?_
    subst hEqAns
    obtain ⟨hGNext, hpcNext, hOLNext, _, hCapNext, hSavedNext, hInNext, hOutNext, _, htNext⟩ :=
      hPropsP ans₁
    obtain ⟨hTAns, _, hIcoAns⟩ := hAnsQ ans₁
    let bits := BitCodec.encode
      (⟨.inl mpq, ans₁.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q')
    let ws := packBits w bits
    have hTotCW₁ : wordsFor w (c₀_q.data.regs len) + ws.length ≤ cw := by
      rw [hLenEqP]
      exact primCallWords_ge_req_and_ans (G := G_out) hw0 mpq ans₁.2
    have hOutBankAns : c_rt.data.regs regAOut + ws.length ≤ bankBase + bankSz w := by
      rw [hAORt, hAOQ]; exact bankOut_end_le_of_ico hIcoAns
    have hNextMemW : ∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
        (nextC ans₁).data.mem addr = (writeWords c_rt.data.mem (c_rt.data.regs regAOut) ws) addr := by
      intro addr hNotHub
      by_cases hInW : c_rt.data.regs regAOut ≤ addr ∧ addr < c_rt.data.regs regAOut + ws.length
      · have hj : addr - c_rt.data.regs regAOut < ws.length := by omega
        have hEqA : addr = c_rt.data.regs regAOut + (addr - c_rt.data.regs regAOut) := by omega
        rw [hEqA, hInNext _ hj, writeWords_in _ _ _ _ hj]
      · dsimp only [ws, bits] at hInW
        rw [hOutNext addr hNotHub (by omega), writeWords_out _ _ _ _ (by dsimp only [ws, bits]; omega)]
    have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w)
      (outR := c₀_q.data.regs outR) (mem_R := c₀_q.data.mem) (mem_L := c_rt.data.mem) (ws := ws)
      (fun u hu => by rw [hmemRt]; exact hMemBankQ u hu) hIcoAns
    have hAORtEq : (if c₀_q.data.regs outR < bankSz w then c₀_q.data.regs outR + bankBase else bankBase) =
        c_rt.data.regs regAOut := by rw [hAORt, hAOQ]
    dsimp only at hBankEq
    rw [hAORtEq] at hBankEq
    have hMemBankNext : ∀ u < bankSz w,
        (nextC ans₁).data.mem (bankBase + u) = (writeWords c₀_q.data.mem (c₀_q.data.regs outR) ws) u := by
      intro u hu
      rw [hNextMemW (bankBase + u) (Or.inl (by unfold hubBuf1Addr; omega))]
      exact hBankEq.1 u hu
    have hSavedHub : ∀ rg, KiSavedAbove (j.val + 1) rg →
        (nextC ans₁).data.regs rg = c_pre.data.regs rg := by
      intro rg hS
      rw [hSavedNext rg (isHubSavedReg_of_kiSavedAbove hS mpq),
        hFrRt rg (isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega))
          (isSavedAbove_ne_low_fR hS.1 _ (by dsimp [regHubCaller]; omega))
          (isSavedAbove_ne_sys_work hS.1 (by decide) ⟨by decide, by decide, by decide⟩
            ⟨by decide, by decide, by decide, by decide⟩),
        hFrQ rg (ki_savedAbove_not_mem_qRegs hS)]
    have hSavedBelowNext : ∀ rg, IsSavedBelow j.val rg →
        (nextC ans₁).data.regs rg = c_pre.data.regs rg := by
      intro rg hB
      rw [hSavedNext rg (isHubSavedReg_of_isSavedBelow (mprimCls mpq) hB),
        hFrRt rg (isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega))
          (by
            rcases hB with ⟨k, rfl⟩ | ⟨i, hI, rfl⟩
            · exact (fR_ne_fA _ _).symm
            · intro h; have := congrArg Fin.val (fR_injective h)
              dsimp [regHubCaller] at this; rcases hI with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          (isSavedBelow_ne_sys hB (by decide)),
        hFrQ rg (ki_savedBelow_not_mem_qRegs hB)]
    have hCtrlNext : ∀ rC : Fin (linkRegs rChain r_A),
        (rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) →
        (nextC ans₁).data.regs rC = c_pre.data.regs rC := by
      intro rC hrC
      obtain ⟨n1, _, _, _, nHC⟩ := hCtrlNeStage rC hrC
      rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 nHC ⊢;
         rw [hSavedNext _ (isHubSavedReg_fR hrChain (mprimCls mpq) _ (by dsimp; omega) (by dsimp; omega)),
           hFrRt _ n1 nHC (sysReg_ne_fR 16 (by decide) _).symm,
           hFrQ _ (ki_fR_not_mem_qRegs _)])
    have hPNext : parentInv st (nextC ans₁) :=
      hParentPres hPPre hSavedHub fun addr hM => by
        rw [hNextMemW addr (isSavedMemAbove_not_hub G_geom hM), writeWords_out _ _ _ _ (by
          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · dsimp [bankBase, stageBank] at hOutBankAns
            have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
            omega
          · unfold slotBase at h1; omega
          · unfold slotBase at h1; omega), hmemRt, hmemQ]
    have hLNext : localInv (nextC ans₁) :=
      hLocalPres hLPre hSavedBelowNext
        (fun addr hM => by
          have hOutB := isSavedMemBelow_not_stageBank j le_rfl hM
          have hAO_ge : bankBase ≤ c_rt.data.regs regAOut := by rw [hAORt, hAOQ]; split_ifs <;> omega
          rw [hNextMemW addr (isSavedMemBelow_not_hub (by omega) hM),
            writeWords_out _ _ _ _ (by omega), hmemRt, hmemQ])
        (hCtrlNext _ (Or.inl rfl))
        (hCtrlNext _ (Or.inr (Or.inl rfl)))
        (hCtrlNext _ (Or.inr (Or.inr (Or.inl rfl))))
        (hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hBkNext : (nextC ans₁).data.regs (sBank j) = bankBase :=
      (hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBkPre
    have hCapsNext : ∀ cls : Fin 4, (nextC ans₁).data.regs (capReg cls) =
        Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1) cls := fun cls => by
      by_cases hEq : cls = mprimCls mpq
      · subst hEq; rw [Function.update_self, hCapNext, hCapsRt]
      · rw [Function.update_of_ne hEq, hSavedNext (capReg cls) (isHubSavedReg_otherCap hrChain hEq), hCapsRt]
    have hTSubLeP : 2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + ws.length)) ≤
        2 * (T₀ - c₀_q.time) :=
      Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by omega) T₀)
    rw [hALRt, hALQ] at htNext
    have hTimeNext2W : (nextC ans₁).time + (2 * w + 4) +
        (2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + ws.length)) +
          (qPrim - 1) * primGlue + 36 * (wExtra - usedExtra) + qGame * gameGlue + 20) +
        postReserve + parentReserve st ≤ maxTime := by
      dsimp only [ws, bits] at hTSubLeP hTotCW₁ htNext ⊢
      clear * - hTPre htQ htRt htNext hTSubLeP hTotCW₁ hPrimSplit hExtraSplit hGlueCW hPhLt hPhLe6
      omega
    have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₀).length ≤ w :=
      advDispFuel_le_of_lt_pow hw1 hSitesLt
    dsimp only [ws, bits] at hTimeNext2W hOutBankAns ⊢
    exact hCont ans₁ (nextC ans₁)
      (hpcNext.trans hCallerTgt)
      hGNext.hZero hOLNext
      ((hSavedNext regRetIdx (isHubSavedReg_regRetIdx hrChain (mprimCls mpq))).trans (hRIRt.trans hRIQ))
      (fun idx => (hSavedNext (fR (embStage j hr₀ idx))
          (isHubSavedReg_fR hrChain (mprimCls mpq) _ (by dsimp [embStage]; omega) (by dsimp [embStage]; omega))).trans
        ((hFrRt _
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sSavePh, embStage] at this; omega)
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [regHubCaller, embStage] at this; omega)
          (sysReg_ne_fR 16 (by decide) _).symm).trans (hRegsQ idx)))
      hMemBankNext
      (by clear * - hTimeNext2W hFuelLeW; omega)
      (fun c_L' htL' _ htcL' hmemL' hFrL' => by
        obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ :=
          kiStagePhase_disp_pres (parentInv := parentInv) j hr₀ outLen hParentPres hLocalPres hGNext hPNext hLNext hCapsNext hBkNext htcL' hmemL' hFrL'
        exact ⟨hGL'.hZero, hGL'.hOne, hGL'.hW, fun a _ => hGL'.hMemFits a, hGL'.hTouched, hGL'.hCapsFit,
          hPL', hLL', hCapsL', hBkL', by omega, by omega, hQGLePre, by clear * - hTimeNext2W htL' hFuelLeW; omega⟩)
      (hNextQB ans₁)
  · -- 5. `hQueryGame` (`.inr gq`):
    clear hHalts hCanon hSQ₀ hFits₀ hGStart hPStart hLStart hCapsStart hBankStart hpcStart
      hRegsStart hMemStart hTimeStart hProgUnit hExit H hQP0Le hWE0Le hQG0Le
    intro qPrim wExtra qGame caps st c₀_q c_q ptr len outR outLen k hk gq rem cont_exec K_after
      _ hFitsQ hSiteQ hp₀Q hPreTQ hQG1 hQBQ hDecQ hIcoInQ hAnsQ
      hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ hRegsQ hMemBankQ
      ⟨c_pre, hInvPre, htQ, _, htcQ, hmemQ, hFrQ⟩
      hCont
    obtain ⟨hZPre, hOPre, hWPre, hMOPre, hTcPre, hCFPre, hPPre, hLPre, hCapsPre, hBkPre,
      hQPLePre, hWELePre, hQGLePre, hTPre⟩ := hInvPre
    have hGQ : GlobalStateInv w c_q :=
      kiStagePhase_mkGInv hFitsQ hMemBankQ
        ((hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZPre)
        ((hFrQ regOne (by simp [sysReg, Fin.ext_iff])).trans hOPre)
        ((hFrQ regW (by simp [sysReg, Fin.ext_iff])).trans hWPre)
        (fun addr hOut => by rw [hmemQ]; exact hMOPre addr hOut)
        (fun addr ha => by rw [htcQ] at ha; exact hTcPre addr ha)
        (fun cls => by rw [hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]; exact hCFPre cls)
    have hRawLen : (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)).length =
        c₀_q.data.regs len := unpackWords_length hw0 _ _ _
    obtain ⟨hBsTrue, rfl, hGQLen, hGQPred⟩ := decode_inr_of_stageQBufOKWhere hLawOut hRawLen hQBQ hDecQ
    let qBits := BitCodec.encode gq
    have hQLenLe : qBits.length ≤ n_out := hGQLen
    have hUnpQTrue : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        true :: qBits := hUnpQ.trans hBsTrue
    have hALQEq : c_q.data.regs regALen = qBits.length + 1 := by
      rw [hALQ, ← hRawLen, hBsTrue, List.length_cons]
    have hWFPosG : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    have hGlueDef : gameGlue = 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subNumCallers + 6) + 200 := rfl
    have hQGameSplit : qGame * gameGlue = (qGame - 1) * gameGlue + gameGlue := by
      cases qGame with | zero => omega | succ m => simp [Nat.succ_mul]
    obtain ⟨c_rt, hExRt, hGRt, hpcRt, hPhRt, _, hFrRt, hmemRt, _, htRt⟩ :=
      stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom hFitPh hFitCaller
        hProgRouter c_q hpcQ hGQ (by clear * - hALQEq hAPHiQ hBankEnd12 hWFPosG; omega) hUnpQTrue
        (by clear * - hTPre htQ hQGameSplit hGlueDef; omega)
    simp only [↓reduceIte] at hpcRt
    have hAPRt : c_rt.data.regs regAPtr = c_q.data.regs regAPtr :=
      hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
    have hALRt : c_rt.data.regs regALen = qBits.length + 1 :=
      (hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
        (sysReg_ne (by decide))).trans hALQEq
    have hAORt : c_rt.data.regs regAOut = c_q.data.regs regAOut :=
      hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
    have hRIRt : c_rt.data.regs regRetIdx = c_q.data.regs regRetIdx :=
      hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
    have hFitQ1 : Fits w (qBits.length + 1) := by
      clear * - hFitTotOut hQLenLe; unfold Fits at hFitTotOut ⊢; omega
    have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hGQLen) hSlotOut
    obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp,
      hRawUnpUp, hUpUnpUp, hMemOUp, _, htUp, hFrUp⟩ :=
      stageRawQBridge_exec (spec := spec_out) (maxTime := maxTime) j qBits G_geom hProgRawBr
        c_rt hpcRt hGRt hALRt
        (by rw [hmemRt, hAPRt, hALRt, ← hALQEq]; exact hUnpQTrue)
        (by rw [hAPRt, hALRt, ← hALQEq]; exact le_trans hAPHiQ hBankEnd12)
        hFitQ1 hSlotQ (by clear * - hTPre htQ htRt hQGameSplit hGlueDef hQLenLe; omega)
    have hPhUp : c_up.data.regs (sSavePh j) = phIdx :=
      (hFrUp (sSavePh j) (ki_fR_not_mem_upRegs j _
        (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sSavePh, sSaveOut] at this; omega)
        (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sSavePh, sSaveRet] at this; omega)
        (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sSavePh, sSaveQLen] at this; omega))).trans hPhRt
    have hCapsUp : ∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls := fun cls => by
      rw [hFrUp (capReg cls) (ki_capReg_not_mem_upRegs j cls),
        hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _)
          (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)),
        hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]
      exact hCapsPre cls
    have hPUp : parentInv st c_up :=
      hParentPres hPPre
        (fun rg hS => by
          rw [hFrUp rg (ki_savedAbove_not_mem_upRegs hS),
            hFrRt rg (isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega))
              (isSavedAbove_ne_low_fR hS.1 _ (by dsimp [regHubCaller]; omega))
              (isSavedAbove_ne_sys_work hS.1 (by decide) ⟨by decide, by decide, by decide⟩
                ⟨by decide, by decide, by decide, by decide⟩),
            hFrQ rg (ki_savedAbove_not_mem_qRegs hS)])
        (fun addr hM => by
          have hRawBelow : sRawQSlot w slotWords j + slotWords ≤ slotBase w slotWords (4 + 3 * (j.val + 1)) := by
            unfold sRawQSlot slotBase
            have : (4 + 3 * j.val + 1) * slotWords ≤ (4 + 3 * (j.val + 1)) * slotWords :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hUpBelow : upGQSlot w slotWords (j.val + 1) + slotWords ≤
              slotBase w slotWords (4 + 3 * (j.val + 1)) := by
            unfold upGQSlot slotBase
            have : (3 + 3 * (j.val + 1) + 1) * slotWords ≤ (4 + 3 * (j.val + 1)) * slotWords :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hCtxRaw : slotBase w slotWords 2 ≤ sRawQSlot w slotWords j := by
            unfold sRawQSlot slotBase
            have : 2 * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega)
            omega
          have hCtxUp : slotBase w slotWords 2 ≤ upGQSlot w slotWords (j.val + 1) := by
            unfold upGQSlot slotBase
            have : 2 * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [hMemOUp addr
            (by rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                · unfold sRawQSlot slotBase; left; omega
                · left; omega
                · right; omega)
            (by rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                · unfold upGQSlot slotBase; left; omega
                · left; omega
                · right; omega),
            hmemRt, hmemQ])
    have hCtrlUp : ∀ rC : Fin (linkRegs rChain r_A),
        (rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) →
        c_up.data.regs rC = c_pre.data.regs rC := by
      intro rC hrC
      obtain ⟨n1, n2, n3, n4, nHC⟩ := hCtrlNeStage rC hrC
      rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 n2 n3 n4 nHC ⊢;
         rw [hFrUp _ (ki_fR_not_mem_upRegs j _ n2 n3 n4),
           hFrRt _ n1 nHC (sysReg_ne_fR 16 (by decide) _).symm,
           hFrQ _ (ki_fR_not_mem_qRegs _)])
    have hLUp : localInv c_up :=
      hLocalPres hLPre
        (fun rg hB => by
          rw [hFrUp rg (ki_savedBelow_not_mem_upRegs hB),
            hFrRt rg (isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega))
              (by
                rcases hB with ⟨k, rfl⟩ | ⟨i, hI, rfl⟩
                · exact (fR_ne_fA _ _).symm
                · intro h; have := congrArg Fin.val (fR_injective h)
                  dsimp [regHubCaller] at this; rcases hI with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
              (isSavedBelow_ne_sys hB (by decide)),
            hFrQ rg (ki_savedBelow_not_mem_qRegs hB)])
        (fun addr hM => by
          have hLtS := isSavedMemBelow_not_highSlot (by omega) hM
          rw [hMemOUp addr
            (Or.inl (by
              unfold sRawQSlot; unfold slotBase at hLtS ⊢
              have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords :=
                Nat.mul_le_mul_right _ (by omega)
              omega))
            (Or.inl (by
              unfold upGQSlot; unfold slotBase at hLtS ⊢
              have : (3 + 3 * j.val) * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords :=
                Nat.mul_le_mul_right _ (by omega)
              omega)),
            hmemRt, hmemQ])
        (hCtrlUp _ (Or.inl rfl))
        (hCtrlUp _ (Or.inr (Or.inl rfl)))
        (hCtrlUp _ (Or.inr (Or.inr (Or.inl rfl))))
        (hCtrlUp _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hEmbUp : ∀ idx : Fin r₀, c_up.data.regs (fR (embStage j hr₀ idx)) = c₀_q.data.regs idx := fun idx => by
      rw [hFrUp _ (ki_fR_not_mem_upRegs j _
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, sSaveOut] at this; omega)
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, sSaveRet] at this; omega)
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, sSaveQLen] at this; omega)),
        hFrRt _
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, sSavePh] at this; omega)
          (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, regHubCaller] at this; omega)
          (sysReg_ne_fR 16 (by decide) _).symm]
      exact hRegsQ idx
    have hBankMemUp : ∀ u < bankSz w, c_up.data.mem (stageBank w j + u) = c₀_q.data.mem u := fun u hu => by
      rw [hMemOUp _ (Or.inl (by unfold sRawQSlot slotBase; dsimp [bankBase] at hBankEnd12; omega))
          (Or.inl (by unfold upGQSlot slotBase; dsimp [bankBase] at hBankEnd12; omega)),
        hmemRt]
      exact hMemBankQ u hu
    let bRem := (2 * (T₀ - c₀_q.time) + qPrim * primGlue + 36 * wExtra +
        (qGame - 1) * gameGlue + 20) +
      (2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4)) + postReserve
    let pCtx : StagePhasePausedCtx r₀ :=
      ⟨c₀_q, ptr, len, outR, outLen, k, qPrim, wExtra, qGame - 1⟩
    have hPausedUp : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
        w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv tail
        gq (fun a => cont_exec a >>= tail) bRem pCtx c_up := by
      refine ⟨hk, by rw [List.getElem?_eq_getElem hk, hSiteQ], hp₀Q, hFitsQ, hPreTQ,
        hQPLePre, hWELePre, by dsimp only [pCtx]; omega, hGQPred, hGQLen, hQBQ, hDecQ, hIcoInQ,
        fun ans => by
          obtain ⟨hTA, hFB, hIco, ⟨fN, hFN_fits, hFN_h, hFN_c, hFN_sp⟩, hCEq⟩ := hAnsQ ans
          exact ⟨hTA, hFB, hIco,
            ⟨fN, hFN_fits, ki_ramRunHaltsAt_mono (fun _ _ h => h.2) hFN_h, hFN_c, hFN_sp⟩,
            by dsimp only [pCtx]; rw [hCEq]⟩,
        (hCtrlUp _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBkPre,
        hPhUp, hSLUp, by rw [hSOUp, hAORt, hAOQ], by rw [hSRUp, hRIRt, hRIQ],
        hRawUnpUp, hEmbUp, hBankMemUp, hLUp, rfl⟩
    rw [hExRt, hExBr]
    refine hStepGame gq (fun a => cont_exec a >>= tail) st caps bRem pCtx c_up K_after
      hGQPred hGQLen hGUp hPUp hPausedUp hCapsUp hpcUp hOPUp hOLUp hUpUnpUp
      (by dsimp only [bRem]; clear * - hTPre htQ htRt htUp hQGameSplit hGlueDef hQLenLe hPhLt hPhLe6 hWFPosG hALQEq; omega) ?_
    intro ans ansBits st' caps' cRet hPairEnc hAnsBitsLe hGRet hPRet hCapsRet hpcRet
      hALRet hUnpRet _ hAnsLoc hSavedBRet hSavedMBRet hTimeRet
    have hAnsLeMax : ansBits.length ≤ nAns_out := le_trans hAnsBitsLe (hAnsOutLe gq hGQPred hGQLen)
    have hPhRet : cRet.data.regs (sSavePh j) = phIdx :=
      (hSavedBRet (sSavePh j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)).trans hPhUp
    have hSLRet : cRet.data.regs (sSaveQLen j) = qBits.length :=
      (hSavedBRet (sSaveQLen j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)).trans hSLUp
    have hSORet : cRet.data.regs (sSaveOut j) = c_q.data.regs regAOut :=
      (hSavedBRet (sSaveOut j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)).trans
        (hSOUp.trans hAORt)
    have hSRRet : cRet.data.regs (sSaveRet j) = k :=
      (hSavedBRet (sSaveRet j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)).trans
        (hSRUp.trans (hRIRt.trans hRIQ))
    have hRawSaveRet : unpackWords w cRet.data.mem (sRawQSlot w slotWords j) qBits.length = qBits := by
      refine (unpackWords_congr w (sRawQSlot w slotWords j) qBits.length fun idx hidx => ?_).trans hRawUnpUp
      exact hSavedMBRet _ (Or.inr ⟨by unfold sRawQSlot slotBase; omega, by
        unfold sRawQSlot slotBase
        have h1' : idx < slotWords := lt_of_lt_of_le hidx hSlotQ
        have h2' : (4 + 3 * j.val + 1) * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2'; omega⟩)
    obtain ⟨hTAns, _, hIcoAns, _, _⟩ := hAnsQ ans
    let bits := BitCodec.encode
      (⟨.inr gq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q')
    have hBitsEqFull : bits = true :: (qBits ++ ansBits) := by
      change true :: BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = _; rw [hPairEnc]
    have hBankMemRet : ∀ u < bankSz w, cRet.data.mem (stageBank w j + u) = c₀_q.data.mem u := fun u hu => by
      have hBelow1 : IsSavedMemBelow w slotWords (j.val + 1) (stageBank w j + u) := by
        left; unfold stageBank
        have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
        omega
      exact (hSavedMBRet _ hBelow1).trans (hBankMemUp u hu)
    obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩ :=
      kiStagePhase_ret_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv) j qBits ansBits bits G_geom hPhLt hFitPh
        hProgRawBr hParentPres hLocalPres hBitsEqFull hpcRet hGRet hPRet hLUp
        (fun rg hB => hSavedBRet rg (isSavedBelow_mono (Nat.le_succ _) hB))
        (fun addr hM => hSavedMBRet addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
        ⟨hSavedBRet (sFuel1 j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩),
         hSavedBRet (sFuel2 j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩),
         hSavedBRet (sMode j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩),
         hSavedBRet (sBit j) (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)⟩
        hCapsRet
        ((hSavedBRet (sBank j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sBank]; omega, by dsimp [sBank]; omega⟩, rfl⟩)).trans
          ((hCtrlUp _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBkPre))
        hPhRet hRawSaveRet hSLRet (hSORet.trans hAOQ) hALRet hUnpRet hAnsLoc hBankMemRet hIcoAns hSlotQ
        (by clear * - hFitTotOut hQLenLe hAnsLeMax; unfold Fits at hFitTotOut ⊢; omega)
        (le_trans (wordsFor_mono w (by clear * - hQLenLe hAnsLeMax; omega)) hBufOut)
        (by dsimp only [bRem] at hTimeRet; clear * - hTimeRet hQLenLe hAnsLeMax; omega)
    have hTSubLeG : 2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length)) ≤
        2 * (T₀ - c₀_q.time) :=
      Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by omega) T₀)
    have hTimeD2W : c_d.time + (2 * w + 4) +
        (2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length)) +
          qPrim * primGlue + 36 * wExtra + (qGame - 1) * gameGlue + 20) +
        postReserve + parentReserve st' ≤ maxTime := by
      dsimp only [bRem] at hTimeRet
      clear * - hTimeRet htD hTSubLeG hQLenLe hAnsLeMax
      omega
    have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₀).length ≤ w :=
      advDispFuel_le_of_lt_pow hw1 hSitesLt
    rw [hExRet]
    dsimp only [bits] at hTimeD2W ⊢
    exact hCont ans st' caps' c_d
      (hpcD.trans hPhDisp)
      hGD.hZero hOLD (hRID.trans hSRRet)
      (fun idx => (hFrD (fR (embStage j hr₀ idx)) (ki_fR_not_mem_retRegs _)).trans
        ((hSavedBRet (fR (embStage j hr₀ idx)) (Or.inr ⟨embStage j hr₀ idx,
          Or.inr ⟨by dsimp [embStage]; omega, by have := idx.isLt; dsimp [embStage]; omega⟩, rfl⟩)).trans
          (hEmbUp idx)))
      hMemBankD
      (by clear * - hTimeD2W hFuelLeW; omega)
      (fun c_L' htL' _ htcL' hmemL' hFrL' => by
        obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ :=
          kiStagePhase_disp_pres (parentInv := parentInv) j hr₀ outLen hParentPres hLocalPres hGD hPD hLD hCapsD hBkD htcL' hmemL' hFrL'
        exact ⟨hGL'.hZero, hGL'.hOne, hGL'.hW, fun a _ => hGL'.hMemFits a, hGL'.hTouched, hGL'.hCapsFit,
          hPL', hLL', hCapsL', hBkL', hQPLePre, hWELePre, by omega, by clear * - hTimeD2W htL' hFuelLeW; omega⟩)
  · -- 6. `hExit`:
    intro _ _ _ caps st out₀ c₀_end c_pre c_ex hFitsEnd _ ⟨hFitOut, hPostEnd⟩
      ⟨_, hInvPre, _⟩
      hpcEx _ hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx htEx _ htcEx hmemEx hFrEx
    obtain ⟨hZPre, hOPre, hWPre, hMOPre, hTcPre, hCFPre, hPPre, hLPre, hCapsPre, hBkPre,
      _, _, _, hTPre⟩ := hInvPre
    have hCapNotEx : ∀ cls : Fin 4, capReg cls ∉ ([regAPtr, regALen] : List (Fin (linkRegs rChain r_A))) :=
      fun cls => ki_not_mem_sysWork_cap cls (by ki_sys_all)
    have hFR_not_exit : ∀ i : Fin rChain, (fR i : Fin (linkRegs rChain r_A)) ∉ ([regAPtr, regALen] : List _) :=
      fun i => ki_not_mem_sys_fR i (by ki_sys_all)
    have hGEx : GlobalStateInv w c_ex :=
      kiStagePhase_mkGInv hFitsEnd hMemBankEx
        ((hFrEx regZero (by simp [sysReg, Fin.ext_iff])).trans hZPre)
        ((hFrEx regOne (by simp [sysReg, Fin.ext_iff])).trans hOPre)
        ((hFrEx regW (by simp [sysReg, Fin.ext_iff])).trans hWPre)
        (fun addr hOut => by rw [hmemEx]; exact hMOPre addr hOut)
        (fun addr ha => by rw [htcEx] at ha; exact hTcPre addr ha)
        (fun cls => by rw [hFrEx (capReg cls) (hCapNotEx cls)]; exact hCFPre cls)
    have hPEx : parentInv st c_ex :=
      hParentPres hPPre (fun rg hS => hFrEx rg (ki_not_mem_sysWork_abv hS (by ki_sys_all))) (fun _ _ => by rw [hmemEx])
    have hLEx : localInv c_ex :=
      hLocalPres hLPre (fun rg hB => hFrEx rg (ki_not_mem_sys_bel hB (by ki_sys_all))) (fun _ _ => by rw [hmemEx])
        (hFrEx (sFuel1 j) (hFR_not_exit _)) (hFrEx (sFuel2 j) (hFR_not_exit _))
        (hFrEx (sMode j) (hFR_not_exit _)) (hFrEx (sBit j) (hFR_not_exit _))
    exact hExit out₀ ⟨c₀_end.data, c₀_end.touched⟩ st caps c_ex hFitsEnd hPostEnd hGEx hPEx hLEx
      (fun cls => (hFrEx (capReg cls) (hCapNotEx cls)).trans (hCapsPre cls))
      ((hFrEx (sBank j) (hFR_not_exit _)).trans hBkPre)
      hpcEx ⟨hALEx, hFitOut⟩ hAPLoEx (by rw [← hALEx]; exact hAPHiEx)
      (by rw [← hALEx]; exact hUnpEx) hRegsEx hMemBankEx (by omega)

/-- Start-of-phase 4-class banked stage runner (`evalRAMPhase w RAMMacros.none p₀ T₀ snap bs`). -/
theorem kiStagePhase_exec
    (hLawPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawOut : LawfulBitCodec G_out.Domain)
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP) (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hSubRetsLen : subRets.length = subNumCallers) (hPhLt : phIdx < phaseDispPCs.length)
    (hPhLe6 : phaseDispPCs.length ≤ 6) (hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p)
    (hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length))
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w) (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1)) (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hProgUnit : ProgAt p unitPC (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀))
    (hProgRouter : ProgAt p routerPC (stagePhaseRouterCode j phIdx (subNumCallers + phIdx) (PE.midPrimHubPC (dPC + queryDispatchLen mode)) rawBridgePC))
    (hProgRawBr : ProgAt p rawBridgePC (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) → parentInv st c₂)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → localInv c₂)
    (tailPair : (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ qPredOut qs p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv (fun o => tailPair (ramPhaseToPair o)) postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve K_exit)
    {snap : RAMSnapshot r₀} {bs : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c_start : RAMCfg (linkRegs rChain r_A)}
    (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ x ∈ s, x < bankSz w) post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
      (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out qPredOut) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap bs)
    (hQBound : StagePhaseQBound (MPrimGA ℓ Pt) G_out w (mprimAnsBudget ℓ) ansG_out p₀ T₀ qs snap bs)
    (hGStart : GlobalStateInv w c_start)
    (hPStart : parentInv st₀ c_start)
    (hLStart : localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hBankStart : c_start.data.regs (sBank j) = stageBank w j)
    (hpcStart : c_start.pc = unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w,
      c_start.data.mem (stageBank w j + u) =
        (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time + stagePhaseCost w subNumCallers n_out nAns_out T₀ qs +
      postReserve + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_start))
      (kiFold PE.simMPrim
        (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tailPair) s K)
        K_exit
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p₀ T₀ snap bs) st₀) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hC₀ := hCanon c₀ hLoad
  have hFits₀ : RAMDataFits w c₀.data := ramDataFits_ramLoad hSnapFits hLoad
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad with hF
    injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hSQ₀ : SplitQWithin w (mprimAnsBudget ℓ) ansG_out qs.bPrimWords
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀))
      qs.qPrim qs.wPrimExtra qs.qGame := by
    unfold StagePhaseQBound evalRAMPhase at hQBound
    change SplitQWithin w (mprimAnsBudget ℓ) ansG_out qs.bPrimWords
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (ramRunPhase w RAMMacros.none p₀ T₀ snap bs >>= _))
      qs.qPrim qs.wPrimExtra qs.qGame at hQBound
    rw [ramRunPhase_eq_ramExec, hLoad] at hQBound
    dsimp only at hQBound; rw [simulateQ_bind] at hQBound
    exact splitQWithin_of_bind_pure (g := ramPhaseToPair) (by
      convert hQBound using 2; funext o; cases o <;> rfl)
  have hEvalEq : evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p₀ T₀ snap bs =
      (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀ >>= fun o => pure (ramPhaseToPair o)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    exact bind_congr fun o => by cases o <;> rfl
  rw [hEvalEq, kiFold_bind]
  have hStepEq :
      (fun gq (c₁ : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) (Option (List Bool × RAMCfg r₀))) s K =>
        stepGame gq (fun a => (c₁ a >>= fun o => pure (ramPhaseToPair o)) >>= tailPair) s K) =
      (fun gq (c₁ : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) (Option (List Bool × RAMCfg r₀))) s K =>
        stepGame gq (fun a => c₁ a >>= fun o => tailPair (ramPhaseToPair o)) s K) := by
    funext gq c₁ s K; congr 1; funext a; rw [bind_assoc]; simp only [pure_bind]
  have hExitEq :
      (fun o₀ st' => kiFold PE.simMPrim
        (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tailPair) s K)
        K_exit (pure (ramPhaseToPair o₀)) st') =
      (fun o₀ st' => K_exit (ramPhaseToPair o₀) st') := by
    funext o₀ st'; exact kiFold_pure ..
  rw [hStepEq, hExitEq]
  exact kiStagePhase_exec_from hLawPrim hLawOut PE j hr₀ p₀ G_geom hMode hSubRetsLen
    hPhLt hPhLe6 hPhDisp H hCallerFit hSitesLt hT₀Bank hwT₀ hSlotOut hAnsOutLe hFitTotOut hBufOut
    hProgUnit hProgRouter hProgRawBr Rel_final parentReserve parentInv hParentPres
    localInv hLocalPres (fun o => tailPair (ramPhaseToPair o)) postReserve
    stepGame K_exit hStepGame hExit hFits₀ hH₀ hC₀ hSQ₀ le_rfl le_rfl le_rfl
    hGStart hPStart hLStart hCapsStart hBankStart
    (by rw [hc₀Props.1, callOff2_zero, Nat.add_zero]; exact hpcStart)
    (fun i => by rw [hc₀Props.2.2.2.1]; exact hRegsStart i)
    (fun u hu => by rw [hc₀Props.2.2.2.2]; exact hMemStart u hu)
    (by rw [hc₀Props.2.1, Nat.sub_zero]; exact hTimeStart)

set_option maxHeartbeats 1200000 in
/-- Cross-program stage-phase resume: given `stagePhasePaused ... pCtx cRet` at `rawBridgePC + 58`,
executes `stageRawQRet_exec` + `relocCallDisp2_exec` + `kiStagePhase_exec_from` to resume `cont ans.1`! -/
theorem kiStagePhase_resume
    (hLawPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawOut : LawfulBitCodec G_out.Domain)
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP) (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hSubRetsLen : subRets.length = subNumCallers) (hPhLt : phIdx < phaseDispPCs.length)
    (hPhLe6 : phaseDispPCs.length ≤ 6) (hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p)
    (hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length))
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w) (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1)) (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hProgUnit : ProgAt p unitPC (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀))
    (hProgRouter : ProgAt p routerPC (stagePhaseRouterCode j phIdx (subNumCallers + phIdx) (PE.midPrimHubPC (dPC + queryDispatchLen mode)) rawBridgePC))
    (hProgRawBr : ProgAt p rawBridgePC (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) → parentInv st c₂)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → localInv c₂)
    (tailPair : (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ qPredOut qs p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv (fun o => tailPair (ramPhaseToPair o)) postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve
      (fun res st => kiFold PE.simMPrim stepGame K_halt (tailPair res) st))
    {gq : G_out.Domain} {cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool}
    {bRem : ℕ} {pCtx : StagePhasePausedCtx r₀}
    {ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a }} {ansBits : List Bool}
    {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : RAMCfg (linkRegs rChain r_A)}
    (hPairEnc : BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ ansG_out gq)
    (hGRet : GlobalStateInv w cRet)
    (hPRet : parentInv st₀ cRet)
    (hPaused : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve localInv
      (fun o => tailPair (ramPhaseToPair o)) gq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls)
    (hpcRet : cRet.pc = rawBridgePC + 58)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime cRet))
      (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hFitPh : Fits w phIdx := by unfold Fits at hCallerFit ⊢; omega
  obtain ⟨hk, hSite?, _, _, _, hQPLe, hWELe, hQGLe, hGQPred, hGQLen, _, _, _, hAnsAll,
    hBkRet, hPhRet, hSLRet, hSORet, hSRRet, hRawSaveRet, hEmbRet, hBankMemRet, hLRet, hBR⟩ := hPaused
  have hSite : (advQuerySitesAux 0 p₀)[pCtx.k]'hk =
      (pCtx.c₀.pc, pCtx.ptr, pCtx.len, pCtx.outR, pCtx.outLen) := by
    rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
  obtain ⟨hTAns, _, hIcoAns, ⟨fuelNext, hFitsNext, hHNext, hCNext, hSQNext⟩, hContEq⟩ := hAnsAll ans
  let qBits := BitCodec.encode gq
  let bits := BitCodec.encode
    (⟨.inr gq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q')
  let ws := packBits w bits
  let cNext : RAMCfg r₀ :=
    { pc := pCtx.c₀.pc + 1
      data := ⟨Function.update pCtx.c₀.data.regs pCtx.outLen bits.length,
        writeWords pCtx.c₀.data.mem (pCtx.c₀.data.regs pCtx.outR) ws⟩
      time := pCtx.c₀.time + 1 + wordsFor w (pCtx.c₀.data.regs pCtx.len) + ws.length
      queries := pCtx.c₀.queries + 1
      touched := pCtx.c₀.touched ∪
        Finset.Ico (pCtx.c₀.data.regs pCtx.ptr)
          (pCtx.c₀.data.regs pCtx.ptr + wordsFor w (pCtx.c₀.data.regs pCtx.len)) ∪
        Finset.Ico (pCtx.c₀.data.regs pCtx.outR) (pCtx.c₀.data.regs pCtx.outR + ws.length) }
  have hAnsLeMax : ansBits.length ≤ nAns_out := le_trans hAnsBitsLe (hAnsOutLe gq hGQPred hGQLen)
  have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hGQLen) hSlotOut
  have hBitsEqFull : bits = true :: (qBits ++ ansBits) := by
    change true :: BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = _; rw [hPairEnc]
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩ :=
    kiStagePhase_ret_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv) j qBits ansBits bits G_geom hPhLt hFitPh
      hProgRawBr hParentPres hLocalPres hBitsEqFull hpcRet hGRet hPRet hLRet
      (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩ hCapsRet hBkRet hPhRet hRawSaveRet hSLRet
      hSORet hALRet hUnpRet hAnsLoc hBankMemRet hIcoAns hSlotQ
      (by dsimp only [qBits]; unfold Fits at hFitTotOut ⊢; omega)
      (le_trans (wordsFor_mono w (by dsimp only [qBits]; omega)) hBufOut)
      (by rw [hBR] at hTimeRet; dsimp only [qBits]; clear * - hTimeRet hGQLen hAnsLeMax; omega)
  have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₀).length ≤ w :=
    advDispFuel_le_of_lt_pow hw1 hSitesLt
  have hTSubLe : 2 * (T₀ - cNext.time) ≤ 2 * (T₀ - pCtx.c₀.time) :=
    Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by dsimp [cNext]; omega) T₀)
  have hTimeD2W : c_d.time + (2 * w + 4) +
      (2 * (T₀ - cNext.time) + pCtx.qPrim * stagePrimQueryGlue w subNumCallers qs.bPrimWords +
        36 * pCtx.wExtra + pCtx.qGame * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      postReserve + parentReserve st₀ ≤ maxTime := by
    rw [hBR] at hTimeRet; dsimp only [qBits] at htD
    clear * - hTimeRet htD hTSubLe hGQLen hAnsLeMax; omega
  obtain ⟨c_L', hExDisp, hpcL', hmemL', _, htcL', htL', hOLSet, hFrL'⟩ :=
    relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) (embStage j hr₀) (sBank j)
      (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀ hProgUnit hk hSite
      (by unfold Fits; exact hSitesLt) c_d (hpcD.trans hPhDisp) (hRID.trans hSRRet)
      (by clear * - hTimeD2W hFuelLeW; omega)
  obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ :=
    kiStagePhase_disp_pres (parentInv := parentInv) j hr₀ pCtx.outLen hParentPres hLocalPres hGD hPD hLD hCapsD hBkD htcL' hmemL' hFrL'
  have hRegsL' : ∀ idx : Fin r₀, c_L'.data.regs (fR (embStage j hr₀ idx)) = cNext.data.regs idx := by
    intro idx
    by_cases hIdx : idx = pCtx.outLen
    · subst hIdx; rw [hOLSet, hOLD]; simp [cNext, bits]
    · have hne : fR (r_A := r_A) (embStage j hr₀ idx) ≠ fR (embStage j hr₀ pCtx.outLen) :=
        (fR_injective.comp (embStage_injective j hr₀)).ne hIdx
      rw [hFrL' _ (sysReg_ne_fR 16 (by decide) _).symm hne,
        hFrD _ (ki_fR_not_mem_retRegs _), hEmbRet idx]
      simp [cNext, Function.update_of_ne hIdx]
  rw [hExRet, hExDisp, hContEq, kiFold_bind]
  exact kiStagePhase_exec_from hLawPrim hLawOut PE j hr₀ p₀ G_geom hMode hSubRetsLen
    hPhLt hPhLe6 hPhDisp H hCallerFit hSitesLt hT₀Bank hwT₀ hSlotOut hAnsOutLe hFitTotOut hBufOut
    hProgUnit hProgRouter hProgRawBr Rel_final parentReserve parentInv hParentPres
    localInv hLocalPres (fun o => tailPair (ramPhaseToPair o)) postReserve
    stepGame (fun res st' => kiFold PE.simMPrim stepGame K_halt (tailPair res) st')
    hStepGame hExit hFitsNext hHNext hCNext hSQNext hQPLe hWELe (by omega)
    hGL' hPL' hLL' hCapsL' hBkL' hpcL' hRegsL' (fun u hu => by rw [hmemL']; exact hMemBankD u hu)
    (by dsimp only [cNext, ws, bits] at hTimeD2W ⊢; omega)

end KiStagePhaseExec

theorem stagePhasePaused_mono_localInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {r₀ r_A w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ} {qs : PhaseQSpec}
    {j : Fin 8} {hr₀ : r₀ ≤ 256} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {postReserve : ℕ} {L₁ L₂ : RAMCfg (linkRegs rChain r_A) → Prop}
    (hImp : ∀ c, L₁ c → L₂ c) {tail gq cont bRem ctx c}
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve L₁ tail
      gq cont bRem ctx c) :
    stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out qPredOut
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ qs j hr₀ p₀ post₀ postReserve L₂ tail
      gq cont bRem ctx c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQL, h10, h11, h12, h13,
    hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQL, h10, h11, h12, h13,
    hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hImp c hLoc, hBR⟩

theorem ki_ramExec_short_of_halts_canon {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (hLaw : LawfulBitCodec G_out.Domain)
    {r w T Q S n_out : ℕ} {qPredOut : G_out.Domain → Prop} {p : RAMProgram r}
    {ansG : G_out.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hw0 : 0 < w) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p T Q S (ansBudgetSum (mprimAnsBudget ℓ) ansG)
        memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
        (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out qPredOut) p T
        (ansBudgetSum (mprimAnsBudget ℓ) ansG) fuel c →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out qPredOut
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p T c) := by
  intro fuel
  induction fuel with
  | zero => intro _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c hH hC
      obtain ⟨hCHere, hCNext⟩ := hC
      obtain ⟨hcT, _, _, _, _, hStep⟩ := hH
      have hLt : c.time < T := by
        by_contra hNLt
        apply hStep .fault
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | ins
        · simp [supportAnsAt]
        · have hPos : 1 ≤ MainSecurity.ramInstrPreCost w RAMMacros.none ins c.data.regs := by
            cases ins <;> (dsimp [MainSecurity.ramInstrPreCost]; omega)
          have hNP : ¬ (c.time + MainSecurity.ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T) := by omega
          simp [hNP, supportAnsAt]
      rw [ramExec_step w p T c hLt]
      have hPostStep : ∀ s : RAMStep r,
          AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out qPredOut
            (match s with
             | .next c' => if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
             | .halt out c' => if c'.time ≤ T then pure (RAMStep.halt out c') else pure RAMStep.fault
             | .fault => pure RAMStep.fault) := by
        intro s; cases s <;> (dsimp only; try split_ifs) <;> trivial
      have hStepShort : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out qPredOut
          (ramStepWithin (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none T p c) := by
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | ins
        · trivial
        · dsimp only
          split_ifs with hPre
          · refine allGameQueriesShortWhere_bind ?_ (fun s _ => hPostStep s)
            unfold MainSecurity.ramStep; rw [hp]
            cases ins with
            | const d v => dsimp only; trivial
            | copy d s => dsimp only; trivial
            | bin f d i j => dsimp only; trivial
            | load d a => dsimp only; trivial
            | store a s => dsimp only; trivial
            | jump t => dsimp only; trivial
            | branch cnd t => dsimp only; trivial
            | halt ptr len => dsimp only; split_ifs <;> trivial
            | «macro» id ptr len o ol =>
                dsimp only
                split_ifs with hFM
                · dsimp only [RAMMacros.none]; simp only [simulateQ_pure, pure_bind]; trivial
                · trivial
            | rand d s =>
                dsimp only
                exact allGameQueriesShortWhere_bind (fun _ => trivial) (fun _ _ => trivial)
            | query ptr len outR outLen =>
                dsimp only
                split_ifs with hFitQ
                · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    _ | ⟨mpq | gq, rem⟩
                  · trivial
                  · exact allGameQueriesShortWhere_bind (fun _ _ => trivial)
                      (fun _ _ => by split_ifs <;> trivial)
                  · rw [hp] at hCHere
                    simp only [MainSecurity.ramInstrPreCost] at hPre
                    have hQB := hCHere (by omega)
                    have hRawL := unpackWords_length hw0 c.data.mem (c.data.regs ptr) (c.data.regs len)
                    obtain ⟨_, _, hGQLen, hPG⟩ := decode_inr_of_stageQBufOKWhere hLaw hRawL hQB hDec
                    exact allGameQueriesShortWhere_bind ⟨hPG, hGQLen, fun _ _ => trivial⟩
                      (fun _ _ => by split_ifs <;> trivial)
                · trivial
          · trivial
      exact allGameQueriesShortWhere_bind hStepShort fun st hst => by
        have hN := hStep st hst
        have hCN := hCNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => trivial
        | next c' => exact ih c' hN hCN

end KiInnerStack

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore
