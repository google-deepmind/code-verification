/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import PrimEnv, BankGeom, rChain, foldSub, GlobalStateInv appear in public signatures
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Banked Coroutine Stage Wrappers & Query-Bounded CPS Execution (`BankedChainStep`)

Untrusted companion module to `BankedChainExec` (`0` `ReductionDsl/` or `Session/` imports;
`std3` axioms only) providing:

1. **§1. `CoupPureQB`, `PrimEnvQB`, `foldSub` Monad Algebra, & CPS `relocCallUnit_exec_foldQB`**:
   couples `relocCallUnit` directly against CPS `foldSub` while extracting `0 < capReg 0` and
   `0 < capReg 1` from semantic `IsQueryBoundP` on the composed target computation.
2. **§2. `r_A`-Unbounded `compileAdvUnit` Description-Bit Bound (`compileAdvUnit_instrSum_le_chain`)**:
   proves `≤ 512 * (p_A.map ramInstrBits).sum + 456` for `K ≤ 198` and arbitrary `r_A`.
3. **§3. Unified `StageInMode` & `PassAIn` Gadgets** (covering all L2 and L3 static/slot/context inputs).
4. **§4. `AdvSub` Coroutine Block Specification & Bank-0 `advSubOfGameAdv` Base Case**.
5. **§5. Inductive Bank-`4..11` Stage Wrappers (`step1AdvSub` & `step2AdvSub`)**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainStep

open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight_jump_noMem
  ramExec_straight_noMem straightData straightData_regs_of_not_mem straightOk straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked (bankSz_pos globalStateInv_of_frame
  globalStateInv_of_mem_eq globalStateInv_of_regs_mem memFits_writeWords_len_packBits
  memFits_writeWords_packBits sar_aptr_alen_optr_srcb slotBase_add_fits slotBase_disj slotBase_end
  slotBase_fits slotBase_ge stageBank_add_fits stageBank_end stageBank_fits writeWords_stageBank_eq)

open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM natFieldBits natToBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramStep
  ramStepWithin restrictAnsAt specAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  natFieldBits_le_of_lt_pow natToBits_length_mono ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR clsPredOne clsPredTwoSum concatPackToACode concatPackToACode_exec concatPackToACode_length
  exec_const fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs
  natFieldBits_pos_two not_isProtectedCapReg_fA packBits_length packBits_mem_lt packBits_nil
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramInstrBits_ge_six regALen regAOut
  regAPtr regBank regCur regOne regOutLen regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono
  writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AllQueriesFitShortAt CoupPure InstrAllowed
  ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux
  compileAdvBodyAux_length compileAdvUnit compileAdvUnit_instrSum_le_gen compileAdvUnit_progAllowed
  compileHaltStubs compileHaltStubs_length compileQueryStubsAux compileQueryStubsAux_length
  le_two_pow_advDispFuel progAllowed_append progAllowed_nil ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand streamAppendCode_progAllowed
  unpackWords_writeWords_packBits writeConstWordsCode writeConstWordsCode_exec
  writeConstWordsCode_length writeConstWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv ramLoadCtxCode
  ramLoadCtxCode_exec ramLoadCtxCode_length ramLoadCtxCode_progAllowed shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove PrimEnv ProgSmallC
  advQBridgeAndRetCode advQBridgeAndRetCode_length advQBridgeAndRetCode_progAllowed
  advQBridgeAndRetCode_progSmallC advQSaveSlot allGameQueriesShortAt_liftGameToPrim bankSz
  ctxSlotAddr embStage eqOnAnsAt_liftGameToPrim foldSub hrChain hubBuf1Addr hubBuf2Addr immCapC
  isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work liftGameToPrim primEnv_l2Adv
  primEnv_l2Coin primEnv_l3Adv primEnv_l3Coin progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC ramLoadCtxCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet sGQSlot slotBase stageBank streamAppendCode_progSmallC
  writeConstWordsCode_progSmallC)

/-! ## §1. `CoupPureQB`, `PrimEnvQB`, `foldSub` Monad Algebra, & `relocCallUnit_exec_foldQB` -/

section FoldQBCoupling

/-- Query-bounded `CoupPure`: couples `x` and `y` under semantic two-class query bounds `(cap0, cap1)`
on `y`, allowing each oracle query site along `y` to extract `0 < cap0` / `0 < cap1` before stepping
the single-hub machine `x`. -/
@[expose] def CoupPureQB {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (P0 P1 : (unifSpec + spec).Domain → Bool)
    (Rel : α → β → Prop) (cap0 cap1 : ℕ)
    (x : OracleComp (unifSpec + spec) α) (y : OracleComp (unifSpec + spec) β) : Prop :=
  IsQueryBoundP y (fun q => P0 q = true) cap0 →
  IsQueryBoundP y (fun q => P1 q = true) cap1 →
  CoupPure Rel x y

theorem CoupPureQB.pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P0 P1 : (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {cap0 cap1 : ℕ}
    {a : α} {b : β} (h : Rel a b) :
    CoupPureQB (spec := spec) P0 P1 Rel cap0 cap1 (Pure.pure a) (Pure.pure b) :=
  fun _ _ => CoupPure.pure h

theorem CoupPureQB.query_inl {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P0 P1 : (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {cap0 cap1 : ℕ}
    (u : ℕ)
    (hP0 : P0 (.inl u) = false) (hP1 : P1 (.inl u) = false)
    (k₁ : unifSpec.Range u → OracleComp (unifSpec + spec) α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + spec) β)
    (hk : ∀ r, CoupPureQB P0 P1 Rel cap0 cap1 (k₁ r) (k₂ r)) :
    CoupPureQB P0 P1 Rel cap0 cap1
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₂) := by
  intro hB0 hB1
  have h0 := (isQueryBoundP_query_bind_iff _ _ _ _).1 hB0
  have h1 := (isQueryBoundP_query_bind_iff _ _ _ _).1 hB1
  simp only [hP0, Bool.false_eq_true, ↓reduceIte] at h0
  simp only [hP1, Bool.false_eq_true, ↓reduceIte] at h1
  exact CoupPure.query_inl u k₁ k₂ fun r => hk r (h0.2 r) (h1.2 r)

theorem isQueryBoundP_inr_step {ι : Type} {spec : OracleSpec.{0, 0} ι} {β : Type}
    (P : (unifSpec + spec).Domain → Bool) (wq : spec.Domain)
    (k : spec.Range wq → OracleComp (unifSpec + spec) β) (cap : ℕ)
    (hB : IsQueryBoundP
      ((OracleSpec.query (spec := unifSpec + spec) (.inr wq) :
        OracleComp (unifSpec + spec) (spec.Range wq)) >>= k)
      (fun q => P q = true) cap) :
    (P (.inr wq) = true → 0 < cap) ∧
    ∀ a, IsQueryBoundP (k a) (fun q => P q = true) (if P (.inr wq) = true then cap - 1 else cap) := by
  obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hB
  refine ⟨fun hT => ?_, hNext⟩
  rcases hPos with hF | hLt
  · exact absurd hT hF
  · exact hLt

/-- Query-budget extraction law for a `PrimEnv`: `primCls = 0`, and `PE.simPrim pq >>= K` consumes
1 unit of `cap0` (`clsP 0`) while leaving `cap1` (`clsP 1`) intact. -/
structure PrimEnvQB {ιP ιOut : Type} {Prim : OracleSpec ιP} {bPrim : Prim.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (PE : PrimEnv Prim bPrim spec_out ansOut mode clsP) : Prop where
  hPrimCls0 : PE.primCls = 0
  hSimQB : ∀ {β : Type} (pq : Prim.Domain)
      (K : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (cap0 cap1 : ℕ),
    IsQueryBoundP (PE.simPrim pq >>= K)
      (fun q => liftPred (clsP 0) q = true) cap0 →
    IsQueryBoundP (PE.simPrim pq >>= K)
      (fun q => liftPred (clsP 1) q = true) cap1 →
    0 < cap0 ∧
    ∀ a, IsQueryBoundP (K a)
           (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
         IsQueryBoundP (K a)
           (fun q => liftPred (clsP 1) q = true) cap1

private theorem primEnvQB_of_query_map {ιP ιOut : Type} {Prim : OracleSpec ιP}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : PrimEnv Prim bPrim spec_out ansOut mode clsP)
    (hCls0 : PE.primCls = 0)
    (embQ : Prim.Domain → spec_out.Domain)
    (hT0 : ∀ pq, clsP 0 (embQ pq) = true) (hT1 : ∀ pq, clsP 1 (embQ pq) = false)
    (toP : ∀ pq, { a : spec_out.Range (embQ pq) // ShortAnsAt spec_out ansOut (embQ pq) a } →
      { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (ofP : ∀ pq, { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
      { a : spec_out.Range (embQ pq) // ShortAnsAt spec_out ansOut (embQ pq) a })
    (hLeft : ∀ pq a, toP pq (ofP pq a) = a)
    (hSim : ∀ pq, PE.simPrim pq = toP pq <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr (embQ pq)) :
        OracleComp (unifSpec + specAnsAt spec_out ansOut) _)) :
    PrimEnvQB PE where
  hPrimCls0 := hCls0
  hSimQB pq K cap0 cap1 h0 h1 := by
    rw [hSim pq, map_eq_bind_pure_comp, bind_assoc] at h0 h1
    obtain ⟨hPos0, hN0⟩ := isQueryBoundP_inr_step (spec := specAnsAt spec_out ansOut)
      (liftPred (clsP 0)) (embQ pq) _ cap0 h0
    obtain ⟨_, hN1⟩ := isQueryBoundP_inr_step (spec := specAnsAt spec_out ansOut)
      (liftPred (clsP 1)) (embQ pq) _ cap1 h1
    have hL0 : liftPred (clsP 0) (.inr (embQ pq)) = true := hT0 pq
    have hL1 : liftPred (clsP 1) (.inr (embQ pq)) = false := hT1 pq
    simp only [hL0, ↓reduceIte, Function.comp, pure_bind] at hPos0 hN0
    simp only [hL1, Bool.false_eq_true, ↓reduceIte, Function.comp, pure_bind] at hN1
    exact ⟨hPos0 trivial, fun a => by simpa [hLeft pq a] using And.intro (hN0 (ofP pq a)) (hN1 (ofP pq a))⟩

theorem primEnvQB_l2Adv {ιP ιW : Type} (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    PrimEnvQB (primEnv_l2Adv Prim W_leaf bPrim bChal) :=
  primEnvQB_of_query_map _ rfl Sum.inl (fun _ => rfl) (fun _ => rfl)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inl_iff bPrim bChal pq a.1).1 a.2⟩)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inl_iff bPrim bChal pq a.1).2 a.2⟩)
    (fun _ _ => rfl) (fun _ => rfl)

theorem primEnvQB_l2Coin {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    PrimEnvQB (primEnv_l2Coin Prim bPrim) :=
  primEnvQB_of_query_map _ rfl id (fun _ => rfl) (fun _ => rfl)
    (fun _ a => a) (fun _ a => a) (fun _ _ => rfl) (fun pq => by simp [primEnv_l2Coin])

theorem primEnvQB_l3Adv {ιB ιP ιW : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    (W_leaf : OracleSpec ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    PrimEnvQB (primEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) :=
  primEnvQB_of_query_map _ rfl (fun pq => .inl (.inr pq)) (fun _ => rfl) (fun _ => rfl)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).1
      ((shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) bChal (.inr pq) a.1).1 a.2)⟩)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) bChal (.inr pq) a.1).2
      ((shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2)⟩)
    (fun _ _ => rfl) (fun _ => rfl)

theorem primEnvQB_l3Coin {ιB ιP : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    PrimEnvQB (primEnv_l3Coin Base Prim bBase bPrim) :=
  primEnvQB_of_query_map _ rfl Sum.inr (fun _ => rfl) (fun _ => rfl)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).1 a.2⟩)
    (fun pq a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2⟩)
    (fun _ _ => rfl) (fun _ => rfl)

/-! ### Monad algebra laws for CPS `foldSub` -/

@[simp] theorem foldSub_pure {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : α) (st : σ) :
    foldSub simPrim stepGame K_halt (pure x) st = K_halt x st := rfl

theorem foldSub_bind {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α₁ α₂ σ β : Type}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α₂ → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (t₁ : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α₁)
    (t₂ : α₁ → OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α₂)
    (st : σ) :
    foldSub simPrim stepGame K_halt (t₁ >>= t₂) st =
      foldSub simPrim stepGame
        (fun x st' => foldSub simPrim stepGame K_halt (t₂ x) st') t₁ st := by
  induction t₁ using OracleComp.inductionOn generalizing st with
  | pure x => simp [foldSub]
  | query_bind q mx ih =>
      rw [bind_assoc]
      rcases q with u | ⟨pq | gq⟩
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun r => foldSub simPrim stepGame K_halt (mx r >>= t₂) st) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun r => foldSub simPrim stepGame
              (fun x st' => foldSub simPrim stepGame K_halt (t₂ x) st') (mx r) st)
        exact bind_congr fun r => ih r st
      · change (simPrim pq >>= fun ans =>
            foldSub simPrim stepGame K_halt (mx ⟨ans.1, _⟩ >>= t₂) st) =
          (simPrim pq >>= fun ans =>
            foldSub simPrim stepGame
              (fun x st' => foldSub simPrim stepGame K_halt (t₂ x) st') (mx ⟨ans.1, _⟩) st)
        exact bind_congr fun ans => ih _ st
      · change stepGame gq st (fun ans st' =>
            foldSub simPrim stepGame K_halt (mx ⟨ans.1, _⟩ >>= t₂) st') =
          stepGame gq st (fun ans st' =>
            foldSub simPrim stepGame
              (fun x st'' => foldSub simPrim stepGame K_halt (t₂ x) st'') (mx ⟨ans.1, _⟩) st')
        exact congrArg (stepGame gq st) (funext fun ans => funext fun st' => ih _ st')

end FoldQBCoupling

/-! ## §2. `r_A`-Unbounded `compileAdvUnit` Description-Bit Bound (`K ≤ 198`) -/

section AdvBitsBound

theorem natFieldBits_add_2198_le (x : ℕ) :
    natFieldBits (2198 + x) ≤ 24 + natFieldBits x := by
  rcases x with _ | x'
  · rw [Nat.add_zero]; have := natFieldBits_pos_two 0
    have := natFieldBits_le_of_lt_pow (by decide : (2198 : ℕ) < 2 ^ 12); omega
  · by_cases hab : 2198 ≤ x' + 1
    · have := natToBits_length_mono (show 2198 + (x' + 1) ≤ 2 * x' + 1 + 1 by omega)
      have htb : (natToBits (2 * x' + 1 + 1)).length = 1 + (natToBits (x' + 1)).length := by
        simp [natToBits, show (2 * x' + 1 + 1) / 2 = x' + 1 by omega]; omega
      unfold natFieldBits; omega
    · have := natFieldBits_le_of_lt_pow (show 2198 + (x' + 1) < 2 ^ 13 by omega)
      have : 4 ≤ natFieldBits (x' + 1) := by unfold natFieldBits natToBits; simp
      omega

/-- **`r_A`-unbounded `compileAdvUnit` instruction-bit bound (`K = 198`):**
holds for **arbitrary** `r_A` whenever `advBasePC + len ≤ 2 ^ 198` (covering `Fits 192 D_A`). -/
theorem compileAdvUnit_instrSum_le_chain {r_A : ℕ}
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEnd : advBasePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤ 2 ^ 198)
    (hQH : qHandlerPC < 2 ^ 198) (hHH : hHandlerPC < 2 ^ 198) (hFault : faultPC < 2 ^ 198) :
    ((compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + 456 :=
  compileAdvUnit_instrSum_le_gen (fA (r_R := rChain) (r_A := r_A))
    regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    advBasePC qHandlerPC hHandlerPC faultPC 198 p_A le_rfl
    (by simp [regAPtr, regALen, regAOut, regRetIdx, regTmp1, regSrcB, sysReg])
    (fun j => (natFieldBits_add_2198_le j.val).trans (by omega)) hEnd hQH hHH hFault

theorem length_le_ramInstrBits_sum {r : ℕ} :
    ∀ (xs : List (RAMInstr r)),
      6 * xs.length + 11 * (advQuerySitesAux 0 xs).length + 3 * (advHaltSitesAux 0 xs).length ≤
        3 * (xs.map ramInstrBits).sum := by
  suffices ∀ (pc : ℕ) (xs : List (RAMInstr r)),
      6 * xs.length + 11 * (advQuerySitesAux pc xs).length + 3 * (advHaltSitesAux pc xs).length ≤
        3 * (xs.map ramInstrBits).sum from this 0
  intro pc xs; induction xs generalizing pc with
  | nil => simp [advQuerySitesAux, advHaltSitesAux]
  | cons instr rest ih =>
      have := ih (pc + 1); have := ramInstrBits_ge_six instr
      cases instr with
      | query p l o n =>
          have := natFieldBits_pos_two p.val; have := natFieldBits_pos_two l.val
          have := natFieldBits_pos_two o.val; have := natFieldBits_pos_two n.val
          simp only [List.length_cons, advQuerySitesAux, advHaltSitesAux, List.map_cons,
            List.sum_cons, ramInstrBits] at *; omega
      | halt p l =>
          have := natFieldBits_pos_two p.val; have := natFieldBits_pos_two l.val
          simp only [List.length_cons, advQuerySitesAux, advHaltSitesAux, List.map_cons,
            List.sum_cons, ramInstrBits] at *; omega
      | _ => simp only [List.length_cons, advQuerySitesAux, advHaltSitesAux, List.map_cons,
              List.sum_cons] at *; omega

end AdvBitsBound

/-! ## §3. `AmbEnv`, `IsSavedBelow`/`IsSavedMemBelow`, `StageInMode`, & `PassAIn` -/

section StageEnvAndGadgets

/-- Ambient primitive environment unifying L2 (`Prim_amb = Prim`) and L3/Main
(`Prim_amb = Base + Prim`, while transducer phases execute over `Prim + W_out`). -/
structure AmbEnv {ιP ιA ιOut : Type}
    (Prim : OracleSpec ιP) (bPrim : Prim.Domain → ℕ)
    (Prim_amb : OracleSpec ιA) (bAmb : Prim_amb.Domain → ℕ)
    (spec_out : OracleSpec ιOut) (ansOut : spec_out.Domain → ℕ)
    (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)] where
  PE : PrimEnv Prim bPrim spec_out ansOut mode clsP
  hPE_QB : PrimEnvQB PE
  simAmb : (pa : Prim_amb.Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : Prim_amb.Range pa // ShortAnsAt Prim_amb bAmb pa a }
  hSimAmbQB : ∀ {β : Type} (pa : Prim_amb.Domain)
    (K : { a : Prim_amb.Range pa // ShortAnsAt Prim_amb bAmb pa a } →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap0 cap1 : ℕ),
    IsQueryBoundP (simAmb pa >>= K) (fun q => liftPred (clsP 0) q = true) cap0 →
    IsQueryBoundP (simAmb pa >>= K) (fun q => liftPred (clsP 1) q = true) cap1 →
    0 < cap0 ∧
      ∀ a, IsQueryBoundP (K a) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
           IsQueryBoundP (K a) (fun q => liftPred (clsP 1) q = true) cap1
  liftComp : ∀ {ιW α : Type} (W : OracleSpec ιW),
    OracleComp (unifSpec + (Prim + W)) α → OracleComp (unifSpec + (Prim_amb + W)) α
  foldSub_liftComp : ∀ {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α σ β : Type}
    (stepW : (wq : W.Domain) → σ →
      (({ a : W.Range wq // ShortAnsAt W ansW wq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (Prim + W)) α) (st : σ),
    foldSub simAmb stepW K_halt
      (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (liftComp W X)) st =
    foldSub PE.simPrim stepW K_halt
      (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X) st
  allGameQueriesShortAt_liftComp : ∀ {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {n_W : ℕ} {α : Type}
    {X : OracleComp (unifSpec + (Prim + W)) α},
    AllGameQueriesShortAt Prim W bPrim ansW n_W X →
    AllGameQueriesShortAt Prim_amb W bAmb ansW n_W (liftComp W X)

/-- L2 `Adv` ambient environment (`Prim_amb = Prim`, `spec_out = Prim + W_leaf`). -/
@[expose] def ambEnv_l2Adv {ιP ιW : Type} (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnv Prim bPrim Prim bPrim (Prim + W_leaf) (ansBudgetSum bPrim bChal)
      .twoSum clsPredTwoSum where
  PE := primEnv_l2Adv Prim W_leaf bPrim bChal
  hPE_QB := primEnvQB_l2Adv Prim W_leaf bPrim bChal
  simAmb := (primEnv_l2Adv Prim W_leaf bPrim bChal).simPrim
  hSimAmbQB := (primEnvQB_l2Adv Prim W_leaf bPrim bChal).hSimQB
  liftComp _ X := X
  foldSub_liftComp _ _ _ _ := rfl
  allGameQueriesShortAt_liftComp h := h

/-- L2 `Coin` ambient environment (`Prim_amb = Prim`, `spec_out = Prim`). -/
@[expose] def ambEnv_l2Coin {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    AmbEnv Prim bPrim Prim bPrim Prim bPrim .one clsPredOne where
  PE := primEnv_l2Coin Prim bPrim
  hPE_QB := primEnvQB_l2Coin Prim bPrim
  simAmb := (primEnv_l2Coin Prim bPrim).simPrim
  hSimAmbQB := (primEnvQB_l2Coin Prim bPrim).hSimQB
  liftComp _ X := X
  foldSub_liftComp _ _ _ _ := rfl
  allGameQueriesShortAt_liftComp h := h

theorem allGameQueriesShortAt_liftPrimInrAdv {ιB ιP ιW : Type}
    (Base : OracleSpec ιB) (Prim : OracleSpec ιP) (W : OracleSpec ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    {ansW : W.Domain → ℕ} {n_W : ℕ} {α : Type}
    {X : OracleComp (unifSpec + (Prim + W)) α}
    (h : AllGameQueriesShortAt Prim W bPrim ansW n_W X) :
    AllGameQueriesShortAt (Base + Prim) W (ansBudgetSum bBase bPrim) ansW n_W
      (simulateQ (liftPrimInrAdv Base Prim W) X) := by
  induction X with
  | pure _ => trivial
  | queryBind q mx ih =>
      rcases q with u | (pq | wq)
      · change AllGameQueriesShortAt (Base + Prim) W (ansBudgetSum bBase bPrim) ansW n_W
          (OracleComp.queryBind (.inl u) fun r => simulateQ (liftPrimInrAdv Base Prim W) (mx r))
        exact fun r => ih r (h r)
      · change AllGameQueriesShortAt (Base + Prim) W (ansBudgetSum bBase bPrim) ansW n_W
          (OracleComp.queryBind (.inr (.inl (.inr pq))) fun a =>
            simulateQ (liftPrimInrAdv Base Prim W) (mx a))
        exact fun a ha => ih a (h a ((shortAnsAt_sum_inr_iff bBase bPrim pq a).1 ha))
      · change AllGameQueriesShortAt (Base + Prim) W (ansBudgetSum bBase bPrim) ansW n_W
          (OracleComp.queryBind (.inr (.inr wq)) fun a =>
            simulateQ (liftPrimInrAdv Base Prim W) (mx a))
        exact ⟨h.1, fun a ha => ih a (h.2 a ha)⟩

theorem foldSub_liftPrimInrAdv_gen {ιB ιP ιW ιOut : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {W : OracleSpec ιW} {spec_out : OracleSpec ιOut}
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bBase : Base.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {ansW : W.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {α σ β : Type}
    (simAmb : (pq : (Base + Prim).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (Base + Prim).Range pq // ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) pq a })
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (hSim : ∀ pq (k : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (simAmb (.inr pq) >>= fun a => k ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).1 a.2⟩) =
        (simPrim pq >>= k))
    (stepW : (gq : W.Domain) → σ →
      (({ a : W.Range gq // ShortAnsAt W ansW gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (Prim + W)) α) (st : σ) :
    foldSub simAmb stepW K_halt
        (simulateQ (restrictAnsAt (spec := (Base + Prim) + W)
          (ansBudgetSum (ansBudgetSum bBase bPrim) ansW))
          (simulateQ (liftPrimInrAdv Base Prim W) X)) st =
      foldSub simPrim stepW K_halt
        (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X) st := by
  induction X using OracleComp.inductionOn generalizing st with
  | pure x => simp [foldSub]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt, foldSub_bind]
        exact bind_congr fun r => ih r st
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact (hSim pq _).trans (bind_congr fun ans => ih ans.1 st)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, foldSub_bind]
        exact congrArg (stepW wq st) (funext fun ans => funext fun st' => ih ans.1 st')

/-- L3/Main `Adv` ambient environment (`Prim_amb = Base + Prim`, `spec_out = (Base + Prim) + W_leaf`). -/
@[expose] def ambEnv_l3Adv {ιB ιP ιW : Type}
    (Base : OracleSpec ιB) (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim)
      ((Base + Prim) + W_leaf) (ansBudgetSum (ansBudgetSum bBase bPrim) bChal)
      .twoSum clsPredTwoSum where
  PE := primEnv_l3Adv Base Prim W_leaf bBase bPrim bChal
  hPE_QB := primEnvQB_l3Adv Base Prim W_leaf bBase bPrim bChal
  simAmb := (primEnv_l2Adv (Base + Prim) W_leaf (ansBudgetSum bBase bPrim) bChal).simPrim
  hSimAmbQB := (primEnvQB_l2Adv (Base + Prim) W_leaf (ansBudgetSum bBase bPrim) bChal).hSimQB
  liftComp W X := simulateQ (liftPrimInrAdv Base Prim W) X
  foldSub_liftComp stepW K_halt X st :=
    foldSub_liftPrimInrAdv_gen _ _ (fun pq k => by
      dsimp only [primEnv_l2Adv, primEnv_l3Adv]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]) stepW K_halt X st
  allGameQueriesShortAt_liftComp h := allGameQueriesShortAt_liftPrimInrAdv Base Prim _ bBase bPrim h

/-- L3/Main `Coin` ambient environment (`Prim_amb = Base + Prim`, `spec_out = Base + Prim`). -/
@[expose] def ambEnv_l3Coin {ιB ιP : Type}
    (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    AmbEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim)
      (Base + Prim) (ansBudgetSum bBase bPrim) .one clsPredOne where
  PE := primEnv_l3Coin Base Prim bBase bPrim
  hPE_QB := primEnvQB_l3Coin Base Prim bBase bPrim
  simAmb := (primEnv_l2Coin (Base + Prim) (ansBudgetSum bBase bPrim)).simPrim
  hSimAmbQB := (primEnvQB_l2Coin (Base + Prim) (ansBudgetSum bBase bPrim)).hSimQB
  liftComp W X := simulateQ (liftPrimInrAdv Base Prim W) X
  foldSub_liftComp stepW K_halt X st :=
    foldSub_liftPrimInrAdv_gen _ _ (fun pq k => by
      dsimp only [primEnv_l2Coin, primEnv_l3Coin]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]) stepW K_halt X st
  allGameQueriesShortAt_liftComp h := allGameQueriesShortAt_liftPrimInrAdv Base Prim _ bBase bPrim h

/-! ### Slot helpers & `IsSavedBelow` / `IsSavedMemBelow` -/

/-- Outgoing game-query / `aIn` slot for depth `d` (`slot (3 + 3 * d)`, `= sGQSlot j` for `d < 8`). -/
@[expose] def upGQSlot (w slotWords d : ℕ) : ℕ := slotBase w slotWords (3 + 3 * d)

/-- Per-depth scratch / saved raw-query slot (`slot (4 + 3 * d)`, `= sRawQSlot j` for `d < 8`). -/
@[expose] def stageScratchSlot (w slotWords d : ℕ) : ℕ := slotBase w slotWords (4 + 3 * d)

/-- Every register belonging to bank-0 `p_A` (`fA`) or stages `< depth` (`fR 3..15+12*depth` and
`fR 128..128+256*depth-1`) is preserved across all parent handling at depth `≥ depth` and `PrimHub`. -/
@[expose] def IsSavedBelow {r_A : ℕ} (depth : ℕ)
    (rg : Fin (linkRegs rChain r_A)) : Prop :=
  (∃ k : Fin r_A, rg = fA k) ∨
  (∃ i : Fin rChain,
    ((3 ≤ i.val ∧ i.val < 16 + 12 * depth) ∨
     (128 ≤ i.val ∧ i.val < 128 + 256 * depth)) ∧ rg = fR i)

theorem isSavedBelow_mono {r_A d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedBelow d₁ rg) : IsSavedBelow d₂ rg := by
  rcases h with ⟨k, rfl⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨i, Or.inl ⟨h1, by omega⟩, rfl⟩
  · exact Or.inr ⟨i, Or.inr ⟨h1, by omega⟩, rfl⟩

theorem isHubSavedReg_of_isSavedBelow {r_A depth : ℕ} (primCls : Fin 4)
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedBelow depth rg) :
    IsHubSavedReg hrChain primCls rg := by
  rcases h with ⟨k, rfl⟩ | ⟨i, hi, rfl⟩
  · exact isHubSavedReg_fA hrChain primCls k
  · exact isHubSavedReg_fR hrChain primCls i (by omega) (by omega)

theorem isSavedBelow_ne_sys {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (h : IsSavedBelow depth rg) {k : ℕ} (hk : k < 22) : rg ≠ sysReg k hk := by
  rcases h with ⟨j, rfl⟩ | ⟨i, _, rfl⟩
  · exact (sysReg_ne_fA k hk j).symm
  · exact (sysReg_ne_fR k hk i).symm

theorem isSavedBelow_ne_cap {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (h : IsSavedBelow depth rg) (cls : Fin 4) : rg ≠ capReg cls := by
  rcases h with ⟨j, rfl⟩ | ⟨i, _, rfl⟩
  · exact (capReg_ne_fA cls j).symm
  · exact (capReg_ne_fR cls i).symm

theorem isSavedBelow_ne_high_fR {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (h : IsSavedBelow depth rg) (m : Fin rChain)
    (hm_lo : 16 + 12 * depth ≤ m.val) (hm_hi : m.val < 128) : rg ≠ fR m := by
  rcases h with ⟨j, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (fR_ne_fA m j).symm
  · intro hEq; have := congrArg Fin.val (fR_injective hEq); rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem isSavedBelow_ne_embStage {r_A depth : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (h : IsSavedBelow depth rg) (j : Fin 8) (hj : depth ≤ j.val)
    {r₀ : ℕ} (hr₀ : r₀ ≤ 256) (idx : Fin r₀) : rg ≠ fR (embStage j hr₀ idx) := by
  rcases h with ⟨k, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (fR_ne_fA _ k).symm
  · intro hEq; have : i.val = 128 + 256 * j.val + idx.val := congrArg Fin.val (fR_injective hEq)
    have := j.isLt; rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Memory preserved across all parent activity at depth `≥ depth` and `PrimHub`:
banks `0 .. 4 + depth - 1` and Bank-`14` slots `< 3 + 3 * depth`. -/
@[expose] def IsSavedMemBelow (w slotWords depth a : ℕ) : Prop :=
  a < (4 + depth) * bankSz w ∨
  (slotBase w slotWords 0 ≤ a ∧ a < slotBase w slotWords (3 + 3 * depth))

theorem isSavedMemBelow_mono {w slotWords d₁ d₂ a : ℕ} (hle : d₁ ≤ d₂)
    (h : IsSavedMemBelow w slotWords d₁ a) : IsSavedMemBelow w slotWords d₂ a := by
  rcases h with h1 | ⟨h1, h2⟩
  · have := Nat.mul_le_mul_right (bankSz w) (show 4 + d₁ ≤ 4 + d₂ by omega)
    exact Or.inl (by omega)
  · have := Nat.mul_le_mul_right slotWords (show 3 + 3 * d₁ ≤ 3 + 3 * d₂ by omega)
    exact Or.inr ⟨h1, by unfold slotBase at h2 ⊢; omega⟩

theorem isSavedMemBelow_not_hub {w slotWords depth a : ℕ}
    (hd : depth ≤ 8) (h : IsSavedMemBelow w slotWords depth a) :
    a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
  unfold hubBuf1Addr hubBuf2Addr
  rcases h with h1 | ⟨h1, _⟩
  · have := Nat.mul_le_mul_right (bankSz w) (show 4 + depth ≤ 12 by omega); exact Or.inl (by omega)
  · unfold slotBase at h1; exact Or.inr (by omega)

theorem isSavedMemBelow_not_stageBank {w slotWords depth a : ℕ} (j : Fin 8)
    (hj : depth ≤ j.val) (h : IsSavedMemBelow w slotWords depth a) :
    a < stageBank w j ∨ stageBank w j + bankSz w ≤ a := by
  have := j.isLt; have := stageBank_end (w := w) j; unfold stageBank at *
  rcases h with h1 | ⟨h1, _⟩
  · have := Nat.mul_le_mul_right (bankSz w) (show 4 + depth ≤ 4 + j.val by omega); exact Or.inl (by omega)
  · unfold slotBase at h1; exact Or.inr (by omega)

theorem isSavedMemBelow_not_highSlot {w slotWords depth a : ℕ} (hd : depth ≤ 8)
    (h : IsSavedMemBelow w slotWords depth a) :
    a < slotBase w slotWords (3 + 3 * depth) := by
  rcases h with h1 | ⟨_, h2⟩
  · have := Nat.mul_le_mul_right (bankSz w) (show 4 + depth ≤ 14 by omega); unfold slotBase; omega
  · exact h2

/-! ### `StageInMode`: unified static / context / dynamic-slot stage input loader -/

/-- Unified stage input-loading mode into `bankBase`:
* `constBits bs`: writes constant `bs.length :: packBits w bs` directly into `bankBase`.
* `ctxPlusConst ctxLen tailBits`: concatenates `ctxLen` bits from `ctxSlotAddr w slotWords` with
  constant `tailBits` (via `stageScratchSlot w slotWords depth`).
* `ctxPlusSlot ctxLen slotAddr slotLen`: concatenates `ctxLen` bits from `ctxSlotAddr w slotWords`
  with `slotLen` bits from `slotAddr` (`ctxLen = 0` gives pure slot load). -/
inductive StageInMode : Type where
  | constBits (bs : List Bool)
  | ctxPlusConst (ctxLen : ℕ) (tailBits : List Bool)
  | ctxPlusSlot (ctxLen slotAddr slotLen : ℕ)

@[expose] def stageInCode {r_A : ℕ} (w slotWords depth bankBase basePC : ℕ) :
    StageInMode → RAMProgram (linkRegs rChain r_A)
  | .constBits bs =>
      [.const regBank bankBase] ++
        writeConstWordsCode regTmp1 regTmp2 bankBase (bs.length :: packBits w bs)
  | .ctxPlusConst ctxLen tailBits =>
      let sc := stageScratchSlot w slotWords depth
      let ws := packBits w tailBits
      writeConstWordsCode regTmp1 regTmp2 sc ws ++
        [ .const regBank bankBase,
          .const regOutPtr sc,
          .const regOutLen tailBits.length ] ++
        ramLoadCtxCode (ctxSlotAddr w slotWords) ctxLen (basePC + 3 * ws.length + 3)
  | .ctxPlusSlot ctxLen slotAddr slotLen =>
      [ .const regBank bankBase,
        .const regOutPtr slotAddr,
        .const regOutLen slotLen ] ++
        ramLoadCtxCode (ctxSlotAddr w slotWords) ctxLen (basePC + 3)

@[expose] def stageInStepBound (w : ℕ) : StageInMode → ℕ
  | .constBits bs => 3 * (packBits w bs).length + 4
  | .ctxPlusConst ctxLen tailBits =>
      3 * (packBits w tailBits).length + 21 * (ctxLen + tailBits.length) + 13
  | .ctxPlusSlot ctxLen _ slotLen =>
      21 * (ctxLen + slotLen) + 13

theorem stageInCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords depth bankBase basePC : ℕ) (m : StageInMode)
    (hIn : ∀ t, basePC ≤ t →
      t ≤ basePC + (stageInCode (r_A := r_A) w slotWords depth bankBase basePC m).length →
      tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (stageInCode w slotWords depth bankBase basePC m) := by
  have p3 : isProtectedCapReg (regBank (r_R := rChain) (r_A := r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p15 : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false := rfl
  cases m with
  | constBits bs =>
      exact progAllowed_append (by simp [ProgAllowed, InstrAllowed, p3])
        (writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl bankBase _)
  | ctxPlusConst ctxLen tailBits =>
      refine progAllowed_append (progAllowed_append
        (writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl _ _)
        (by simp [ProgAllowed, InstrAllowed, p3, p14, p15]))
        (ramLoadCtxCode_progAllowed _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl fun t _ _ =>
          hIn t (by omega) (by simp only [stageInCode, List.length_append,
            writeConstWordsCode_length, ramLoadCtxCode_length, List.length_cons, List.length_nil]; omega))
  | ctxPlusSlot ctxLen slotAddr slotLen =>
      exact progAllowed_append (by simp [ProgAllowed, InstrAllowed, p3, p14, p15])
        (ramLoadCtxCode_progAllowed _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl fun t _ _ =>
          hIn t (by omega) (by simp only [stageInCode, List.length_append, ramLoadCtxCode_length,
            List.length_cons, List.length_nil]; omega))

theorem stageInCode_progSmallC {r_A w slotWords depth bankBase basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (m : StageInMode)
    (hBank : bankBase + bankSz w < immCapC)
    (hPC : basePC + (stageInCode (r_A := r_A) w slotWords depth bankBase basePC m).length + 10 <
      immCapC)
    (hModeOK : match m with
      | .constBits bs => bs.length < immCapC ∧ (packBits w bs).length < bankSz w
      | .ctxPlusConst ctxLen tailBits =>
          ctxLen < immCapC ∧ tailBits.length < immCapC ∧
            (packBits w tailBits).length ≤ slotWords
      | .ctxPlusSlot ctxLen slotAddr slotLen =>
          ctxLen < immCapC ∧ slotAddr < immCapC ∧ slotLen < immCapC) :
    ProgSmallC (stageInCode (r_A := r_A) w slotWords depth bankBase basePC m) := by
  have hPow192 : 2 ^ w ≤ immCapC :=
    Nat.pow_le_pow_right (by decide) (le_trans G_geom.hw_hi (by decide))
  have hCtx : ctxSlotAddr w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hb : bankBase < immCapC := by omega
  cases m with
  | constBits bs =>
      obtain ⟨hBL, hPBL⟩ := hModeOK
      refine progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hb])
        (writeConstWordsCode_progSmallC regTmp1 regTmp2 (regSmall_sys _) (regSmall_sys _)
          bankBase (bs.length :: packBits w bs) (by simp; omega) fun v hv =>
            (List.mem_cons.1 hv).elim (fun h => h ▸ hBL) (fun h => Nat.lt_of_lt_of_le (packBits_mem_lt bs h) hPow192))
  | ctxPlusConst ctxLen tailBits =>
      obtain ⟨hCL, hTL, hPTL⟩ := hModeOK
      have hSc1 : slotBase w slotWords (4 + 3 * depth + 1) < immCapC := G_geom.slot_lt_immCap (by omega)
      have hScEnd : stageScratchSlot w slotWords depth + (packBits w tailBits).length < immCapC := by
        unfold stageScratchSlot slotBase at hSc1 ⊢; rw [Nat.add_mul, Nat.one_mul] at hSc1; omega
      simp only [stageInCode, List.length_append, writeConstWordsCode_length,
        ramLoadCtxCode_length, List.length_cons, List.length_nil] at hPC
      exact progSmallC_append (progSmallC_append
        (writeConstWordsCode_progSmallC regTmp1 regTmp2 (regSmall_sys _) (regSmall_sys _)
          _ _ hScEnd fun _ hv => Nat.lt_of_lt_of_le (packBits_mem_lt tailBits hv) hPow192)
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hb, show stageScratchSlot w slotWords depth < immCapC by omega, hTL]))
        (ramLoadCtxCode_progSmallC hCtx hCL (by omega))
  | ctxPlusSlot ctxLen slotAddr slotLen =>
      obtain ⟨hCL, hSA, hSL⟩ := hModeOK
      simp only [stageInCode, List.length_append, ramLoadCtxCode_length, List.length_cons, List.length_nil] at hPC
      exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hb, hSA, hSL])
        (ramLoadCtxCode_progSmallC hCtx hCL (by omega))

/-- Semantic bit-vector computed by `StageInMode` on memory `mem`. -/
@[expose] def stageInBits (w slotWords : ℕ) (mem : ℕ → ℕ) : StageInMode → List Bool
  | .constBits bs => bs
  | .ctxPlusConst ctxLen tailBits =>
      unpackWords w mem (ctxSlotAddr w slotWords) ctxLen ++ tailBits
  | .ctxPlusSlot ctxLen slotAddr slotLen =>
      unpackWords w mem (ctxSlotAddr w slotWords) ctxLen ++ unpackWords w mem slotAddr slotLen

/-- Word-fit preconditions for `StageInMode`. -/
@[expose] def StageInFits (w slotWords depth : ℕ) : StageInMode → Prop
  | .constBits bs =>
      Fits w bs.length ∧ 1 + (packBits w bs).length ≤ bankSz w
  | .ctxPlusConst ctxLen tailBits =>
      Fits w (ctxLen + tailBits.length) ∧
      wordsFor w ctxLen ≤ slotWords ∧
      wordsFor w tailBits.length ≤ slotWords ∧
      1 + wordsFor w (ctxLen + tailBits.length) ≤ bankSz w ∧
      depth ≤ 8
  | .ctxPlusSlot ctxLen slotAddr slotLen =>
      Fits w (ctxLen + slotLen) ∧
      wordsFor w ctxLen ≤ slotWords ∧
      12 * bankSz w ≤ slotAddr ∧
      slotAddr + wordsFor w slotLen ≤ 15 * bankSz w ∧
      1 + wordsFor w (ctxLen + slotLen) ≤ bankSz w

private theorem stageIn_ctxTail_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC ctxLen srcPtr srcLen : ℕ} (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC
      ([.const regBank (stageBank w j), .const regOutPtr srcPtr, .const regOutLen srcLen] ++
        ramLoadCtxCode (ctxSlotAddr w slotWords) ctxLen (basePC + 3)))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCapsFit : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls)))
    (hFTot : Fits w (ctxLen + srcLen))
    (hWCtx : wordsFor w ctxLen ≤ slotWords)
    (hSrcGe : 12 * bankSz w ≤ srcPtr)
    (hSrcEnd : srcPtr + wordsFor w srcLen ≤ 15 * bankSz w)
    (hWBank : 1 + wordsFor w (ctxLen + srcLen) ≤ bankSz w)
    (hTime : c.time + (21 * (ctxLen + srcLen) + 13) ≤ maxTime) :
    let bankBase := stageBank w j
    let inBits := unpackWords w c.data.mem (ctxSlotAddr w slotWords) ctxLen ++
      unpackWords w c.data.mem srcPtr srcLen
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 53 ∧
      c'.data.regs regBank = bankBase ∧
      c'.data.mem = writeWords c.data.mem bankBase (inBits.length :: packBits w inBits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (ctxLen + srcLen) + 13) ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
          regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro bankBase inBits
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hPosB := bankSz_pos w
  have hBankEnd := stageBank_end (w := w) j
  have hCtxGe := slotBase_ge w slotWords 1; have hCtxEnd := slotBase_end G_geom (s := 1) (by decide)
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.const regBank bankBase, .const regOutPtr srcPtr, .const regOutLen srcLen]
  let c₃ : RAMCfg (linkRegs rChain r_A) :=
    ⟨basePC + 3, ⟨(straightData pre c.data).regs, c.data.mem⟩, c.time + 3, c.queries, c.touched⟩
  have hsPre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ :=
    ramExec_straight_noMem hP0 hpc rfl
      ⟨stageBank_fits G_geom j, by unfold Fits; omega, by unfold Fits at hFTot ⊢; omega, trivial⟩
      (by dsimp [pre]; omega)
  have hFr3 : ∀ rg, rg ∉ ([regBank, regOutPtr, regOutLen] : List _) → c₃.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre c.data rg (by simpa [pre, straightWrittenRegs] using hrg)
  have hB3 : c₃.data.regs regBank = bankBase := by dsimp [c₃, pre]; chain_upd
  have hOP3 : c₃.data.regs regOutPtr = srcPtr := by dsimp [c₃, pre]; chain_upd
  have hOL3 : c₃.data.regs regOutLen = srcLen := by dsimp [c₃, pre]; chain_upd
  obtain ⟨c', hs1, hpc', hmem', hq', htc', ht', hfr'⟩ :=
    ramLoadCtxCode_exec (spec := spec) (maxTime := maxTime) hw0 (by simpa [c₃, ctxSlotAddr] using hP1) c₃ rfl
      ((hFr3 _ (by chain_not_mem)).trans hZ) ((hFr3 _ (by chain_not_mem)).trans hO)
      ((hFr3 _ (by chain_not_mem)).trans hW)
      (slotBase_fits G_geom (s := 1) (by decide)) (by unfold Fits at hFTot ⊢; omega)
      (slotBase_add_fits G_geom (s := 1) (by decide) hWCtx) (by rw [hOL3]; unfold Fits at hFTot ⊢; omega)
      (by rw [hOP3, hOL3]; unfold Fits; omega) (by rw [hOL3]; exact hFTot)
      (by rw [hB3, hOL3, Nat.add_assoc]; exact stageBank_add_fits G_geom j hWBank)
      (Or.inr (by rw [hB3]; dsimp [ctxSlotAddr, bankBase] at hBankEnd hCtxGe ⊢; omega))
      (Or.inr (by rw [hB3, hOP3, hOL3]; dsimp [bankBase] at hBankEnd ⊢; omega))
      (by rw [hOL3]; dsimp [c₃]; omega)
  rw [hB3, hOP3, hOL3] at hmem'
  have hLenIn : (unpackWords w c.data.mem (slotBase w slotWords 1) ctxLen ++
      unpackWords w c.data.mem srcPtr srcLen).length = ctxLen + srcLen := by simp [unpackWords_length hw0]
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nB, nOP, nOL, nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3⟩
    exact (hfr' rg (by simp [nSt, nAL, nAO, nSB, nCu, nT1, nT2, nT3])).trans (hFr3 rg (by simp [nB, nOP, nOL]))
  have hG' : GlobalStateInv w c' :=
    ⟨(hFrAll _ (by chain_not_mem)).trans hZ, (hFrAll _ (by chain_not_mem)).trans hO,
     (hFrAll _ (by chain_not_mem)).trans hW,
     by rw [hmem']; exact memFits_writeWords_len_packBits hMemFits (by rw [hLenIn]; exact hFTot),
     fun a ha => by
       have ha' := htc' ha; rw [hB3, hOP3, hOL3] at ha'
       simp only [c₃, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
       rcases ha' with (((rfl | ha0) | _) | _) | hI3
       · dsimp only [bankBase]; omega
       · exact hTouched a ha0
       · omega
       · omega
       · dsimp only [bankBase] at hI3; omega,
     fun cls => by rw [hFrAll (capReg cls) (by chain_not_mem)]; exact hCapsFit cls⟩
  exact ⟨c', hsPre.trans hs1, hG', by omega, (hfr' regBank (by chain_not_mem)).trans hB3,
    hmem', hq', by rw [hOL3] at ht'; dsimp [c₃] at ht'; omega, hFrAll⟩

theorem stageInCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords depth maxTime basePC : ℕ} (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)} (m : StageInMode)
    (G_geom : BankGeom w slotWords)
    (hFitsM : StageInFits w slotWords depth m)
    (hProg : ProgAt p basePC (stageInCode w slotWords depth (stageBank w j) basePC m))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (hTime : c.time + stageInStepBound w m ≤ maxTime) :
    let bankBase := stageBank w j
    let inBits := stageInBits w slotWords c.data.mem m
    let codeLen := (stageInCode (r_A := r_A) w slotWords depth bankBase basePC m).length
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + codeLen ∧
      c'.data.regs regBank = bankBase ∧
      Fits w inBits.length ∧
      Fits w ((packBits w inBits).length + 1) ∧
      (∀ u < bankSz w,
        c'.data.mem (bankBase + u) =
          (writeWords (fun k => c.data.mem (bankBase + k)) 0
            (inBits.length :: packBits w inBits)) u) ∧
      (∀ addr,
        (addr < bankBase ∨ bankBase + bankSz w ≤ addr) →
        (addr < stageScratchSlot w slotWords depth ∨
          stageScratchSlot w slotWords depth + slotWords ≤ addr) →
        c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + stageInStepBound w m ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regBank, regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
          regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hPosB := bankSz_pos w
  let bankBase := stageBank w j
  have hBankEnd := stageBank_end (w := w) j
  cases m with
  | constBits bs =>
      obtain ⟨hFB, hWB⟩ := hFitsM
      dsimp only [stageInCode, stageInBits, stageInStepBound] at hProg hTime ⊢
      obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
      let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regBank bankBase) (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp))
          (stageBank_fits G_geom j) (by omega)
      let ws := bs.length :: packBits w bs
      obtain ⟨c', hs1, hpc', hmem', hq', htc', ht', hfr'⟩ :=
        writeConstWordsCode_exec (spec := spec) (maxTime := maxTime) regTmp1 regTmp2 (by chain_ne)
          ws bankBase (basePC + 1) c₁ hP1
          (fun v hv => by rcases List.mem_cons.1 hv with rfl | hv; exact hFB; exact packBits_mem_lt bs hv)
          (stageBank_add_fits G_geom j (by simp only [ws, List.length_cons]; omega))
          rfl (by dsimp [c₁, ws]; omega)
      have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regBank, regTmp1, regTmp2] : List _) → c'.data.regs rg = c.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hfr' rg hrg.2.1 hrg.2.2).trans (by simp [c₁, RAMData.set, Function.update_of_ne hrg.1])
      have hBankEq := writeWords_stageBank_eq (w := w) j (m0 := c.data.mem) (m := c.data.mem) (ws := ws)
        (fun _ _ => rfl) (by simp only [ws, List.length_cons]; omega)
      have hG' := globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem)
        (by chain_not_mem) (fun cls => by chain_not_mem)
        (by rw [hmem']; exact memFits_writeWords_len_packBits hGInv.hMemFits hFB)
        (fun a ha => by
          rcases Finset.mem_union.1 (htc' ha) with ha0 | haI
          · exact hGInv.hTouched a ha0
          · simp only [Finset.mem_Ico, ws, List.length_cons] at haI
            dsimp only [bankBase] at haI; omega)
      refine ⟨c', hs0.trans hs1, hG',
        by simp only [List.length_append, List.length_cons, List.length_nil, writeConstWordsCode_length, ws] at hpc' ⊢; omega,
        (hfr' regBank (by chain_ne) (by chain_ne)).trans (by dsimp [c₁, RAMData.set]; rw [Function.update_self]),
        hFB, by rw [packBits_length hw0] at hWB ⊢; unfold Fits; omega,
        fun u hu => by rw [hmem']; exact hBankEq.1 u hu,
        fun addr hA _ => by rw [hmem']; exact hBankEq.2 addr hA,
        hq', by dsimp [c₁, ws] at ht'; omega,
        fun rg hrg => hFrAll rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨hrg.1, hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1⟩)⟩
  | ctxPlusConst ctxLen tailBits =>
      obtain ⟨hFTot, hWCtx, hWTail, hWBank, hd8⟩ := hFitsM
      dsimp only [stageInCode, stageInBits, stageInStepBound] at hProg hTime ⊢
      let sc := stageScratchSlot w slotWords depth
      let wsT := packBits w tailBits
      have hScGe := slotBase_ge w slotWords (4 + 3 * depth)
      have hScEnd := slotBase_end G_geom (s := 4 + 3 * depth) (by omega)
      have hWsTLen : wsT.length ≤ slotWords := by dsimp [wsT]; rw [packBits_length hw0]; exact hWTail
      obtain ⟨hP0, hP12⟩ := ProgAt.split_append (by simpa [List.append_assoc] using hProg :
        ProgAt p basePC (writeConstWordsCode regTmp1 regTmp2 sc wsT ++
          ([.const regBank bankBase, .const regOutPtr sc, .const regOutLen tailBits.length] ++
            ramLoadCtxCode (ctxSlotAddr w slotWords) ctxLen (basePC + 3 * wsT.length + 3))))
      obtain ⟨c₁, hs0, hpc₁, hmem₁, hq₁, htc₁, ht₁, hfr₁⟩ :=
        writeConstWordsCode_exec (spec := spec) (maxTime := maxTime) regTmp1 regTmp2 (by chain_ne)
          wsT sc basePC c hP0 (fun _ hv => packBits_mem_lt tailBits hv)
          (slotBase_add_fits G_geom (s := 4 + 3 * depth) (by omega) hWsTLen) hpc (by dsimp [wsT]; omega)
      obtain ⟨c', hsTail, hG', hpc', hB', hmem', hq', ht', hFrT⟩ :=
        stageIn_ctxTail_exec (spec := spec) (maxTime := maxTime) j G_geom
          (by simpa [writeConstWordsCode_length] using hP12) c₁ (by simpa [wsT] using hpc₁)
          ((hfr₁ regZero (by chain_ne) (by chain_ne)).trans hGInv.hZero)
          ((hfr₁ regOne (by chain_ne) (by chain_ne)).trans hGInv.hOne)
          ((hfr₁ regW (by chain_ne) (by chain_ne)).trans hGInv.hW)
          (by rw [hmem₁]; exact memFits_writeWords_packBits hGInv.hMemFits)
          (fun a ha => by
            rcases Finset.mem_union.1 (htc₁ ha) with ha0 | hI
            · exact hGInv.hTouched a ha0
            · simp only [Finset.mem_Ico] at hI; dsimp only [sc, stageScratchSlot] at hI
              rw [packBits_length hw0] at hI; omega)
          (fun cls => by rw [hfr₁ (capReg cls) (by chain_ne) (by chain_ne)]; exact hGInv.hCapsFit cls)
          hFTot hWCtx (by dsimp only [sc, stageScratchSlot]; omega) (by dsimp [sc, stageScratchSlot]; omega) hWBank (by dsimp [wsT] at ht₁; omega)
      have hCtxDisj := slotBase_disj (w := w) (slotWords := slotWords) (s₁ := 1) (s₂ := 4 + 3 * depth) (by omega)
      have hCtxUnp : unpackWords w c₁.data.mem (ctxSlotAddr w slotWords) ctxLen =
          unpackWords w c.data.mem (ctxSlotAddr w slotWords) ctxLen :=
        unpackWords_congr _ _ _ fun k hk => by
          rw [hmem₁, writeWords_out _ _ _ _ (by dsimp [ctxSlotAddr, sc, stageScratchSlot] at hCtxDisj ⊢; omega)]
      have hTailUnp : unpackWords w c₁.data.mem sc tailBits.length = tailBits := by
        rw [hmem₁]; exact unpackWords_writeWords_packBits hw0 c.data.mem sc tailBits
      rw [hCtxUnp, hTailUnp] at hmem'
      let inBits := unpackWords w c.data.mem (ctxSlotAddr w slotWords) ctxLen ++ tailBits
      have hLenIn : inBits.length = ctxLen + tailBits.length := by simp [inBits, unpackWords_length hw0]
      have hPackInLen : (packBits w inBits).length = wordsFor w (ctxLen + tailBits.length) := by
        rw [packBits_length hw0, hLenIn]
      have hBankEq := writeWords_stageBank_eq (w := w) j (m0 := c.data.mem) (m := c₁.data.mem)
        (ws := inBits.length :: packBits w inBits)
        (fun k hk => by rw [hmem₁, writeWords_out _ _ _ _ (by dsimp [bankBase, sc, stageScratchSlot] at hBankEnd hScGe ⊢; omega)])
        (by simp only [List.length_cons, hPackInLen]; omega)
      exact ⟨c', hs0.trans hsTail, hG',
        by simp only [List.length_append, writeConstWordsCode_length, ramLoadCtxCode_length, List.length_cons, List.length_nil] at hpc' ⊢; omega,
        hB', by rw [hLenIn]; exact hFTot, by rw [hPackInLen]; unfold Fits; omega,
        fun u hu => by rw [hmem']; exact hBankEq.1 u hu,
        fun addr hAB hASc => by rw [hmem', hBankEq.2 addr hAB, hmem₁, writeWords_out _ _ _ _ (by dsimp only [wsT, sc] at hASc ⊢; rw [packBits_length hw0]; omega)],
        hq'.trans hq₁, by dsimp [wsT] at ht₁; omega,
        fun rg hrg => (hFrT rg hrg).trans (hfr₁ rg
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hrg.2.2.2.2.2.2.2.2.1)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hrg.2.2.2.2.2.2.2.2.2.1))⟩
  | ctxPlusSlot ctxLen slotAddr slotLen =>
      obtain ⟨hFTot, hWCtx, hSAGe, hSAEnd, hWBank⟩ := hFitsM
      dsimp only [stageInCode, stageInBits, stageInStepBound] at hProg hTime ⊢
      obtain ⟨c', hsTail, hG', hpc', hB', hmem', hq', ht', hFrT⟩ :=
        stageIn_ctxTail_exec (spec := spec) (maxTime := maxTime) j G_geom hProg c hpc
          hGInv.hZero hGInv.hOne hGInv.hW hGInv.hMemFits hGInv.hTouched hGInv.hCapsFit
          hFTot hWCtx hSAGe hSAEnd hWBank hTime
      let inBits := unpackWords w c.data.mem (ctxSlotAddr w slotWords) ctxLen ++
        unpackWords w c.data.mem slotAddr slotLen
      have hLenIn : inBits.length = ctxLen + slotLen := by simp [inBits, unpackWords_length hw0]
      have hPackInLen : (packBits w inBits).length = wordsFor w (ctxLen + slotLen) := by
        rw [packBits_length hw0, hLenIn]
      have hBankEq := writeWords_stageBank_eq (w := w) j (m0 := c.data.mem) (m := c.data.mem)
        (ws := inBits.length :: packBits w inBits) (fun _ _ => rfl)
        (by simp only [List.length_cons, hPackInLen]; omega)
      exact ⟨c', hsTail, hG',
        by simp only [List.length_append, ramLoadCtxCode_length, List.length_cons, List.length_nil] at hpc' ⊢; omega,
        hB', by rw [hLenIn]; exact hFTot, by rw [hPackInLen]; unfold Fits; omega,
        fun u hu => by rw [hmem']; exact hBankEq.1 u hu,
        fun addr hAB _ => by rw [hmem']; exact hBankEq.2 addr hAB,
        hq', ht', hFrT⟩

/-! ### `PassAInMode`: passing `initP`'s `aBits` output into `upGQSlot w slotWords d_sub` -/

/-- Passing `aBits` from a parent stage's `initP` halt into child `sub` (at depth `d_sub`):
* `unitAIn`: `BitCodec.encode a = []` (`0` instructions, `0` steps; `upGQSlot` unpacks `0` bits `= []`).
* `slotAIn aLen`: packs `aLen` bits from `(regAPtr, regALen)` into `upGQSlot w slotWords d_sub`. -/
inductive PassAInMode : Type where
  | unitAIn
  | slotAIn (aLen : ℕ)

@[expose] def PassAInMode.bitLen : PassAInMode → ℕ
  | .unitAIn => 0
  | .slotAIn aLen => aLen

@[expose] def passAInCode {r_A : ℕ}
    (w slotWords d_sub basePC : ℕ) : PassAInMode → RAMProgram (linkRegs rChain r_A)
  | .unitAIn => []
  | .slotAIn _ =>
      let dst := upGQSlot w slotWords d_sub
      [ .const regOutPtr dst,
        .const regSrcB 0 ] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 2)

@[expose] def passAInStepBound : PassAInMode → ℕ
  | .unitAIn => 0
  | .slotAIn aLen => 21 * aLen + 4

theorem passAInCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords d_sub basePC : ℕ) (pa : PassAInMode)
    (hIn : ∀ t, basePC ≤ t →
      t ≤ basePC + (passAInCode (r_A := r_A) w slotWords d_sub basePC pa).length → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (passAInCode w slotWords d_sub basePC pa) := by
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  cases pa with
  | unitAIn => exact progAllowed_nil _ _
  | slotAIn _ =>
      dsimp only [passAInCode]
      refine progAllowed_append (by simp [ProgAllowed, InstrAllowed, p14, p20]) ?_
      exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 2)
        rfl rfl rfl rfl rfl
        (hIn _ (by omega) (by simp [passAInCode]))
        (hIn _ (by omega) (by simp [passAInCode]))
        (hIn _ (by omega) (by simp [passAInCode]))
        (hIn _ (by omega) (by simp [passAInCode]))

theorem passAInCode_progSmallC {r_A w slotWords d_sub basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hd : d_sub ≤ 8) (pa : PassAInMode)
    (hPC : basePC + 30 < immCapC) :
    ProgSmallC (passAInCode (r_A := r_A) w slotWords d_sub basePC pa) := by
  cases pa with
  | unitAIn => simp [ProgSmallC, passAInCode]
  | slotAIn _ =>
      have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
      have hDst : upGQSlot w slotWords d_sub < immCapC := G_geom.slot_lt_immCap (by omega)
      dsimp only [passAInCode, upGQSlot] at hDst ⊢
      exact progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hDst, c0])
        (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 2)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))

theorem passAInCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords d_sub maxTime basePC : ℕ} {aIn : Type} [BitCodec aIn]
    {p : RAMProgram (linkRegs rChain r_A)} (pa : PassAInMode) (a : aIn)
    (G_geom : BankGeom w slotWords) (hd : d_sub ≤ 8)
    (hProg : ProgAt p basePC (passAInCode w slotWords d_sub basePC pa))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (hSrcBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hAOK : match pa with
      | .unitAIn => BitCodec.encode a = []
      | .slotAIn aLen =>
          c.data.regs regALen = aLen ∧
          unpackWords w c.data.mem (c.data.regs regAPtr) aLen = BitCodec.encode a ∧
          Fits w aLen ∧
          wordsFor w aLen ≤ slotWords)
    (hTime : c.time + passAInStepBound pa ≤ maxTime) :
    let codeLen := (passAInCode (r_A := r_A) w slotWords d_sub basePC pa).length
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + codeLen ∧
      unpackWords w c'.data.mem (upGQSlot w slotWords d_sub) pa.bitLen = BitCodec.encode a ∧
      (∀ addr,
        (addr < upGQSlot w slotWords d_sub ∨
          upGQSlot w slotWords d_sub + slotWords ≤ addr) →
        c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + passAInStepBound pa ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hPosB := bankSz_pos w
  cases pa with
  | unitAIn =>
      exact ⟨c, rfl, hGInv, by simpa [passAInCode] using hpc,
        by simp [PassAInMode.bitLen, unpackWords, hAOK],
        fun _ _ => rfl, rfl, by simp [passAInStepBound], fun _ _ => rfl⟩
  | slotAIn aLen =>
      obtain ⟨hALen, hUnp, hFitAL, hWAL⟩ := hAOK
      dsimp only [passAInCode, passAInStepBound, PassAInMode.bitLen] at hProg hTime ⊢
      obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
      let dst := upGQSlot w slotWords d_sub
      have hDstGe := slotBase_ge w slotWords (3 + 3 * d_sub)
      have hDstEnd := slotBase_end G_geom (s := 3 + 3 * d_sub) (by omega)
      let pre : RAMProgram (linkRegs rChain r_A) := [.const regOutPtr dst, .const regSrcB 0]
      let c₂ : RAMCfg (linkRegs rChain r_A) :=
        ⟨basePC + 2, ⟨(straightData pre c.data).regs, c.data.mem⟩, c.time + 2, c.queries, c.touched⟩
      have hsPre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ :=
        ramExec_straight_noMem hP0 hpc rfl
          ⟨slotBase_fits G_geom (s := 3 + 3 * d_sub) (by omega), Nat.two_pow_pos w, trivial⟩ (by dsimp [pre]; omega)
      have hFr2 : ∀ rg, rg ∉ ([regOutPtr, regSrcB] : List _) → c₂.data.regs rg = c.data.regs rg :=
        fun rg hrg => straightData_regs_of_not_mem pre c.data rg (by simpa [pre, straightWrittenRegs] using hrg)
      have hAP2 : c₂.data.regs regAPtr = c.data.regs regAPtr := hFr2 _ (by chain_not_mem)
      have hAL2 : c₂.data.regs regALen = aLen := (hFr2 _ (by chain_not_mem)).trans hALen
      have hOP2 : c₂.data.regs regOutPtr = dst := by dsimp [c₂, pre]; chain_upd
      have hSB2 : c₂.data.regs regSrcB = 0 := by dsimp [c₂, pre]; chain_upd
      obtain ⟨c', hs2, hpc', _, hmem', hq', htc', ht', hfr'⟩ :=
        streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 (sar_aptr_alen_optr_srcb r_A)
          (by simpa using hP1) c.data.mem [] c₂ rfl
          ((hFr2 _ (by chain_not_mem)).trans hGInv.hZero)
          ((hFr2 _ (by chain_not_mem)).trans hGInv.hOne)
          ((hFr2 _ (by chain_not_mem)).trans hGInv.hW) hSB2
          (by simp [c₂, packBits_nil, writeWords_nil])
          (Or.inl (by rw [hAP2, hAL2, hOP2]; rw [hALen] at hSrcBank; dsimp [dst, upGQSlot] at hDstGe ⊢; omega))
          (by rw [hAL2]; exact hFitAL)
          (by rw [hAP2, hAL2]; rw [hALen] at hSrcBank; unfold Fits; omega)
          (by rw [List.length_nil, Nat.zero_add, hAL2]; exact hFitAL)
          (by rw [hOP2, List.length_nil, Nat.zero_add, hAL2]; exact slotBase_add_fits G_geom (s := 3 + 3 * d_sub) (by omega) hWAL)
          (by rw [hAL2]; dsimp [c₂]; omega)
      rw [hOP2, hAP2, hAL2, List.nil_append] at hmem'; dsimp only [c₂] at hmem'; rw [hUnp] at hmem'
      have hEncLen : (BitCodec.encode a).length = aLen := by rw [← hUnp, unpackWords_length hw0]
      have hPackLen : (packBits w (BitCodec.encode a)).length ≤ slotWords := by rw [packBits_length hw0, hEncLen]; exact hWAL
      have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
          c'.data.regs rg = c.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nOP, nSB, nCu, nT1, nT2, nT3⟩
        exact (hfr' rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans (hFr2 rg (by simp [nOP, nSB]))
      have hG' := globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem)
        (by chain_not_mem) (fun cls => by chain_not_mem)
        (by rw [hmem']; exact memFits_writeWords_packBits hGInv.hMemFits)
        (fun addr ha => by
          have ha' := htc' ha; rw [hAP2, hAL2, hOP2] at ha'
          simp only [c₂, List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha'
          rcases ha' with (ha0 | hI1) | hI2
          · exact hGInv.hTouched addr ha0
          · rw [hALen] at hSrcBank; omega
          · dsimp only [dst, upGQSlot] at hI2; omega)
      exact ⟨c', hsPre.trans hs2, hG',
        by simp only [List.length_append, streamAppendCode_length, List.length_cons, List.length_nil] at hpc' ⊢; omega,
        by rw [hmem', ← hEncLen]; exact unpackWords_writeWords_packBits hw0 c.data.mem dst _,
        fun addr hOut => by rw [hmem', writeWords_out _ _ _ _ (by omega)],
        hq', by rw [hAL2] at ht'; dsimp [c₂] at ht'; omega, hFrAll⟩

end StageEnvAndGadgets

/-! ## §4. `AdvSub` Coroutine Block Specification & Bank-0 `advSubOfGameAdv` Base Case -/

section AdvSubAndBase

/-- Composable banked coroutine block at depth `depth ≤ 8` computing
`comp : aIn → OracleComp (unifSpec + (Prim_amb + G)) Bool`:
* Runs inside banks `< 4 + depth` and slots `< 4 + 3 * depth`, preserving all
  `(IsSavedAbove AE.PE.primCls depth, IsSavedMemAbove w slotWords depth)` registers/memory!
* Emits game queries `gq : G.Domain` (`(BitCodec.encode gq).length ≤ n_G`) at `upGQSlot w slotWords depth`
  by jumping to `qUpPC`, and resumes at `basePC + qRetOff` when the parent passes raw answer bits
  `ansBits` (`BitCodec.encode ⟨gq, ans.1⟩ = BitCodec.encode gq ++ ansBits`) in `(regAPtr, regALen)`
  while preserving `(IsSavedBelow depth, IsSavedMemBelow w slotWords depth)`.
* Halts by jumping to `hDonePC` with `(regAPtr, regALen)` holding `outBits` such that
  `decodeOrDefault false outBits = b`. -/
structure AdvSub {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG : G.Domain → ℕ) (n_G : ℕ)
    (aIn : Type) [BitCodec aIn]
    (r_A w slotWords : ℕ)
    (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (depth : ℕ) where
  aInLen : ℕ
  comp : aIn → OracleComp (unifSpec + (Prim_amb + G)) Bool
  hShort : ∀ a : aIn, AllGameQueriesShortAt Prim_amb G bAmb ansG n_G (comp a)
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
    (∀ t, 21 ≤ t → tgtOK t) →
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  queryBudget : ℕ
  exec : ∀ {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC
      (mkCode basePC qUpPC hDonePC (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove AE.PE.primCls depth rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (_hStepGame : ∀ (gq : G.Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
      (c_up : RAMCfg (linkRegs rChain r_A))
      (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (BitCodec.encode gq).length ≤ n_G →
      GlobalStateInv w c_up →
      parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 →
      c_up.data.regs (capReg 1) = cap1 →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords depth →
      c_up.data.regs regOutLen = (BitCodec.encode gq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords depth) (BitCodec.encode gq).length =
        BitCodec.encode gq →
      c_up.time + bRem + parentReserve st ≤ maxTime →
      qUsed ≤ queryBudget →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
         (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
         (c_ret : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
        ansBits.length ≤ ansG gq →
        GlobalStateInv w c_ret →
        parentInv st' c_ret →
        c_ret.data.regs (capReg 0) = cap0' →
        c_ret.data.regs (capReg 1) = cap1' →
        c_ret.pc = basePC + qRetOff →
        c_ret.data.regs regALen = ansBits.length →
        unpackWords w c_ret.data.mem (c_ret.data.regs regAPtr) ansBits.length = ansBits →
        (4 + depth) * bankSz w ≤ c_ret.data.regs regAPtr →
        (c_ret.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords (4 + 3 * depth) ≤ c_ret.data.regs regAPtr ∧
            c_ret.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow depth rg → c_ret.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords depth addr → c_ret.data.mem addr = c_up.data.mem addr) →
        c_ret.time + bRem + parentReserve st' ≤ maxTime →
        c_ret.queries = c_up.queries + qParent →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_ret))
          (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up))
        (stepGame gq st K_after))
    (_hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
      (c_done : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_done →
      parentInv st c_done →
      c_done.data.regs (capReg 0) = cap0 →
      c_done.data.regs (capReg 1) = cap1 →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
        x < (4 + depth) * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime →
      qUsed ≤ queryBudget →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_done))
        (K_halt b st))
    (a : aIn) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c_in →
    InitBelow w initP0 depth c_in →
    parentInv st₀ c_in →
    c_in.data.regs (capReg 0) = cap0 →
    c_in.data.regs (capReg 1) = cap1 →
    c_in.pc = basePC + entryOff →
    unpackWords w c_in.data.mem (upGQSlot w slotWords depth) aInLen = BitCodec.encode a →
    c_in.time + timeBudget + parentReserve st₀ ≤ maxTime →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub AE.simAmb stepGame K_halt
        (simulateQ (restrictAnsAt (spec := Prim_amb + G) (ansBudgetSum bAmb ansG)) (comp a)) st₀)

/-! ### Execution specs for `advQBridgeAndRetCode` (`qBridge` at `+0`, `qRet` at `+53`) -/

theorem advQBridge_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime qBridgePC qUpPC advDispPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)} (qBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p qBridgePC (advQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = qBridgePC)
    (hGInv : GlobalStateInv w c)
    (hQLen : c.data.regs regALen = qBits.length)
    (hQUnp : unpackWords w c.data.mem (c.data.regs regAPtr) qBits.length = qBits)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w qBits.length))
    (hSrcBank : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w qBits.length), x < 4 * bankSz w)
    (hFitQL : Fits w qBits.length)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c.time + (42 * qBits.length + 14) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = qUpPC ∧
      c'.data.regs regAdvSaveOut = c.data.regs regAOut ∧
      c'.data.regs regAdvSaveRet = c.data.regs regRetIdx ∧
      c'.data.regs regAdvSaveQLen = qBits.length ∧
      c'.data.regs regOutPtr = upGQSlot w slotWords 0 ∧
      c'.data.regs regOutLen = qBits.length ∧
      unpackWords w c'.data.mem (advQSaveSlot w slotWords) qBits.length = qBits ∧
      unpackWords w c'.data.mem (upGQSlot w slotWords 0) qBits.length = qBits ∧
      (∀ addr,
        (addr < advQSaveSlot w slotWords ∨ advQSaveSlot w slotWords + slotWords ≤ addr) →
        (addr < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ addr) →
        c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * qBits.length + 14) ∧
      (∀ k : Fin r_A, c'.data.regs (fA k) = c.data.regs (fA k)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), IsSavedAbove 0 0 rg → c'.data.regs rg = c.data.regs rg) ∧
      ∀ cls : Fin 4, c'.data.regs (capReg cls) = c.data.regs (capReg cls) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hPosB := bankSz_pos w
  let qSave := advQSaveSlot w slotWords
  let gq0 := upGQSlot w slotWords 0
  have hQSGe := slotBase_ge w slotWords 0
  have hQSEnd := slotBase_end G_geom (s := 0) (by decide)
  have hGQGe := slotBase_ge w slotWords 3
  have hGQEnd := slotBase_end G_geom (s := 3) (by decide)
  have hDisjQSGQ := slotBase_disj (w := w) (slotWords := slotWords) (s₁ := 0) (s₂ := 3) (by decide)
  have hSrcLt14 : ∀ a, 14 * bankSz w ≤ a → c.data.regs regAPtr + wordsFor w qBits.length ≤ a ∨ a + wordsFor w qBits.length ≤ c.data.regs regAPtr := by
    intro a ha
    by_cases hW0 : wordsFor w qBits.length = 0
    · rw [hW0]; omega
    · have hIn := hSrcBank (c.data.regs regAPtr + wordsFor w qBits.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); exact Or.inl (by omega)
  dsimp only [advQBridgeAndRetCode] at hProg
  obtain ⟨hBr, _⟩ := ProgAt.split_append hProg
  obtain ⟨hB0123, hB4⟩ := ProgAt.split_append hBr
  obtain ⟨hB012, hB3⟩ := ProgAt.split_append hB0123
  obtain ⟨hB01, hB2⟩ := ProgAt.split_append hB012
  obtain ⟨hB0, hB1⟩ := ProgAt.split_append hB01
  let pre1 : RAMProgram (linkRegs rChain r_A) :=
    [.copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
      .const regOutPtr qSave, .const regSrcB 0]
  let s5 : RAMCfg (linkRegs rChain r_A) :=
    ⟨qBridgePC + 5, ⟨(straightData pre1 c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have ePre1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s5 :=
    ramExec_straight_noMem hB0 hpc rfl
      ⟨slotBase_fits G_geom (s := 0) (by decide), Nat.two_pow_pos w, trivial⟩ (by dsimp [pre1]; omega)
  have hFr5 : ∀ rg, rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regSrcB] : List _) →
      s5.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre1 c.data rg (by simpa [pre1, straightWrittenRegs] using hrg)
  have hAP5 : s5.data.regs regAPtr = c.data.regs regAPtr := hFr5 _ (by chain_not_mem)
  have hAL5 : s5.data.regs regALen = qBits.length := (hFr5 _ (by chain_not_mem)).trans hQLen
  have hOP5 : s5.data.regs regOutPtr = qSave := by dsimp [s5, pre1]; chain_upd
  have hSB5 : s5.data.regs regSrcB = 0 := by dsimp [s5, pre1]; chain_upd
  obtain ⟨s6, e5, hpc6, _, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 (sar_aptr_alen_optr_srcb r_A)
      (by simpa using hB1) c.data.mem [] s5 rfl
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hZero)
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hOne)
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hW) hSB5
      (by simp [s5, packBits_nil, writeWords_nil])
      (by rw [hAP5, hAL5, hOP5, List.length_nil, Nat.zero_add]; exact hSrcLt14 qSave hQSGe)
      (by rw [hAL5]; exact hFitQL) (by rw [hAP5, hAL5]; exact hFitSrc)
      (by rw [List.length_nil, Nat.zero_add, hAL5]; exact hFitQL)
      (by rw [hOP5, List.length_nil, Nat.zero_add, hAL5]; exact slotBase_add_fits G_geom (s := 0) (by decide) hSlotQ)
      (by rw [hAL5]; dsimp [s5]; omega)
  rw [hOP5, hAP5, hAL5, List.nil_append] at hmem6; dsimp only [s5] at hmem6; rw [hQUnp] at hmem6
  let pre2 : RAMProgram (linkRegs rChain r_A) := [.const regOutPtr gq0, .const regSrcB 0]
  let s8 : RAMCfg (linkRegs rChain r_A) :=
    ⟨qBridgePC + 29, ⟨(straightData pre2 s6.data).regs, s6.data.mem⟩, s6.time + 2, s6.queries, s6.touched⟩
  have ePre2 : ramExec (spec := spec) w p maxTime s6 = ramExec (spec := spec) w p maxTime s8 :=
    ramExec_straight_noMem (is := pre2)
      (by simpa [pre2, gq0, sGQSlot, upGQSlot, streamAppendCode_length, Nat.add_assoc] using hB2) (by omega) rfl
      ⟨slotBase_fits G_geom (s := 3) (by decide), Nat.two_pow_pos w, trivial⟩
      (by rw [hAL5] at ht6; dsimp [s5, pre2] at ht6 ⊢; omega)
  have hFr8 : ∀ rg, rg ∉ ([regOutPtr, regSrcB] : List _) → s8.data.regs rg = s6.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre2 s6.data rg (by simpa [pre2, straightWrittenRegs] using hrg)
  have hAP8 : s8.data.regs regAPtr = c.data.regs regAPtr := (hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hAP5)
  have hAL8 : s8.data.regs regALen = qBits.length := (hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hAL5)
  have hOP8 : s8.data.regs regOutPtr = gq0 := by dsimp [s8, pre2]; chain_upd
  have hSB8 : s8.data.regs regSrcB = 0 := by dsimp [s8, pre2]; chain_upd
  have hQUnp8 : unpackWords w s8.data.mem (c.data.regs regAPtr) qBits.length = qBits :=
    (unpackWords_congr w _ _ fun k hk => by
      dsimp only [s8]; rw [hmem6, writeWords_out _ _ _ _ (by have := hSrcBank (c.data.regs regAPtr + k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); dsimp only [qSave, advQSaveSlot]; omega)]).trans hQUnp
  obtain ⟨s9, e8, hpc9, _, hmem9, hq9, htc9, ht9, hfr9⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 (sar_aptr_alen_optr_srcb r_A)
      (by simpa [streamAppendCode_length, Nat.add_assoc] using hB3) s6.data.mem [] s8 rfl
      ((hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans ((hFr5 _ (by chain_not_mem)).trans hGInv.hZero)))
      ((hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans ((hFr5 _ (by chain_not_mem)).trans hGInv.hOne)))
      ((hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans ((hFr5 _ (by chain_not_mem)).trans hGInv.hW)))
      hSB8 (by simp [s8, packBits_nil, writeWords_nil])
      (by rw [hAP8, hAL8, hOP8, List.length_nil, Nat.zero_add]; exact hSrcLt14 gq0 hGQGe)
      (by rw [hAL8]; exact hFitQL) (by rw [hAP8, hAL8]; exact hFitSrc)
      (by rw [List.length_nil, Nat.zero_add, hAL8]; exact hFitQL)
      (by rw [hOP8, List.length_nil, Nat.zero_add, hAL8]; exact slotBase_add_fits G_geom (s := 3) (by decide) hSlotQ)
      (by rw [hAL8]; rw [hAL5] at ht6; dsimp [s8, s5] at ht6 ⊢; omega)
  rw [hOP8, hAP8, hAL8, List.nil_append, hQUnp8] at hmem9
  let post : RAMProgram (linkRegs rChain r_A) := [.copy regOutLen regAdvSaveQLen]
  let s11 : RAMCfg (linkRegs rChain r_A) :=
    ⟨qUpPC, ⟨(straightData post s9.data).regs, s9.data.mem⟩, s9.time + 2, s9.queries, s9.touched⟩
  have hTime9 : s9.time + 2 ≤ maxTime := by
    rw [hAL8] at ht9; rw [hAL5] at ht6; dsimp [s8, s5] at ht9 ht6; omega
  have ePost : ramExec (spec := spec) w p maxTime s9 = ramExec (spec := spec) w p maxTime s11 :=
    ramExec_straight_jump_noMem (is := post) (target := qUpPC)
      (by simpa [post, streamAppendCode_length, Nat.add_assoc] using hB4) (by omega) rfl trivial
      (by dsimp [post]; omega)
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
        regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      s11.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSO, nSR, nSL, nOP, nOL, nSB, nCu, nT1, nT2, nT3⟩
    exact (straightData_regs_of_not_mem post s9.data rg (by simpa [post, straightWrittenRegs] using nOL)).trans
      ((hfr9 rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans
        ((hFr8 rg (by simp [nOP, nSB])).trans
          ((hfr6 rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans
            (hFr5 rg (by simp [nSO, nSR, nSL, nOP, nSB])))))
  have hSavedA0 : ∀ rg, IsSavedAbove 0 0 rg → s11.data.regs rg = c.data.regs rg := fun rg hS =>
    hFrAll rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact isSavedAbove_ne_low_fR hS _ (by decide) rfl
      · exact isSavedAbove_ne_low_fR hS _ (by decide) rfl
      · exact isSavedAbove_ne_low_fR hS _ (by decide) rfl
      all_goals chain_saved_work hS)
  have hCaps11 : ∀ cls : Fin 4, s11.data.regs (capReg cls) = c.data.regs (capReg cls) :=
    fun cls => hFrAll (capReg cls) (by chain_not_mem)
  have hPackQLen : (packBits w qBits).length ≤ slotWords := by rw [packBits_length hw0]; exact hSlotQ
  have hMem11 : s11.data.mem = writeWords s6.data.mem gq0 (packBits w qBits) := hmem9
  have hG11 := globalStateInv_of_regs_mem hGInv
    ((hSavedA0 _ (Or.inl rfl)).trans hGInv.hZero)
    ((hSavedA0 _ (Or.inr (Or.inl rfl))).trans hGInv.hOne)
    ((hSavedA0 _ (Or.inr (Or.inr (Or.inl rfl)))).trans hGInv.hW) hCaps11
    (by rw [hMem11]; exact memFits_writeWords_packBits (by rw [hmem6]; exact memFits_writeWords_packBits hGInv.hMemFits))
    (fun addr ha => by
      have ha9 := htc9 ha; rw [hAP8, hAL8, hOP8] at ha9
      simp only [s8, List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha9
      rcases ha9 with (ha6 | hI1) | hI2
      · have ha6' := htc6 ha6; rw [hAP5, hAL5, hOP5] at ha6'
        simp only [s5, List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha6'
        rcases ha6' with (ha0 | hJ1) | hJ2
        · exact hGInv.hTouched addr ha0
        · have := hSrcBank addr (Finset.mem_Ico.2 hJ1); omega
        · dsimp only [qSave, advQSaveSlot] at hJ2; omega
      · have := hSrcBank addr (Finset.mem_Ico.2 hI1); omega
      · dsimp only [gq0, upGQSlot] at hI2; simp only [Nat.mul_zero, Nat.add_zero] at hI2; omega)
  have hSL9 : s9.data.regs regAdvSaveQLen = qBits.length :=
    (hfr9 _ (by chain_not_mem)).trans ((hFr8 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans
      (by dsimp [s5, pre1]; chain_upd; exact hQLen)))
  refine ⟨s11, ePre1.trans (e5.trans (ePre2.trans (e8.trans ePost))), hG11, rfl,
    by dsimp [s11, post]; chain_upd; rw [hfr9 _ (by chain_not_mem), hFr8 _ (by chain_not_mem), hfr6 _ (by chain_not_mem)]; dsimp [s5, pre1]; chain_upd,
    by dsimp [s11, post]; chain_upd; rw [hfr9 _ (by chain_not_mem), hFr8 _ (by chain_not_mem), hfr6 _ (by chain_not_mem)]; dsimp [s5, pre1]; chain_upd,
    by dsimp [s11, post]; chain_upd; exact hSL9,
    by dsimp [s11, post]; chain_upd; rw [hfr9 _ (by chain_not_mem)]; exact hOP8,
    by dsimp [s11, post]; chain_upd; exact hSL9,
    by rw [hMem11]; exact (unpackWords_congr _ _ _ fun k hk => writeWords_out _ _ _ _ (by dsimp only [qSave, advQSaveSlot, gq0, upGQSlot]; simp only [Nat.mul_zero, Nat.add_zero]; omega)).trans (by rw [hmem6]; exact unpackWords_writeWords_packBits hw0 c.data.mem qSave qBits),
    by rw [hMem11]; exact unpackWords_writeWords_packBits hw0 s6.data.mem gq0 qBits,
    fun addr h1 h2 => by rw [hMem11, writeWords_out _ _ _ _ (by omega), hmem6, writeWords_out _ _ _ _ (by omega)],
    by dsimp [s11]; rw [hq9]; exact hq6,
    by dsimp [s11]; rw [hAL8] at ht9; rw [hAL5] at ht6; dsimp [s8, s5] at ht9 ht6; omega,
    fun k => hFrAll (fA k) (by chain_not_mem), hSavedA0, hCaps11⟩

theorem advQRet_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime qBridgePC qUpPC advDispPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)} (qBits ansBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p qBridgePC (advQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = qBridgePC + 53)
    (hGInv : GlobalStateInv w c)
    (hSaveQ : unpackWords w c.data.mem (advQSaveSlot w slotWords) qBits.length = qBits)
    (hSaveQL : c.data.regs regAdvSaveQLen = qBits.length)
    (hAnsLen : c.data.regs regALen = ansBits.length)
    (hAnsUnp : unpackWords w c.data.mem (c.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : 4 * bankSz w ≤ c.data.regs regAPtr ∧
      (c.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ c.data.regs regAPtr ∧
          c.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)))
    (hFitOut : Fits w (c.data.regs regAdvSaveOut + wordsFor w (qBits.length + ansBits.length)))
    (hOutDest : ∀ x ∈ Finset.Ico (c.data.regs regAdvSaveOut)
      (c.data.regs regAdvSaveOut + wordsFor w (qBits.length + ansBits.length)),
      x < 4 * bankSz w)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hFitTot : Fits w (qBits.length + ansBits.length))
    (hTime : c.time + (21 * (qBits.length + ansBits.length) + 14) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = advDispPC ∧
      c'.data.regs regSrcB = (qBits ++ ansBits).length ∧
      c'.data.regs regOutLen = (qBits ++ ansBits).length ∧
      c'.data.regs regRetIdx = c.data.regs regAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut)
        (packBits w (qBits ++ ansBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (qBits.length + ansBits.length) + 14) ∧
      (∀ k : Fin r_A, c'.data.regs (fA k) = c.data.regs (fA k)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), IsSavedAbove 0 0 rg → c'.data.regs rg = c.data.regs rg) ∧
      ∀ cls : Fin 4, c'.data.regs (capReg cls) = c.data.regs (capReg cls) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hPosB := bankSz_pos w
  let qSave := advQSaveSlot w slotWords
  have hQSGe := slotBase_ge w slotWords 0
  have hQSEnd := slotBase_end G_geom (s := 0) (by decide)
  dsimp only [advQBridgeAndRetCode] at hProg
  obtain ⟨_, hRet0⟩ := ProgAt.split_append hProg
  have hRet : ProgAt p (qBridgePC + 53)
      ([ .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage qSave,
         .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut ] ++
       concatPackToACode (qBridgePC + 53 + 5) ++
       [ .copy regOutLen regSrcB, .copy regRetIdx regAdvSaveRet, .jump advDispPC ]) := by
    simpa [streamAppendCode_length, qSave] using hRet0
  obtain ⟨hR01, hR2⟩ := ProgAt.split_append hRet
  obtain ⟨hR0, hR1⟩ := ProgAt.split_append hR01
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage qSave,
      .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut]
  let r5 : RAMCfg (linkRegs rChain r_A) :=
    ⟨qBridgePC + 58, ⟨(straightData pre c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have ePre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime r5 :=
    ramExec_straight_noMem hR0 hpc rfl ⟨slotBase_fits G_geom (s := 0) (by decide), trivial⟩ (by dsimp [pre]; omega)
  have hFr5 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List _) →
      r5.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre c.data rg (by simpa [pre, straightWrittenRegs] using hrg)
  have hSt5 : r5.data.regs regStage = qSave := by dsimp [r5, pre]; chain_upd
  have hAL5 : r5.data.regs regALen = qBits.length := by dsimp [r5, pre]; chain_upd; exact hSaveQL
  have hAO5 : r5.data.regs regAOut = c.data.regs regAdvSaveOut := by dsimp [r5, pre]; chain_upd
  have hOP5 : r5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp [r5, pre]; chain_upd
  have hOL5 : r5.data.regs regOutLen = ansBits.length := by dsimp [r5, pre]; chain_upd; exact hAnsLen
  have hWQL : wordsFor w qBits.length ≤ wordsFor w (qBits.length + ansBits.length) := wordsFor_mono w (Nat.le_add_right _ _)
  have hWAL : wordsFor w ansBits.length ≤ wordsFor w (qBits.length + ansBits.length) := wordsFor_mono w (Nat.le_add_left _ _)
  have hAnsEnd : c.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w := by
    rcases hAnsLoc.2 with h1 | ⟨_, h2⟩ <;> omega
  obtain ⟨r6, e5, hpc6, hSB6, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    concatPackToACode_exec (spec := spec) (maxTime := maxTime) hw0 (by simpa [Nat.add_assoc] using hR1) r5 rfl
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hZero)
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hOne)
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hW)
      (by rw [hAO5, hAL5, hSt5]; by_cases hW0 : wordsFor w qBits.length = 0; · rw [hW0]; omega
          · have := hOutDest (c.data.regs regAdvSaveOut + wordsFor w (qBits.length + ansBits.length) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            dsimp only [qSave, advQSaveSlot]; exact Or.inr (by omega))
      (by rw [hAO5, hAL5, hOL5, hOP5]; by_cases hW0 : wordsFor w (qBits.length + ansBits.length) = 0
          · have : wordsFor w ansBits.length = 0 := by omega
            rw [hW0, this]; omega
          · have := hOutDest (c.data.regs regAdvSaveOut + wordsFor w (qBits.length + ansBits.length) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have := hAnsLoc.1; exact Or.inr (by omega))
      (by rw [hAL5]; unfold Fits at hFitTot ⊢; omega)
      (by rw [hSt5, hAL5]; exact slotBase_add_fits G_geom (s := 0) (by decide) hSlotQ)
      (by rw [hOL5]; unfold Fits at hFitTot ⊢; omega)
      (by rw [hOP5, hOL5]; unfold Fits; omega)
      (by rw [hAL5, hOL5]; exact hFitTot) (by rw [hAO5, hAL5, hOL5]; exact hFitOut)
      (by rw [hAL5, hOL5]; dsimp [r5]; omega)
  rw [hSt5, hAL5, hOP5, hOL5] at hSB6 hmem6; dsimp only [r5] at hSB6 hmem6
  rw [hSaveQ, hAnsUnp] at hSB6 hmem6; rw [hAO5] at hmem6
  let post : RAMProgram (linkRegs rChain r_A) := [.copy regOutLen regSrcB, .copy regRetIdx regAdvSaveRet]
  let r9 : RAMCfg (linkRegs rChain r_A) :=
    ⟨advDispPC, ⟨(straightData post r6.data).regs, r6.data.mem⟩, r6.time + 3, r6.queries, r6.touched⟩
  have hT6 : r6.time + 3 ≤ maxTime := by rw [hAL5, hOL5] at ht6; dsimp [r5] at ht6; omega
  have ePost : ramExec (spec := spec) w p maxTime r6 = ramExec (spec := spec) w p maxTime r9 :=
    ramExec_straight_jump_noMem (is := post) (target := advDispPC)
      (by simpa [post, concatPackToACode_length, Nat.add_assoc] using hR2) (by omega) rfl trivial
      (by dsimp [post]; omega)
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
        regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      r9.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nRI, nSB, nCu, nT1, nT2, nT3⟩
    exact (straightData_regs_of_not_mem post r6.data rg (by simp [post, straightWrittenRegs, nOL, nRI])).trans
      ((hfr6 rg (by simp [nSB, nCu, nT1, nT2, nT3])).trans (hFr5 rg (by simp [nOP, nOL, nSt, nAL, nAO])))
  have hSavedA0 : ∀ rg, IsSavedAbove 0 0 rg → r9.data.regs rg = c.data.regs rg := fun rg hS =>
    hFrAll rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> chain_saved_work hS)
  have hCaps9 : ∀ cls : Fin 4, r9.data.regs (capReg cls) = c.data.regs (capReg cls) :=
    fun cls => hFrAll (capReg cls) (by chain_not_mem)
  have hMem9 : r9.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut) (packBits w (qBits ++ ansBits)) := hmem6
  have hG9 := globalStateInv_of_regs_mem hGInv
    ((hSavedA0 _ (Or.inl rfl)).trans hGInv.hZero)
    ((hSavedA0 _ (Or.inr (Or.inl rfl))).trans hGInv.hOne)
    ((hSavedA0 _ (Or.inr (Or.inr (Or.inl rfl)))).trans hGInv.hW) hCaps9
    (by rw [hMem9]; exact memFits_writeWords_packBits hGInv.hMemFits)
    (fun addr ha => by
      have ha6 := htc6 ha; rw [hSt5, hAL5, hOP5, hOL5, hAO5] at ha6
      simp only [r5, Finset.mem_union, Finset.mem_Ico] at ha6
      rcases ha6 with ((ha0 | hI1) | hI2) | hI3
      · exact hGInv.hTouched addr ha0
      · dsimp only [qSave, advQSaveSlot] at hI1; omega
      · omega
      · have := hOutDest addr (Finset.mem_Ico.2 hI3); omega)
  exact ⟨r9, ePre.trans (e5.trans ePost), hG9, rfl,
    by dsimp [r9, post]; chain_upd; exact hSB6,
    by dsimp [r9, post]; chain_upd; exact hSB6,
    by dsimp [r9, post]; chain_upd; exact (hfr6 _ (by chain_not_mem)).trans (hFr5 _ (by chain_not_mem)),
    hMem9, hq6, by dsimp [r9]; rw [hAL5, hOL5] at ht6; dsimp [r5] at ht6; omega,
    fun k => hFrAll (fA k) (by chain_not_mem), hSavedA0, hCaps9⟩

private theorem getElem_advDispLeaves {r_A r : ℕ} (embA : Fin r_A → Fin r) (advBasePC : ℕ)
    (qSites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A))
    {k : ℕ} (hk : k < qSites.length) {pc : ℕ} {ptr len outR outLen : Fin r_A}
    (hSite : qSites[k] = (pc, ptr, len, outR, outLen)) :
    (advDispLeaves embA advBasePC qSites)[k]'(by simp [advDispLeaves, hk]) =
      (embA outLen, advBasePC + pc + 1) := by
  simp [advDispLeaves, List.getElem_map, hSite]

private theorem binTreeAux_length_eq_of_len {r : ℕ} (rRet rTmp rVal : Fin r) :
    ∀ (f idx d1 d2 : ℕ) (ls1 ls2 : List (Fin r × ℕ)), ls1.length = ls2.length →
      (binTreeAux rRet rTmp rVal f idx d1 ls1).length =
      (binTreeAux rRet rTmp rVal f idx d2 ls2).length
  | 0, _, _, _, ls1, ls2, hlen => by
      rcases ls1 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rcases ls2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [binTreeAux] at hlen ⊢
  | f + 1, idx, d1, d2, ls1, ls2, hlen => by
      rcases ls1 with _ | ⟨a1, _ | ⟨b1, t1⟩⟩ <;> rcases ls2 with _ | ⟨a2, _ | ⟨b2, t2⟩⟩
      all_goals try (simp only [List.length_nil, List.length_cons] at hlen; omega)
      · rfl
      · rfl
      · simp only [List.length_cons] at hlen
        have htEq : t1.length = t2.length := by omega
        simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil, htEq]
        refine congrArg₂ (· + ·) (congrArg (0 + 1 + 1 + ·)
          (binTreeAux_length_eq_of_len rRet rTmp rVal f _ (d1 + 2) (d2 + 2) _ _ (by simp [htEq])))
          (binTreeAux_length_eq_of_len rRet rTmp rVal f idx _ _ _ _ (by simp [htEq]))

private theorem isSavedMemAbove_ge_four_bank {w slotWords a : ℕ}
    (hM : IsSavedMemAbove w slotWords 0 a) : 4 * bankSz w ≤ a := by
  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · omega
  · unfold slotBase at h1; omega
  · unfold slotBase at h1; omega

private theorem isSavedMemAbove_not_slot03 {w slotWords a : ℕ} (G_geom : BankGeom w slotWords)
    (hM : IsSavedMemAbove w slotWords 0 a) :
    (a < advQSaveSlot w slotWords ∨ advQSaveSlot w slotWords + slotWords ≤ a) ∧
    (a < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ a) := by
  have := G_geom.hSlot_fit
  unfold advQSaveSlot upGQSlot
  rcases hM with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ <;> unfold slotBase at * <;> constructor <;>
    first | exact Or.inl (by omega) | exact Or.inr (by omega)

private theorem globalStateInv_of_fA_frame {r_A w : ℕ} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hGL : GlobalStateInv w c₁)
    (hFr : ∀ rg : Fin (linkRegs rChain r_A), (∀ j : Fin r_A, rg ≠ fA j) → c₂.data.regs rg = c₁.data.regs rg)
    (hMemFits : ∀ a, c₂.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c₂.touched, a < 15 * bankSz w) :
    GlobalStateInv w c₂ :=
  ⟨(hFr regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero,
   (hFr regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne,
   (hFr regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW,
   hMemFits, hTouched, fun cls => (hFr (capReg cls) fun j => capReg_ne_fA cls j) ▸ hGL.hCapsFit cls⟩

private theorem ramStepWithin_rand_mem_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A} {d s : Fin r_A}
    {c_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hpA : p_A[c_A.pc]? = some (.rand d s)) (hPreT : c_A.time + 1 ≤ T_A)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
        OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>= fun v => pure (.next (c_next v))))
    (v : Fin (c_A.data.regs s + 1)) : (c_next v).data.mem = c_A.data.mem := by
  unfold ramStepWithin ramStep at hSW
  simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, bind_assoc] at hSW
  have hMemS : RAMStep.next (c_next v) ∈ support (((OracleSpec.query (spec := unifSpec + G)
      (.inl (c_A.data.regs s)) : OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
      fun u => pure (.next (c_next u)))) := by
    rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  rw [← hSW, mem_support_bind_iff] at hMemS
  obtain ⟨u, _, hPure⟩ := hMemS
  by_cases hFitU : Fits w u.val
  · simp [hFitU, hPreT, RAMData.set] at hPure; rw [hPure]
  · simp [hFitU] at hPure

/-- **Per-query Bank-0 `AdvSub` base case (`advSubOfGameAdvAt`):** wraps an external game adversary
`p_A` (`GameAdvRAMWithinAt G addrBound w n ansG T_A Q_A D_A oa` with `addrBound ≤ 4 * bankSz w` and
`∀ q, ansG q ≤ nAns`) into a `depth = 0` `AdvSub` with **`1 * T_A`** non-query step factor and
`r_A`-unbounded description-bit bound! -/
@[expose] def advSubOfGameAdvAt {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLawfulG : LawfulBitCodec G.Domain)
    {r_A w slotWords addrBound n nAns T_A Q_A Sp_A : ℕ}
    (ansG : G.Domain → ℕ)
    (hAnsMax : ∀ q : G.Domain, ansG q ≤ nAns)
    (p_A : RAMProgram r_A) (dOut : Bool)
    (oa : OracleComp (unifSpec + G) Bool)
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
      p_A T_A ansG (RAMSnapshot.empty r_A) [])
    (hEq0 : eqOnAnsAt (spec := G) ansG (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) oa)
    (hFitQ : AllQueriesFit n oa) :
    AdvSub (G := G) AE ansG n Unit r_A w slotWords
      (fun mem regs =>
        (∀ a < addrBound, mem a = 0) ∧
        ∀ k : Fin r_A, regs k = 0)
      0 :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p_A).length
  have hUnitLenEq : ∀ basePC qB hD flt,
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        basePC qB hD flt p_A).length = unitLen := fun basePC _ _ _ => by
    dsimp only [unitLen, compileAdvUnit]
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
    rw [binTreeAux_length_eq_of_len regRetIdx regTmp1 regSrcB _ 0 _ _
      (advDispLeaves embA basePC (advQuerySitesAux 0 p_A))
      (advDispLeaves embA 0 (advQuerySitesAux 0 p_A)) (by simp [advDispLeaves])]
  let perQueryGlue := 63 * n + 21 * nAns + 2 * w + 40
  { aInLen := 0
    comp := fun () => simulateQ (liftGameToPrim Prim_amb G) oa
    hShort := fun () =>
      allGameQueriesShortAt_liftGameToPrim Prim_amb G bAmb ansG
        (allQueriesFitShortAt_of_allQueriesFit ansG hFitQ)
    numCallers := 0
    mkRetTargets := fun _ => []
    hRetLen := fun _ => rfl
    codeLen := unitLen + 106
    entryOff := 0
    qRetOff := unitLen + 53
    hEntryOff := Nat.zero_le _
    hQRetOff := by omega
    mkCode := fun basePC qUpPC hDonePC _ faultPC =>
      let qBridgePC := basePC + unitLen
      compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        basePC qBridgePC hDonePC faultPC p_A ++
      advQBridgeAndRetCode w slotWords qBridgePC qUpPC (advDispBasePC basePC p_A)
    hCodeLen := fun basePC qUpPC hDonePC _ faultPC => by
      simp only [List.length_append, hUnitLenEq, advQBridgeAndRetCode_length]
    hRetBounds := fun _ _ ht => by simp at ht
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC _ faultPC hQUp hHD _ hFlt hGe _ => by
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
      have hUL := hUnitLenEq basePC (basePC + unitLen) hDonePC faultPC
      have h198 : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
      have hU := compileAdvUnit_instrSum_le_chain basePC (basePC + unitLen) hDonePC faultPC p_A
        (by rw [hUL]; omega) (by omega) (by omega) (by omega)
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
    queryBudget := 0
    exec := by
      intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
        _hMode _H _hCallerFit hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit _a st₀ cap0 cap1 c_in
        hGIn hInit0 hPIn hCap0In hCap1In hpcIn _hAIn hTimeIn
      have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
      have hw0 : 0 < w := by omega
      have hPow := G_geom.pow_eq
      have hPrimCls0 : AE.PE.primCls = 0 := AE.hPE_QB.hPrimCls0
      let qBridgePC := basePC + unitLen
      let dispPC := advDispBasePC basePC p_A
      have hUL := hUnitLenEq basePC qBridgePC hDonePC faultPC
      obtain ⟨hProgUnit, hProgBr0⟩ := ProgAt.split_append hProg
      have hProgBr : ProgAt p qBridgePC
          (advQBridgeAndRetCode w slotWords qBridgePC qUpPC dispPC) := by
        simpa [hUL, qBridgePC] using hProgBr0
      have hProgDisp : ProgAt p dispPC
          (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
            0 dispPC (advDispLeaves embA basePC (advQuerySitesAux 0 p_A))) := by
        dsimp only [compileAdvUnit] at hProgUnit
        obtain ⟨hP012, hP3⟩ := ProgAt.split_append hProgUnit
        have hL012 : (compileAdvBodyAux embA basePC (basePC + p_A.length + 1)
            (basePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length) faultPC
            p_A.length 0 0 p_A ++
          compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qBridgePC 0
            (advQuerySitesAux 0 p_A) ++
          compileHaltStubs embA regAPtr regALen hDonePC (advHaltSitesAux 0 p_A)).length =
          p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
            3 * (advHaltSitesAux 0 p_A).length := by
          simp [compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
          omega
        rw [hL012] at hP3
        have hEqD : basePC + (p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
            3 * (advHaltSitesAux 0 p_A).length) = dispPC := by
          unfold dispPC advDispBasePC; omega
        rw [hEqD] at hP3
        exact hP3
      have hEqLift := eqOnAnsAt_liftGameToPrim bAmb hEq0
      unfold eqOnAnsAt at hEqLift
      rw [← hEqLift]
      have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) =
          some { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0,
                 touched := Finset.range 1 } := by
        unfold ramLoad
        have hF0 : Fits w 0 := Nat.two_pow_pos w
        have hF1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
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
          (ramExec (spec := G) w p_A T_A c_A₀ >>= fun res =>
            match res with
            | some (out, _) => pure (decodeOrDefault dOut out)
            | none => pure dOut) := by
        unfold evalOracleRAM
        change (ramRunPhase w RAMMacros.none p_A T_A (RAMSnapshot.empty r_A) [] >>= _) = _
        rw [ramRunPhase_eq_ramExec, hLoad0]
        dsimp only
        refine bind_congr fun res => ?_
        cases res with
        | none => rfl
        | some oc =>
            dsimp only [decodeOrDefault]
            cases BitCodec.decode (α := Bool) oc.1 <;> rfl
      rw [hEvalEq, simulateQ_bind, simulateQ_bind, foldSub_bind]
      obtain ⟨c_A₀_raw, hLoadRaw, hH₀_raw⟩ := hHalts0
      have hcA0_eq : c_A₀_raw = c_A₀ := by
        rw [hLoad0] at hLoadRaw
        injection hLoadRaw with hEq
        exact hEq.symm
      subst hcA0_eq
      have hC₀ := hCanon0 c_A₀ hLoad0
      have hFitsA₀ : RAMDataFits w c_A₀.data :=
        ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0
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
      suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A)
          (c_L : RAMCfg (linkRegs rChain r_A)) (st : σ_ext) (c0 c1 : ℕ),
          RAMDataFits w c_A.data →
          ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG
            (fun s => ∀ a ∈ s, a < addrBound)
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
            fuel c_A →
          ramCanonQueriesWhere G w
            (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
            p_A T_A ansG fuel c_A →
          GlobalStateInv w c_L →
          parentInv st c_L →
          c_L.data.regs (capReg 0) = c0 →
          c_L.data.regs (capReg 1) = c1 →
          c_L.pc = basePC + c_A.pc →
          (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
          (∀ a < addrBound, c_L.data.mem a = c_A.data.mem a) →
          c_L.time + ((T_A - c_A.time) + (Q_A - c_A.queries) * perQueryGlue + 10) +
            parentReserve st ≤ maxTime →
          CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1
            (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime c_L))
            (foldSub AE.simAmb stepGame
              (fun res st' =>
                foldSub AE.simAmb stepGame K_halt
                  (simulateQ (restrictAnsAt (spec := Prim_amb + G)
                      (ansBudgetSum bAmb ansG))
                    (simulateQ (liftGameToPrim Prim_amb G)
                      (match res with
                       | some (out, _) => pure (decodeOrDefault dOut out)
                       | none => pure dOut))) st')
              (simulateQ (restrictAnsAt (spec := Prim_amb + G)
                  (ansBudgetSum bAmb ansG))
                (simulateQ (liftGameToPrim Prim_amb G)
                  (ramExec (spec := G) w p_A T_A c_A))) st) by
        exact hLoop T_A c_A₀ c_in st₀ cap0 cap1 hFitsA₀ hH₀_raw hC₀
          hGIn hPIn hCap0In hCap1In (by simpa [c_A₀] using hpcIn)
          (fun j => by simpa [c_A₀, embA] using hInit0.1.2 j)
          (fun a ha => by simpa [c_A₀] using hInit0.1.1 a ha)
          (by simpa [c_A₀] using hTimeIn)
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ _ hH; exact False.elim hH
      | succ fuel ih =>
          intro c_A c_L st c0 c1 hFitsA hH hC hGL hPL hC0 hC1 hpcL hRegs hMem hTime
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
          · -- `detStep`:
            have hcAT_lt : c_A.time < T_A := by
              cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
            obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ := hStepL (by omega)
            have hExA : ramExec (spec := G) w p_A T_A c_A = ramExec (spec := G) w p_A T_A c_A' := by
              rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, pure_bind]
            have hFitsA' : RAMDataFits w c_A'.data :=
              AutoLinkNativeRelocCall.ramDataFits_of_stepWithin_gen (G := G) (c' := c_A') hFitsA (by rw [hSW]; simp)
            have hGL' := globalStateInv_of_fA_frame hGL hFrR
              (fun a => by by_cases ha : a < addrBound; rw [hMem' a ha]; exact hFitsA'.2 a; rw [hMemO a (by omega)]; exact hGL.hMemFits a)
              (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; exact hGL.hTouched a ha0; simp only [Finset.mem_Ico] at haI; omega)
            have hPL' := hParentPres hPL (fun rg hS => hFrR rg fun j => isSavedAbove_ne_fA hS j)
              (fun addr hM => hMemO addr (by have := isSavedMemAbove_ge_four_bank hM; omega))
            rw [hExL, hExA]
            exact ih c_A' c_L' st c0 c1 hFitsA' hH' (ramCanonQueriesAt_of_det hC hSW) hGL' hPL'
              ((hFrR (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0)
              ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
              hpcL' hRegs' hMem' (by rw [hts, hqs, htL']; omega)
          · -- `randStep`:
            have hcAT_lt : c_A.time < T_A := by omega
            obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
            have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s)) :
                  OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c_A.data.regs s + 1))) >>= fun v =>
                  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
              rw [hExL, simulateQ_bind]; change (restrictAnsAt (spec := spec_out) ansOut (.inl (c_A.data.regs s)) >>= _) = _; simp [restrictAnsAt]
            have hSimR : simulateQ (restrictAnsAt (spec := Prim_amb + G) (ansBudgetSum bAmb ansG))
                  (simulateQ (liftGameToPrim Prim_amb G) (ramExec (spec := G) w p_A T_A c_A)) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim_amb + G) (ansBudgetSum bAmb ansG)) (.inl (c_A.data.regs s)) :
                  OracleComp (unifSpec + specAnsAt (Prim_amb + G) (ansBudgetSum bAmb ansG)) (Fin (c_A.data.regs s + 1))) >>= fun v =>
                  simulateQ (restrictAnsAt (spec := Prim_amb + G) (ansBudgetSum bAmb ansG))
                    (simulateQ (liftGameToPrim Prim_amb G) (ramExec (spec := G) w p_A T_A (c_A_next v)))) := by
              rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, bind_assoc, simulateQ_bind, simulateQ_bind]
              simp [liftGameToPrim, restrictAnsAt, pure_bind]
            rw [hSimL, hSimR, foldSub_bind]
            refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1)) (c_A.data.regs s) rfl rfl _ _ fun v => ?_
            obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, _, hTcv⟩ := hBrL v
            have hFitsAv : RAMDataFits w (c_A_next v).data :=
              AutoLinkNativeRelocCall.ramDataFits_of_stepWithin_gen (G := G) (c' := c_A_next v) hFitsA
                (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)
            have hGLv := globalStateInv_of_fA_frame hGL hFrv
              (fun a => by rw [hMemv]; exact hGL.hMemFits a) (fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha)
            have hPLv := hParentPres hPL (fun rg hS => hFrv rg fun j => isSavedAbove_ne_fA hS j) (fun addr _ => congrFun hMemv addr)
            have hMemAv : ∀ a < addrBound, (c_L_next v).data.mem a = (c_A_next v).data.mem a := fun a ha => by
              rw [hMemv, ramStepWithin_rand_mem_eq hpA hPreT hSW v, hMem a ha]
            exact ih (c_A_next v) (c_L_next v) st c0 c1 hFitsAv (hHv v) (ramCanonQueriesAt_of_rand hC hSW v) hGLv hPLv
              ((hFrv (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0)
              ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
              hpcLv hRegsv hMemAv (by rw [(hTQv v).1, (hTQv v).2, htv]; omega)
          · -- `querySite`:
            obtain ⟨hLenLe, hUnpA, rfl, hCanonNext⟩ :=
              ramCanonQueriesAt_at_query hLawfulG hC hpA hPreT hFitInA hDec
            have hcAT_lt : c_A.time < T_A := by omega
            obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ :=
              hStubL (lt_trans hk hSitesLt) (by omega)
            let qBits := BitCodec.encode gq
            have hQLenEq : c_A.data.regs len = qBits.length := by
              have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
              rw [hUnpA] at this; exact this.symm
            have hQBitsLe : qBits.length ≤ n := by rw [← hQLenEq]; exact hLenLe
            have hGL_q := globalStateInv_of_mem_eq hGL hFrQ (by chain_not_mem) (by chain_not_mem)
              (by chain_not_mem) (fun cls => by chain_not_mem) hmemQ (by rw [htcQ])
            have hQUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) qBits.length = qBits := by
              rw [hmemQ, hAPQ, ← hQLenEq, hUnpL, hUnpA]
            have hPG_gt : perQueryGlue ≥ 63 * qBits.length + 21 * nAns + 2 * w + 40 := by dsimp only [perQueryGlue]; omega
            have hQSub : (Q_A - c_A.queries) * perQueryGlue = (Q_A - (c_A.queries + 1)) * perQueryGlue + perQueryGlue := by
              rw [show Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
            obtain ⟨c_up, hExBr, hGL_up, hpcUp, hSO_up, hSR_up, hSL_up, hOP_up, hOL_up,
              hSaveQ_up, hGQ_up, hMemO_up, hqUp, htUp, hFA_up, hSavedA_up, hCaps_up⟩ :=
              advQBridge_exec (spec := spec_out) (maxTime := maxTime) qBits G_geom hProgBr c_q hpcQ
                hGL_q (hALQ.trans hQLenEq) hQUnpQ (by rw [hAPQ, ← hQLenEq]; exact hFitInA)
                (fun x hx => by rw [hAPQ, ← hQLenEq] at hx; exact Nat.lt_of_lt_of_le (hIcoIn x hx) hAddr)
                (by unfold Fits at hFitTot ⊢; omega) (le_trans (wordsFor_mono w (by omega)) hSlotG) (by omega)
            have hPL_up : parentInv st c_up := hParentPres hPL
              (fun rg hS => by
                rw [hPrimCls0] at hS
                exact (hSavedA_up rg hS).trans (hFrQ rg (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl) <;> chain_saved_work hS)))
              (fun addr hM => by
                obtain ⟨h1, h2⟩ := isSavedMemAbove_not_slot03 G_geom hM
                rw [hMemO_up addr h1 h2, hmemQ])
            let nextA : G.Range gq → RAMCfg r_A := fun a =>
              let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'); let ws := packBits w bits
              ⟨c_A.pc + 1, ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
               c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length, c_A.queries + 1,
               c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                 Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length)⟩
            have hSimQ : simulateQ (restrictAnsAt (spec := Prim_amb + G) (ansBudgetSum bAmb ansG))
                  (simulateQ (liftGameToPrim Prim_amb G) (ramExec (spec := G) w p_A T_A c_A)) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim_amb + G) (ansBudgetSum bAmb ansG)) (.inr (.inr gq)) :
                  OracleComp (unifSpec + specAnsAt (Prim_amb + G) (ansBudgetSum bAmb ansG))
                    { a : (Prim_amb + G).Range (.inr gq) // ShortAnsAt (Prim_amb + G) (ansBudgetSum bAmb ansG) (.inr gq) a }) >>=
                  fun ans => simulateQ (restrictAnsAt (spec := Prim_amb + G) (ansBudgetSum bAmb ansG))
                    (simulateQ (liftGameToPrim Prim_amb G) (ramExec (spec := G) w p_A T_A (nextA ans.1)))) := by
              rw [ramExec_step w p_A T_A c_A hcAT_lt]
              have hSW_q : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
                  ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) (G.Range gq)) >>= fun a =>
                    let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
                    if Fits w b.length ∧ Fits w (c_A.data.regs outR + (packBits w b).length) then
                      if (nextA a).time ≤ T_A then pure (.next (nextA a)) else pure .fault
                    else pure .fault) := by
                unfold ramStepWithin ramStep
                simp only [hpA, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A by omega,
                  ↓reduceIte, hFitInA, hDec, bind_assoc]
                refine bind_congr fun a => ?_; dsimp only [nextA]
                split_ifs <;> (try simp [Finset.union_assoc, Nat.add_assoc]; try omega)
              rw [hSW_q, bind_assoc, simulateQ_bind, simulateQ_bind]
              simp only [simulateQ_spec_query, liftGameToPrim, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
              refine bind_congr fun ans => ?_
              obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA ans.1 ((shortAnsAt_sum_inr_iff bAmb ansG gq ans.1).1 ans.2)
              dsimp only [nextA] at hTA ⊢; simp [hFB, hFO, hTA]
            rw [hExStub, hExBr, hSimQ, foldSub_bind]
            let bRem := (T_A - c_A.time) + (Q_A - (c_A.queries + 1)) * perQueryGlue + (21 * (n + nAns) + 2 * w + 20) + 10
            refine hStepGame gq st c0 c1 bRem 0 c_up _ hQBitsLe hGL_up hPL_up
              ((hCaps_up 0).trans ((hFrQ _ (by chain_not_mem)).trans hC0))
              ((hCaps_up 1).trans ((hFrQ _ (by chain_not_mem)).trans hC1))
              hpcUp hOP_up hOL_up hGQ_up (by dsimp only [bRem]; omega) (Nat.zero_le _)
              fun ans ansBits st' c0' c1' qParent c_ret hCatAns hAnsLe
                hGL_ret hPL_ret hC0_ret hC1_ret hpcRet hAL_ret hUnp_ret
                hAP_ge hAP_loc hSavedB_ret hSavedMB_ret hTime_ret _ => ?_
            have hAnsLe : ansBits.length ≤ nAns := le_trans hAnsLe (hAnsMax gq)
            obtain ⟨hFB, hFO, hTA, hIcoOut, hHNext⟩ := hAnsA ans.1 ans.2
            have hCNext := hCanonNext ans.1 ans.2 hFB hFO hTA
            let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
            have hBitsEq : bits = qBits ++ ansBits := hCatAns
            have hBitsLen : bits.length = qBits.length + ansBits.length := by rw [hBitsEq, List.length_append]
            have hSO_ret : c_ret.data.regs regAdvSaveOut = c_A.data.regs outR := by
              rw [hSavedB_ret regAdvSaveOut (Or.inr ⟨⟨3, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩), hSO_up, hAOQ]
            have hSR_ret : c_ret.data.regs regAdvSaveRet = k := by
              rw [hSavedB_ret regAdvSaveRet (Or.inr ⟨⟨4, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩), hSR_up, hRIQ]
            have hSL_ret : c_ret.data.regs regAdvSaveQLen = qBits.length := by
              rw [hSavedB_ret regAdvSaveQLen (Or.inr ⟨⟨5, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩), hSL_up]
            have hSaveQ_ret : unpackWords w c_ret.data.mem (advQSaveSlot w slotWords) qBits.length = qBits :=
              (unpackWords_congr w _ _ fun idx hidx => hSavedMB_ret _ (Or.inr ⟨by unfold advQSaveSlot slotBase; omega,
                by have := le_trans (wordsFor_mono w (by omega : qBits.length ≤ n + nAns + 1)) hSlotG; unfold advQSaveSlot slotBase; omega⟩)).trans hSaveQ_up
            obtain ⟨r9, hExRet, hGL_r9, hpcR9, hSB_r9, _, hRI_r9, hmemR9, _, htR9,
              hFA_r9, hSavedA_r9, hCaps_r9⟩ :=
              advQRet_exec (spec := spec_out) (maxTime := maxTime) qBits ansBits G_geom hProgBr c_ret
                (by dsimp only [qBridgePC]; omega) hGL_ret hSaveQ_ret hSL_ret hAL_ret hUnp_ret
                ⟨by simpa using hAP_ge, by simpa using hAP_loc⟩
                (by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0]; exact hFO)
                (fun x hx => by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0] at hx; exact Nat.lt_of_lt_of_le (hIcoOut x hx) hAddr)
                (le_trans (wordsFor_mono w (by omega)) hSlotG) (by unfold Fits at hFitTot ⊢; omega) (by dsimp only [bRem] at hTime_ret; omega)
            let leaves := advDispLeaves embA basePC (advQuerySitesAux 0 p_A)
            have hFuelLeW : advDispFuel (advQuerySitesAux 0 p_A).length ≤ w := advDispFuel_le_of_lt_pow hw1 hSitesLt
            obtain ⟨c_d, hExDisp, hpcD, hmemD, _, htcD, htD, hValD, hFrD⟩ :=
              binTreeAux_exec (spec := spec_out) (maxTime := maxTime) regRetIdx regTmp1 regSrcB
                (sysReg_ne (by decide)) (sysReg_ne (by decide)) (advDispFuel (advQuerySitesAux 0 p_A).length) 0 dispPC leaves k
                (by simp [leaves, advDispLeaves, hk]) (by simpa [leaves, advDispLeaves] using le_two_pow_advDispFuel (advQuerySitesAux 0 p_A).length)
                (by unfold Fits; simpa [leaves, advDispLeaves] using hSitesLt) hProgDisp r9 hpcR9
                (by rw [hRI_r9, hSR_ret, Nat.zero_add]) (by dsimp only [bRem] at hTime_ret; omega)
            rw [getElem_advDispLeaves embA basePC (advQuerySitesAux 0 p_A) hk hSite] at hpcD hValD hFrD
            dsimp only at hpcD hValD
            have hGL_d := globalStateInv_of_mem_eq hGL_r9 (written := [regTmp1, fA outLen])
              (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hFrD rg hrg.1 hrg.2)
              (by chain_not_mem) (by chain_not_mem) (by chain_not_mem) (fun cls => by chain_not_mem) hmemD (by rw [htcD])
            have hPL_d : parentInv st' c_d := hParentPres hPL_ret
              (fun rg hS => by
                rw [hPrimCls0] at hS
                exact (hFrD rg (isSavedAbove_ne_sys_work hS (k := 16) (by decide) (by decide) (by decide)) (isSavedAbove_ne_fA hS _)).trans (hSavedA_r9 rg hS))
              (fun addr hM => by
                rw [hmemD, hmemR9]
                refine writeWords_out _ _ _ _ ?_
                by_cases hW0 : (packBits w (qBits ++ ansBits)).length = 0
                · rw [hW0]; omega
                · rw [← hBitsEq] at hW0 ⊢; dsimp only [bits] at hW0 ⊢
                  have := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q'))).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
                  have := isSavedMemAbove_ge_four_bank hM; rw [hSO_ret]; omega)
            have hFitsNextA : RAMDataFits w (nextA ans.1).data :=
              ⟨fun j => by dsimp [nextA]; by_cases hj : j = outLen; subst hj; rw [Function.update_self]; exact hFB; rw [Function.update_of_ne hj]; exact hFitsA.1 j,
               fun addr => by dsimp [nextA]; exact writeWords_packBits_lt hFitsA.2 _ _ addr⟩
            have hRegsD : ∀ j : Fin r_A, c_d.data.regs (embA j) = (nextA ans.1).data.regs j := fun j => by
              dsimp only [nextA]; by_cases hj : j = outLen
              · subst hj; rw [Function.update_self, hValD, hSB_r9, ← hBitsEq]
              · rw [Function.update_of_ne hj, hFrD (embA j) (sysReg_ne_fA 16 (by decide) j).symm (fun hEq => hj (hInjA hEq)),
                  hFA_r9 j, hSavedB_ret (embA j) (Or.inl ⟨j, rfl⟩), hFA_up j, hFrQ (embA j) (hDisjSysA j), hRegs j]
            have hMemD : ∀ a < addrBound, c_d.data.mem a = (nextA ans.1).data.mem a := fun a ha => by
              dsimp only [nextA]; rw [hmemD, hmemR9, hSO_ret, ← hBitsEq]
              by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
              · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
                rw [show a = c_A.data.regs outR + (a - c_A.data.regs outR) by omega, writeWords_in _ _ _ _ hk', writeWords_in _ _ _ _ hk']
              · dsimp only [bits] at hIn ⊢
                rw [writeWords_out _ _ _ _ (by omega), writeWords_out _ _ _ _ (by omega),
                  hSavedMB_ret a (Or.inl (by omega)), hMemO_up a (Or.inl (by unfold advQSaveSlot slotBase; omega))
                    (Or.inl (by unfold upGQSlot slotBase; omega)), hmemQ, hMem a ha]
            rw [hExRet, hExDisp]
            exact ih (nextA ans.1) c_d st' c0' c1' hFitsNextA hHNext hCNext hGL_d hPL_d
              ((hFrD (capReg 0) (by chain_ne) (capReg_ne_fA 0 _)).trans ((hCaps_r9 0).trans hC0_ret))
              ((hFrD (capReg 1) (by chain_ne) (capReg_ne_fA 1 _)).trans ((hCaps_r9 1).trans hC1_ret))
              (by dsimp [nextA]; omega) hRegsD hMemD (by dsimp only [nextA]; dsimp only [bRem] at hTime_ret; omega)
          · -- `haltSite`:
            have hcAT_lt : c_A.time < T_A := by omega
            obtain ⟨c_done, hExH, hpcDone, hmemDone, _, htcDone, htDone, hAPDone, hALDone, hFrDone⟩ := hStubL (by omega)
            have hExA : ramExec (spec := G) w p_A T_A c_A = pure (some (outBits, c_A')) := by
              rw [ramExec_step w p_A T_A c_A hcAT_lt, hSW, pure_bind]
            obtain ⟨y, remB, hDecB⟩ := hPost
            have hDecEq : decodeOrDefault false outBits = decodeOrDefault dOut outBits := by unfold decodeOrDefault; rw [hDecB]
            have hGL_done := globalStateInv_of_mem_eq hGL hFrDone (by chain_not_mem) (by chain_not_mem)
              (by chain_not_mem) (fun cls => by chain_not_mem) hmemDone (by rw [htcDone])
            have hPL_done := hParentPres hPL (fun rg hS => by
              rw [hPrimCls0] at hS
              exact hFrDone rg (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl|rfl) <;> chain_saved_work hS))
              (fun addr _ => congrFun hmemDone addr)
            rw [hExH, hExA]; simp only [simulateQ_pure, foldSub_pure]; rw [← hDecEq]
            exact hExit (decodeOrDefault false outBits) st c0 c1 0 c_done hGL_done hPL_done
              ((hFrDone _ (by chain_not_mem)).trans hC0) ((hFrDone _ (by chain_not_mem)).trans hC1) hpcDone
              (by rw [hAPDone, hALDone]; exact hFitH)
              (fun x hx => by rw [hAPDone, hALDone] at hx; exact Nat.lt_of_lt_of_le (hIcoH x hx) hAddr)
              (by rw [hmemDone, hAPDone, hALDone, hUnpH]) (by omega) (Nat.zero_le _) }

/-- **Uniform-budget Bank-0 `AdvSub` base case (`advSubOfGameAdv`):** specialization of
`advSubOfGameAdvAt` at constant `fun _ => nAns`. -/
@[expose] def advSubOfGameAdv {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLawfulG : LawfulBitCodec G.Domain)
    {r_A w slotWords addrBound n nAns T_A Q_A Sp_A : ℕ}
    (p_A : RAMProgram r_A) (dOut : Bool)
    (oa : OracleComp (unifSpec + G) Bool)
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
      p_A T_A (fun _ => nAns) (RAMSnapshot.empty r_A) [])
    (hEq0 : eqOnAnsAt (spec := G) (fun _ => nAns) (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) oa)
    (hFitQ : AllQueriesFit n oa) :
    AdvSub (G := G) AE (fun _ => nAns) n Unit r_A w slotWords
      (fun mem regs =>
        (∀ a < addrBound, mem a = 0) ∧
        ∀ k : Fin r_A, regs k = 0)
      0 :=
  advSubOfGameAdvAt AE hLawfulG (fun _ => nAns) (fun _ => le_rfl) p_A dOut oa G_geom
    hAddr hSlotG hFitTot hSitesLt hHalts0 hCanon0 hEq0 hFitQ

end AdvSubAndBase

/-! ## §5. Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Satisfiability Witnesses -/

/-- Regime B (`w = 192`, `slotWords = 2 ^ 132`, accommodating `192 * 2 ^ 132` bits `≫ n = 2 ^ 130`)
satisfiability witness for `BankGeom`. -/
theorem bankGeom_regimeB : BankGeom 192 (2 ^ 132) where
  hw_lo := by decide
  hw_hi := le_refl 192
  hSlot_lo := by norm_num
  hSlot_fit := by unfold bankSz; norm_num

end Computational.Proofs.WordRAM.Link.BankedChainStep
