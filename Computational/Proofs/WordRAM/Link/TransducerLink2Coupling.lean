/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2Exec -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Two-Stage `CoupPure` Simulation & Honest `primBaseImpl` Transfer (`TransducerLink2Coupling`)

Untrusted leaf module (`0` `ReductionDsl` imports, `std3` axioms only) completing the end-to-end
2-stage coupling on top of `TransducerLink2Exec`:

1. **`ShortAnsNonemptyAt` & `min q_prim (2 ^ w - 1)` query bound (`§1`):**
   combines `Res2ForAbstract.queryCaps` (`≤ q_prim`) with `RAMStage1ChainHaltsByKind` +
   `PrimStepBudget.hQUnifFits` (`≤ 2 ^ w - 1`) so `(linkProg1, linkProg2)` never hit `abortPC` even
   without `SetupFits32 S`.
2. **Reusable relocated-phase `CoupPure` combinator (`relocPhase_coup_step`, `§2`):**
   wraps `relocProg_step_classify` + `emitDummy` + `withQueryCount` so every relocated phase of
   `R` (`initP`, `handlePreP`, `chDoneP`, `resumeP`, `handlePostP`, `finishP`) transfers remaining
   `regCap0` budget across arbitrary index families `i : I` (such as Stage-2 inputs `x₂`).
3. **Stage-1 & Stage-2 `CoupPure` inductions (`stage1_exec_coup`, `stage2_exec_coup`, `§3`):**
   couples `(linkProg1, linkProg2)` along `restrictAnsAt pqPrimAnsBudget` against
   `(R.eval1Kernel, R.eval2Kernel)` on `clampGameAns n ans₀ (evalOracleRAM ... p_A)`, extracting
   both worst-case `RAMPhaseHaltsStepAt` and honest `primBaseImpl P` game equality.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink2Coupling

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAns ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec WireCodec capDec capImpl capQ decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase nativeWire packBits ramCanonQueriesAt ramInstrPreCost ramKindIO
  ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax restrictAnsAt
  runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge unpackWords wordsFor
  writeWords)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthResponse Bytes CryptoWellFormedPrimitivesδ
  DRKey KemShCr KemShCrAdv KeyIndResponse MessageKeys PrimBaseSpec PrimQuery Primitives
  QueryBudget Setup aeadIndCpaExp authSpec isPrimQuery₀ kemShCrExp keyIndSpec primBaseImpl
  primImpl primQueryBudget primSpec sampleCoins32 sampleKemKeyGen sampleMessageKeys80)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame cpaAdvOf cpaWire instInhabitedPrimSpecRange
  keyIndGame shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded authWireMin pqxdhAddrBudget pqxdhTimeH
  primAnsBudget ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadEnc_byte_len_le encode_bool_len
  encode_bytes_len encode_option_some_len encode_prod_len primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CpaIn₂Honest
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind RAMStage1LoopHonestResp
  RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind RAMStage2PausedHonestResp
  RAMStage2PostLoopHaltsByKind RAMStage2PostLoopHonestResp Res2ForAbstract ShcrIn₁Honest
  ShcrIn₂Honest SpqrOutBoundedLinear UnitInHonest authNIO cpaChOK isGameKind isQueryBoundP_min
  isQueryBoundP_mono_pred pqPrimAnsBudget restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec ramRunWithin_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode IsRelocPreservedReg ModeSpec
  PhaseRel RAMDataFits capReg capReg_ne_fA capReg_ne_other_sys clsPredOne fA fR fR_ne_fA
  isRelocPreservedReg_fA isRelocPreservedReg_sys linkRegs modeNumClasses modeSpec_one
  packBits_length packBits_nil phaseRemComp ramDataFits_empty ramDataFits_ramLoad regALen regAOut regAPtr
  regBank regBankSz regCap0 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero relocOff relocProg relocProg_step_classify
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesShortUnderAt
  CoupPure Link2Params advQuerySitesAux adv_step_classify_at allQueriesShortUnderAt_of_answersFitAt
  compileAdvUnit copyMemRange coupPure_simulateQ_of_ansAt embA2 embA2_injective
  embA2_ne_abortLen embA2_ne_abortPtr eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left linkProg1 linkProg1_segments linkProg2 linkProg2_segments
  np_coupPure_iff np_ramRunHaltsAt_iff ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det
  ramCanonQueriesAt_of_rand regAbortLen regAbortPtr)
open Computational.Proofs.WordRAM.Link.TransducerLink2Exec (PrimLink2Layout PrimStepBudget
  advCompOfCfg bootAndPre2_done_exec bootAndPre2_paused_exec bootAndPreInit1_exec chDoneExit1_exec
  clampAdvComp_detStep clampAdvComp_haltSite clampAdvComp_querySite clampAdvComp_randStep
  clampGameAns clampGameAns_advGameBounded clampGameAns_eqOnAnsAt clampGameAns_shortAns emitDummy
  evalOracleRAM_eq_advCompOfCfg finExit2_exec fst_map_withQueryCount isQueryBoundP_emitDummy_iff
  isQueryBoundP_of_withQueryCount isQueryBoundP_phaseRemComp_emitDummy mkPrimLink2Layout
  mkPrimStepBudget primLink2Params ramPhaseHaltsAt_to_ramRunHaltsAt segFinPrep2_exec
  segHAndFinPrep2_from_h_exec segHPre1_exec segPostInit1_exec segPostPost2_exec segPostPre1_cont_exec
  segPostPre1_pause_exec segPostRes2_exec segQPre1_pos_exec segQPre2_pos_exec stepFuel_le_unif
  withQueryCount withQueryCount_bind)

local macro "tl2c_nmem" : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    try dsimp only [regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, NativePhaseReloc.regCap1, NativePhaseReloc.regCap2, NativePhaseReloc.regCap3,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3]
    repeat' (apply And.intro)
    all_goals (first
      | exact embA2_ne_abortPtr _
      | exact (embA2_ne_abortPtr _).symm
      | exact embA2_ne_abortLen _
      | exact (embA2_ne_abortLen _).symm
      | (try dsimp only [embA2, regAbortPtr, regAbortLen]
         first
          | (apply sysReg_ne; decide)
          | exact sysReg_ne_fA _ _ _
          | exact (sysReg_ne_fA _ _ _).symm
          | exact sysReg_ne_fR _ _ _
          | exact (sysReg_ne_fR _ _ _).symm
          | exact capReg_ne_fA _ _
          | exact (capReg_ne_fA _ _).symm
          | (apply capReg_ne_other_sys; decide)
          | (apply Ne.symm; apply capReg_ne_other_sys; decide)
          | exact fR_ne_fA _ _
          | exact (fR_ne_fA _ _).symm
          | assumption))))

private theorem ptr_add_wordsFor_le_of_Ico {w ptr len B : ℕ} (hw : 0 < w) (hPos : 1 ≤ len)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < B) :
    ptr + wordsFor w len ≤ B := by
  have hWPos : 1 ≤ wordsFor w len := by
    unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by omega]
    exact (Nat.le_div_iff_mul_le hw).2 (by omega)
  have hLast := hRange (ptr + wordsFor w len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  omega

private theorem writeWords_congr_at {m₁ m₂ : ℕ → ℕ} {outR a : ℕ} {ws : List ℕ}
    (hm : m₁ a = m₂ a) :
    writeWords m₁ outR ws a = writeWords m₂ outR ws a := by
  by_cases hIn : outR ≤ a ∧ a < outR + ws.length
  · obtain ⟨idx, hidx, rfl⟩ : ∃ idx < ws.length, a = outR + idx := ⟨a - outR, by omega, by omega⟩
    rw [NativePhaseReloc.writeWords_in _ _ _ idx hidx, NativePhaseReloc.writeWords_in _ _ _ idx hidx]
  · rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega), hm]

private theorem cap_inl_query_unwrap {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {n : ℕ} {k : unifSpec.Range n → OracleComp (unifSpec + W) α} {b : ℕ}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (query (spec := unifSpec + W) (.inl n) >>= k)) (fun q => q.isRight = true) b) (v : unifSpec.Range n) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (k v)) (fun q => q.isRight = true) b := by
  rw [simulateQ_bind, simulateQ_HasQuery_query] at h
  dsimp only [restrictAnsAt] at h
  change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl n)) >>= _) _ _ at h
  rw [isQueryBoundP_query_bind_iff] at h
  simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
  exact h v

private theorem queryBind_eq_liftM_bind {ι : Type} {S : OracleSpec ι} {α : Type}
    (i : S.Domain) (k : S.Range i → OracleComp S α) :
    OracleComp.queryBind i k = (liftM (S.query i) >>= k) := rfl

private theorem remUpd_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {gq : G.Domain} {k_kind : Fin 2} (hkEq : k_kind.val = g.kind gq)
    {k_cont : G.Range gq → OracleComp (unifSpec + G) Bool} {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k)) :
    0 < rem k_kind ∧
      ∀ (a : G.Range gq) (k' : Fin 2),
        IsQueryBoundP (k_cont a) (fun q => isGameKind g k'.val q = true)
          (Function.update rem k_kind (rem k_kind - 1) k') := by
  have hkRem := hRem k_kind
  rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hkRem
  have hIsK : isGameKind g k_kind.val (.inr gq) = true := by simp [isGameKind, hkEq]
  simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
  refine ⟨hkRem.1, fun a k' => ?_⟩
  by_cases hkk : k' = k_kind
  · subst hkk; rw [Function.update_self]; exact hkRem.2 a
  · rw [Function.update_of_ne hkk]
    have hk' := hRem k'
    rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk'
    have hNotK : isGameKind g k'.val (.inr gq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; intro heq; apply hkk; ext; omega
    simp only [hNotK, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk'
    exact hk' a

private theorem remInl_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {u : ℕ} {k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool}
    {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inl u : (unifSpec + G).Domain) k_oa)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k))
    (r : unifSpec.Range u) (k : Fin 2) :
    IsQueryBoundP (k_oa r) (fun q => isGameKind g k.val q = true) (rem k) := by
  have hk := hRem k
  rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk
  simpa [isGameKind] using hk.2 r

private theorem tc_sub_step {α : Type} [DecidableEq α] {s₁ s₂ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₁ ⊆ b) : s₂ ⊆ b := fun _ hx =>
  (Finset.mem_union.1 (h₁ hx)).elim (fun h => h₂ h) id

private theorem tc_sub_union {α : Type} [DecidableEq α] {s₁ s₂ s₃ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₃ ⊆ s₂ ∪ b) : s₃ ⊆ s₁ ∪ b := fun _ hx =>
  (Finset.mem_union.1 (h₂ hx)).elim (fun h => h₁ h) (Finset.mem_union_right _)

private theorem fin2_le_max (f : Fin 2 → ℕ) (k : Fin 2) : f k ≤ max (f 0) (f 1) := by
  fin_cases k <;> simp

private theorem rem_update_le {rem counts : Fin 2 → ℕ} (hLe : ∀ k : Fin 2, rem k ≤ counts k)
    (k₀ k' : Fin 2) : Function.update rem k₀ (rem k₀ - 1) k' ≤ counts k' := by
  by_cases h : k' = k₀
  · subst h; simp only [Function.update_self]; have := hLe k'; omega
  · rw [Function.update_of_ne h]; exact hLe k'

private theorem params_geom (P : Link2Params) :
    P.bankBase ≤ P.memTop ∧ P.bankBase + P.bankSize ≤ P.memTop ∧ P.saveWords ≤ P.memTop ∧
    P.bankBase ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.x2SaveBase ∧
    P.qSaveBase + P.saveWords ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.bSaveBase ∧
    P.ioOutBase ≤ P.qSaveBase := by
  dsimp [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
    Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
    Link2Params.ioOutBase]
  omega

private theorem aPtr_lt_of_halt {w ptr len bankBase : ℕ} {mem : ℕ → ℕ} {outBits : List Bool}
    {b : Bool} {rem_b : List Bool} (hw : 0 < w)
    (hUnp : unpackWords w mem ptr len = outBits)
    (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem_b))
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankBase) :
    ptr < bankBase := by
  have hLenPos : 1 ≤ outBits.length := by
    cases outBits with | nil => simp [BitCodec.decode] at hDec | cons _ _ => simp
  have hUL := unpackWords_length hw mem ptr len
  rw [hUnp] at hUL
  have hWPos : 1 ≤ wordsFor w len := by
    unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by omega]
    exact (Nat.le_div_iff_mul_le hw).2 (by omega)
  exact hRange ptr (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

/-! ## 1. `ShortAnsNonemptyAt` on `pqPrimAnsBudget` and `min q_prim (2 ^ w - 1)` query bounds -/

theorem pqPrim_shortAnsAt_iff (q : PrimQuery) (a : primSpec.Range q) :
    NativePhaseReloc.ShortAnsAt primSpec pqPrimAnsBudget q a ↔
      (BitCodec.encode a).length ≤ pqPrimAnsBudget q := by
  unfold NativePhaseReloc.ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤
      (BitCodec.encode q).length + pqPrimAnsBudget q ↔ _
  rw [List.length_append]
  omega

/-- Canonical dummy `PrimQuery` used by `emitDummy`. -/
@[expose] def dummyPrimQuery : PrimQuery := .isCanonical []

/-- Canonical short answer for `dummyPrimQuery` (`1` bit `≤ 2 ^ 17`). -/
@[expose] def dummyPrimAns : (specAnsAt primSpec pqPrimAnsBudget).Range dummyPrimQuery :=
  ⟨false, (pqPrim_shortAnsAt_iff dummyPrimQuery false).2 (by decide)⟩

/-- Every `PrimQuery` has at least one answer fitting within `pqPrimAnsBudget`. -/
theorem shortAnsNonemptyAt_pqPrim :
    NativePhaseReloc.ShortAnsNonemptyAt primSpec pqPrimAnsBudget := fun q => by
  cases q <;> refine ⟨default, (pqPrim_shortAnsAt_iff _ default).2 ?_⟩ <;>
    (dsimp only [pqPrimAnsBudget, default, instInhabitedPrimSpecRange, BitCodec.encode, SignalPqxdh.NativeCodecs.enc];
     first | decide | (simp only [MainSecurity.instBitCodecList.encodeList, List.length_cons, List.length_nil]; omega))

private theorem isQueryBoundP_mono_bound {ι : Type} {T : OracleSpec ι} {α : Type}
    (X : OracleComp T α) {p : ι → Prop} [DecidablePred p] :
    ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → IsQueryBoundP X p b₁ → IsQueryBoundP X p b₂ := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind i mx ih =>
      intro b₁ b₂ hle h
      obtain ⟨h0, hCont⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨h0.imp id fun hp => by omega, fun u => ih u ?_ (hCont u)⟩
      split_ifs <;> omega

private theorem isQueryBoundP_of_bind_left {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ}, IsQueryBoundP (M >>= N) p b → IsQueryBoundP M p b := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro b h
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem isQueryBoundP_bind_add {ι : Type} {S : OracleSpec ι} {α β : Type}
    (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β) :
    ∀ {a b : ℕ},
      IsQueryBoundP M (fun t => t.isRight = true) a →
      (∀ x ∈ support M, IsQueryBoundP (N x) (fun t => t.isRight = true) b) →
      IsQueryBoundP (M >>= N) (fun t => t.isRight = true) (a + b) := by
  induction M using OracleComp.inductionOn with
  | pure x =>
      intro a b _ hN
      simpa using isQueryBoundP_mono_bound (N x) (Nat.le_add_left b a) (hN x (by simp))
  | query_bind i mx ih =>
      intro a b hM hN
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      rw [isQueryBoundP_query_bind_iff] at hM
      rcases i with u | q
      · simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hM ⊢
        exact fun r => ih r (hM r)
          (fun x hx => hN x (by rw [mem_support_bind_iff]; exact ⟨r, by simp, hx⟩))
      · simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hM ⊢
        refine ⟨by omega, fun v => ?_⟩
        have hEq : a - 1 + b = a + b - 1 := by omega
        rw [← hEq]
        exact ih v (hM.2 v)
          (fun x hx => hN x (by rw [mem_support_bind_iff]; exact ⟨v, by simp, hx⟩))

private theorem isQueryBoundP_bind_pure {ι : Type} {T : OracleSpec ι} {α β : Type}
    (X : OracleComp T α) (f : α → β) (p : ι → Prop) [DecidablePred p] (b : ℕ)
    (h : IsQueryBoundP X p b) :
    IsQueryBoundP (X >>= fun x => pure (f x)) p b := by
  have hEq : (X >>= fun x => pure (f x)) = f <$> X := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hEq, isQueryBoundP_map_iff]
  exact h

/-- `ramRunHaltsAt` bounds `.inr` queries of `simulateQ (restrictAnsAt ansW) (ramRunWithin ...)` by
`Q - c.queries`. -/
private theorem ramRunWithin_isQueryBoundP_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} {w maxT Q S : ℕ} {ansW : W.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      NativePhaseReloc.ramRunHaltsAt W w p maxT Q S ansW memOK post fuel c →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW)
          (ramRunWithin (spec := W) w RAMMacros.none p maxT fuel c))
        (fun t => t.isRight = true) (Q - c.queries)
  | 0, _, h => False.elim h
  | fuel + 1, c, h => by
      obtain ⟨_, hcq, _, _, hPreOK, hStep⟩ := h
      unfold ramRunWithin ramStepWithin
      rcases hp : p[c.pc]? with _ | instr
      · simp
      · dsimp only
        split_ifs with hpre
        · rw [bind_assoc, simulateQ_bind]
          cases instr with
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
          | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              have hStepDet : ∀ s ∈ support
                  (simulateQ (restrictAnsAt (spec := W) ansW)
                    (MainSecurity.ramStep (spec := W) w RAMMacros.none p c)),
                  IsQueryBoundP
                    (simulateQ (restrictAnsAt (spec := W) ansW)
                      ((match s with
                        | RAMStep.next c' =>
                            if c'.time ≤ maxT then pure (RAMStep.next c') else pure RAMStep.fault
                        | RAMStep.halt out c' =>
                            if c'.time ≤ maxT then pure (RAMStep.halt out c')
                            else pure RAMStep.fault
                        | RAMStep.fault => pure RAMStep.fault) >>= fun st =>
                       match st with
                       | RAMStep.next c' => ramRunWithin (spec := W) w RAMMacros.none p maxT fuel c'
                       | RAMStep.halt out c' => pure (some (out, c'))
                       | RAMStep.fault => pure none))
                    (fun t => t.isRight = true) (Q - c.queries) := by
                intro s hs
                cases s with
                | fault => simp
                | halt out c' => dsimp only; split_ifs <;> simp
                | next c' =>
                    dsimp only
                    split_ifs with hT
                    · simp only [pure_bind]
                      have hMemStep : RAMStep.next c' ∈
                          NativePhaseReloc.supportAnsAt (spec := W) ansW
                            (ramStepWithin (spec := W) w RAMMacros.none maxT p c) := by
                        unfold NativePhaseReloc.supportAnsAt ramStepWithin
                        simp only [hp, hpre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
                        exact ⟨RAMStep.next c', hs, by simp [hT]⟩
                      have hcqEq : c'.queries = c.queries := by
                        unfold MainSecurity.ramStep at hs
                        rw [hp] at hs
                        first
                        | (dsimp only [RAMMacros.none] at hs; split_ifs at hs <;>
                            (simp at hs; try (subst hs; rfl)))
                        | (simp at hs; subst hs; rfl)
                      rw [← hcqEq]
                      exact ramRunWithin_isQueryBoundP_of_halts fuel c'
                        (hStep (RAMStep.next c') hMemStep)
                    · simp
              have hZeroQ : IsQueryBoundP
                  (simulateQ (restrictAnsAt (spec := W) ansW)
                    (MainSecurity.ramStep (spec := W) w RAMMacros.none p c))
                  (fun t => t.isRight = true) 0 := by
                unfold MainSecurity.ramStep; rw [hp]
                first
                | (dsimp only [RAMMacros.none]; split_ifs <;> simp)
                | simp
              have hAdd := isQueryBoundP_bind_add _ _ hZeroQ hStepDet
              rwa [Nat.zero_add] at hAdd
          | rand d src =>
              unfold MainSecurity.ramStep
              rw [hp]
              simp only [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]
              dsimp only [restrictAnsAt]
              change IsQueryBoundP
                (liftM ((unifSpec + specAnsAt W ansW).query (.inl (c.data.regs src))) >>= _) _ _
              rw [isQueryBoundP_query_bind_iff]
              simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or,
                ↓reduceIte, true_and]
              intro v
              split_ifs with hFV
              · change IsQueryBoundP
                  (simulateQ (restrictAnsAt ansW)
                    (if c.time + 1 ≤ maxT then
                      pure (RAMStep.next
                        { c with pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1 })
                    else pure RAMStep.fault) >>= _) _ _
                split_ifs with hTO
                · rw [simulateQ_pure, pure_bind]
                  have hMemStep : RAMStep.next
                      { c with pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1 } ∈
                      NativePhaseReloc.supportAnsAt (spec := W) ansW
                        (ramStepWithin (spec := W) w RAMMacros.none maxT p c) := by
                    unfold NativePhaseReloc.supportAnsAt ramStepWithin MainSecurity.ramStep
                    simp only [hp, hpre, ↓reduceIte, bind_assoc, simulateQ_bind,
                      simulateQ_HasQuery_query, mem_support_bind_iff]
                    exact ⟨v, by dsimp [NativePhaseReloc.restrictAnsAt]; simp, by simp [hFV, hTO]⟩
                  exact ramRunWithin_isQueryBoundP_of_halts fuel _ (hStep _ hMemStep)
                · rw [simulateQ_pure, pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
              · rw [simulateQ_pure, pure_bind, simulateQ_pure, pure_bind, simulateQ_pure]
                exact isQueryBoundP_pure _ _ _
          | query ptr len outR outLen =>
              have hqLt : c.queries + 1 ≤ Q := by
                unfold NativeRelocCap.ramQueryPreOK at hPreOK
                rw [hp] at hPreOK
                exact hPreOK.1
              unfold MainSecurity.ramStep
              rw [hp]
              dsimp only
              split_ifs with hFQ
              · rcases hDec : BitCodec.decode (α := W.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨wq, _⟩
                · simp
                · simp only [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]
                  dsimp only [restrictAnsAt]
                  rw [bind_map_left]
                  change IsQueryBoundP
                    (liftM ((unifSpec + specAnsAt W ansW).query (.inr wq)) >>= _) _ _
                  rw [isQueryBoundP_query_bind_iff]
                  simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte]
                  refine ⟨by omega, fun u => ?_⟩
                  split_ifs with hFO
                  · let c_q : RAMCfg r :=
                      { pc := c.pc + 1
                        data :=
                          { regs := Function.update c.data.regs outLen
                              (BitCodec.encode (⟨wq, u.1⟩ : Σ q', W.Range q')).length
                            mem := writeWords c.data.mem (c.data.regs outR)
                              (packBits w (BitCodec.encode (⟨wq, u.1⟩ : Σ q', W.Range q'))) }
                        time := c.time + 1 + wordsFor w (c.data.regs len) +
                          (packBits w (BitCodec.encode (⟨wq, u.1⟩ : Σ q', W.Range q'))).length
                        queries := c.queries + 1
                        touched := c.touched ∪
                          Finset.Ico (c.data.regs ptr)
                            (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                          Finset.Ico (c.data.regs outR)
                            (c.data.regs outR +
                              (packBits w (BitCodec.encode (⟨wq, u.1⟩ : Σ q', W.Range q'))).length) }
                    change IsQueryBoundP
                      (simulateQ (restrictAnsAt ansW)
                        (if c_q.time ≤ maxT then pure (RAMStep.next c_q) else pure RAMStep.fault) >>=
                        _) _ _
                    split_ifs with hTO
                    · rw [simulateQ_pure, pure_bind]
                      have hMemStep : RAMStep.next c_q ∈
                          NativePhaseReloc.supportAnsAt (spec := W) ansW
                            (ramStepWithin (spec := W) w RAMMacros.none maxT p c) := by
                        unfold NativePhaseReloc.supportAnsAt ramStepWithin MainSecurity.ramStep
                        simp only [hp, hpre, hFQ, hDec, ↓reduceIte, bind_assoc, simulateQ_bind,
                          simulateQ_HasQuery_query, mem_support_bind_iff]
                        exact ⟨u.1,
                          by
                            dsimp [NativePhaseReloc.restrictAnsAt]
                            rw [support_map]
                            exact ⟨⟨u.1, u.2⟩, by simp, rfl⟩,
                          by simp [hFO, hTO, c_q]⟩
                      have hSubEq : Q - (c_q.queries) = Q - c.queries - 1 := by
                        dsimp [c_q]; omega
                      rw [← hSubEq]
                      exact ramRunWithin_isQueryBoundP_of_halts fuel c_q (hStep _ hMemStep)
                    · rw [simulateQ_pure, pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
                  · rw [simulateQ_pure, pure_bind, simulateQ_pure, pure_bind, simulateQ_pure]
                    exact isQueryBoundP_pure _ _ _
              · simp
        · simp

/-- `RAMPhaseHaltsAt` bounds `.inr` queries of `evalRAMPhase` by `Q`. -/
private theorem evalRAMPhase_isQueryBoundP_of_halts
    {r : ℕ} {w T Q S bankSize : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs)
    (hAddr : ∀ out snap', post out snap' → ∀ a ∈ snap'.touched, a < bankSize) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))
      (fun t => t.isRight = true) Q := by
  obtain ⟨c₀, hLoad, _, hc0q, hRun⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hw shortAnsNonemptyAt_pqPrim hHalts hAddr
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  rw [simulateQ_bind]
  have hCont :
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀) >>=
        fun x => simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (match x with
           | some (out, c) => pure (out, ({ data := c.data, touched := c.touched } : RAMSnapshot r))
           | none => pure ([], RAMSnapshot.empty r))) =
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀) >>=
        fun x => pure (match x with
          | some (out, c) => (out, ({ data := c.data, touched := c.touched } : RAMSnapshot r))
          | none => ([], RAMSnapshot.empty r))) := by
    refine bind_congr fun x => ?_
    cases x <;> simp
  refine hCont.symm ▸ isQueryBoundP_bind_pure _ _ _ _
    (by simpa [hc0q] using ramRunWithin_isQueryBoundP_of_halts T c₀ hRun)

private theorem evalRAMPhase_supportAnsAt_post
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ x ∈ support
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs)),
      post x.1 x.2 := by
  intro x hx
  unfold evalRAMPhase at hx
  rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨o, ho, hxo⟩ := hx
  obtain ⟨out, c, rfl, _, _, _, hPost⟩ := hHalts o ho
  simp at hxo
  subst hxo
  exact hPost

private theorem stage2PostLoop_isQueryBoundP
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w n S_R bankSize qFin : ℕ} {qPostK : Fin 2 → ℕ}
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    (x₂ : In₂) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind wire R w RAMMacros.none 2 qPostK qFin n S_R
        pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (do
            let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa fuel snap
            let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
              snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
            pure (wire.cOut.decodeOut outBits)))
        (fun t => t.isRight = true) (fuel * max (qPostK 0) (qPostK 1) + qFin)
  | fuel, .pure b, _, snap, _, _, hLoop => by
      have hFin := match fuel, hLoop with | 0, h => h b (hcAOut b) | _ + 1, h => h.1 b (hcAOut b)
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind]; simp only [simulateQ_pure]
      exact isQueryBoundP_mono_bound _ (Nat.le_add_left qFin _)
        (isQueryBoundP_bind_pure _ _ _ _
          (evalRAMPhase_isQueryBoundP_of_halts hw hFin (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        (liftM ((unifSpec + primSpec).query (.inl u)) >>= fun r =>
          runRAMHandleLoop w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK wire.game)
            wire.game wire.cAOut (k_oa r) fuel snap >>= fun bs =>
            evalRAMPhase w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
      change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact fun r => stage2PostLoop_isQueryBoundP hw hS hEncQ hKindLt hcAOut x₂ fuel (k_oa r) rem snap
        (remInl_of_querySite rfl hRem r) (hFit r) hLoop
  | 0, .queryBind (.inr _) _, _, snap, _, _, hLoop => by
      have hFin := hLoop wire.cAOut.defaultVal (hcAOut _)
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
          (wire.cAOut.encode wire.cAOut.defaultVal ++ wire.cIn₂.encode x₂) >>= fun p =>
          pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind]; simp only [simulateQ_pure]
      exact isQueryBoundP_mono_bound _ (by omega)
        (isQueryBoundP_bind_pure _ _ _ _
          (evalRAMPhase_isQueryBoundP_of_halts hw hFin (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hStep := hLoop.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1)
      have hStepQ := evalRAMPhase_isQueryBoundP_of_halts hw hStep (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hStepPost := evalRAMPhase_supportAnsAt_post hStep
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t) >>= fun p =>
            runRAMHandleLoop w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK wire.game)
              wire.game wire.cAOut (k_oa (wire.game.decR t p.1)) fuel p.2) >>= fun bs =>
            evalRAMPhase w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1))) _ _
      rw [bind_assoc, simulateQ_bind]
      have hMaxLe : qPostK k + (fuel * max (qPostK 0) (qPostK 1) + qFin) ≤
          (fuel + 1) * max (qPostK 0) (qPostK 1) + qFin := by
        have := fin2_le_max qPostK k; rw [Nat.succ_mul]; omega
      exact isQueryBoundP_mono_bound _ hMaxLe (isQueryBoundP_bind_add _ _ hStepQ fun p hp =>
        stage2PostLoop_isQueryBoundP hw hS hEncQ hKindLt hcAOut x₂ fuel
          (k_oa (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
          (hRemUpd _) (hFit.2 _) (hStepPost p hp).2.2)

private theorem stage1Loop_eval2_isQueryBoundP
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {w n nIO S_R bankSize qFuel₂ qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin 2 → ℕ} {chOK : Ch → Prop}
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    {x₂ : In₂} (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind wire R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (do
            let (_, mid) ← runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
              oa fuel snap
            R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (fuel * max (qPreK 0) (qPreK 1) + qCD + qRes +
          qFuel₂ * max (qPostK 0) (qPostK 1) + qFin)
  | fuel, .pure b, _, snap, _, _, hLoop => by
      have hCD := match fuel, hLoop with | 0, h => h b (hcAOut b) | _ + 1, h => h.1 b (hcAOut b)
      have hCDQ := evalRAMPhase_isQueryBoundP_of_halts hw hCD (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hCDPost := evalRAMPhase_supportAnsAt_post hCD
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
            (wire.cAOut.encode b) >>= fun p => pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>=
          fun cm => R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_bound _ (show qCD + qFin ≤ _ by omega)
        (isQueryBoundP_bind_add _ _ hCDQ fun p hp => ?_)
      simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_bind, simulateQ_pure]
      exact isQueryBoundP_bind_pure _ _ _ _
        (evalRAMPhase_isQueryBoundP_of_halts hw ((hCDPost p hp).2.2 x₂ hx₂)
          (fun _ _ hp' a ha => lt_trans (hp'.1 a ha) hS))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        ((liftM ((unifSpec + primSpec).query (.inl u)) >>= fun r =>
            runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
              R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_oa r) fuel snap) >>= fun cm =>
          R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
      change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact fun r => stage1Loop_eval2_isQueryBoundP hw hS hEncQ hKindLt hcAOut hx₂ fuel (k_oa r) rem snap
        (remInl_of_querySite rfl hRem r) (hFit r) hLoop
  | 0, .queryBind (.inr _) _, _, snap, _, _, hLoop => by
      have hCD := hLoop wire.cAOut.defaultVal (hcAOut _)
      have hCDQ := evalRAMPhase_isQueryBoundP_of_halts hw hCD (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hCDPost := evalRAMPhase_supportAnsAt_post hCD
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
            (wire.cAOut.encode wire.cAOut.defaultVal) >>= fun p =>
            pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done wire.cAOut.defaultVal p.2)) >>=
          fun cm => R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_bound _ (show qCD + qFin ≤ _ by omega)
        (isQueryBoundP_bind_add _ _ hCDQ fun p hp => ?_)
      simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_bind, simulateQ_pure]
      exact isQueryBoundP_bind_pure _ _ _ _
        (evalRAMPhase_isQueryBoundP_of_halts hw ((hCDPost p hp).2.2 x₂ hx₂)
          (fun _ _ hp' a ha => lt_trans (hp'.1 a ha) hS))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hPre := hLoop.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1)
      have hPreQ := evalRAMPhase_isQueryBoundP_of_halts hw hPre (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hPrePost := evalRAMPhase_supportAnsAt_post hPre
      change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t) >>= fun p =>
            match p.1 with
            | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t p.2 k_oa)
            | false :: respBits =>
                runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
                  R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_oa (wire.game.decR t respBits)) fuel p.2
            | [] =>
                runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
                  R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_oa (wire.game.decR t [])) fuel p.2) >>=
          fun cm => R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      have hMaxLe : qPreK k + (fuel * max (qPreK 0) (qPreK 1) + qCD + qRes +
            qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) ≤
          (fuel + 1) * max (qPreK 0) (qPreK 1) + qCD + qRes +
            qFuel₂ * max (qPostK 0) (qPostK 1) + qFin := by
        have := fin2_le_max qPreK k; rw [Nat.succ_mul]; omega
      refine isQueryBoundP_mono_bound _ hMaxLe (isQueryBoundP_bind_add _ _ hPreQ fun p hp => ?_)
      have hp' := hPrePost p hp
      rcases hOut : p.1 with _ | ⟨hd, tl⟩
      · rw [hOut] at hp'; exact False.elim hp'.2
      · cases hd
        · rw [hOut] at hp'; dsimp only
          exact stage1Loop_eval2_isQueryBoundP hw hS hEncQ hKindLt hcAOut hx₂ fuel
            (k_oa (wire.game.decR t tl)) (Function.update rem k (rem k - 1)) p.2
            (hRemUpd _) (hFit.2 _) hp'.2.2
        · rw [hOut] at hp'; simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]; rw [simulateQ_bind]
          have hRes := hp'.2.2 x₂ hx₂
          have hResQ := evalRAMPhase_isQueryBoundP_of_halts hw hRes (fun _ _ hr a ha => lt_trans (hr.1 a ha) hS)
          have hResPost := evalRAMPhase_supportAnsAt_post hRes
          exact isQueryBoundP_mono_bound _
            (show qRes + (qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) ≤ _ by omega)
            (isQueryBoundP_bind_add _ _ hResQ fun pr hpr =>
              stage2PostLoop_isQueryBoundP hw hS hEncQ hKindLt hcAOut x₂ qFuel₂
                (k_oa (wire.game.decR t pr.1)) (Function.update rem k (rem k - 1)) pr.2
                (hRemUpd _) (hFit.2 _) (hResPost pr hpr).2.2)

private theorem fin2_dec_weight_le (rem : Fin 2 → ℕ) (w0 w1 : ℕ) (k : Fin 2) (hkPos : 0 < rem k) :
    (match k.val with | 0 => w0 | _ => w1) +
      (Function.update rem k (rem k - 1) 0 * w0 + Function.update rem k (rem k - 1) 1 * w1) =
    rem 0 * w0 + rem 1 * w1 := by
  rcases k with ⟨_ | _ | _, hk2⟩
  · have h0 : Function.update rem ⟨0, hk2⟩ (rem ⟨0, hk2⟩ - 1) 0 = rem 0 - 1 := by simp
    have h1 : Function.update rem ⟨0, hk2⟩ (rem ⟨0, hk2⟩ - 1) 1 = rem 1 := by
      exact Function.update_of_ne (by intro h; cases h) _ _
    rw [h0, h1]
    dsimp only
    cases hr : rem 0 with
    | zero => simp [hr] at hkPos
    | succ m => simp [Nat.succ_mul]; omega
  · have h0 : Function.update rem ⟨1, hk2⟩ (rem ⟨1, hk2⟩ - 1) 0 = rem 0 := by
      exact Function.update_of_ne (by intro h; cases h) _ _
    have h1 : Function.update rem ⟨1, hk2⟩ (rem ⟨1, hk2⟩ - 1) 1 = rem 1 - 1 := by simp
    rw [h0, h1]
    dsimp only
    cases hr : rem 1 with
    | zero => simp [hr] at hkPos
    | succ m => simp [Nat.succ_mul]; omega
  · omega

private theorem stage2PostLoop_isQueryBoundP_split
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {w n S_R bankSize qFin : ℕ} {qPostK : Fin 2 → ℕ}
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    (x₂ : In₂) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind wire R w RAMMacros.none 2 qPostK qFin n S_R pqPrimAnsBudget
        x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMHandleLoop w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa fuel snap >>=
            fun bs => evalRAMPhase w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1)))
        (fun t => t.isRight = true) (rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin)
  | fuel, .pure b, _, snap, _, _, hLoop => by
      have hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R
          pqPrimAnsBudget
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ out tail, wire.cOut.decode outBits = some (out, tail)))
          snap (wire.cAOut.encode b ++ wire.cIn₂.encode x₂) := by
        cases fuel with
        | zero => exact hLoop b (hcAOut b)
        | succ _ => exact hLoop.1 b (hcAOut b)
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
            (wire.cAOut.encode b ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind]
      simp only [simulateQ_pure]
      exact isQueryBoundP_mono_bound _ (Nat.le_add_left qFin _)
        (isQueryBoundP_bind_pure _ _ _ _
          (evalRAMPhase_isQueryBoundP_of_halts hw hFin
            (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          (liftM ((unifSpec + primSpec).query (.inl u)) >>= fun r =>
            runRAMHandleLoop w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut (k_oa r) fuel snap >>=
              fun bs => evalRAMPhase w RAMMacros.none R.finishP R.tFin bs.2
                (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
                pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind, simulateQ_spec_query]
      dsimp only [restrictAnsAt]
      change IsQueryBoundP
        (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and]
      intro r
      exact stage2PostLoop_isQueryBoundP_split hw hS hEncQ hKindLt hcAOut x₂ fuel (k_oa r) rem snap
        (fun k => by
          have hk := hRem k
          change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= k_oa) _ _ at hk
          rw [isQueryBoundP_query_bind_iff] at hk
          simpa [isGameKind] using hk.2 r)
        (hFit r) hLoop
  | 0, .queryBind (.inr _) _, _, snap, _, _, hLoop => by
      have hFin := hLoop wire.cAOut.defaultVal (hcAOut _)
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
            (wire.cAOut.encode wire.cAOut.defaultVal ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1))) _ _
      rw [simulateQ_bind]
      simp only [simulateQ_pure]
      exact isQueryBoundP_mono_bound _ (by omega)
        (isQueryBoundP_bind_pure _ _ _ _
          (evalRAMPhase_isQueryBoundP_of_halts hw hFin
            (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      have hkRem := hRem k
      change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= k_oa) _ _ at hkRem
      rw [isQueryBoundP_query_bind_iff] at hkRem
      have hIsK : isGameKind wire.game k.val (.inr t) = true := by simp [isGameKind, k]
      simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
      have hStep := hLoop.2 t k rfl hkRem.1 (by rw [hEncQ]; exact hFit.1)
      have hStepQ := evalRAMPhase_isQueryBoundP_of_halts hw hStep
        (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hStepPost := evalRAMPhase_supportAnsAt_post hStep
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t) >>= fun p =>
              runRAMHandleLoop w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut
                (k_oa (wire.game.decR t p.1)) fuel p.2) >>= fun bs =>
              evalRAMPhase w RAMMacros.none R.finishP R.tFin bs.2
                (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
                pure (wire.cOut.decodeOut p.1))) _ _
      rw [bind_assoc, simulateQ_bind]
      have hSplitLe :
          qPostK k +
            (Function.update rem k (rem k - 1) 0 * qPostK 0 +
              Function.update rem k (rem k - 1) 1 * qPostK 1 + qFin) ≤
          rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin := by
        have hEq := fin2_dec_weight_le rem (qPostK 0) (qPostK 1) k hkRem.1
        have hkEq : qPostK k = match k.val with | 0 => qPostK 0 | _ => qPostK 1 := by
          rcases k with ⟨_ | _ | _, hk2⟩ <;> [rfl; rfl; omega]
        rw [hkEq]; omega
      refine isQueryBoundP_mono_bound _ hSplitLe (isQueryBoundP_bind_add _ _ hStepQ fun p hp => ?_)
      have hp' := hStepPost p hp
      exact stage2PostLoop_isQueryBoundP_split hw hS hEncQ hKindLt hcAOut x₂ fuel
        (k_oa (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
        (fun k' => by
          by_cases hkk : k' = k
          · subst hkk; simpa using hkRem.2 (wire.game.decR t p.1)
          · rw [Function.update_of_ne hkk]
            have hk' := hRem k'
            change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= k_oa) _ _ at hk'
            rw [isQueryBoundP_query_bind_iff] at hk'
            have hNotK : isGameKind wire.game k'.val (.inr t) = false := by
              simp only [isGameKind, decide_eq_false_iff_not]
              intro heq; apply hkk; ext; exact heq.symm
            simp only [hNotK, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
              true_and] at hk'
            exact hk' (wire.game.decR t p.1))
        (hFit.2 _) hp'.2.2

private theorem stage1Loop_eval2_isQueryBoundP_split
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {w n nIO S_R bankSize qFuel₂ qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin 2 → ℕ} {chOK : Ch → Prop}
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    {x₂ : In₂} (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind wire R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (do
            let (_, mid) ← runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
              oa fuel snap
            R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
          qCD + qRes + qFin)
  | fuel, .pure b, _, snap, _, _, hLoop => by
      have hCD : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R
          pqPrimAnsBudget
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ ch tail, wire.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind wire R w RAMMacros.none qFin nIO S_R pqPrimAnsBudget b snap')
          snap (wire.cAOut.encode b) := by
        cases fuel with
        | zero => exact hLoop b (hcAOut b)
        | succ _ => exact hLoop.1 b (hcAOut b)
      have hCDQ := evalRAMPhase_isQueryBoundP_of_halts hw hCD
        (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hCDPost := evalRAMPhase_supportAnsAt_post hCD
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
              (wire.cAOut.encode b) >>= fun p =>
              pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= fun cm =>
            R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_bound _ (show qCD + qFin ≤ _ by omega)
        (isQueryBoundP_bind_add _ _ hCDQ fun p hp => ?_)
      simp only [pure_bind]
      have hDone := (hCDPost p hp).2.2 x₂ hx₂
      unfold TwoStageRAMTransducer.eval2Kernel
      dsimp only
      simp only [simulateQ_bind, simulateQ_pure]
      exact isQueryBoundP_bind_pure _ _ _ _
        (evalRAMPhase_isQueryBoundP_of_halts hw hDone
          (fun _ _ hp' a ha => lt_trans (hp'.1 a ha) hS))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          ((liftM ((unifSpec + primSpec).query (.inl u)) >>= fun r =>
              runRAMStage1Loop w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh
                wire.cAOut (k_oa r) fuel snap) >>= fun cm =>
            R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]
      dsimp only [restrictAnsAt]
      change IsQueryBoundP
        (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and]
      intro r
      exact stage1Loop_eval2_isQueryBoundP_split hw hS hEncQ hKindLt hcAOut hx₂ fuel (k_oa r) rem snap
        (fun k => by
          have hk := hRem k
          change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= k_oa) _ _ at hk
          rw [isQueryBoundP_query_bind_iff] at hk
          simpa [isGameKind] using hk.2 r)
        (hFit r) hLoop
  | 0, .queryBind (.inr _) _, _, snap, _, _, hLoop => by
      have hCD := hLoop wire.cAOut.defaultVal (hcAOut _)
      have hCDQ := evalRAMPhase_isQueryBoundP_of_halts hw hCD
        (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hCDPost := evalRAMPhase_supportAnsAt_post hCD
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
              (wire.cAOut.encode wire.cAOut.defaultVal) >>= fun p =>
              pure (wire.cCh.decodeOut p.1,
                RAMTransducerMid.done wire.cAOut.defaultVal p.2)) >>= fun cm =>
            R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_bound _ (show qCD + qFin ≤ _ by omega)
        (isQueryBoundP_bind_add _ _ hCDQ fun p hp => ?_)
      simp only [pure_bind]
      have hDone := (hCDPost p hp).2.2 x₂ hx₂
      unfold TwoStageRAMTransducer.eval2Kernel
      dsimp only
      simp only [simulateQ_bind, simulateQ_pure]
      exact isQueryBoundP_bind_pure _ _ _ _
        (evalRAMPhase_isQueryBoundP_of_halts hw hDone
          (fun _ _ hp' a ha => lt_trans (hp'.1 a ha) hS))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      have hkRem := hRem k
      change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= k_oa) _ _ at hkRem
      rw [isQueryBoundP_query_bind_iff] at hkRem
      have hIsK : isGameKind wire.game k.val (.inr t) = true := by simp [isGameKind, k]
      simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
      have hPre := hLoop.2 t k rfl hkRem.1 (by rw [hEncQ]; exact hFit.1)
      have hPreQ := evalRAMPhase_isQueryBoundP_of_halts hw hPre
        (fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
      have hPrePost := evalRAMPhase_supportAnsAt_post hPre
      have hRemUpd : ∀ a : G.Range t, ∀ k' : Fin 2,
          IsQueryBoundP (k_oa a) (fun q => isGameKind wire.game k'.val q = true)
            (Function.update rem k (rem k - 1) k') := fun a k' => by
        by_cases hkk : k' = k
        · subst hkk; simpa using hkRem.2 a
        · rw [Function.update_of_ne hkk]
          have hk' := hRem k'
          change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= k_oa) _ _ at hk'
          rw [isQueryBoundP_query_bind_iff] at hk'
          have hNotK : isGameKind wire.game k'.val (.inr t) = false := by
            simp only [isGameKind, decide_eq_false_iff_not]
            intro heq; apply hkk; ext; exact heq.symm
          simp only [hNotK, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
            true_and] at hk'
          exact hk' a
      change IsQueryBoundP
        (simulateQ (restrictAnsAt pqPrimAnsBudget)
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t) >>= fun p =>
              match p.1 with
              | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t p.2 k_oa)
              | false :: respBits =>
                  runRAMStage1Loop w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh
                    wire.cAOut (k_oa (wire.game.decR t respBits)) fuel p.2
              | [] =>
                  runRAMStage1Loop w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh
                    wire.cAOut (k_oa (wire.game.decR t [])) fuel p.2) >>= fun cm =>
            R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂)) _ _
      rw [bind_assoc, simulateQ_bind]
      have hSplitLe :
          qPreK k +
            (Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) +
              Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) +
              qCD + qRes + qFin) ≤
          rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
            qCD + qRes + qFin := by
        have hEq := fin2_dec_weight_le rem (max (qPreK 0) (qPostK 0))
          (max (qPreK 1) (qPostK 1)) k hkRem.1
        have hkLe : qPreK k ≤ match k.val with
            | 0 => max (qPreK 0) (qPostK 0)
            | _ => max (qPreK 1) (qPostK 1) := by
          rcases k with ⟨_ | _ | _, hk2⟩
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_left _ _
          · omega
        omega
      refine isQueryBoundP_mono_bound _ hSplitLe (isQueryBoundP_bind_add _ _ hPreQ fun p hp => ?_)
      have hp' := hPrePost p hp
      rcases hOut : p.1 with _ | ⟨hd, tl⟩
      · rw [hOut] at hp'; exact False.elim hp'.2
      · cases hd
        · rw [hOut] at hp'
          dsimp only
          exact stage1Loop_eval2_isQueryBoundP_split hw hS hEncQ hKindLt hcAOut hx₂ fuel
            (k_oa (wire.game.decR t tl)) (Function.update rem k (rem k - 1)) p.2
            (hRemUpd _) (hFit.2 _) hp'.2.2
        · rw [hOut] at hp'
          simp only [pure_bind]
          have hRes := hp'.2.2 x₂ hx₂
          have hResQ := evalRAMPhase_isQueryBoundP_of_halts hw hRes
            (fun _ _ hr a ha => lt_trans (hr.1 a ha) hS)
          have hResPost := evalRAMPhase_supportAnsAt_post hRes
          unfold TwoStageRAMTransducer.eval2Kernel
          dsimp only
          rw [simulateQ_bind]
          have hPostLe :
              qRes + (Function.update rem k (rem k - 1) 0 * qPostK 0 +
                Function.update rem k (rem k - 1) 1 * qPostK 1 + qFin) ≤
              Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) +
                Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) +
                qCD + qRes + qFin := by
            have h0 := Nat.mul_le_mul_left (Function.update rem k (rem k - 1) 0)
              (Nat.le_max_right (qPreK 0) (qPostK 0))
            have h1 := Nat.mul_le_mul_left (Function.update rem k (rem k - 1) 1)
              (Nat.le_max_right (qPreK 1) (qPostK 1))
            omega
          refine isQueryBoundP_mono_bound _ hPostLe
            (isQueryBoundP_bind_add _ _ hResQ fun pr hpr => ?_)
          have hpr' := hResPost pr hpr
          exact stage2PostLoop_isQueryBoundP_split hw hS hEncQ hKindLt hcAOut x₂ qFuel₂
            (k_oa (wire.game.decR t pr.1)) (Function.update rem k (rem k - 1)) pr.2
            (hRemUpd _) (hFit.2 _) hpr'.2.2

/-- **Unconditional `min q_prim (2 ^ w - 1)` query bound (`eval12_isQueryBoundP_min`):**
combines `Res2ForAbstract.queryCaps` (`≤ q_prim`) with `RAMStage1ChainHaltsByKind` +
`PrimStepBudget.hQMinFits` (`min Q_unif Q_split ≤ 2 ^ w - 1`) without requiring `SetupFits32 S`. -/
theorem eval12_isQueryBoundP_min
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {w n nIO T_A T_H bankSize qFuel q_prim S_R : ℕ}
    {counts : Fin 2 → ℕ}
    {qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ} {chOK : Ch → Prop}
    (hw : 0 < w)
    (hSB : PrimStepBudget wire.game R w n nIO T_A T_H bankSize qFuel counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    (hChain : RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 qFuel qFuel counts
      qInit qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    {oa : OracleComp (unifSpec + G) Bool}
    (hB : AdvGameBounded wire.game qFuel counts n oa)
    {x₁ : In₁} {x₂ : In₂}
    (hx₁ : (wire.cIn₁.encode x₁).length ≤ nIO)
    (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO)
    (hQCap : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) q_prim) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) (min q_prim (2 ^ w - 1)) := by
  have hInit := hChain x₁ hx₁
  have hInitQ := evalRAMPhase_isQueryBoundP_of_halts hw hInit
    (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hInitPost := evalRAMPhase_supportAnsAt_post hInit
  have hUnif : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      (qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD +
        qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin) := by
    unfold TwoStageRAMTransducer.eval1Kernel
    rw [bind_assoc, simulateQ_bind]
    have hB0 := isQueryBoundP_bind_add _ _ hInitQ fun p₀ hp₀ =>
      stage1Loop_eval2_isQueryBoundP hw hSB.hSpaceLtBank hEncQ hKindLt hcAOut hx₂
        qFuel oa counts p₀.2 hB.2.1 hB.2.2 (hInitPost p₀ hp₀).2.2
    exact isQueryBoundP_mono_bound _ (by omega) hB0
  have hSplit : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) := by
    unfold TwoStageRAMTransducer.eval1Kernel
    rw [bind_assoc, simulateQ_bind]
    have hB0 := isQueryBoundP_bind_add _ _ hInitQ fun p₀ hp₀ =>
      stage1Loop_eval2_isQueryBoundP_split hw hSB.hSpaceLtBank hEncQ hKindLt hcAOut hx₂
        qFuel oa counts p₀.2 hB.2.1 hB.2.2 (hInitPost p₀ hp₀).2.2
    exact isQueryBoundP_mono_bound _ (by omega) hB0
  have hMinFits : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) (2 ^ w - 1) :=
    isQueryBoundP_mono_bound _ hSB.hQMinFits (isQueryBoundP_min _ hUnif hSplit)
  exact isQueryBoundP_min _ hQCap hMinFits

/-! ## 2. Reusable relocated-phase `CoupPure` combinator (`relocPhase_coup_step`) -/

private theorem np_restrictAnsAt_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget =
      restrictAnsAt (spec := spec) ansBudget := by
  funext t
  cases t <;> rfl

/-- Support-aware refinement of `relocProg_exec_coup_tight` passing
`some (out_R, c_R_end) ∈ support (simulateQ (restrictAnsAt ansBudget) (ramExec w p_R maxTime_R c_R))`
into `hExit`. -/
private theorem relocProg_exec_coup_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q bankBase bankSize maxTime_R Q_R S_R maxTime_L : ℕ}
    {ansBudget : spec.Domain → ℕ} {mode : CapMode}
    {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {p_L : RAMProgram (linkRegs r_R r_A)}
    {basePC exitPC abortPC : ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β γ : Type} {Rel : Option (List Bool × RAMCfg (linkRegs r_R r_A)) → β → Prop}
    {F_R : Option (List Bool × RAMCfg r_R) →
      OracleComp (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget) β}
    (W_exit : List Bool → RAMCfg r_R →
      OracleComp (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget) γ)
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hQLen : ∀ {c_R' : RAMCfg r_R} {ptr len o ol : Fin r_R},
      RAMDataFits w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor w (c_R'.data.regs len)), x < bankSize) →
      (∃ q rem, BitCodec.decode (α := spec.Domain)
        (unpackWords w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min n_q (2 ^ w - 1)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      NativePhaseReloc.ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      (∀ j : Fin 4, j.val < modeNumClasses mode →
        IsQueryBoundP (phaseRemComp w p_R maxTime_R ansBudget W_exit c_R)
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A)),
        some (out_R, c_R_end) ∈ support
          (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_R maxTime_R c_R)) →
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        PhaseRel w bankBase bankSize c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        bankBase ≤ c_exit.data.regs regOutPtr →
        c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
          bankBase + bankSize →
        c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
          c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 →
        c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg) →
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          IsQueryBoundP (W_exit out_R c_R_end)
            (fun t => liftPred (clsPred j) t = true) (c_exit.data.regs (capReg j))) →
        (mode = .one ∧ clsPred = clsPredOne →
          c_exit.queries + c_exit.data.regs (capReg 0) =
            c_L.queries + c_L.data.regs (capReg 0)) →
        NativePhaseReloc.CoupPure Rel
          (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p_L maxTime_L c_exit))
          (F_R (some (out_R, c_R_end)))) →
      NativePhaseReloc.CoupPure Rel
        (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_L maxTime_L c_L))
        (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p_R maxTime_R c_R) >>= F_R)
  | 0, _, _, hH, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, hCap, hExit => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      have liftExit : ∀ {c_R' : RAMCfg r_R} {c_L' : RAMCfg (linkRegs r_R r_A)},
          (∀ out_R c_R_end,
            some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
              (ramExec (spec := spec) w p_R maxTime_R c_R')) →
            some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
              (ramExec (spec := spec) w p_R maxTime_R c_R))) →
          c_R.time ≤ c_R'.time → c_R.queries ≤ c_R'.queries →
          c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) + 16 * (c_R'.queries - c_R.queries) →
          c_L'.queries = c_L.queries + (c_R'.queries - c_R.queries) →
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
          (∀ a, a < bankBase ∨ bankBase + bankSize ≤ a → c_L'.data.mem a = c_L.data.mem a) →
          (∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg) →
          (mode = .one ∧ clsPred = clsPredOne →
            c_L'.queries + c_L'.data.regs (capReg 0) = c_L.queries + c_L.data.regs (capReg 0)) →
          ∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_ex : RAMCfg (linkRegs r_R r_A)),
            some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
              (ramExec (spec := spec) w p_R maxTime_R c_R')) →
            c_ex.pc = exitPC → c_R'.time ≤ c_R_end.time → c_R'.queries ≤ c_R_end.queries →
            c_R_end.time ≤ maxTime_R → c_R_end.queries ≤ Q_R →
            post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ → RAMDataFits w c_R_end.data →
            PhaseRel w bankBase bankSize c_R_end c_ex →
            unpackWords w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R →
            bankBase ≤ c_ex.data.regs regOutPtr →
            c_ex.data.regs regOutPtr + wordsFor w (c_ex.data.regs regOutLen) ≤ bankBase + bankSize →
            c_ex.time + 2 * wordsFor w (c_ex.data.regs regOutLen) ≤
              c_L'.time + 2 * (c_R_end.time - c_R'.time) + 16 * (c_R_end.queries - c_R'.queries) + 3 →
            c_ex.queries = c_L'.queries + (c_R_end.queries - c_R'.queries) →
            c_ex.touched ⊆ c_L'.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
            (∀ a, a < bankBase ∨ bankBase + bankSize ≤ a → c_ex.data.mem a = c_L'.data.mem a) →
            (∀ rg, IsRelocPreservedReg mode rg → c_ex.data.regs rg = c_L'.data.regs rg) →
            (∀ j : Fin 4, j.val < modeNumClasses mode →
              IsQueryBoundP (W_exit out_R c_R_end) (fun t => liftPred (clsPred j) t = true)
                (c_ex.data.regs (capReg j))) →
            (mode = .one ∧ clsPred = clsPredOne →
              c_ex.queries + c_ex.data.regs (capReg 0) = c_L'.queries + c_L'.data.regs (capReg 0)) →
            NativePhaseReloc.CoupPure Rel
              (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
                (ramExec (spec := spec) w p_L maxTime_L c_ex))
              (F_R (some (out_R, c_R_end))) :=
        fun hSupp ht1 hq1 htL1 hqL1 hTc1 hM1 hPr1 hCap1 out_R c_R_end c_ex hMem h1 htM hqM h2 h3
            h4 h5 h6 h7 h8 h9 ht2 hq2 hTc2 hM2 hPr2 hCap2 hSum2 =>
          hExit out_R c_R_end c_ex (hSupp _ _ hMem) h1 (by omega) (by omega) h2 h3 h4 h5 h6 h7 h8 h9
            (by omega) (by omega) (tc_sub_union hTc1 hTc2)
            (fun a ha => (hM2 a ha).trans (hM1 a ha)) (fun rg hP => (hPr2 rg hP).trans (hPr1 rg hP))
            hCap2 (fun hm => by have := hCap1 hm; have := hSum2 hm; omega)
      rcases relocProg_step_classify hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', hExecR, hExecL, hRel', hpc', hTStep, ⟨htLt, htLe⟩,
          ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExecR, hExecL, ⟨htEnd, hqEnd, _, _, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, ⟨hTEx, htLtEx⟩, ⟨hqREx, hqLEx⟩,
          hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨ptr, len, outR, outLen, q, rem, nextR, c_ab, hpR, hRangeIn, hDec, hSimR, hViol,
          _, _, _, _, _, _, _, _, _⟩ |
        ⟨q, nextR, nextL, hSimR, hSimL, _, hBr⟩
      · rw [hExecL, hExecR]
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel'
          hpc' (by omega) (fun j hj => by rw [hCapEq j hj]; unfold phaseRemComp; rw [← hExecR]; exact hCap j hj)
          (liftExit (fun _ _ hM => by rwa [hExecR]) (by omega) (by omega) (by omega) (by omega)
            hTc hMOut hPr (fun hm => by rw [hqL', hCapEq 0 (by rw [hm.1]; simp [modeNumClasses])]))
      · rw [hSimL, hSimR, bind_assoc]
        refine NativePhaseReloc.CoupPure.bind_query
          (Sum.inl (c_R.data.regs s) : (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget).Domain) fun v => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ := hBr v
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel'
          hpc' (by omega) (fun j hj => ?_)
          (liftExit (fun _ _ hM => by rw [hSimR, mem_support_bind_iff]; exact ⟨v, by simp, hM⟩)
            (by omega) (by omega) (by omega) (by omega) hTc hMOut hPr
            (fun hm => by rw [hqL', hCapEq 0 (by rw [hm.1]; simp [modeNumClasses])]))
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV
        rwa [hCapEq j hj]
      · have hMemH : some (out_R, c_R_end) ∈ support
            (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget)
              (ramExec (spec := spec) w p_R maxTime_R c_R)) := by rw [hExecR]; simp
        rw [hExecL, hExecR, simulateQ_pure, pure_bind]
        refine hExit out_R c_R_end c_exit hMemH hpcEx (by omega) (by omega) htEnd hqEnd hPost
          hFitsEnd hRelEnd hOutEq hOB1 hOB2 (by omega) (by omega) hTcEx hMOutEx hPrEx (fun j hj => ?_)
          (fun hm => by have := hCapEx 0 (by rw [hm.1]; simp [modeNumClasses]); omega)
        have hCj := hCap j hj; unfold phaseRemComp at hCj
        rw [hExecR, simulateQ_pure, pure_bind, isQueryBoundP_map_iff] at hCj
        rwa [hCapEx j hj]
      · exfalso
        refine hViol ⟨hQLen hFits hpR hRangeIn ⟨q, rem, hDec⟩, fun j hj hPj => ?_⟩
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        exact ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).1.elim
          (fun hNot => absurd hPj (by simpa [liftPred] using hNot)) id
      · rw [hSimL, hSimR, bind_assoc]
        refine NativePhaseReloc.CoupPure.bind_query
          (Sum.inr q : (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget).Domain) fun ans => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapUpd⟩ := hBr ans
        have hqLe' : (nextR ans).queries ≤ Q_R := by
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel'
          hpc' (by omega) (fun j hj => ?_)
          (liftExit (fun _ _ hM => by rw [hSimR, mem_support_bind_iff]; exact ⟨ans, by simp, hM⟩)
            (by omega) (by omega) (by omega) (by omega) hTc hMOut hPr (fun hm => by
              have hj0 : (0 : Fin 4).val < modeNumClasses mode := by rw [hm.1]; simp [modeNumClasses]
              have hc0 := hCapUpd 0 hj0; have hCj0 := hCap 0 hj0
              unfold phaseRemComp at hCj0; rw [hSimR, bind_assoc] at hCj0
              have hP0 : clsPred 0 q = true := by rw [hm.2]; rfl
              have hGt0 : 0 < c_L.data.regs (capReg 0) :=
                ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj0).1.elim
                  (fun hNot => absurd hP0 (by simpa [liftPred] using hNot)) id
              simp only [hP0, ↓reduceIte] at hc0; omega))
        have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
        have hSubA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 ans
        rwa [show (if liftPred (clsPred j) (.inr q) = true then c_L.data.regs (capReg j) - 1
          else c_L.data.regs (capReg j)) = (nextL ans).data.regs (capReg j) from by rw [hCapUpd j hj]; rfl] at hSubA

@[simp] private theorem withQueryCount_pure {ι : Type} {S : OracleSpec ι} {α : Type} (x : α) :
    withQueryCount (pure x : OracleComp (unifSpec + S) α) = pure (x, 0) := rfl

private theorem evalRAMPhase_withQueryCount_halt
    {r : ℕ} {w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    {c_R0 c_R_end : RAMCfg r} {out_R : List Bool}
    (hLoad : ramLoad w snap bs = some c_R0)
    (hc0q : c_R0.queries = 0)
    (hMem : some (out_R, c_R_end) ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) w p T c_R0))) :
    ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot r)), c_R_end.queries) ∈ support
      (withQueryCount
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))) := by
  have hExEq : ramExec (spec := primSpec) w p T c_R0 =
      ramRunWithin (spec := primSpec) w RAMMacros.none p T T c_R0 := by
    rw [ramRunWithin_eq_ramExec]; simp
  have hMemW : some (out_R, c_R_end) ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c_R0)) := by
    rwa [← hExEq]
  have hImg : some (out_R, c_R_end) ∈ Prod.fst '' support
      (withQueryCount (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c_R0))) := by
    rw [← support_map, fst_map_withQueryCount]
    exact hMemW
  obtain ⟨⟨o', k⟩, hWC, hFst⟩ := hImg
  dsimp only at hFst
  subst hFst
  have hkEq : ∀ (fuel : ℕ) (c : RAMCfg r) (k' : ℕ),
      (some (out_R, c_R_end), k') ∈ support
        (withQueryCount (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramRunWithin (spec := primSpec) w RAMMacros.none p T fuel c))) →
      c_R_end.queries = c.queries + k' := by
    intro fuel
    induction fuel with
    | zero => intro c k' h0; simp [ramRunWithin] at h0
    | succ f ih =>
        intro c k' hf
        simp only [ramRunWithin, simulateQ_bind, withQueryCount_bind, support_bind,
          Set.mem_iUnion, support_map, Set.mem_image] at hf
        obtain ⟨⟨st, k₁⟩, hst, ⟨⟨res, k₂⟩, hres, hPair⟩⟩ := hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
        have hSt : (∀ c', st = .next c' → c'.queries = c.queries + k₁) ∧
            (st = .halt out_R c_R_end → c_R_end.queries = c.queries + k₁) := by
          unfold ramStepWithin at hst
          rcases hp : p[c.pc]? with _ | ins
          · simp [hp] at hst; rcases hst with ⟨rfl, rfl⟩; simp
          · simp only [hp] at hst
            split_ifs at hst with hpre
            · rw [simulateQ_bind, withQueryCount_bind] at hst
              simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at hst
              obtain ⟨⟨s, ks₁⟩, hs, ⟨⟨st', ks₂⟩, hst', hEqS⟩⟩ := hst
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqS
              have hRaw : (∀ c', s = .next c' → c'.queries = c.queries + ks₁) ∧
                  (∀ o' c', s = .halt o' c' → c'.queries = c.queries + ks₁) := by
                unfold MainSecurity.ramStep at hs; rw [hp] at hs
                cases ins with
                | const _ _ | bin _ _ _ _ | branch _ _ | halt _ _ =>
                    dsimp only at hs; split_ifs at hs <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩; simp)
                | copy _ _ | load _ _ | store _ _ | jump _ =>
                    simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
                | «macro» _ _ _ _ _ =>
                    dsimp only at hs
                    split_ifs at hs <;> (simp [RAMMacros.none] at hs; rcases hs with ⟨rfl, rfl⟩; simp)
                | rand d src =>
                    simp only [simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
                      support_map, Set.mem_image] at hs
                    obtain ⟨⟨v, kv⟩, hv, ⟨⟨_, _⟩, hs', hE⟩⟩ := hs
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
                    have hkv0 : kv = 0 := by
                      have hSimR : simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
                          (query (spec := unifSpec + primSpec) (Sum.inl (c.data.regs src))) =
                          OracleComp.queryBind (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget)
                            (.inl (c.data.regs src)) pure := by
                        rw [simulateQ_HasQuery_query]; rfl
                      rw [hSimR] at hv
                      simp [withQueryCount] at hv
                      exact hv.symm
                    subst hkv0
                    split_ifs at hs' <;> (simp at hs'; rcases hs' with ⟨rfl, rfl⟩; simp)
                | query ptr len outR outLen =>
                    dsimp only at hs
                    split_ifs at hs
                    · rcases hDec : BitCodec.decode (α := primSpec.Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨wq, _⟩
                      · rw [hDec] at hs; simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
                      · rw [hDec] at hs
                        simp only [simulateQ_bind, withQueryCount_bind, support_bind,
                          Set.mem_iUnion, support_map, Set.mem_image] at hs
                        obtain ⟨⟨ans, ka⟩, ha, ⟨⟨_, _⟩, hs', hE⟩⟩ := hs
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
                        have hka1 : ka = 1 := by
                          have hSimQ : simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
                              (query (spec := unifSpec + primSpec) (Sum.inr wq)) =
                              OracleComp.queryBind
                                (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget)
                                (.inr wq) (fun u => pure u.1) := by
                            rw [simulateQ_HasQuery_query]
                            dsimp [restrictAnsAt]
                            rw [map_eq_bind_pure_comp]
                            rfl
                          rw [hSimQ] at ha
                          simp [withQueryCount] at ha
                          obtain ⟨_, _, rfl⟩ := ha
                          rfl
                        subst hka1
                        split_ifs at hs' <;> (simp at hs'; rcases hs' with ⟨rfl, rfl⟩; simp)
                    · simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
              cases s with
              | fault => simp at hst'; rcases hst' with ⟨rfl, rfl⟩; simp
              | next c₁ =>
                  dsimp only at hst'
                  split_ifs at hst'
                  · simp at hst'; rcases hst' with ⟨rfl, rfl⟩
                    exact ⟨(fun c' h => by injection h with h1; subst h1; simpa using hRaw.1 c₁ rfl),
                      (fun h => by cases h)⟩
                  · simp at hst'; rcases hst' with ⟨rfl, rfl⟩; simp
              | halt o₁ c₁ =>
                  dsimp only at hst'
                  split_ifs at hst'
                  · simp at hst'; rcases hst' with ⟨rfl, rfl⟩
                    exact ⟨(fun _ h => by cases h),
                      (fun h => by
                        injection h with h1 h2; subst h1; subst h2; simpa using hRaw.2 _ _ rfl)⟩
                  · simp at hst'; rcases hst' with ⟨rfl, rfl⟩; simp
            · simp at hst; rcases hst with ⟨rfl, rfl⟩; simp
        cases st with
        | fault => simp at hres
        | halt o' c' =>
            simp at hres
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hres
            have := hSt.2 rfl; omega
        | next c' =>
            have hc' := hSt.1 c' rfl
            have hih := ih c' k₂ hres
            omega
  have hkVal : k = c_R_end.queries := by
    have := hkEq T c_R0 k hWC
    omega
  subst hkVal
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  rw [simulateQ_bind, withQueryCount_bind]
  simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image]
  exact ⟨(some (out_R, c_R_end), c_R_end.queries), hWC,
    ((out_R, ⟨c_R_end.data, c_R_end.touched⟩), 0),
    by simp,
    by simp⟩

/-- **Reusable relocated-phase coupling step (`relocPhase_coup_step`):**
steps `ramExec` on `p_L` across `relocProg P.w (2 ^ P.w - 1) .one p_R basePC exitPC abortPC`
against `evalRAMPhase P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R`, while transporting any
indexed family `K i` (`i : I`) of remaining `IsQueryBoundP` obligations from `c_L.data.regs regCap0`
to `c_exit.data.regs regCap0`. -/
theorem relocPhase_coup_step
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {p_L : RAMProgram (linkRegs R.r (r_A + 2))}
    {p_R : RAMProgram R.r} {basePC exitPC abortPC maxTime_L T_R Q_R S_R : ℕ}
    {post : List Bool → RAMSnapshot R.r → Prop}
    {snap_R : RAMSnapshot R.r} {bs_R : List Bool}
    {c_R0 : RAMCfg R.r} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {β : Type} {Rel : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → β → Prop}
    {Cont_R : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) β}
    {I : Type} (i₀ : I) {γ : Type}
    {K : I → List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) γ}
    (hL : PrimLink2Layout P p_A)
    (hProg : ProgAt p_L basePC (relocProg P.w (2 ^ P.w - 1) .one p_R basePC exitPC abortPC))
    (hFitsSnap : RAMDataFits P.w snap_R.data)
    (hLoadR : ramLoad P.w snap_R bs_R = some c_R0)
    (hc0t : c_R0.time = 0) (hc0q : c_R0.queries = 0)
    (hRunR : NativePhaseReloc.ramRunHaltsAt primSpec P.w p_R T_R Q_R S_R pqPrimAnsBudget
      (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun out snap' => post out snap' ∧ 1 + wordsFor P.w out.length ≤ T_R) T_R c_R0)
    (hRel : PhaseRel P.w P.bankBase P.bankSize c_R0 c_L)
    (hpcL : c_L.pc = basePC)
    (hTimeL : c_L.time + 2 * T_R + 16 * Q_R + 3 ≤ maxTime_L)
    (hCapAll : ∀ i : I,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= K i))
        (fun t => t.isRight = true) (c_L.data.regs regCap0))
    (hExit : ∀ (out_R : List Bool) (snap_R' : RAMSnapshot R.r)
        (t_phase q_phase : ℕ) (c_exit : RAMCfg (linkRegs R.r (r_A + 2))),
      c_exit.pc = exitPC →
      t_phase ≤ T_R →
      q_phase ≤ Q_R →
      post out_R snap_R' →
      1 + wordsFor P.w out_R.length ≤ T_R →
      RAMDataFits P.w snap_R'.data →
      (∀ u : Fin R.r, c_exit.data.regs (fR u) = snap_R'.data.regs u) →
      (∀ a < P.bankSize, c_exit.data.mem (P.bankBase + a) = snap_R'.data.mem a) →
      c_exit.data.regs regZero = 0 →
      c_exit.data.regs regOne = 1 →
      c_exit.data.regs regBank = P.bankBase →
      c_exit.data.regs regBankSz = P.bankSize →
      (∀ j : Fin 4, Fits P.w (c_exit.data.regs (capReg j))) →
      (∀ q < wordsFor P.w (c_exit.data.regs regOutLen),
        c_exit.data.mem (c_exit.data.regs regOutPtr + q) < 2 ^ P.w) →
      unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
        (c_exit.data.regs regOutLen) = out_R →
      P.bankBase ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ P.ioOutBase →
      c_exit.time + 2 * wordsFor P.w (c_exit.data.regs regOutLen) ≤
        c_L.time + 2 * t_phase + 16 * q_phase + 3 →
      c_exit.queries = c_L.queries + q_phase →
      c_exit.queries + c_exit.data.regs regCap0 = c_L.queries + c_L.data.regs regCap0 →
      c_exit.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.memTop →
      (∀ addr, (addr < P.bankBase ∨ P.ioOutBase ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsRelocPreservedReg .one rg → c_exit.data.regs rg = c_L.data.regs rg) →
      (∀ i : I,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) (K i (out_R, snap_R')))
          (fun t => t.isRight = true) (c_exit.data.regs regCap0)) →
      CoupPure Rel
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w p_L maxTime_L c_exit))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (Cont_R (out_R, snap_R')))) :
    CoupPure Rel
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w p_L maxTime_L c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R)) := by
  have hw2 : 2 ≤ P.w := by have := hL.hw64; omega
  have hBankPos : 1 ≤ P.bankSize := by
    rw [hL.hBankSzEq]
    calc 1 ≤ 2 ^ 60 := by decide
      _ ≤ 2 ^ (P.w - 4) := Nat.pow_le_pow_right (by decide) (by have := hL.hw64; omega)
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by
    rw [hL.hBankBaseEq, hL.hBankSzEq]
    have h4 := hL.hFourBanksLt
    have hp := Nat.two_pow_pos (P.w - 4)
    omega
  have hMode : ModeSpec .one primSpec P.w clsPredOne := modeSpec_one primSpec (by omega)
  have hFitsR0 : RAMDataFits P.w c_R0.data :=
    ramDataFits_ramLoad hFitsSnap hLoadR
  have hc0pc : c_R0.pc = 0 := by
    unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  let E_exec := simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
    (ramExec (spec := primSpec) P.w p_R T_R c_R0)
  have hEvalEq : simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R) =
      (E_exec >>= fun o =>
        simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (Cont_R (match o with
            | some (out, c') => (out, ⟨c'.data, c'.touched⟩)
            | none => ([], RAMSnapshot.empty R.r)))) := by
    unfold evalRAMPhase
    rw [ramRunPhase_eq_ramExec, hLoadR]
    dsimp only
    rw [bind_assoc, simulateQ_bind]
    refine bind_congr fun o => ?_
    cases o <;> simp
  rw [hEvalEq]
  have hCapPhase : IsQueryBoundP E_exec (fun t => t.isRight = true) (c_L.data.regs regCap0) := by
    have h0 := hCapAll i₀
    rw [simulateQ_bind] at h0
    have hL0 := isQueryBoundP_of_bind_left _ _ _ h0
    unfold evalRAMPhase at hL0
    rw [ramRunPhase_eq_ramExec, hLoadR] at hL0
    dsimp only at hL0
    rw [simulateQ_bind] at hL0
    exact isQueryBoundP_of_bind_left _ _ _ hL0
  let W_exit : List Bool → RAMCfg R.r →
      OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) Unit :=
    fun _ c_R_end => emitDummy pqPrimAnsBudget dummyPrimQuery
      (c_L.data.regs regCap0 - (c_R_end.queries - c_R0.queries))
  have hQLen : ∀ {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      RAMDataFits P.w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor P.w (c_R'.data.regs len)), x < P.bankSize) →
      (∃ q rem, BitCodec.decode (α := primSpec.Domain)
        (unpackWords P.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min (2 ^ P.w - 1) (2 ^ P.w - 1) := by
    intro c_R' _ len _ _ hF _ _ _
    have hlt := hF.1 len
    unfold Fits at hlt
    omega
  have hpcL' : c_L.pc = basePC + relocOff .one p_R c_R0.pc := by
    simp [hc0pc, relocOff, hpcL]
  rw [← np_coupPure_iff]
  have hNP := np_restrictAnsAt_eq (spec := primSpec) pqPrimAnsBudget
  dsimp only [E_exec]
  rw [← hNP]
  refine relocProg_exec_coup_mem W_exit hw2 hBankPos hBankFit hMode hProg hQLen hRunR hFitsR0
    hRel hpcL'
    (by rw [hc0t, hc0q]; simpa using hTimeL)
    (fun j hj => ?_)
    (fun out_R c_R_end c_exit hMemSupp hpcEx _ _ htEnd hqEnd hPostW hFitsEnd hRelEnd hOutEq
      hOB1 hOB2 hTEx hqEx hTcEx hMOutEx hPrEx hCapEx hQCapSum => ?_)
  · simp [modeNumClasses] at hj
    subst hj
    have hCapReg0 : capReg (r_R := R.r) (r_A := r_A + 2) 0 = regCap0 := rfl
    rw [hCapReg0]
    simpa [W_exit] using
      isQueryBoundP_phaseRemComp_emitDummy dummyPrimQuery dummyPrimAns c_R0
        (c_L.data.regs regCap0) hCapPhase
  · rw [hNP, np_coupPure_iff]
    rw [hNP] at hMemSupp
    have hWC := evalRAMPhase_withQueryCount_halt hLoadR hc0q hMemSupp
    have hCapRem : c_L.data.regs regCap0 - c_R_end.queries ≤ c_exit.data.regs regCap0 := by
      have h0 := hCapEx 0 (by simp [modeNumClasses])
      dsimp only [W_exit] at h0
      rw [hc0q, Nat.sub_zero] at h0
      have hCapReg0 : capReg (r_R := R.r) (r_A := r_A + 2) 0 = regCap0 := rfl
      rw [hCapReg0] at h0
      exact (isQueryBoundP_emitDummy_iff dummyPrimAns _ _).1 h0
    have hWordsFit : ∀ q < wordsFor P.w (c_exit.data.regs regOutLen),
        c_exit.data.mem (c_exit.data.regs regOutPtr + q) < 2 ^ P.w := by
      intro q hq
      have hOffLt : c_exit.data.regs regOutPtr - P.bankBase + q < P.bankSize := by omega
      have hAddrEq : c_exit.data.regs regOutPtr + q =
          P.bankBase + (c_exit.data.regs regOutPtr - P.bankBase + q) := by omega
      rw [hAddrEq, hRelEnd.mem_eq _ hOffLt]
      exact hFitsEnd.2 _
    have hTcSub : c_exit.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.memTop := by
      intro x hx
      rcases Finset.mem_union.1 (hTcEx hx) with hxL | hxB
      · exact Finset.mem_union_left _ hxL
      · have := Finset.mem_Ico.1 hxB
        have hBankMT : P.bankBase + P.bankSize ≤ P.memTop := by
          dsimp [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
            Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
            Link2Params.ioOutBase]; omega
        exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
    refine hExit out_R ⟨c_R_end.data, c_R_end.touched⟩ c_R_end.time c_R_end.queries c_exit
      hpcEx htEnd hqEnd hPostW.1 hPostW.2 hFitsEnd
      hRelEnd.regs_eq hRelEnd.mem_eq hRelEnd.zero_ok hRelEnd.one_ok hRelEnd.bank_ok
      hRelEnd.banksz_ok hRelEnd.caps_fit hWordsFit hOutEq
      ⟨hOB1, by dsimp [Link2Params.ioOutBase]; exact hOB2⟩
      (by rw [hc0t, hc0q, Nat.sub_zero, Nat.sub_zero] at hTEx; exact hTEx)
      (by rw [hc0q, Nat.sub_zero] at hqEx; exact hqEx)
      (by
        have hCapReg0 : capReg (r_R := R.r) (r_A := r_A + 2) 0 = regCap0 := rfl
        have hs := hQCapSum ⟨rfl, rfl⟩
        rwa [hCapReg0] at hs)
      hTcSub
      (fun addr hA => hMOutEx addr (by dsimp [Link2Params.ioOutBase] at hA; exact hA))
      hPrEx
      (fun i => ?_)
    have hKi := hCapAll i
    rw [simulateQ_bind] at hKi
    obtain ⟨_, hRemI⟩ := isQueryBoundP_of_withQueryCount _ _ hWC hKi
    exact isQueryBoundP_mono_bound _ hCapRem hRemI

/-! ## 3. Stage-1 & Stage-2 `CoupPure` simulation along `pqPrimAnsBudget` -/

/-- Wire-codec properties shared by `shcrWire g` and `cpaWire (authGame S)`. -/
structure TwoStageNativeWire {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    (P : Link2Params)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (dCh : Ch) (dOut : Out) (dIn₂ : In₂)
    (ans₀ : (t : G.Domain) → G.Range t) : Prop where
  lawfulG : LawfulBitCodec G.Domain
  gq_enc_pos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length
  sigG : ∀ (q : G.Domain) (a : G.Range q),
    BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a
  encQ_eq : wire.game.encQ = BitCodec.encode
  kind_lt : ∀ t : G.Domain, wire.game.kind t < 2
  cIn₁_enc : wire.cIn₁.encode = BitCodec.encode
  cCh_dec : wire.cCh.decode = BitCodec.decode
  cCh_decOut : wire.cCh.decodeOut = decodeOrDefault dCh
  cIn₂_enc : wire.cIn₂.encode = BitCodec.encode
  cAOut_eq : wire.cAOut = nativeWire false
  cOut_dec : wire.cOut.decode = BitCodec.decode
  cOut_decOut : wire.cOut.decodeOut = decodeOrDefault dOut
  bridge₁_eq : wire.bridge₁ = unifBridge primSpec
  bridge₂_eq : wire.bridge₂ = unifBridge primSpec
  dIn₂_len : (BitCodec.encode dIn₂).length ≤ P.nIO
  ans₀_enc : ∀ t : G.Domain, P.dAnsBits = BitCodec.encode (ans₀ t)

private theorem TwoStageNativeWire.cAOut_len {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (b : Bool) :
    (wire.cAOut.encode b).length ≤ P.n := by
  rw [hW.cAOut_eq]
  change 1 ≤ P.n
  have := hL.hnMin; unfold ramWireMin at this; omega

private theorem stepFuel_le_split {ιG : Type} {G : OracleSpec ιG}
    {w tStep n : ℕ} {tStepK : List ℕ} {g : GameWireCodec G} {t : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind t = k.val) (hEnc : (g.encQ t).length ≤ n) :
    stepFuel w tStep tStepK g t ≤ tStepK.getD k.val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO
  cases hL : tStepK with
  | nil => simp [hL] at hLen
  | cons a rest =>
      dsimp only
      rw [← hL, hKind]
      have hGetD : tStepK.getD k.val tStep = tStepK.getD k.val 0 := by
        have hkLt : k.val < tStepK.length := by rw [hLen]; exact k.isLt
        simp [List.getD, List.getElem?_eq_getElem hkLt]
      rw [hGetD]
      have hDiv : (g.encQ t).length / w ≤ n / w := Nat.div_le_div_right hEnc
      have : MainSecurity.runnerIOK * ((g.encQ t).length / w + 1) ≤
          MainSecurity.runnerIOK * (n / w + 1) :=
        Nat.mul_le_mul_left MainSecurity.runnerIOK (by omega)
      exact le_trans (Nat.min_le_right _ _) (by omega)

private def tPot (R : TwoStageRAMTransducer) (w n : ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) +
    rem 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n)

private def qPot (qPreK qPostK : Fin 2 → ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1)

private theorem pot_step_le (c₀ c₁ : ℕ) (rem : Fin 2 → ℕ) (k : Fin 2)
    (hPos : 0 < rem k) (v : ℕ) (hv : v ≤ if k.val = 0 then c₀ else c₁) :
    v + (Function.update rem k (rem k - 1) 0 * c₀ +
      Function.update rem k (rem k - 1) 1 * c₁) ≤
      rem 0 * c₀ + rem 1 * c₁ := by
  rcases k with ⟨_ | _ | _, hk2⟩
  · have hEq0 : Function.update rem ⟨0, hk2⟩ (rem ⟨0, hk2⟩ - 1) 0 = rem 0 - 1 := rfl
    have hNe1 : (1 : Fin 2) ≠ ⟨0, hk2⟩ := by intro h; cases h
    have hEq1 : Function.update rem ⟨0, hk2⟩ (rem ⟨0, hk2⟩ - 1) 1 = rem 1 :=
      Function.update_of_ne hNe1 _ _
    rw [hEq0, hEq1]
    have hv' : v ≤ c₀ := by simpa using hv
    have hPos0 : 1 ≤ rem 0 := hPos
    have hMul : (rem 0 - 1) * c₀ + c₀ = rem 0 * c₀ := by
      conv_rhs => rw [← Nat.sub_add_cancel hPos0, Nat.add_mul, Nat.one_mul]
    omega
  · have hNe0 : (0 : Fin 2) ≠ ⟨1, hk2⟩ := by intro h; cases h
    have hEq0 : Function.update rem ⟨1, hk2⟩ (rem ⟨1, hk2⟩ - 1) 0 = rem 0 :=
      Function.update_of_ne hNe0 _ _
    have hEq1 : Function.update rem ⟨1, hk2⟩ (rem ⟨1, hk2⟩ - 1) 1 = rem 1 - 1 := rfl
    rw [hEq0, hEq1]
    have hv' : v ≤ c₁ := by simpa using hv
    have hPos1 : 1 ≤ rem 1 := hPos
    have hMul : (rem 1 - 1) * c₁ + c₁ = rem 1 * c₁ := by
      conv_rhs => rw [← Nat.sub_add_cancel hPos1, Nat.add_mul, Nat.one_mul]
    omega
  · omega

private theorem ramLoad_some_of_le_nIO {P : Link2Params} {r_A r : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) (snap : RAMSnapshot r) {bs : List Bool}
    (hbs : bs.length ≤ P.nIO) (hTc : snap.touched ⊆ Finset.Ico 0 P.memTop) :
    ∃ c₀ : RAMCfg r,
      ramLoad P.w snap bs = some c₀ ∧
      c₀.time = 0 ∧
      c₀.queries = 0 ∧
      c₀.touched ⊆ Finset.Ico 0 P.memTop := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  have hWS : (packBits P.w bs).length ≤ P.nIO := by
    rw [packBits_length hwPos]
    exact le_trans (NativePhaseReloc.wordsFor_le_self P.w bs.length) hbs
  have hFit1 : Fits P.w bs.length := by
    have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  have hFit2 : Fits P.w ((packBits P.w bs).length + 1) := by
    have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  have hBoth : Fits P.w bs.length ∧ Fits P.w ((packBits P.w bs).length + 1) := ⟨hFit1, hFit2⟩
  let c₀ : RAMCfg r :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits P.w bs)⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range ((packBits P.w bs).length + 1) }
  refine ⟨c₀, ?_, rfl, rfl, ?_⟩
  · unfold ramLoad; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hBoth h]
  · intro x hx
    rcases Finset.mem_union.1 hx with hxS | hxR
    · exact hTc hxS
    · have := Finset.mem_range.1 hxR
      have hWLe : (packBits P.w bs).length + 1 ≤ P.saveWords := by
        rw [packBits_length hwPos]
        have := wordsFor_mono P.w hbs
        dsimp [Link2Params.saveWords]; omega
      have hMT : P.saveWords ≤ P.memTop := by
        dsimp [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
          Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
          Link2Params.ioOutBase]; omega
      exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩

private theorem embA2_nodup (r_R r_A : ℕ) :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [regAPtr, regALen, regAOut, regRetIdx, sysReg, Fin.ext_iff]

private theorem embA2_disj_stubRegs {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ∉
      ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h | h)
  · exact sysReg_ne_fA 10 (by decide) (Fin.castAdd 2 j) h.symm
  · exact sysReg_ne_fA 11 (by decide) (Fin.castAdd 2 j) h.symm
  · exact sysReg_ne_fA 12 (by decide) (Fin.castAdd 2 j) h.symm
  · exact sysReg_ne_fA 13 (by decide) (Fin.castAdd 2 j) h.symm

private theorem randStep_mem_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A}
    {d s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hpA : p_A[c_A.pc]? = some (.rand d s))
    (htA : c_A.time + 1 ≤ T_A)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (v : Fin (c_A.data.regs s + 1)) :
    (c_A_next v).data.mem = c_A.data.mem := by
  have hMem : RAMStep.next (c_A_next v) ∈
      support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
    rw [hSW, mem_support_bind_iff]
    exact ⟨v, by simp, by simp⟩
  unfold ramStepWithin ramStep at hMem
  rw [hpA] at hMem
  simp only [ramInstrPreCost, htA, ↓reduceIte] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hst, hcont⟩
  rcases (mem_support_bind_iff _ _ _).1 hst with ⟨r, _, hr⟩
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  split_ifs at hcont with hFit
  · simp only [htA, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hcont
    rw [hcont]; rfl
  · simp at hcont

private theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; omega)

/-- Next configuration of `p_A` after game query `gq` receives `ans`. -/
@[expose] def nextAdvCfg {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A)
    (gq : G.Domain) (ans : G.Range gq) : RAMCfg r_A :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bits.length,
      writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪
      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }

/-- Snapshot relation for `.done b snap_R` exiting Stage 1. -/
structure MidRelDone {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (qFin S_R : ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2)))
    (b : Bool) (snap_R : RAMSnapshot R.r) : Prop where
  tc_sub : snap₁.touched ⊆ Finset.Ico 0 P.memTop
  paused_zero : snap₁.data.regs regPaused = 0
  cap0_le : snap₁.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  bSave_ok : unpackWords P.w snap₁.data.mem P.bSaveBase 1 = [b]
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i
  mem_R : ∀ a < P.bankSize, snap₁.data.mem (P.bankBase + a) = snap_R.data.mem a
  done_halts : RAMStage2DoneHaltsByKind wire R P.w RAMMacros.none qFin P.nIO S_R
    pqPrimAnsBudget b snap_R
  eval2_cap : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel P.w RAMMacros.none wire (.done b snap_R) x₂ P.qFuel₂))
      (fun t => t.isRight = true) (snap₁.data.regs regCap0)

/-- Snapshot relation for `.paused gq snap_R k_oa` exiting Stage 1. -/
structure MidRelPaused {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2)))
    (gq : G.Domain) (snap_R : RAMSnapshot R.r)
    (k_oa : G.Range gq → OracleComp (unifSpec + G) Bool) : Prop where
  tc_sub : snap₁.touched ⊆ Finset.Ico 0 P.memTop
  paused_one : snap₁.data.regs regPaused = 1
  cap0_le : snap₁.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i
  witness :
    ∃ (m_mid : ℕ → ℕ) (fuel_A siteIdx : ℕ) (c_A : RAMCfg r_A)
      (ptr len outR outLen : Fin r_A) (rem_k : Fin 2 → ℕ),
      snap₁.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords ∧
      (∀ a < P.bankSize, m_mid (P.bankBase + a) = snap_R.data.mem a) ∧
      (∀ j : Fin r_A, snap₁.data.regs (embA2 j) = c_A.data.regs j) ∧
      (∀ a < P.bankBase, m_mid a = c_A.data.mem a) ∧
      snap₁.data.regs regALen = (BitCodec.encode gq).length ∧
      snap₁.data.regs regAOut = c_A.data.regs outR ∧
      snap₁.data.regs regRetIdx = siteIdx ∧
      unpackWords P.w m_mid P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (BitCodec.encode gq).length ≤ P.n ∧
      siteIdx < (advQuerySitesAux 0 p_A).length ∧
      (advQuerySitesAux 0 p_A)[siteIdx]? = some (c_A.pc, ptr, len, outR, outLen) ∧
      c_A.queries + 1 ≤ P.qFuel₁ ∧
      (∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let ws := packBits P.w bits
        let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
        Fits P.w bits.length ∧
        Fits P.w (c_A.data.regs outR + ws.length) ∧
        c_A'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length),
          x < P.bankBase) ∧
        ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
          (fun s => ∀ x ∈ s, x < P.bankBase)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          fuel_A c_A' ∧
        ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A') ∧
      (k_oa = fun a => clampGameAns P.n ans₀
        (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq
            (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))) ∧
      (∀ k : Fin 2, rem_k k ≤ counts k) ∧
      (∀ a : G.Range gq,
        (∀ k : Fin 2, IsQueryBoundP (k_oa a) (fun q => isGameKind wire.game k.val q = true)
          (rem_k k)) ∧
        AllGameQueriesFit P.n (k_oa a)) ∧
      RAMStage2PausedHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₂ rem_k qRes qPostK qFin
        P.n P.nIO S_R pqPrimAnsBudget gq snap_R
  eval2_cap : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel P.w RAMMacros.none wire (.paused gq snap_R k_oa) x₂ P.qFuel₂))
      (fun t => t.isRight = true) (snap₁.data.regs regCap0)

/-- Combined Stage-1 → Stage-2 snapshot coupling invariant (`MidRel`). -/
@[expose] def MidRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))) :
    RAMTransducerMid G Bool R.r → Prop
  | .done b snap_R => MidRelDone P R r_A wire qFin S_R snap₁ b snap_R
  | .paused gq snap_R k_oa =>
      MidRelPaused P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK snap₁ gq snap_R k_oa

/-- Stage-1 exit coupling relation between `ramExec` on `linkProg1` and `R.eval1Kernel`. -/
@[expose] def Stage1ExitRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec Ch] [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A T_H : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (res : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))))
    (cm : Ch × RAMTransducerMid G Bool R.r) : Prop :=
  ∃ out_L c_end,
    res = some (out_L, c_end) ∧
    c_end.time ≤ T_H ∧
    c_end.queries ≤ P.caps₁ 0 ∧
    c_end.touched ⊆ Finset.Ico 0 P.memTop ∧
    (∃ ch tail, BitCodec.decode (α := Ch) out_L = some (ch, tail) ∧ ch = cm.1 ∧ chOK ch) ∧
    MidRel P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK ⟨c_end.data, c_end.touched⟩ cm.2

/-- Stage-1 loop invariant at `c_L.pc = P.advBasePC₁ R + c_A.pc`. -/
private structure Stage1LoopInv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (R_k2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  pc_eq : c_L.pc = P.advBasePC₁ R + c_A.pc
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
    (fun s => ∀ x ∈ s, x < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A
  canon_A : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ counts k
  rem_qb : ∀ k : Fin 2,
    IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
      (fun q => isGameKind wire.game k.val q = true) (rem k)
  fit_oa : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ u : Fin R.r, c_L.data.regs (fR u) = snap_R.data.regs u
  mem_R : ∀ a < P.bankSize, c_L.data.mem (P.bankBase + a) = snap_R.data.mem a
  loop_R : RAMStage1LoopHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₂ qCD qRes qFin qPreK qPostK
    P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK (c_L.data.regs regStage) rem snap_R
  zero_ok : c_L.data.regs regZero = 0
  one_ok : c_L.data.regs regOne = 1
  w_ok : c_L.data.regs regW = P.w
  bank_ok : c_L.data.regs regBank = P.bankBase
  banksz_ok : c_L.data.regs regBankSz = P.bankSize
  caps_fit : ∀ j : Fin 4, Fits P.w (c_L.data.regs (capReg j))
  stg_sum : c_A.queries + c_L.data.regs regStage = P.qFuel₁
  qcap_sum : c_L.queries + c_L.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1)
  tc_sub : c_L.touched ⊆ Finset.Ico 0 P.memTop
  t_unif : tUsed ≤ R.tInit + (P.qFuel₁ - c_L.data.regs regStage) * R.tPre
  q_unif : qUsed ≤ qInit + (P.qFuel₁ - c_L.data.regs regStage) * max (qPreK 0) (qPreK 1)
  t_split : tUsed + tPot R P.w P.n rem ≤ R.tInit + tPot R P.w P.n counts
  q_split : qUsed + qPot qPreK qPostK rem ≤ qInit + qPot qPreK qPostK counts
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 11 * P.nIO
  cap_all : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
          (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun cm =>
          R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

private theorem stage_time_bound_apply {ιG : Type} {G : OracleSpec ιG}
    {g : GameWireCodec G} {R : TwoStageRAMTransducer}
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (_hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget g R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {tUsed qUsed nw_pause : ℕ}
    (htU : tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + P.qFuel₁ * max R.tPre R.tPost)
    (hqU : qUsed ≤ qInit + P.qFuel₁ * max (qPreK 0) (qPreK 1) + qCD +
      qRes + P.qFuel₁ * max (qPostK 0) (qPostK 1) + qFin)
    (hnwU : nw_pause ≤ R.tPre)
    (htS : tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + tPot R P.w P.n counts)
    (hqS : qUsed ≤ qInit + qPot qPreK qPostK counts + qCD + qRes + qFin)
    (hnwS : nw_pause ≤ R.tInit + R.tCD + R.tRes + R.tFin + tPot R P.w P.n counts) :
    T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hSumEq : (∑ k : Fin 2,
      counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)) =
      tPot R P.w P.n counts := by
    rw [Fin.sum_univ_two]; rfl
  exact hSB.stage_time_le tUsed qUsed nw_pause ⟨htU, hqU, hnwU⟩ fun _ _ h1 h2 => by
    rw [h1, h2, hSumEq]
    dsimp [qPot] at hqS
    exact ⟨htS, by omega, hnwS⟩

private theorem nIO_pos_large {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) :
    327680 ≤ P.nIO ∧ P.saveWords ≤ P.nIO + 3 ∧ P.w ≤ 192 ∧ P.n + 2 ^ 18 ≤ P.nIO := by
  have := hL.hnMin; unfold ramWireMin at this
  exact ⟨by have := hL.hnIO_ge; omega, hL.hSaveWordsLe, hL.hw192, hL.hnIO_ge⟩

private theorem linkOv_bound {m qFuel nIO a : ℕ} (hm : m ≤ qFuel) (ha : a ≤ 120) :
    m * (85 * nIO) + a * nIO ≤ 120 * ((qFuel + 1) * (nIO + 1)) := by
  have h1 : m * (85 * nIO) ≤ qFuel * (85 * nIO) := Nat.mul_le_mul_right _ hm
  have h2 : a * nIO ≤ 120 * nIO := Nat.mul_le_mul_right _ ha
  have h3 : qFuel * (85 * nIO) = 85 * (qFuel * nIO) := by ring
  have h4 : 120 * ((qFuel + 1) * (nIO + 1)) =
      120 * (qFuel * nIO) + 120 * nIO + 120 * qFuel + 120 := by ring
  omega

private theorem pot_step_pre {ιG : Type} {G : OracleSpec ιG}
    {g : GameWireCodec G} {R : TwoStageRAMTransducer} {w n : ℕ}
    {qPreK qPostK rem : Fin 2 → ℕ} {gq : G.Domain} {k : Fin 2}
    (hLen : R.tPreK.length = 2) (hKind : g.kind gq = k.val)
    (hEnc : (g.encQ gq).length ≤ n) (hPos : 0 < rem k) :
    stepFuel w R.tPre R.tPreK g gq +
      tPot R w n (Function.update rem k (rem k - 1)) ≤ tPot R w n rem ∧
    qPreK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤
      qPot qPreK qPostK rem := by
  have hS := stepFuel_le_split (w := w) (tStep := R.tPre) (n := n) hLen hKind hEnc
  refine ⟨pot_step_le _ _ rem k hPos _ ?_, pot_step_le _ _ rem k hPos _ ?_⟩
  · fin_cases k <;> exact le_trans hS (Nat.add_le_add_right (Nat.le_max_left _ _) _)
  · fin_cases k <;> exact Nat.le_max_left _ _

private theorem pot_step_post {ιG : Type} {G : OracleSpec ιG}
    {g : GameWireCodec G} {R : TwoStageRAMTransducer} {w n : ℕ}
    {qPreK qPostK rem : Fin 2 → ℕ} {gq : G.Domain} {k : Fin 2}
    (hLen : R.tPostK.length = 2) (hKind : g.kind gq = k.val)
    (hEnc : (g.encQ gq).length ≤ n) (hPos : 0 < rem k) :
    stepFuel w R.tPost R.tPostK g gq +
      tPot R w n (Function.update rem k (rem k - 1)) ≤ tPot R w n rem ∧
    qPostK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤
      qPot qPreK qPostK rem := by
  have hS := stepFuel_le_split (w := w) (tStep := R.tPost) (n := n) hLen hKind hEnc
  refine ⟨pot_step_le _ _ rem k hPos _ ?_, pot_step_le _ _ rem k hPos _ ?_⟩
  · fin_cases k <;> exact le_trans hS (Nat.add_le_add_right (Nat.le_max_right _ _) _)
  · fin_cases k <;> exact Nat.le_max_right _ _

private theorem effResp_step {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A} {T_A Sp_A fuel_A : ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t}
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {gq : G.Domain} {respBits : List Bool}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hRespEnc : respBits = BitCodec.encode (wire.game.decR gq respBits))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
        (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A') :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    let a_dec := wire.game.decR gq respBits
    let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
    let bits := BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q')
    let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
    ShortAnsAt G (fun _ => P.n) gq a_eff ∧
    bits = BitCodec.encode gq ++ effResp ∧
    c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + effResp.length) ≤ P.bankBase ∧
    Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + (packBits P.w bits).length) ∧
    c_A'.time ≤ T_A ∧
    ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A' := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  have hdAnsN : P.dAnsBits.length ≤ P.n := by
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; omega
  let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
  let a_dec := wire.game.decR gq respBits
  let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
  have hEffEnc : BitCodec.encode a_eff = effResp := by
    dsimp only [a_eff, effResp]; rw [hRespEnc]; split_ifs
    · rfl
    · exact (hW.ans₀_enc gq).symm
  have hShortEff : ShortAnsAt G (fun _ => P.n) gq a_eff :=
    clampGameAns_shortAns hW.sigG hW.ans₀_enc hdAnsN gq a_dec
  obtain ⟨hFitB, hFitO, htA, hRangeO, hHaltsA⟩ := hShortStep a_eff hShortEff
  have hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp := by
    rw [hW.sigG, hEffEnc]
  refine ⟨hShortEff, hBitsEq, ?_, hFitB, hFitO, htA, hHaltsA⟩
  rw [← List.length_append, ← hBitsEq]
  have := hW.gq_enc_pos gq
  exact ptr_add_wordsFor_le_of_Ico hwPos (by rw [hBitsEq, List.length_append]; omega)
    (by simpa only [packBits_length hwPos] using hRangeO)

private theorem regsA_after_cont {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A w : ℕ} {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A}
    {gq : G.Domain} {a_eff : G.Range gq} {effResp : List Bool}
    {c_exit c_cont : RAMCfg (linkRegs r_R (r_A + 2))} {excl : List (Fin (linkRegs r_R (r_A + 2)))}
    (hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp)
    (hOutLenCont : c_cont.data.regs (embA2 outLen) = (BitCodec.encode gq).length + effResp.length)
    (hFrCont : ∀ rg ∉ embA2 outLen :: excl, c_cont.data.regs rg = c_exit.data.regs rg)
    (hExcl : ∀ j : Fin r_A, embA2 (r_R := r_R) j ∉ excl)
    (hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j)
    (j : Fin r_A) :
    c_cont.data.regs (embA2 j) = (nextAdvCfg w c_A ptr len outR outLen gq a_eff).data.regs j := by
  by_cases hj : j = outLen
  · subst hj; rw [hOutLenCont]; dsimp [nextAdvCfg]; rw [Function.update_self, hBitsEq, List.length_append]
  · have hne : embA2 (r_R := r_R) j ≠ embA2 outLen := fun h => hj (embA2_injective h)
    rw [hFrCont (embA2 j) (by simp only [List.mem_cons, not_or]; exact ⟨hne, hExcl j⟩), hExRegsA j]
    dsimp [nextAdvCfg]; rw [Function.update_of_ne hj]

section Stage1Priv

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} [BitCodec In₂]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
  {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
  {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
  {Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2}

private theorem stage1_budget_0
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq : ℕ}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hdt : dt ≤ R.tCD) (hdq : dq ≤ qCD) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hmLe : P.qFuel₁ - c_L.data.regs regStage ≤ P.qFuel₁ := Nat.sub_le _ _
  refine stage_time_bound_apply hL hSB
    (by have := hInv.t_unif; have := Nat.mul_le_mul hmLe (Nat.le_max_left R.tPre R.tPost); omega)
    (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPreK 0) (qPreK 1)) hmLe; omega)
    (Nat.zero_le _) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega) (Nat.zero_le _)

private theorem stage1_budget_step
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq nw : ℕ}
    {k : Fin 2} {gq : G.Domain}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hm1Le : P.qFuel₁ - c_L.data.regs regStage + 1 ≤ P.qFuel₁)
    (hStepU : stepFuel P.w R.tPre R.tPreK wire.game gq ≤ R.tPre)
    (htPot : stepFuel P.w R.tPre R.tPreK wire.game gq +
      tPot R P.w P.n (Function.update rem k (rem k - 1)) ≤ tPot R P.w P.n rem)
    (hqPot : qPreK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤ qPot qPreK qPostK rem)
    (hdt : dt ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) (hdq : dq ≤ qPreK k)
    (hnw : nw ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (nw / 2) - nw) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hkMax := fin2_le_max qPreK k
  refine stage_time_bound_apply hL hSB
    (by
      have := hInv.t_unif
      have h2 := Nat.mul_le_mul hm1Le (Nat.le_max_left R.tPre R.tPost)
      rw [Nat.add_mul, Nat.one_mul] at h2; omega)
    (by
      have := hInv.q_unif
      have h2 := Nat.mul_le_mul_right (max (qPreK 0) (qPreK 1)) hm1Le
      rw [Nat.add_mul, Nat.one_mul] at h2; omega)
    (le_trans hnw hStepU) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega)
    (by have := hInv.t_split; omega)

private theorem Stage1LoopInv.of_advStep
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpc : c_L'.pc = P.advBasePC₁ R + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)), (∀ j : Fin r_A, rg ≠ embA2 j) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemR : ∀ a < P.bankSize, c_L'.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A')
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
        (fun q => isGameKind wire.game k.val q = true) (rem k))
    (hFit : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A')))
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ Finset.Ico 0 P.memTop)
    (hCap : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
            (c_L.data.regs regStage) snap_R >>= fun cm =>
            R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
        (fun t => t.isRight = true) (c_L.data.regs regCap0)) :
    Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 fuel_A c_A' c_L' snap_R rem tUsed qUsed := by
  have hStg : c_L'.data.regs regStage = c_L.data.regs regStage :=
    hFrA regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
  have hCap0 : c_L'.data.regs regCap0 = c_L.data.regs regCap0 :=
    hFrA regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j)
  exact
    { pc_eq := hpc, regs_A := hRegsA, mem_A := hMemA, halts_A := hHalts, canon_A := hCanon,
      rem_le := hInv.rem_le, rem_qb := hRemQB, fit_oa := hFit, fits_R := hInv.fits_R,
      regs_R := fun u => (hFrA (fR u) fun j => fR_ne_fA u (Fin.castAdd 2 j)).trans (hInv.regs_R u),
      mem_R := hMemR, loop_R := by rw [hStg]; exact hInv.loop_R,
      zero_ok := (hFrA regZero fun j => sysReg_ne_fA 0 (by decide) (Fin.castAdd 2 j)).trans hInv.zero_ok,
      one_ok := (hFrA regOne fun j => sysReg_ne_fA 1 (by decide) (Fin.castAdd 2 j)).trans hInv.one_ok,
      w_ok := (hFrA regW fun j => sysReg_ne_fA 2 (by decide) (Fin.castAdd 2 j)).trans hInv.w_ok,
      bank_ok := (hFrA regBank fun j => sysReg_ne_fA 3 (by decide) (Fin.castAdd 2 j)).trans hInv.bank_ok,
      banksz_ok := (hFrA regBankSz fun j => sysReg_ne_fA 4 (by decide) (Fin.castAdd 2 j)).trans hInv.banksz_ok,
      caps_fit := fun j => by rw [hFrA (capReg j) fun i => capReg_ne_fA j (Fin.castAdd 2 i)]; exact hInv.caps_fit j,
      stg_sum := by rw [hqA, hStg]; exact hInv.stg_sum,
      qcap_sum := by rw [hqL, hCap0]; exact hInv.qcap_sum,
      tc_sub := hTc, t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
      t_split := hInv.t_split, q_split := hInv.q_split,
      time_L := by rw [htL, htA, hStg]; have := hInv.time_L; omega,
      cap_all := fun x₂ => by rw [hStg, hCap0]; exact hCap x₂ }

section Stage1Wire
variable [BitCodec In₁] [BitCodec Ch] [BitCodec Out] {dCh : Ch} {dOut : Out} {dIn₂ : In₂}

private theorem stage1_halt_coup
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    {ptr len : Fin r_A} {outBits : List Bool}
    (hSW : ramStepWithin (spec := G) P.w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (hUnpL : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hRange : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.bankBase)
    (hPostA : ∃ y rem_b, BitCodec.decode (α := Bool) outBits = some (y, rem_b))
    (hStepL : c_L.time + 4 ≤ T_H →
      ∃ c_L' : RAMCfg (linkRegs R.r (r_A + 2)),
        ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L =
          ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L' ∧
        c_L'.pc = P.hHandlerPC₁ R ∧ c_L'.data.mem = c_L.data.mem ∧
        c_L'.queries = c_L.queries ∧ c_L'.touched = c_L.touched ∧ c_L'.time ≤ c_L.time + 4 ∧
        c_L'.data.regs regAPtr = c_A.data.regs ptr ∧ c_L'.data.regs regALen = c_A.data.regs len ∧
        ∀ rg : Fin (linkRegs R.r (r_A + 2)), rg ∉ [regAPtr, regALen] →
          c_L'.data.regs rg = c_L.data.regs rg) :
    CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
          (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
  obtain ⟨b, rem_b, hDecB⟩ := hPostA
  have hPureB := clampAdvComp_haltSite (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega) hDecB
  have hAPtrLt := aPtr_lt_of_halt hwPos hUnpL hDecB hRange
  have hBudgetCD := stage1_budget_0 hL hSB hInv le_rfl le_rfl
  have hOvLe : (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 12 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound (Nat.sub_le _ _) (by decide)
  obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ :=
    hStepL (by have := hInv.time_L; omega)
  have hCDHalts := match c_L.data.regs regStage, hInv.loop_R with
    | 0, hL0 => hL0 b (hW.cAOut_len hL b)
    | _ + 1, hLS => hLS.1 b (hW.cAOut_len hL b)
  have hEncBEq : wire.cAOut.encode b = BitCodec.encode b := by rw [hW.cAOut_eq]; rfl
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunCD⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hCDHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b) = some c_R0 := by rwa [← hEncBEq]
  obtain ⟨c_cd, hExCD, hpcCD, hqCD, htCD, htcCD, hRelCD, hBSaveCD, _, _, hFrCD⟩ :=
    segHPre1_exec (W := primSpec) (maxTime := T_H) hL hLoadR0' c_h hpcH
      ((hFrH _ (by tl2c_nmem)).trans hInv.zero_ok) ((hFrH _ (by tl2c_nmem)).trans hInv.one_ok)
      ((hFrH _ (by tl2c_nmem)).trans hInv.bank_ok) ((hFrH _ (by tl2c_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrH (capReg j) (by tl2c_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrH (fR i) (by tl2c_nmem)]; exact hInv.regs_R i)
      (fun a ha => by rw [hmemH]; exact hInv.mem_R a ha)
      (by rw [hAPtrH]; exact hAPtrLt) (by rw [hmemH, hAPtrH, hALenH, hUnpL]; exact hDecB)
      (by have := hInv.time_L; omega)
  rw [hExH, hExCD, hPureB]
  have hLoopPureEq :
      runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
        (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
        (.pure b) (c_L.data.regs regStage) snap_R =
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snap_R (BitCodec.encode b) >>=
        fun p => pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) := by rw [← hEncBEq]; rfl
  rw [hLoopPureEq]
  have hCapCD : c_cd.data.regs regCap0 = c_L.data.regs regCap0 :=
    (hFrCD _ (by tl2c_nmem)).trans (hFrH _ (by tl2c_nmem))
  obtain ⟨_, _, _, _, _, _, _, _, hProgCD, _⟩ := linkProg1_segments P R p_A
  refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO })
    ⟨dIn₂, hW.dIn₂_len⟩
    (K := fun x₂ p => R.eval2Kernel P.w RAMMacros.none wire (.done b p.2) x₂.1 P.qFuel₂)
    hL (by rw [hL.hMode1] at hProgCD; exact hProgCD) hInv.fits_R hLoadR0' hcR0_t hcR0_q
    hRunCD hRelCD hpcCD (by have := hInv.time_L; omega)
    (fun x₂ => by
      have hCx := hInv.cap_all x₂; rw [hPureB, hLoopPureEq, bind_assoc] at hCx
      simp only [pure_bind] at hCx; rwa [hCapCD])
    (fun out_R snap_R' t_cd q_cd c_exit hpcEx htCD_le hqCD_le hPostCD _ hFitsEnd
      hRegsEnd hMemEnd _ _ _ _ _ _ hOutUnp hOutRange hTEx hqEx hQCapEx hTcEx hMemOutEx
      _ hCapEx => ?_)
  obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd, hPaused0, hmemEnd, hFrEnd⟩ :=
    chDoneExit1_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx hOutUnp hOutRange
      (by have := hInv.time_L; omega)
  rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
  obtain ⟨_, ⟨ch, tail, hDecCh, hChOK⟩, hDone2⟩ := hPostCD
  rw [hW.cCh_dec] at hDecCh
  have hDecOutEq : wire.cCh.decodeOut out_R = ch := by rw [hW.cCh_decOut]; simp [decodeOrDefault, hDecCh]
  have hCapEnd : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrEnd _ (sysReg_ne (by decide))
  have hQSumEnd : c_end.queries + c_end.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) := by
    rw [hqEnd, hCapEnd, hQCapEx, hqCD, hqH, hCapCD]; exact hInv.qcap_sum
  have hTcAll : c_end.touched ⊆ Finset.Ico 0 P.memTop :=
    tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcCD (htcH ▸ hInv.tc_sub)))
  have hBSaveEnd : unpackWords P.w c_end.data.mem P.bSaveBase 1 = [b] := by
    rw [hmemEnd]
    exact (unpackWords_congr P.w _ _ fun q _ =>
      hMemOutEx (P.bSaveBase + q) (Or.inr (by have := (params_geom P).2.2.2.2.2.2.1; omega))).trans hBSaveCD
  refine ⟨out_R, c_end, rfl, by have := hInv.time_L; omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); omega,
    hTcAll, ⟨ch, tail, hDecCh, hDecOutEq.symm, hChOK⟩,
    { tc_sub := hTcAll, paused_zero := hPaused0, cap0_le := by dsimp only; omega,
      bSave_ok := hBSaveEnd, fits_R := hFitsEnd,
      regs_R := fun i => (hFrEnd _ (sysReg_ne_fR 21 (by decide) i).symm).trans (hRegsEnd i),
      mem_R := fun a ha => by rw [hmemEnd]; exact hMemEnd a ha,
      done_halts := hDone2, eval2_cap := fun x₂ hx₂ => by rw [hCapEnd]; exact hCapEx ⟨x₂, hx₂⟩ }⟩

private theorem stage1_query_pause
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L c_q c_pre c_exit : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R snap_R' : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed t_pre q_pre : ℕ}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    {ptr len outR outLen : Fin r_A} {siteIdx : ℕ} {gq : G.Domain} {k_kind : Fin 2}
    {out_R payload : List Bool}
    (hkLt : siteIdx < (advQuerySitesAux 0 p_A).length)
    (hSiteEq : (advQuerySitesAux 0 p_A)[siteIdx] = (c_A.pc, ptr, len, outR, outLen))
    (hqALt : c_A.queries + 1 ≤ P.qFuel₁)
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hQLenEnc : (BitCodec.encode gq).length ≤ P.n)
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
        (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanonNext : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length → Fits P.w (c_A.data.regs outR + ws.length) → c_A'.time ≤ T_A →
      ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A')
    (hRemUpd : ∀ (a : G.Range gq) (k' : Fin 2),
      IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
        (nextAdvCfg P.w c_A ptr len outR outLen gq
          (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq))))
        (fun q => isGameKind wire.game k'.val q = true) (Function.update rem k_kind (rem k_kind - 1) k'))
    (hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq
        (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))))
    (hStepFuelU : stepFuel P.w R.tPre R.tPreK wire.game gq ≤ R.tPre)
    (hm1Le : P.qFuel₁ - c_L.data.regs regStage + 1 ≤ P.qFuel₁)
    (htPotStep : stepFuel P.w R.tPre R.tPreK wire.game gq +
      tPot R P.w P.n (Function.update rem k_kind (rem k_kind - 1)) ≤ tPot R P.w P.n rem)
    (hqPotStep : qPreK k_kind + qPot qPreK qPostK (Function.update rem k_kind (rem k_kind - 1)) ≤
      qPot qPreK qPostK rem)
    (hPreOv : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) + 20 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)))
    (hPreExpand : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) =
      (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 85 * P.nIO)
    (hmemQ : c_q.data.mem = c_L.data.mem) (hqQ : c_q.queries = c_L.queries)
    (htcQ : c_q.touched = c_L.touched) (htQ : c_q.time ≤ c_L.time + 6)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg)
    (hqPre : c_pre.queries = c_q.queries) (htPre : c_pre.time ≤ c_q.time + (42 * (BitCodec.encode gq).length + 12))
    (htcPre : c_pre.touched ⊆ c_q.touched ∪ Finset.Ico 0 P.memTop)
    (hMemPreLo : ∀ a < P.bankBase, c_pre.data.mem a = c_q.data.mem a)
    (hFrPre : ∀ rg ∉ [regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3],
      c_pre.data.regs rg = c_q.data.regs rg)
    (hCapPre : c_pre.data.regs regCap0 = c_L.data.regs regCap0)
    (k_cont : G.Range gq → OracleComp (unifSpec + G) Bool)
    (hk_cont_def : k_cont = fun a => clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq))))
    (branchPre : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r))
    (hBranchTrue : ∀ chBits s, branchPre (true :: chBits, s) = pure (wire.cCh.decodeOut chBits, .paused gq s k_cont))
    (hpcEx : c_exit.pc = P.postPrePC₁ R)
    (htPre_le : t_pre ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) (hqPre_le : q_pre ≤ qPreK k_kind)
    (hPostPre : (∀ a ∈ snap_R'.touched, a < S_R) ∧
      (∃ ch tail, wire.cCh.decode payload = some (ch, tail) ∧ chOK ch) ∧
      RAMStage2PausedHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₂
        (Function.update rem k_kind (rem k_kind - 1)) qRes qPostK qFin P.n P.nIO S_R
        pqPrimAnsBudget gq snap_R')
    (hWordsPre : 1 + wordsFor P.w (true :: payload).length ≤ stepFuel P.w R.tPre R.tPreK wire.game gq)
    (hFitsEnd : RAMDataFits P.w snap_R'.data)
    (hRegsEnd : ∀ u : Fin R.r, c_exit.data.regs (fR u) = snap_R'.data.regs u)
    (hMemEnd : ∀ a < P.bankSize, c_exit.data.mem (P.bankBase + a) = snap_R'.data.mem a)
    (hZeroEx : c_exit.data.regs regZero = 0) (hOneEx : c_exit.data.regs regOne = 1)
    (hWEx : c_exit.data.regs regW = P.w)
    (hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length)
    (hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR)
    (hRetEx : c_exit.data.regs regRetIdx = siteIdx)
    (hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq)
    (hWordsFitEx : ∀ q < wordsFor P.w (c_exit.data.regs regOutLen), c_exit.data.mem (c_exit.data.regs regOutPtr + q) < 2 ^ P.w)
    (hOutUnp : unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = true :: payload)
    (hOutRange : P.bankBase ≤ c_exit.data.regs regOutPtr ∧
      c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ P.ioOutBase)
    (hTEx : c_exit.time + 2 * wordsFor P.w (c_exit.data.regs regOutLen) ≤ c_pre.time + 2 * t_pre + 16 * q_pre + 3)
    (hQCapEx : c_exit.queries + c_exit.data.regs regCap0 = c_pre.queries + c_pre.data.regs regCap0)
    (hTcEx : c_exit.touched ⊆ c_pre.touched ∪ Finset.Ico 0 P.memTop)
    (hMemOutEx : ∀ addr, addr < P.bankBase ∨ P.ioOutBase ≤ addr → c_exit.data.mem addr = c_pre.data.mem addr)
    (hPrEx : ∀ rg, IsRelocPreservedReg .one rg → c_exit.data.regs rg = c_pre.data.regs rg)
    (hCapEx : ∀ i : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let cm ← branchPre (out_R, snap_R'); R.eval2Kernel P.w RAMMacros.none wire cm.2 i.1 P.qFuel₂)
        (fun t => t.isRight = true) (c_exit.data.regs regCap0))
    (hOutCases : out_R = true :: payload) :
    CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_exit))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (branchPre (true :: payload, snap_R'))) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  subst hk_cont_def
  obtain ⟨_, ⟨ch, tail, hDecCh, hChOK⟩, hPaused2⟩ := hPostPre
  rw [hW.cCh_dec] at hDecCh
  have hOutLenEq : c_exit.data.regs regOutLen = (true :: payload).length := by
    have := unpackWords_length hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
    rw [hOutUnp] at this; exact this.symm
  have hPauseBudget := stage1_budget_step (nw := wordsFor P.w (c_exit.data.regs regOutLen)) hL hSB hInv
    hm1Le hStepFuelU htPotStep hqPotStep htPre_le hqPre_le (by rw [hOutLenEq]; omega)
  have hFitOutLen : Fits P.w (c_exit.data.regs regOutLen) := by
    unfold Fits
    by_cases h0 : c_exit.data.regs regOutLen = 0
    · rw [h0]; exact Nat.two_pow_pos P.w
    · have hWLe : c_exit.data.regs regOutLen ≤ P.w * wordsFor P.w (c_exit.data.regs regOutLen) := by
        unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by omega]
        have := Nat.div_add_mod (c_exit.data.regs regOutLen + P.w - 1) P.w
        have := Nat.mod_lt (c_exit.data.regs regOutLen + P.w - 1) hwPos; omega
      have := Nat.mul_le_mul_left P.w (show wordsFor P.w (c_exit.data.regs regOutLen) ≤ T_H by
        have := hInv.time_L; omega)
      omega
  obtain ⟨c_end, m_mid, hExPause, hqPause, htPause, htcPause, hPaused1, hMemPause, hMidLo, hMidHi, hFrPause⟩ :=
    segPostPre1_pause_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx
      hZeroEx hOneEx hWEx hFitOutLen hOutUnp hOutRange hWordsFitEx (by have := hInv.time_L; omega)
  rw [hExPause, hBranchTrue, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
  have hDecOutEq : wire.cCh.decodeOut payload = ch := by rw [hW.cCh_decOut]; simp [decodeOrDefault, hDecCh]
  have hCapPause : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrPause regCap0 (by tl2c_nmem)
  have hQSumPause : c_end.queries + c_end.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) := by
    rw [hqPause, hCapPause, hQCapEx, hqPre, hqQ, hCapPre]; exact hInv.qcap_sum
  have hTcPauseAll : c_end.touched ⊆ Finset.Ico 0 P.memTop :=
    tc_sub_step htcPause (tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hInv.tc_sub)))
  have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
    (hMemOutEx a (Or.inl ha)).trans ((hMemPreLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
  have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
    (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
      ((hFrPre (embA2 j) (by tl2c_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
  refine ⟨payload, c_end, rfl, by have := hInv.time_L; omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); omega,
    hTcPauseAll, ⟨ch, tail, hDecCh, hDecOutEq.symm, hChOK⟩, ?_⟩
  exact
    { tc_sub := hTcPauseAll, paused_one := hPaused1, cap0_le := by dsimp only; omega,
      fits_R := hFitsEnd, regs_R := fun i => (hFrPause (fR i) (by tl2c_nmem)).trans (hRegsEnd i),
      witness := ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen,
        Function.update rem k_kind (rem k_kind - 1), hMemPause,
        fun a ha => (hMidLo (P.bankBase + a) (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
        fun j => (hFrPause (embA2 j) (by tl2c_nmem)).trans (hExRegsA j),
        fun a ha => (hMidLo a (by dsimp [Link2Params.ioOutBase]; omega)).trans (hExBank0 a ha),
        (hFrPause regALen (by tl2c_nmem)).trans hALenEx,
        (hFrPause regAOut (by tl2c_nmem)).trans hAOutEx,
        (hFrPause regRetIdx (by tl2c_nmem)).trans hRetEx,
        (unpackWords_congr P.w _ _ fun q _ => hMidHi (P.qSaveBase + q) (by omega)).trans hQSaveEx,
        hQLenEnc, hkLt, by rw [List.getElem?_eq_getElem hkLt, hSiteEq], hqALt,
        fun ans hShort => let ⟨h1, h2, h3, h4, h5⟩ := hShortStep ans hShort; ⟨h1, h2, h3, h4, h5, hCanonNext ans hShort h1 h2 h3⟩,
        rfl, rem_update_le hInv.rem_le k_kind, fun a => ⟨hRemUpd a, hFitUpd a⟩, hPaused2⟩,
      eval2_cap := fun x₂ hx₂ => by
        rw [hCapPause]; have hExX := hCapEx ⟨x₂, hx₂⟩
        rw [hOutCases, hBranchTrue] at hExX; simpa using hExX }

private theorem stage1_query_coup
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (ih : ∀ (c_A' : RAMCfg r_A) (c_L' : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R' : RAMSnapshot R.r) (rem' : Fin 2 → ℕ) (tUsed' qUsed' : ℕ),
      Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
        qPreK qPostK Rk2 fuel_A c_A' c_L' snap_R' rem' tUsed' qUsed' →
      CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L'))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
            (c_L'.data.regs regStage) snap_R')))
    {ptr len outR outLen : Fin r_A} {siteIdx : ℕ} {gq : G.Domain} {rem_q : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hkLt : siteIdx < (advQuerySitesAux 0 p_A).length)
    (hSiteEq : (advQuerySitesAux 0 p_A)[siteIdx] = (c_A.pc, ptr, len, outR, outLen))
    (hqALt : c_A.queries + 1 ≤ P.qFuel₁)
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.bankBase)
    (hUnpEq : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hDecQ : BitCodec.decode (α := G.Domain)
      (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem_q))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
        (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hStepL : Fits P.w siteIdx → c_L.time + 6 ≤ T_H →
      ∃ c_L' : RAMCfg (linkRegs R.r (r_A + 2)),
        ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L =
          ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L' ∧
        c_L'.pc = P.qHandlerPC₁ R ∧ c_L'.data.mem = c_L.data.mem ∧
        c_L'.queries = c_L.queries ∧ c_L'.touched = c_L.touched ∧ c_L'.time ≤ c_L.time + 6 ∧
        c_L'.data.regs regAPtr = c_A.data.regs ptr ∧ c_L'.data.regs regALen = c_A.data.regs len ∧
        c_L'.data.regs regAOut = c_A.data.regs outR ∧ c_L'.data.regs regRetIdx = siteIdx ∧
        ∀ rg : Fin (linkRegs R.r (r_A + 2)), rg ∉ [regAPtr, regALen, regAOut, regRetIdx] →
          c_L'.data.regs rg = c_L.data.regs rg) :
    CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
          (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  have hdAnsN : P.dAnsBits.length ≤ P.n := by
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; omega
  obtain ⟨_, _, _, _, _, hProgPre, _⟩ := linkProg1_segments P R p_A
  have hStgPos : 0 < c_L.data.regs regStage := by have := hInv.stg_sum; omega
  obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by omega⟩
  obtain ⟨hqLenN, hUnpEnc, rfl, hCanonNext⟩ :=
    ramCanonQueriesAt_at_query hW.lawfulG hInv.canon_A hpA hPreT hFitQ hDecQ
  have hEqOA := clampAdvComp_querySite (dAOut := P.dAOut) hW.sigG hW.ans₀_enc hdAnsN
    hpA hPreT hFitQ hDecQ fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
  let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
  obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k_kind) rfl hEqOA hInv.rem_qb
  have hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
    (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))) :=
    fun a => by have hf := hInv.fit_oa; rw [hEqOA] at hf; exact hf.2 a
  have hFitSite : Fits P.w siteIdx := by
    have := advQuerySitesAux_length_le 0 p_A; have := hL.hPLenFits; unfold Fits; omega
  have hULen : c_A.data.regs len = (BitCodec.encode gq).length := by
    have := unpackWords_length hwPos c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hUnpEnc] at this; exact this.symm
  have hQLenEnc : (BitCodec.encode gq).length ≤ P.n := by omega
  have hStepFuelU := stepFuel_le_unif P.w R.tPre R.tPreK wire.game gq
  have hm1Le : P.qFuel₁ - c_L.data.regs regStage + 1 ≤ P.qFuel₁ := by have := hInv.stg_sum; omega
  obtain ⟨htPotStep, hqPotStep⟩ := pot_step_pre (g := wire.game) (n := P.n) Rk2.1 rfl (by rw [hW.encQ_eq]; exact hQLenEnc) hkRemPos
  have hPreBudget := stage1_budget_step (nw := 0) hL hSB hInv hm1Le hStepFuelU htPotStep hqPotStep le_rfl le_rfl (Nat.zero_le _)
  have hPreOv : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) + 20 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hm1Le (by decide)
  have hPreExpand : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) =
      (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 85 * P.nIO := by ring
  obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPtrQ, hALenQ, hAOutQ, hRetQ, hFrQ⟩ :=
    hStepL hFitSite (by have := hInv.time_L; omega)
  have hLoopSucc := hInv.loop_R; rw [hStgSucc] at hLoopSucc
  have hPreHalts := hLoopSucc.2 gq k_kind rfl hkRemPos (by rw [hW.encQ_eq]; exact hQLenEnc)
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunPre⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hPreHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode gq) = some c_R0 := by rwa [← hW.encQ_eq]
  have hQInBank0 : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ P.bankBase := by
    rw [hAPtrQ, hALenQ]; have := hW.gq_enc_pos gq; exact ptr_add_wordsFor_le_of_Ico hwPos (by omega) hRangeIn
  have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2c_nmem)).trans hStgSucc
  have hFitStgQ : Fits P.w (c_q.data.regs regStage) := by
    rw [hStgQ]; have hQF := hL.hQFuelFits; have := hInv.stg_sum; unfold Fits at hQF ⊢; omega
  obtain ⟨c_pre, hExPre, hpcPre, hqPre, htPre, htcPre, hRelPre, hStgPre, hQSavePre,
      hMemPreLo, _, hFrPre⟩ :=
    segQPre1_pos_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hLoadR0' c_q hpcQ
      ((hFrQ _ (by tl2c_nmem)).trans hInv.zero_ok) ((hFrQ _ (by tl2c_nmem)).trans hInv.one_ok)
      ((hFrQ _ (by tl2c_nmem)).trans hInv.w_ok) ((hFrQ _ (by tl2c_nmem)).trans hInv.bank_ok)
      ((hFrQ _ (by tl2c_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrQ (capReg j) (by tl2c_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrQ (fR i) (by tl2c_nmem)]; exact hInv.regs_R i)
      (fun a ha => by rw [hmemQ]; exact hInv.mem_R a ha) (by rw [hStgQ]; omega) hFitStgQ
      (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hUnpEnc]) hQInBank0
      (by have := hInv.time_L; omega)
  let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))
  have hEqOA' : clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
      OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont := hEqOA
  rw [hExQ, hExPre, hEqOA', hStgSucc]
  let branchPre : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r) :=
    fun p => match p.1 with
      | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused gq p.2 k_cont)
      | false :: respBits => runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
          R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_cont (wire.game.decR gq respBits)) stg' p.2
      | [] => runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
          R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_cont (wire.game.decR gq [])) stg' p.2
  have hLoopInr :
      runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
        (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
        (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R =
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePreP
        (stepFuel P.w R.tPre R.tPreK wire.game gq) snap_R (BitCodec.encode gq) >>= branchPre) :=
    (bind_congr fun ⟨_, _⟩ => rfl).trans (congrArg (· >>= branchPre) (by rw [hW.encQ_eq]))
  rw [hLoopInr]
  have hCapPre : c_pre.data.regs regCap0 = c_L.data.regs regCap0 :=
    (hFrPre _ (by tl2c_nmem)).trans (hFrQ _ (by tl2c_nmem))
  refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO })
    ⟨dIn₂, hW.dIn₂_len⟩
    (K := fun x₂ p => branchPre p >>= fun cm => R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂)
    hL (by rw [hL.hMode1] at hProgPre; exact hProgPre) hInv.fits_R hLoadR0' hcR0_t hcR0_q
    hRunPre hRelPre hpcPre (by have := hInv.time_L; omega)
    (fun x₂ => by have hCx := hInv.cap_all x₂; rw [hEqOA', hStgSucc, hLoopInr, bind_assoc] at hCx; rwa [hCapPre])
    (fun out_R snap_R' t_pre q_pre c_exit hpcEx htPre_le hqPre_le hPostPre hWordsPre
      hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hBankEx hBankSzEx hCapsEx hWordsFitEx
      hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
  have hWEx : c_exit.data.regs regW = P.w :=
    (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans
      ((hFrPre _ (by tl2c_nmem)).trans ((hFrQ _ (by tl2c_nmem)).trans hInv.w_ok))
  have hStgEx : c_exit.data.regs regStage = stg' := by
    rw [hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide)), hStgPre, hStgQ]; omega
  have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length := by
    rw [hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hALenQ, hULen]
  have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR := by
    rw [hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hAOutQ]
  have hRetEx : c_exit.data.regs regRetIdx = siteIdx := by
    rw [hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hRetQ]
  have hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq :=
    (unpackWords_congr P.w _ _ fun q _ =>
      hMemOutEx (P.qSaveBase + q) (Or.inr (by have := (params_geom P).2.2.2.2.2.2.2; omega))).trans hQSavePre
  rcases hOutCases : out_R with _ | ⟨tag, payload⟩
  · rw [hOutCases] at hPostPre; exact False.elim hPostPre.2
  · cases tag
    · rw [hOutCases] at hPostPre hOutUnp
      obtain ⟨_, hRespEnc, hLoopNext⟩ := hPostPre
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
        effResp_step hL hW hRespEnc hShortStep
      let effResp := if payload.length ≤ P.n then payload else P.dAnsBits
      let a_dec := wire.game.decR gq payload
      let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
      have hCanonA_next := hCanonNext a_eff hShortEff hFitBits hFitOutR htA_next
      have hFitOutWord0 : Fits P.w (c_exit.data.mem (c_exit.data.regs regOutPtr)) := by
        have hUL := unpackWords_length hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
        rw [hOutUnp] at hUL
        exact hWordsFitEx 0 (by unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by simp at hUL; omega]; exact (Nat.le_div_iff_mul_le hwPos).2 (by simp at hUL; omega))
      obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, _, hOutLenCont,
          hMemContLo, hMemContBank, _, hFrCont⟩ :=
        segPostPre1_cont_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hkLt
          (by rw [List.getElem?_eq_getElem hkLt, hSiteEq])
          c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
          hFitOutWord0 (by rw [hAOutEx]; exact hAOutBank0') (by have := hInv.time_L; omega)
      rw [hExCont]; dsimp only [branchPre]
      have hStgCont : c_cont.data.regs regStage = stg' := (hFrCont regStage (by tl2c_nmem)).trans hStgEx
      have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2c_nmem)
      let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
      have hKContEq : k_cont (wire.game.decR gq payload) =
          clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
      rw [hKContEq, ← hStgCont]
      have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
        (hMemOutEx a (Or.inl ha)).trans ((hMemPreLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
      have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
        (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
          ((hFrPre (embA2 j) (by tl2c_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
      have hSubEq : P.qFuel₁ - stg' = P.qFuel₁ - c_L.data.regs regStage + 1 := by have := hInv.stg_sum; omega
      refine ih c_A_cont c_cont snap_R'
        (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_pre) (qUsed + q_pre)
        { pc_eq := hpcCont,
          regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont (fun _ => by tl2c_nmem) hExRegsA,
          mem_A := fun a ha => by
            rw [hMemContLo a ha, hAOutEx]; dsimp [c_A_cont, nextAdvCfg]; rw [hBitsEffEq]
            exact writeWords_congr_at (hExBank0 a ha),
          halts_A := hHaltsA_next, canon_A := hCanonA_next,
          rem_le := rem_update_le hInv.rem_le k_kind, rem_qb := hRemUpd a_dec, fit_oa := hFitUpd a_dec,
          fits_R := hFitsEnd,
          regs_R := fun u => (hFrCont (fR u) (by tl2c_nmem)).trans (hRegsEnd u),
          mem_R := fun a ha => (hMemContBank (P.bankBase + a) (by omega)
            (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
          loop_R := by rw [hStgCont]; exact hLoopNext,
          zero_ok := (hFrCont regZero (by tl2c_nmem)).trans hZeroEx,
          one_ok := (hFrCont regOne (by tl2c_nmem)).trans hOneEx,
          w_ok := (hFrCont regW (by tl2c_nmem)).trans hWEx,
          bank_ok := (hFrCont regBank (by tl2c_nmem)).trans hBankEx,
          banksz_ok := (hFrCont regBankSz (by tl2c_nmem)).trans hBankSzEx,
          caps_fit := fun j => by rw [hFrCont (capReg j) (by tl2c_nmem)]; exact hCapsEx j,
          stg_sum := by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont]; have := hInv.stg_sum; omega,
          qcap_sum := by rw [hqCont, hCapCont, hQCapEx, hqPre, hqQ, hCapPre]; exact hInv.qcap_sum,
          tc_sub := tc_sub_step htcCont (tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hInv.tc_sub))),
          t_unif := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.t_unif; omega,
          q_unif := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := fin2_le_max qPreK k_kind; have := hInv.q_unif; omega,
          t_split := by have := hInv.t_split; omega, q_split := by have := hInv.q_split; omega,
          time_L := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hInv.time_L; omega,
          cap_all := fun x₂ => by
            have hExX := hCapEx x₂; rw [hOutCases] at hExX; dsimp only [branchPre] at hExX
            rwa [hKContEq, ← hStgCont, ← hCapCont] at hExX }
    · rw [hOutCases] at hPostPre hOutUnp hWordsPre
      exact stage1_query_pause hL hW hSB hWT hInv hkLt hSiteEq hqALt hPreT hQLenEnc
        hShortStep hCanonNext hRemUpd hFitUpd hStepFuelU hm1Le htPotStep hqPotStep
        hPreOv hPreExpand hmemQ hqQ htcQ htQ hFrQ hqPre htPre htcPre hMemPreLo hFrPre hCapPre
        k_cont rfl branchPre (fun _ _ => rfl) hpcEx htPre_le hqPre_le hPostPre
        hWordsPre hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hWEx hALenEx hAOutEx hRetEx hQSaveEx
        hWordsFitEx hOutUnp hOutRange hTEx hQCapEx hTcEx hMemOutEx hPrEx hCapEx hOutCases

private theorem stage1_loop_coup
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
        qPreK qPostK Rk2 fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
            (c_L.data.regs regStage) snap_R)) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hInv; exact False.elim hInv.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hInv
      obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAdvUnit, _⟩ := linkProg1_segments P R p_A
      have hIdleBudget := stage1_budget_0 hL hSB hInv (Nat.zero_le _) (Nat.zero_le _)
      have hIdleOv : (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 12 * P.nIO ≤
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound (Nat.sub_le _ _) (by decide)
      rcases adv_step_classify_at G primSpec embA2 embA2_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (embA2_nodup R.r r_A) embA2_disj_stubRegs
          (addrBound := P.bankBase) (maxTime_L := T_H)
          hAdvUnit hInv.halts_A hInv.pc_eq hInv.regs_A hInv.mem_A with
        ⟨c_A', hSW, hHalts', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htA1, hSW, hHaltsNext, hTimeQNext, hStepL⟩ |
        ⟨ptr, len, outR, outLen, siteIdx, gq, rem_q, hpA, ⟨hkLt, hSiteEq⟩, hqALt, hPreT,
          hFitQ, hRangeIn, hUnpEq, hDecQ, hShortStep, hStepL⟩ |
        ⟨ptr, len, outBits, c_A', _, hSW, _, hUnpL, hPreT, _, hRangeIn, hPostA, hStepL⟩
      · have hcA_lt : c_A.time < T_A := by cases fuel_A with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; omega
        obtain ⟨c_L', hExL, hpcL', hRegsA', hFrA', hMemA', hMemHi', htL', hqL', htcL'⟩ :=
          hStepL (by have := hInv.time_L; omega)
        have hEqOA := clampAdvComp_detStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW hcA_lt
        have hStgEq : c_L'.data.regs regStage = c_L.data.regs regStage :=
          hFrA' regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
        rw [hExL, hEqOA, ← hStgEq]
        exact ih c_A' c_L' snap_R rem tUsed qUsed (hInv.of_advStep hpcL' hRegsA' hFrA' hMemA'
          (fun a ha => (hMemHi' (P.bankBase + a) (by omega)).trans (hInv.mem_R a ha))
          hHalts' (ramCanonQueriesAt_of_det hInv.canon_A hSW)
          (fun k => by rw [← hEqOA]; exact hInv.rem_qb k) (by rw [← hEqOA]; exact hInv.fit_oa)
          htA' hqA' htL' hqL'
          (fun x hx => (Finset.mem_union.1 (htcL' hx)).elim (fun h => hInv.tc_sub h) fun h =>
            have := Finset.mem_Ico.1 h; have := (params_geom P).1; Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
          (fun x₂ => by rw [← hEqOA]; exact hInv.cap_all x₂))
      · obtain ⟨c_L_next, hExL, hNextProps⟩ := hStepL (by have := hInv.time_L; omega)
        have hEqOA := clampAdvComp_randStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simulateQ (restrictAnsAt pqPrimAnsBudget)
            (query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
              runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
                (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
                (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v))) (c_L.data.regs regStage) snap_R)
          rw [simulateQ_bind, simulateQ_HasQuery_query]
        dsimp only [restrictAnsAt]
        refine CoupPure.query_inl (c_A.data.regs s) _ _ fun v => ?_
        obtain ⟨hpcV, hRegsAV, hFrAV, hMemEqV, htLV, hqLV, htcLV⟩ := hNextProps v
        obtain ⟨htAV, hqAV⟩ := hTimeQNext v
        have hStgEq : (c_L_next v).data.regs regStage = c_L.data.regs regStage :=
          hFrAV regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
        rw [← hStgEq]
        exact ih (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed (hInv.of_advStep hpcV hRegsAV hFrAV
          (fun a ha => by rw [hMemEqV, randStep_mem_eq hpA htA1 hSW v]; exact hInv.mem_A a ha)
          (fun a ha => by rw [hMemEqV]; exact hInv.mem_R a ha)
          (hHaltsNext v) (ramCanonQueriesAt_of_rand hInv.canon_A hSW v)
          (remInl_of_querySite hEqOA hInv.rem_qb v)
          (by have hf := hInv.fit_oa; rw [hEqOA] at hf; exact hf v)
          htAV hqAV htLV hqLV (by rw [htcLV]; exact hInv.tc_sub)
          (fun x₂ => by
            have hCx := hInv.cap_all x₂; rw [hEqOA] at hCx
            change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
              ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= _) >>= _)) _ _ at hCx
            rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v))
      · exact stage1_query_coup hL hW hSB hWT hInv ih hpA hkLt hSiteEq hqALt hPreT
          hFitQ hRangeIn hUnpEq hDecQ hShortStep hStepL
      · exact stage1_halt_coup hL hW hSB hInv hSW hUnpL hPreT hRangeIn hPostA hStepL

end Stage1Wire

end Stage1Priv

/-- **Stage-1 full coupling (`stage1_exec_coup`):**
couples `evalRAMPhase ... (linkProg1 P R p_A) T_H (RAMSnapshot.empty _) (BitCodec.encode x₁)`
against `R.eval1Kernel P.w RAMMacros.none wire (fun _ => oa_C) x₁ P.qFuel₁` along
`restrictAnsAt pqPrimAnsBudget`, yielding `Stage1ExitRel` (including `MidRel` on the output
snapshot). -/
theorem stage1_exec_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => P.n) (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAns P.n ans₀
              (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁
          R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)
        (fun q => q.isRight = true) (P.caps₁ 0)) :
    ∃ c₀ : RAMCfg (linkRegs R.r (r_A + 2)),
      ramLoad P.w (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) (BitCodec.encode x₁) = some c₀ ∧
      CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c₀))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAns P.n ans₀
              (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL
    (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) hx₁ (by simp [RAMSnapshot.empty])
  refine ⟨c₀, hLoadL, ?_⟩
  obtain ⟨c_A₀, hLoadA₀, hRunA₀⟩ := hHaltsA
  have hCanonA₀ : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) T_A c_A₀ := hCanonA c_A₀ hLoadA₀
  have hcA₀_props : c_A₀.pc = 0 ∧ c_A₀.time = 0 ∧ c_A₀.queries = 0 ∧
      (∀ j : Fin r_A, c_A₀.data.regs j = 0) ∧ (∀ a < P.bankBase, c_A₀.data.mem a = 0) := by
    unfold ramLoad at hLoadA₀; dsimp only at hLoadA₀; split_ifs at hLoadA₀; cases hLoadA₀
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun a _ => ?_⟩
    change writeWords (fun _ => 0) 0 ((BitCodec.encode ()).length :: packBits P.w (BitCodec.encode ())) a = 0
    rw [show BitCodec.encode () = [] from rfl, List.length_nil, packBits_nil]
    by_cases ha0 : a < 1
    · obtain rfl : a = 0 := Nat.lt_one_iff.1 ha0; exact NativePhaseReloc.writeWords_in _ 0 [0] 0 (by simp)
    · exact writeWords_out _ 0 [0] a (Or.inr (by simp; omega))
  obtain ⟨hcA₀_pc, hcA₀_t, hcA₀_q, hcA₀_regs, hcA₀_mem⟩ := hcA₀_props
  have hOAEq := evalOracleRAM_eq_advCompOfCfg (G := G) P.w p_A P.dAOut T_A hLoadA₀
  have hInitHalts := hChain x₁ (by rw [hW.cIn₁_enc]; exact hx₁)
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunInit⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hInitHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w (RAMSnapshot.empty R.r) (BitCodec.encode x₁) = some c_R0 := by rwa [← hW.cIn₁_enc]
  have hInitBudget : T_A + 2 * R.tInit + 16 * qInit + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
    stage_time_bound_apply hL hSB (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
  have hInitOv : 12 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
  have hwChLe : P.wCh ≤ 1 := hL.hwChLe
  obtain ⟨c_boot, hExBoot, hpcBoot, hqBoot, htBoot, htcBoot, hRelBoot, hWBoot, _, _, _,
      hCapBoot, hRegsABoot, hMemABoot, _⟩ :=
    bootAndPreInit1_exec (W := primSpec) (maxTime := T_H) hL hx₁ hLoadL hLoadR0' (by omega)
  rw [hExBoot]
  obtain ⟨_, _, hProgInit, _⟩ := linkProg1_segments P R p_A
  have hEval1Unf :
      R.eval1Kernel P.w RAMMacros.none wire
        (fun _ => clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁ =
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
        (BitCodec.encode x₁) >>= fun p₀ =>
        runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
          R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2) := by
    unfold TwoStageRAMTransducer.eval1Kernel; rw [hW.cIn₁_enc, hOAEq]
  have hMinCapAll : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
          (BitCodec.encode x₁) >>= fun p₀ =>
          runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
            R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2) >>= fun cm =>
          R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
        (fun t => t.isRight = true) (c_boot.data.regs regCap0) := fun x₂ => by
    rw [hCapBoot, ← hEval1Unf, hL.hQFuelEq]
    exact eval12_isQueryBoundP_min hwPos hSB hW.encQ_eq hW.kind_lt (hW.cAOut_len hL)
      (by have h := hChain; rwa [hL.hQFuelEq] at h) hB_oaC (by rw [hW.cIn₁_enc]; exact hx₁)
      (by rw [hW.cIn₂_enc]; exact x₂.2) (by have h := hQCapAll x₂.1 x₂.2; rwa [hL.hQFuelEq] at h)
  rw [hEval1Unf]
  refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO })
    ⟨dIn₂, hW.dIn₂_len⟩
    (K := fun x₂ p₀ => runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
        R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
        (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2 >>= fun cm =>
        R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂)
    hL (by rw [hL.hMode1] at hProgInit; exact hProgInit) (ramDataFits_empty P.w R.r)
    hLoadR0' hcR0_t hcR0_q hRunInit hRelBoot hpcBoot (by omega)
    (fun x₂ => by rw [← bind_assoc]; exact hMinCapAll x₂)
    (fun _ snap_R0 t_init q_init c_exit hpcEx htInit_le hqInit_le hPostInit _ hFitsR0
      hRegsR0 hMemR0 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _ _ _ hTEx _ hQCapEx hTcEx
      hMemOutEx hPrEx hCapEx => ?_)
  obtain ⟨c_loop, hExPostInit, hpcLoop, hmemLoop, hqLoop, htcLoop, htLoop, hStgLoop, hFrLoop⟩ :=
    segPostInit1_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx (by omega)
  rw [hExPostInit, ← hStgLoop]
  have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (sysReg_ne (by decide))
  refine stage1_loop_coup (Rk2 := Rk2) hL hW hSB hWT T_A c_A₀ c_loop snap_R0 counts t_init q_init
    { pc_eq := by rw [hpcLoop, hcA₀_pc, Nat.add_zero],
      regs_A := fun j => by
        rw [hFrLoop (embA2 j) (sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)).symm,
          hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j)), hRegsABoot j, hcA₀_regs j],
      mem_A := fun a ha => by rw [hmemLoop, hMemOutEx a (Or.inl ha), hMemABoot a ha, hcA₀_mem a ha],
      halts_A := hRunA₀, canon_A := hCanonA₀, rem_le := fun _ => le_rfl,
      rem_qb := fun k => by rw [← hOAEq]; exact hB_oaC.2.1 k, fit_oa := by rw [← hOAEq]; exact hB_oaC.2.2,
      fits_R := hFitsR0,
      regs_R := fun u => (hFrLoop (fR u) (sysReg_ne_fR 5 (by decide) u).symm).trans (hRegsR0 u),
      mem_R := fun a ha => by rw [hmemLoop]; exact hMemR0 a ha,
      loop_R := by rw [hStgLoop]; exact hPostInit.2.2,
      zero_ok := (hFrLoop regZero (sysReg_ne (by decide))).trans hZeroEx,
      one_ok := (hFrLoop regOne (sysReg_ne (by decide))).trans hOneEx,
      w_ok := (hFrLoop regW (sysReg_ne (by decide))).trans
        ((hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBoot),
      bank_ok := (hFrLoop regBank (sysReg_ne (by decide))).trans hBankEx,
      banksz_ok := (hFrLoop regBankSz (sysReg_ne (by decide))).trans hBankSzEx,
      caps_fit := fun j => by rw [hFrLoop (capReg j) (capReg_ne_other_sys j 5 (by decide) (by decide))]; exact hCapsEx j,
      stg_sum := by rw [hcA₀_q, hStgLoop, Nat.zero_add],
      qcap_sum := by rw [hqLoop, hCapLoop, hQCapEx, hqBoot, hCapBoot, Nat.zero_add],
      tc_sub := tc_sub_step (htcLoop ▸ hTcEx) htcBoot,
      t_unif := by rw [hStgLoop]; omega, q_unif := by rw [hStgLoop]; omega,
      t_split := by omega, q_split := by omega,
      time_L := by rw [hStgLoop, Nat.sub_self, Nat.zero_mul, hcA₀_t]; omega,
      cap_all := fun x₂ => by rw [hStgLoop, hCapLoop]; exact hCapEx x₂ }

/-- Stage-2 exit coupling relation between `ramExec` on `linkProg2` and `R.eval2Kernel`. -/
@[expose] def Stage2ExitRel {Out : Type} [BitCodec Out]
    (P : Link2Params) (R : TwoStageRAMTransducer) (r_A T_H : ℕ)
    (res : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))))
    (out : Out) : Prop :=
  ∃ out_L c_end,
    res = some (out_L, c_end) ∧
    c_end.time ≤ T_H ∧
    c_end.queries ≤ P.caps₁ 0 ∧
    c_end.touched ⊆ Finset.Ico 0 P.memTop ∧
    ∃ y tail, BitCodec.decode (α := Out) out_L = some (y, tail) ∧ y = out

/-- Stage-2 loop invariant at `c_L.pc = P.advBasePC₂ R + c_A.pc`. -/
private structure Stage2LoopInv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (x₂ : In₂)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  pc_eq : c_L.pc = P.advBasePC₂ R + c_A.pc
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
    (fun s => ∀ x ∈ s, x < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A
  canon_A : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ counts k
  rem_qb : ∀ k : Fin 2,
    IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
      (fun q => isGameKind wire.game k.val q = true) (rem k)
  fit_oa : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ u : Fin R.r, c_L.data.regs (fR u) = snap_R.data.regs u
  mem_R : ∀ a < P.bankSize, c_L.data.mem (P.bankBase + a) = snap_R.data.mem a
  loop_R : RAMStage2PostLoopHaltsByKind wire R P.w RAMMacros.none 2 qPostK qFin P.n S_R
    pqPrimAnsBudget x₂ (c_L.data.regs regStage) rem snap_R
  zero_ok : c_L.data.regs regZero = 0
  one_ok : c_L.data.regs regOne = 1
  w_ok : c_L.data.regs regW = P.w
  bank_ok : c_L.data.regs regBank = P.bankBase
  banksz_ok : c_L.data.regs regBankSz = P.bankSize
  caps_fit : ∀ j : Fin 4, Fits P.w (c_L.data.regs (capReg j))
  x2Len_ok : c_L.data.mem P.x2SaveBase = (BitCodec.encode x₂).length
  x2Unp_ok : unpackWords P.w c_L.data.mem (P.x2SaveBase + 1) (BitCodec.encode x₂).length =
    BitCodec.encode x₂
  stg_le : c_L.data.regs regStage ≤ P.qFuel₂
  stg_qA : P.qFuel₂ - c_L.data.regs regStage ≤ c_A.queries
  qcap_le : c_L.queries + c_L.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  tc_sub : c_L.touched ⊆ Finset.Ico 0 P.memTop
  t_unif : tUsed ≤ R.tRes + (P.qFuel₂ - c_L.data.regs regStage) * R.tPost
  q_unif : qUsed ≤ qRes + (P.qFuel₂ - c_L.data.regs regStage) * max (qPostK 0) (qPostK 1)
  t_split : tUsed + tPot R P.w P.n rem ≤ R.tRes + tPot R P.w P.n counts
  q_split : qUsed + qPot qPreK qPostK rem ≤ qRes + qPot qPreK qPostK counts
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 77 * P.nIO
  cap_rem :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
          (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun bs =>
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
            (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1)))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

section Stage2Priv

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} [BitCodec In₂]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
  {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {ans₀ : (t : G.Domain) → G.Range t}
  {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}

private theorem stage2_budget_0
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq : ℕ}
    (hInv : Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hdt : dt ≤ R.tFin) (hdq : dq ≤ qFin) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
  refine stage_time_bound_apply hL hSB
    (by have := hInv.t_unif; have := Nat.mul_le_mul hmLe (Nat.le_max_right R.tPre R.tPost); omega)
    (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPostK 0) (qPostK 1)) hmLe; omega)
    (Nat.zero_le _) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega) (Nat.zero_le _)

private theorem Stage2LoopInv.of_advStep
    {x₂ : In₂} {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpc : c_L'.pc = P.advBasePC₂ R + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)), (∀ j : Fin r_A, rg ≠ embA2 j) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemHi : ∀ a, P.bankBase ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A')
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
        (fun q => isGameKind wire.game k.val q = true) (rem k))
    (hFit : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A')))
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ Finset.Ico 0 P.memTop)
    (hCap :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
            (c_L.data.regs regStage) snap_R >>= fun bs =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1)))
        (fun t => t.isRight = true) (c_L.data.regs regCap0)) :
    Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ fuel_A c_A' c_L' snap_R rem tUsed qUsed := by
  have hStg : c_L'.data.regs regStage = c_L.data.regs regStage :=
    hFrA regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
  have hCap0 : c_L'.data.regs regCap0 = c_L.data.regs regCap0 :=
    hFrA regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j)
  have hX2Ge := (params_geom P).2.2.2.1
  exact
    { pc_eq := hpc, regs_A := hRegsA, mem_A := hMemA, halts_A := hHalts, canon_A := hCanon,
      rem_le := hInv.rem_le, rem_qb := hRemQB, fit_oa := hFit, fits_R := hInv.fits_R,
      regs_R := fun u => (hFrA (fR u) fun j => fR_ne_fA u (Fin.castAdd 2 j)).trans (hInv.regs_R u),
      mem_R := fun a ha => (hMemHi (P.bankBase + a) (by omega)).trans (hInv.mem_R a ha),
      loop_R := by rw [hStg]; exact hInv.loop_R,
      zero_ok := (hFrA regZero fun j => sysReg_ne_fA 0 (by decide) (Fin.castAdd 2 j)).trans hInv.zero_ok,
      one_ok := (hFrA regOne fun j => sysReg_ne_fA 1 (by decide) (Fin.castAdd 2 j)).trans hInv.one_ok,
      w_ok := (hFrA regW fun j => sysReg_ne_fA 2 (by decide) (Fin.castAdd 2 j)).trans hInv.w_ok,
      bank_ok := (hFrA regBank fun j => sysReg_ne_fA 3 (by decide) (Fin.castAdd 2 j)).trans hInv.bank_ok,
      banksz_ok := (hFrA regBankSz fun j => sysReg_ne_fA 4 (by decide) (Fin.castAdd 2 j)).trans hInv.banksz_ok,
      caps_fit := fun j => by rw [hFrA (capReg j) fun i => capReg_ne_fA j (Fin.castAdd 2 i)]; exact hInv.caps_fit j,
      x2Len_ok := (hMemHi P.x2SaveBase hX2Ge).trans hInv.x2Len_ok,
      x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => hMemHi (P.x2SaveBase + 1 + q) (by omega)).trans hInv.x2Unp_ok,
      stg_le := by rw [hStg]; exact hInv.stg_le, stg_qA := by rw [hqA, hStg]; exact hInv.stg_qA,
      qcap_le := by rw [hqL, hCap0]; exact hInv.qcap_le, tc_sub := hTc,
      t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
      t_split := hInv.t_split, q_split := hInv.q_split,
      time_L := by rw [htL, htA, hStg]; have := hInv.time_L; omega,
      cap_rem := by rw [hStg, hCap0]; exact hCap }

section Stage2Wire
variable [BitCodec In₁] [BitCodec Ch] [BitCodec Out] {dCh : Ch} {dOut : Out} {dIn₂ : In₂}

private theorem stage2_halt_coup
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO)
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    {ptr len : Fin r_A} {outBits : List Bool}
    (hSW : ramStepWithin (spec := G) P.w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (hUnpL : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hRange : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.bankBase)
    (hPostA : ∃ y rem_b, BitCodec.decode (α := Bool) outBits = some (y, rem_b))
    (hStepL : c_L.time + 4 ≤ T_H →
      ∃ c_L' : RAMCfg (linkRegs R.r (r_A + 2)),
        ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L =
          ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L' ∧
        c_L'.pc = P.hHandlerPC₂ R ∧ c_L'.data.mem = c_L.data.mem ∧
        c_L'.queries = c_L.queries ∧ c_L'.touched = c_L.touched ∧ c_L'.time ≤ c_L.time + 4 ∧
        c_L'.data.regs regAPtr = c_A.data.regs ptr ∧ c_L'.data.regs regALen = c_A.data.regs len ∧
        ∀ rg : Fin (linkRegs R.r (r_A + 2)), rg ∉ [regAPtr, regALen] →
          c_L'.data.regs rg = c_L.data.regs rg) :
    CoupPure (Stage2ExitRel P R r_A T_H)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
          (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
          (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun bs =>
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
            (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1))) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
  obtain ⟨b, rem_b, hDecB⟩ := hPostA
  have hPureB := clampAdvComp_haltSite (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega) hDecB
  have hAPtrLt := aPtr_lt_of_halt hwPos hUnpL hDecB hRange
  have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
  have hBudgetFin := stage2_budget_0 hL hSB hInv le_rfl le_rfl
  have hOvLe : (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 100 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hmLe (by decide)
  obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ :=
    hStepL (by have := hInv.time_L; omega)
  have hFinHalts := match c_L.data.regs regStage, hInv.loop_R with
    | 0, hL0 => hL0 b (hW.cAOut_len hL b)
    | _ + 1, hLS => hLS.1 b (hW.cAOut_len hL b)
  have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
    rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunFin⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hFinHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0 := by rwa [← hEncB2Eq]
  obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
    segHAndFinPrep2_from_h_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadR0' c_h hpcH
      ((hFrH _ (by tl2c_nmem)).trans hInv.zero_ok) ((hFrH _ (by tl2c_nmem)).trans hInv.one_ok)
      ((hFrH _ (by tl2c_nmem)).trans hInv.w_ok) ((hFrH _ (by tl2c_nmem)).trans hInv.bank_ok)
      ((hFrH _ (by tl2c_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrH (capReg j) (by tl2c_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrH (fR i) (by tl2c_nmem)]; exact hInv.regs_R i)
      (fun a ha => by rw [hmemH]; exact hInv.mem_R a ha) (by rw [hAPtrH]; exact hAPtrLt)
      (by rw [hmemH, hAPtrH, hALenH, hUnpL]; exact hDecB)
      (by rw [hmemH]; exact hInv.x2Len_ok) (by rw [hmemH]; exact hInv.x2Unp_ok)
      (by have := hInv.time_L; omega)
  rw [hExH, hExFin, hPureB]
  have hLoopPureEq :
      (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
        (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
        (.pure b) (c_L.data.regs regStage) snap_R >>= fun bs =>
        evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
          (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)) =
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap_R
        (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)) := by
    rw [← hEncB2Eq]; rfl
  rw [hLoopPureEq]
  have hCapFin : c_fin.data.regs regCap0 = c_L.data.regs regCap0 :=
    (hFrFin _ (by tl2c_nmem)).trans (hFrH _ (by tl2c_nmem))
  obtain ⟨_, _, _, _, _, _, _, _, hProgFin, _⟩ := linkProg2_segments P R p_A
  refine relocPhase_coup_step (I := Unit) () (K := fun _ p => pure (wire.cOut.decodeOut p.1))
    hL (by rw [hL.hMode2] at hProgFin; exact hProgFin) hInv.fits_R hLoadR0' hcR0_t hcR0_q
    hRunFin hRelFin hpcFin (by have := hInv.time_L; omega)
    (fun _ => by have hCx := hInv.cap_rem; rw [hPureB, hLoopPureEq] at hCx; rwa [hCapFin])
    (fun out_R _ t_fin q_fin c_exit hpcEx htFin_le hqFin_le hPostFin _ _ _ _ _ _ _ _ _ _
      hOutUnp hOutRange hTEx _ hQCapEx hTcEx _ _ _ => ?_)
  obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd⟩ :=
    finExit2_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx hOutUnp hOutRange
      (by have := hInv.time_L; omega)
  rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
  obtain ⟨_, out, tail, hDecOut⟩ := hPostFin
  rw [hW.cOut_dec] at hDecOut
  have hDecOutEq : wire.cOut.decodeOut out_R = out := by rw [hW.cOut_decOut]; simp [decodeOrDefault, hDecOut]
  have hFinalBudget := stage2_budget_0 hL hSB hInv htFin_le hqFin_le
  refine ⟨out_R, c_end, rfl, by have := hInv.time_L; omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); have := hInv.qcap_le; omega,
    tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcFin (htcH ▸ hInv.tc_sub))),
    out, tail, hDecOut, hDecOutEq.symm⟩

private theorem stage2_loop_coup
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
        qPreK qPostK x₂ fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage2ExitRel P R r_A T_H)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
            (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
            (c_L.data.regs regStage) snap_R >>= fun bs =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1))) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hInv; exact False.elim hInv.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hInv
      have hwPos : 0 < P.w := by have := hL.hw64; omega
      obtain ⟨hnIO_num, _, hw192, hnIO_ge⟩ := nIO_pos_large hL
      have hdAnsN : P.dAnsBits.length ≤ P.n := by
        have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; omega
      obtain ⟨_, _, _, _, _, hProgPost, _, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
      have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
      have hIdleBudget := stage2_budget_0 hL hSB hInv (Nat.zero_le _) (Nat.zero_le _)
      have hIdleOv : (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 78 * P.nIO ≤
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hmLe (by decide)
      rcases adv_step_classify_at G primSpec embA2 embA2_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (embA2_nodup R.r r_A) embA2_disj_stubRegs
          (addrBound := P.bankBase) (maxTime_L := T_H)
          hAdvUnit hInv.halts_A hInv.pc_eq hInv.regs_A hInv.mem_A with
        ⟨c_A', hSW, hHalts', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htA1, hSW, hHaltsNext, hTimeQNext, hStepL⟩ |
        ⟨ptr, len, outR, outLen, siteIdx, gq, rem_q, hpA, ⟨hkLt, hSiteEq⟩, hqALt, hPreT,
          hFitQ, hRangeIn, hUnpEq, hDecQ, hShortStep, hStepL⟩ |
        ⟨ptr, len, outBits, c_A', _, hSW, _, hUnpL, hPreT, _, hRangeIn, hPostA, hStepL⟩
      · have hcA_lt : c_A.time < T_A := by cases fuel_A with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; omega
        obtain ⟨c_L', hExL, hpcL', hRegsA', hFrA', hMemA', hMemHi', htL', hqL', htcL'⟩ :=
          hStepL (by have := hInv.time_L; omega)
        have hEqOA := clampAdvComp_detStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW hcA_lt
        have hStgEq : c_L'.data.regs regStage = c_L.data.regs regStage :=
          hFrA' regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
        rw [hExL, hEqOA, ← hStgEq]
        exact ih c_A' c_L' snap_R rem tUsed qUsed (hInv.of_advStep hpcL' hRegsA' hFrA' hMemA' hMemHi'
          hHalts' (ramCanonQueriesAt_of_det hInv.canon_A hSW)
          (fun k => by rw [← hEqOA]; exact hInv.rem_qb k) (by rw [← hEqOA]; exact hInv.fit_oa)
          htA' hqA' htL' hqL'
          (fun x hx => (Finset.mem_union.1 (htcL' hx)).elim (fun h => hInv.tc_sub h) fun h =>
            have := Finset.mem_Ico.1 h; have := (params_geom P).1; Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
          (by rw [← hEqOA]; exact hInv.cap_rem))
      · obtain ⟨c_L_next, hExL, hNextProps⟩ := hStepL (by have := hInv.time_L; omega)
        have hEqOA := clampAdvComp_randStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simulateQ (restrictAnsAt pqPrimAnsBudget)
            ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
              runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
                (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
                (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v))) (c_L.data.regs regStage) snap_R) >>=
              fun bs => evalRAMPhase P.w RAMMacros.none R.finishP R.tFin bs.2
                (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1))
          rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]
        dsimp only [restrictAnsAt]
        refine CoupPure.query_inl (c_A.data.regs s) _ _ fun v => ?_
        obtain ⟨hpcV, hRegsAV, hFrAV, hMemEqV, htLV, hqLV, htcLV⟩ := hNextProps v
        obtain ⟨htAV, hqAV⟩ := hTimeQNext v
        have hStgEq : (c_L_next v).data.regs regStage = c_L.data.regs regStage :=
          hFrAV regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)
        rw [← hStgEq]
        exact ih (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed (hInv.of_advStep hpcV hRegsAV hFrAV
          (fun a ha => by rw [hMemEqV, randStep_mem_eq hpA htA1 hSW v]; exact hInv.mem_A a ha)
          (fun a _ => by rw [hMemEqV])
          (hHaltsNext v) (ramCanonQueriesAt_of_rand hInv.canon_A hSW v)
          (remInl_of_querySite hEqOA hInv.rem_qb v)
          (by have hf := hInv.fit_oa; rw [hEqOA] at hf; exact hf v)
          htAV hqAV htLV hqLV (by rw [htcLV]; exact hInv.tc_sub)
          (by
            have hCx := hInv.cap_rem; rw [hEqOA] at hCx
            change IsQueryBoundP (simulateQ (restrictAnsAt pqPrimAnsBudget)
              ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= _) >>= _)) _ _ at hCx
            rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v))
      · have hStgPos : 0 < c_L.data.regs regStage := by
          have := hInv.stg_le; have := hInv.stg_qA; have := hL.hQFuelEq; omega
        obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by omega⟩
        obtain ⟨hqLenN, hUnpEnc, rfl, hCanonNext⟩ :=
          ramCanonQueriesAt_at_query hW.lawfulG hInv.canon_A hpA hPreT hFitQ hDecQ
        have hEqOA := clampAdvComp_querySite (dAOut := P.dAOut) hW.sigG hW.ans₀_enc hdAnsN
          hpA hPreT hFitQ hDecQ fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
        let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
        obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k_kind) rfl hEqOA hInv.rem_qb
        have hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))) :=
          fun a => by have hf := hInv.fit_oa; rw [hEqOA] at hf; exact hf.2 a
        have hFitSite : Fits P.w siteIdx := by
          have := advQuerySitesAux_length_le 0 p_A; have := hL.hPLenFits; unfold Fits; omega
        have hULen : c_A.data.regs len = (BitCodec.encode gq).length := by
          have := unpackWords_length hwPos c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
          rw [hUnpEnc] at this; exact this.symm
        have hQLenEnc : (BitCodec.encode gq).length ≤ P.n := by omega
        have hStepFuelU := stepFuel_le_unif P.w R.tPost R.tPostK wire.game gq
        have hm1Le : P.qFuel₂ - c_L.data.regs regStage + 1 ≤ P.qFuel₁ := by
          have := hInv.stg_le; have := hInv.stg_qA; have := hL.hQFuelEq; omega
        have hkMax := fin2_le_max qPostK k_kind
        obtain ⟨htPotStep, hqPotStep⟩ := pot_step_post (g := wire.game) (w := P.w) (n := P.n) (qPreK := qPreK) (qPostK := qPostK) Rk2.2 rfl (by rw [hW.encQ_eq]; exact hQLenEnc) hkRemPos
        have hPostBudget : T_A + 2 * (tUsed + stepFuel P.w R.tPost R.tPostK wire.game gq) +
            16 * (qUsed + qPostK k_kind) + (17 * (0 / 2) - 0) +
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
          stage_time_bound_apply hL hSB
            (by have := hInv.t_unif; have h2 := Nat.mul_le_mul hm1Le (Nat.le_max_right R.tPre R.tPost); rw [Nat.add_mul, Nat.one_mul] at h2; omega)
            (by have := hInv.q_unif; have h2 := Nat.mul_le_mul_right (max (qPostK 0) (qPostK 1)) hm1Le; rw [Nat.add_mul, Nat.one_mul] at h2; omega)
            (Nat.zero_le _) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega) (by have := hInv.t_split; omega)
        have hPostOv : (P.qFuel₂ - c_L.data.regs regStage + 1) * (85 * P.nIO) + 78 * P.nIO ≤
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hm1Le (by decide)
        have hPostExpand : (P.qFuel₂ - c_L.data.regs regStage + 1) * (85 * P.nIO) =
            (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 85 * P.nIO := by ring
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPtrQ, hALenQ, hAOutQ, hRetQ, hFrQ⟩ :=
          hStepL hFitSite (by have := hInv.time_L; omega)
        have hLoopSucc := hInv.loop_R; rw [hStgSucc] at hLoopSucc
        have hPostHalts := hLoopSucc.2 gq k_kind rfl hkRemPos (by rw [hW.encQ_eq]; exact hQLenEnc)
        obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunPost⟩ :=
          ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hPostHalts
            (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
        have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode gq) = some c_R0 := by rwa [← hW.encQ_eq]
        have hQInBank0 : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ P.bankBase := by
          rw [hAPtrQ, hALenQ]; have := hW.gq_enc_pos gq; exact ptr_add_wordsFor_le_of_Ico hwPos (by omega) hRangeIn
        have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2c_nmem)).trans hStgSucc
        have hFitStgQ : Fits P.w (c_q.data.regs regStage) := by
          rw [hStgQ]; have hQF := hL.hQFuelFits; have := hInv.stg_le; have := hL.hQFuelEq; unfold Fits at hQF ⊢; omega
        obtain ⟨c_post, hExPost, hpcPost, hqPost, htPost, htcPost, hRelPost, hStgPost,
            hQSavePost, hMemPostLo, hMemPostHi, hFrPost⟩ :=
          segQPre2_pos_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hLoadR0' c_q hpcQ
            ((hFrQ _ (by tl2c_nmem)).trans hInv.zero_ok) ((hFrQ _ (by tl2c_nmem)).trans hInv.one_ok)
            ((hFrQ _ (by tl2c_nmem)).trans hInv.w_ok) ((hFrQ _ (by tl2c_nmem)).trans hInv.bank_ok)
            ((hFrQ _ (by tl2c_nmem)).trans hInv.banksz_ok)
            (fun j => by rw [hFrQ (capReg j) (by tl2c_nmem)]; exact hInv.caps_fit j)
            (fun i => by rw [hFrQ (fR i) (by tl2c_nmem)]; exact hInv.regs_R i)
            (fun a ha => by rw [hmemQ]; exact hInv.mem_R a ha) (by rw [hStgQ]; omega) hFitStgQ
            (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hUnpEnc]) hQInBank0 (by have := hInv.time_L; omega)
        let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
          clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
            (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))
        have hEqOA' : clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
            OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont := hEqOA
        rw [hExQ, hExPost, hEqOA', hStgSucc]
        let contPost : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Out := fun p =>
          runRAMHandleLoop P.w RAMMacros.none R.handlePostP (stepFuel P.w R.tPost R.tPostK wire.game)
            wire.game wire.cAOut (k_cont (wire.game.decR gq p.1)) stg' p.2 >>= fun bs =>
            evalRAMPhase P.w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun pFin => pure (wire.cOut.decodeOut pFin.1)
        have hLoopInr :
            (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
              (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
              (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R >>= fun bs =>
              evalRAMPhase P.w RAMMacros.none R.finishP R.tFin bs.2
                (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun pFin => pure (wire.cOut.decodeOut pFin.1)) =
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP
              (stepFuel P.w R.tPost R.tPostK wire.game gq) snap_R (BitCodec.encode gq) >>= contPost) := by
          change (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK wire.game gq) snap_R (wire.game.encQ gq) >>= _) >>= _ = _
          rw [bind_assoc]; congr 1; rw [hW.encQ_eq]
        rw [hLoopInr]
        have hCapPost : c_post.data.regs regCap0 = c_L.data.regs regCap0 :=
          (hFrPost _ (by tl2c_nmem)).trans (hFrQ _ (by tl2c_nmem))
        refine relocPhase_coup_step (I := Unit) () (K := fun _ => contPost)
          hL (by rw [hL.hMode2] at hProgPost; exact hProgPost) hInv.fits_R hLoadR0' hcR0_t hcR0_q
          hRunPost hRelPost hpcPost (by have := hInv.time_L; omega)
          (fun _ => by have hCx := hInv.cap_rem; rw [hEqOA', hStgSucc, hLoopInr] at hCx; rwa [hCapPost])
          (fun respBits snap_R' t_post q_post c_exit hpcEx htPost_le hqPost_le hPostResp _
            hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _
            hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
        obtain ⟨_, hRespEnc, hLoopNext⟩ := hPostResp
        obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
          effResp_step hL hW hRespEnc hShortStep
        let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
        let a_dec := wire.game.decR gq respBits
        let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
        have hCanonA_next := hCanonNext a_eff hShortEff hFitBits hFitOutR htA_next
        have hWEx : c_exit.data.regs regW = P.w :=
          (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans
            ((hFrPost _ (by tl2c_nmem)).trans ((hFrQ _ (by tl2c_nmem)).trans hInv.w_ok))
        have hStgEx : c_exit.data.regs regStage = stg' := by
          rw [hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide)), hStgPost, hStgQ]; omega
        have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length := by
          rw [hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide)), hFrPost _ (by tl2c_nmem), hALenQ, hULen]
        have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR := by
          rw [hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide)), hFrPost _ (by tl2c_nmem), hAOutQ]
        have hRetEx : c_exit.data.regs regRetIdx = siteIdx := by
          rw [hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide)), hFrPost _ (by tl2c_nmem), hRetQ]
        have hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq :=
          (unpackWords_congr P.w _ _ fun q _ =>
            hMemOutEx (P.qSaveBase + q) (Or.inr (by have := (params_geom P).2.2.2.2.2.2.2; omega))).trans hQSavePost
        obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, hStgCont, hOutLenCont,
            hMemContLo, hMemContBank, hMemContHi, hFrCont⟩ :=
          segPostPost2_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hkLt
            (by rw [List.getElem?_eq_getElem hkLt, hSiteEq])
            c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
            (by rw [hAOutEx]; exact hAOutBank0') (by have := hInv.time_L; omega)
        rw [hExCont]; dsimp only [contPost]
        have hStgCont' : c_cont.data.regs regStage = stg' := hStgCont.trans hStgEx
        have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2c_nmem)
        let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
        have hKContEq : k_cont (wire.game.decR gq respBits) =
            clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
        rw [hKContEq, ← hStgCont']
        have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
          (hMemOutEx a (Or.inl ha)).trans ((hMemPostLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
        have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
          (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
            ((hFrPost (embA2 j) (by tl2c_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
        have ⟨_, _, _, _, hX2Io, hX2QSave, _, _⟩ := params_geom P
        have hSubEq : P.qFuel₂ - stg' = P.qFuel₂ - c_L.data.regs regStage + 1 := by have := hInv.stg_le; omega
        refine ih c_A_cont c_cont snap_R'
          (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_post) (qUsed + q_post)
          { pc_eq := hpcCont,
            regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont (fun _ => by tl2c_nmem) hExRegsA,
            mem_A := fun a ha => by
              rw [hMemContLo a ha, hAOutEx]; dsimp [c_A_cont, nextAdvCfg]; rw [hBitsEffEq]
              exact writeWords_congr_at (hExBank0 a ha),
            halts_A := hHaltsA_next, canon_A := hCanonA_next,
            rem_le := rem_update_le hInv.rem_le k_kind, rem_qb := hRemUpd a_dec, fit_oa := hFitUpd a_dec,
            fits_R := hFitsEnd,
            regs_R := fun u => (hFrCont (fR u) (by tl2c_nmem)).trans (hRegsEnd u),
            mem_R := fun a ha => (hMemContBank (P.bankBase + a) (by omega)
              (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
            loop_R := by rw [hStgCont']; exact hLoopNext,
            zero_ok := (hFrCont regZero (by tl2c_nmem)).trans hZeroEx,
            one_ok := (hFrCont regOne (by tl2c_nmem)).trans hOneEx,
            w_ok := (hFrCont regW (by tl2c_nmem)).trans hWEx,
            bank_ok := (hFrCont regBank (by tl2c_nmem)).trans hBankEx,
            banksz_ok := (hFrCont regBankSz (by tl2c_nmem)).trans hBankSzEx,
            caps_fit := fun j => by rw [hFrCont (capReg j) (by tl2c_nmem)]; exact hCapsEx j,
            x2Len_ok := by
              rw [hMemContHi P.x2SaveBase (by omega), hMemOutEx P.x2SaveBase (Or.inr hX2Io),
                hMemPostHi P.x2SaveBase hX2QSave, hmemQ]; exact hInv.x2Len_ok,
            x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => by
              rw [hMemContHi (P.x2SaveBase + 1 + q) (by omega), hMemOutEx (P.x2SaveBase + 1 + q) (Or.inr (by omega)),
                hMemPostHi (P.x2SaveBase + 1 + q) (by omega), hmemQ]).trans hInv.x2Unp_ok,
            stg_le := by rw [hStgCont']; have := hInv.stg_le; omega,
            stg_qA := by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont']; have := hInv.stg_le; have := hInv.stg_qA; omega,
            qcap_le := by rw [hqCont, hCapCont, hQCapEx, hqPost, hqQ, hCapPost]; exact hInv.qcap_le,
            tc_sub := tc_sub_step htcCont (tc_sub_step hTcEx (tc_sub_step htcPost (htcQ ▸ hInv.tc_sub))),
            t_unif := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.t_unif; omega,
            q_unif := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.q_unif; omega,
            t_split := by have := hInv.t_split; omega, q_split := by have := hInv.q_split; omega,
            time_L := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hInv.time_L; omega,
            cap_rem := by have hExX := hCapEx (); dsimp only [contPost] at hExX; rwa [hKContEq, ← hStgCont', ← hCapCont] at hExX }
      · exact stage2_halt_coup hL hW hSB hx₂ hInv hSW hUnpL hPreT hRangeIn hPostA hStepL

end Stage2Wire

end Stage2Priv

/-- **Stage-2 full coupling (`stage2_exec_coup`):**
from any `(snap₁, mid)` satisfying `MidRel`, couples `evalRAMPhase ... (linkProg2 P R p_A) T_H snap₁
(BitCodec.encode x₂)` against `R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂` along
`restrictAnsAt pqPrimAnsBudget`. -/
theorem stage2_exec_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ans₀ : (t : G.Domain) → G.Range t}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))}
    {mid : RAMTransducerMid G Bool R.r}
    (hMid : MidRel P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK snap₁ mid)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO) :
    ∃ c₀ : RAMCfg (linkRegs R.r (r_A + 2)),
      ramLoad P.w snap₁ (BitCodec.encode x₂) = some c₀ ∧
      CoupPure (Stage2ExitRel P R r_A T_H)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c₀))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  have hwOutLe : P.wOut ≤ 1 := hL.hwOutLe
  cases mid with
  | done b snap_R =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      have hDoneBudget : T_A + 2 * R.tFin + 16 * qFin + (17 * (0 / 2) - 0) +
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
        stage_time_bound_apply hL hSB (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      have hDoneOv : 30 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hZBP, hOBP, hWBP, hBankBP, hBSzBP,
          hCapBP, hCapsBP, hRegsRBP, hMemRBP, hBSaveBP, hX2LenBP, hX2UnpBP⟩ :=
        bootAndPre2_done_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadL hMid.paused_zero
          hMid.bSave_ok hMid.regs_R hMid.mem_R hMid.tc_sub (by omega)
      have hFinHalts := hMid.done_halts x₂ (by rw [hW.cIn₂_enc]; exact hx₂)
      have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
        rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunFin⟩ :=
        ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hFinHalts
          (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
      have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0 := by rwa [← hEncB2Eq]
      obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
        segFinPrep2_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadR0' c_bp hpcBP
          hZBP hOBP hWBP hBankBP hBSzBP hCapsBP hRegsRBP hMemRBP hBSaveBP hX2LenBP hX2UnpBP (by omega)
      rw [hExBP, hExFin]
      have hCapFin : c_fin.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hFrFin regCap0 (by tl2c_nmem), hCapBP, show P.caps₂ 0 = P.caps₁ 0 by rw [hL.hCapsEq]]
        exact Nat.min_eq_left hMid.cap0_le
      have hEval2Eq :
          R.eval2Kernel P.w RAMMacros.none wire (.done b snap_R) x₂ P.qFuel₂ =
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap_R
            (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)) := by
        dsimp only [TwoStageRAMTransducer.eval2Kernel]; rw [hEncB2Eq]
      rw [hEval2Eq]
      obtain ⟨_, _, _, _, _, _, _, _, hProgFin, _⟩ := linkProg2_segments P R p_A
      refine relocPhase_coup_step (I := Unit) () (K := fun _ p => pure (wire.cOut.decodeOut p.1))
        hL (by rw [hL.hMode2] at hProgFin; exact hProgFin) hMid.fits_R hLoadR0' hcR0_t hcR0_q
        hRunFin hRelFin hpcFin (by omega)
        (fun _ => by have hCx := hMid.eval2_cap x₂ hx₂; rw [hEval2Eq] at hCx; rwa [hCapFin])
        (fun out_R _ t_fin q_fin c_exit hpcEx htFin_le hqFin_le hPostFin _ _ _ _ _ _ _ _ _ _
          hOutUnp hOutRange hTEx _ hQCapEx hTcEx _ _ _ => ?_)
      obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd⟩ :=
        finExit2_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx hOutUnp hOutRange (by omega)
      rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
      obtain ⟨_, out, tail, hDecOut⟩ := hPostFin
      rw [hW.cOut_dec] at hDecOut
      have hDecOutEq : wire.cOut.decodeOut out_R = out := by rw [hW.cOut_decOut]; simp [decodeOrDefault, hDecOut]
      have hFinalBudget : T_A + 2 * t_fin + 16 * q_fin + (17 * (0 / 2) - 0) +
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
        stage_time_bound_apply hL hSB (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      refine ⟨out_R, c_end, rfl, by omega,
        by have := hMid.cap0_le; have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); omega,
        tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcFin htcBP)), out, tail, hDecOut, hDecOutEq.symm⟩
  | paused gq snap_R k_oa =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      obtain ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen, rem_k,
        hMemSnap1, hMemMidR, hRegsSnapA, hMemMidA, hALenSnap, hAOutSnap, hRetSnap,
        hQSaveMid, hQLenEnc, hkLt, hSiteOpt, hqALt, hShortStep, hk_oaEq, hRemLeCounts,
        hk_oaBounds, hPausedHalts⟩ := hMid.witness
      have hResHalts := hPausedHalts x₂ (by rw [hW.cIn₂_enc]; exact hx₂)
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunRes⟩ :=
        ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hResHalts
          (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
      have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode x₂) = some c_R0 := by rwa [← hW.cIn₂_enc]
      have hResBudget : T_A + 2 * R.tRes + 16 * qRes + (17 * (0 / 2) - 0) +
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
        stage_time_bound_apply hL hSB (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      have hResOv : 80 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hRelBP, hWBP, hCapBP,
          hX2LenBP, hX2UnpBP, hMemBPLo, hMemBPQS, hFrBP⟩ :=
        bootAndPre2_paused_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadL hLoadR0'
          hMid.paused_one hMemSnap1 hMid.regs_R hMemMidR hMid.tc_sub (by omega)
      rw [hExBP]
      have hCapBP' : c_bp.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hCapBP, show P.caps₂ 0 = P.caps₁ 0 by rw [hL.hCapsEq]]; exact Nat.min_eq_left hMid.cap0_le
      let contRes : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Out := fun p =>
        runRAMHandleLoop P.w RAMMacros.none R.handlePostP (stepFuel P.w R.tPost R.tPostK wire.game)
          wire.game wire.cAOut (k_oa (wire.game.decR gq p.1)) P.qFuel₂ p.2 >>= fun bs =>
          evalRAMPhase P.w RAMMacros.none R.finishP R.tFin bs.2
            (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun pFin => pure (wire.cOut.decodeOut pFin.1)
      have hEval2Eq :
          R.eval2Kernel P.w RAMMacros.none wire (.paused gq snap_R k_oa) x₂ P.qFuel₂ =
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.resumeP R.tRes snap_R
            (BitCodec.encode x₂) >>= contRes) := by
        dsimp only [TwoStageRAMTransducer.eval2Kernel, contRes]; rw [hW.cIn₂_enc]
      rw [hEval2Eq]
      obtain ⟨_, _, hProgRes, _⟩ := linkProg2_segments P R p_A
      refine relocPhase_coup_step (I := Unit) () (K := fun _ => contRes)
        hL (by rw [hL.hMode2] at hProgRes; exact hProgRes) hMid.fits_R hLoadR0' hcR0_t hcR0_q
        hRunRes hRelBP hpcBP (by omega)
        (fun _ => by have hCx := hMid.eval2_cap x₂ hx₂; rw [hEval2Eq] at hCx; rwa [hCapBP'])
        (fun respBits snap_R1 t_res q_res c_exit hpcEx htRes_le hqRes_le hPostRes _
          hFitsR1 hRegsR1 hMemR1 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _
          hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
      obtain ⟨_, hRespEnc, hLoopPost⟩ := hPostRes
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', _, _, htA_next, hHaltsA_next⟩ :=
        effResp_step hL hW hRespEnc fun ans hS => let ⟨h1, h2, h3, h4, h5, _⟩ := hShortStep ans hS; ⟨h1, h2, h3, h4, h5⟩
      let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
      let a_dec := wire.game.decR gq respBits
      let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
      have hCanonA_next := (hShortStep a_eff hShortEff).2.2.2.2.2
      have hWEx : c_exit.data.regs regW = P.w :=
        (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBP
      have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length :=
        (hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide))).trans ((hFrBP regALen (by tl2c_nmem)).trans hALenSnap)
      have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR :=
        (hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide))).trans ((hFrBP regAOut (by tl2c_nmem)).trans hAOutSnap)
      have hRetEx : c_exit.data.regs regRetIdx = siteIdx :=
        (hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide))).trans ((hFrBP regRetIdx (by tl2c_nmem)).trans hRetSnap)
      have ⟨_, _, _, _, hX2Io, hX2QSave, _, hQSaveIo⟩ := params_geom P
      have hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq := by
        have hWordsQ : wordsFor P.w (BitCodec.encode gq).length ≤ P.saveWords := by
          have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO by omega)
          dsimp [Link2Params.saveWords]; omega
        refine (unpackWords_congr P.w _ _ fun q hq => ?_).trans hQSaveMid
        rw [hMemOutEx (P.qSaveBase + q) (Or.inr (by omega)), hMemBPQS (P.qSaveBase + q) (by omega) (by omega)]
      obtain ⟨c_loop, hExPostRes, hpcLoop, hqLoop, htLoop, htcLoop, hStgLoop, hOutLenLoop,
          hMemLoopLo, hMemLoopBank, hMemLoopHi, hFrLoop⟩ :=
        segPostRes2_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hkLt hSiteOpt
          c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
          (by rw [hAOutEx]; exact hAOutBank0') (by omega)
      rw [hExPostRes]; dsimp only [contRes]
      let c_A_res := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
      have hKOaEq : k_oa (wire.game.decR gq respBits) =
          clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_res) := by rw [hk_oaEq]
      rw [hKOaEq, ← hStgLoop]
      have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (by tl2c_nmem)
      have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
        (hMemOutEx a (Or.inl ha)).trans ((hMemBPLo a ha).trans (hMemMidA a ha))
      have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
        (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
          ((hFrBP (embA2 j) (by tl2c_nmem)).trans (hRegsSnapA j))
      have hPotMonoT : tPot R P.w P.n rem_k ≤ tPot R P.w P.n counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      have hPotMonoQ : qPot qPreK qPostK rem_k ≤ qPot qPreK qPostK counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      refine stage2_loop_coup Rk2 hL hW hSB hx₂ fuel_A c_A_res c_loop snap_R1 rem_k t_res q_res
        { pc_eq := hpcLoop,
          regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenLoop) hFrLoop (fun _ => by tl2c_nmem) hExRegsA,
          mem_A := fun a ha => by
            rw [hMemLoopLo a ha, hAOutEx]; dsimp [c_A_res, nextAdvCfg]; rw [hBitsEffEq]
            exact writeWords_congr_at (hExBank0 a ha),
          halts_A := hHaltsA_next, canon_A := hCanonA_next, rem_le := hRemLeCounts,
          rem_qb := fun k => by rw [← hKOaEq]; exact (hk_oaBounds a_dec).1 k,
          fit_oa := by rw [← hKOaEq]; exact (hk_oaBounds a_dec).2,
          fits_R := hFitsR1,
          regs_R := fun u => (hFrLoop (fR u) (by tl2c_nmem)).trans (hRegsR1 u),
          mem_R := fun a ha => (hMemLoopBank (P.bankBase + a) (by omega)
            (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemR1 a ha),
          loop_R := by rw [hStgLoop]; exact hLoopPost,
          zero_ok := (hFrLoop regZero (by tl2c_nmem)).trans hZeroEx,
          one_ok := (hFrLoop regOne (by tl2c_nmem)).trans hOneEx,
          w_ok := (hFrLoop regW (by tl2c_nmem)).trans hWEx,
          bank_ok := (hFrLoop regBank (by tl2c_nmem)).trans hBankEx,
          banksz_ok := (hFrLoop regBankSz (by tl2c_nmem)).trans hBankSzEx,
          caps_fit := fun j => by rw [hFrLoop (capReg j) (by tl2c_nmem)]; exact hCapsEx j,
          x2Len_ok := by rw [hMemLoopHi P.x2SaveBase (by omega), hMemOutEx P.x2SaveBase (Or.inr hX2Io)]; exact hX2LenBP,
          x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => by
            rw [hMemLoopHi (P.x2SaveBase + 1 + q) (by omega),
              hMemOutEx (P.x2SaveBase + 1 + q) (Or.inr (by omega))]).trans hX2UnpBP,
          stg_le := by rw [hStgLoop], stg_qA := by rw [hStgLoop, Nat.sub_self]; exact Nat.zero_le _,
          qcap_le := by rw [hqLoop, hCapLoop, hQCapEx, hqBP, hCapBP', Nat.zero_add]; exact hMid.cap0_le,
          tc_sub := tc_sub_step htcLoop (tc_sub_step hTcEx htcBP),
          t_unif := by rw [hStgLoop]; omega, q_unif := by rw [hStgLoop]; omega,
          t_split := by omega, q_split := by omega,
          time_L := by rw [hStgLoop, Nat.sub_self, Nat.zero_mul]; omega,
          cap_rem := by have hExX := hCapEx (); dsimp only [contRes] at hExX; rwa [hKOaEq, ← hStgLoop, ← hCapLoop] at hExX }

/-- Extract `RAMPhaseHaltsStepAt` directly from a `CoupPure` simulation on `ramExec`. -/
private theorem ramPhaseHaltsStepAt_of_coup {r : ℕ} {w T_H Q Sp : ℕ}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    {post : List Bool → RAMSnapshot r → Prop}
    {c₀ : RAMCfg r} {β : Type} {RHS : OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) β}
    {Rel : Option (List Bool × RAMCfg r) → β → Prop}
    (hLoad : ramLoad w snap bs = some c₀)
    (hCoup : CoupPure Rel
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) w p T_H c₀))
      RHS)
    (hRel : ∀ res y, Rel res y →
      ∃ out_L c_end,
        res = some (out_L, c_end) ∧
        c_end.time ≤ T_H ∧
        c_end.queries ≤ Q ∧
        c_end.touched ⊆ Finset.Ico 0 Sp ∧
        post out_L ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt primSpec w p T_H Q Sp primAnsBudget (fun _ => True) post snap bs := by
  have hBudEq : pqPrimAnsBudget = primAnsBudget := by funext q; cases q <;> rfl
  rw [← hBudEq]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff _ _ _ _ _ _ _ _ _ _ _).1 ?_⟩
  refine NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt primSpec shortAnsNonemptyAt_pqPrim
    (fun _ _ => trivial) fun res hres => ?_
  have hExEq : ramRunWithin (spec := primSpec) w RAMMacros.none p T_H T_H c₀ =
      ramExec (spec := primSpec) w p T_H c₀ :=
    ramRunWithin_eq_ramExec w p T_H T_H c₀ (by omega)
  have hres' : res ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) w p T_H c₀)) := by
    rw [← hExEq, ← np_restrictAnsAt_eq]
    exact hres
  obtain ⟨J, hJ1, _, hJR⟩ := hCoup
  rw [← hJ1, support_map, Set.mem_image] at hres'
  obtain ⟨⟨res₀, y₀⟩, hpJ, rfl⟩ := hres'
  obtain ⟨out_L, c_end, rfl, ht, hq, htc, hPost⟩ := hRel res₀ y₀ (hJR _ hpJ)
  have hCard : c_end.touched.card ≤ Sp := by
    calc c_end.touched.card ≤ (Finset.Ico 0 Sp).card := Finset.card_le_card htc
      _ = Sp := by simp
  exact ⟨out_L, c_end, rfl, ht, hq, hCard, hPost, trivial⟩

/-- **Combined worst-case halting theorem (`link12_haltsStepAt`):**
discharges the `halts` conjunct of `Link2ExecSound` (`Sp := P.memTop`) directly from
`stage1_exec_coup` and `stage2_exec_coup`. -/
theorem link12_haltsStepAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => P.n) (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAns P.n ans₀
              (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁
          R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)
        (fun q => q.isRight = true) (P.caps₁ 0)) :
    RAMPhaseHaltsStepAt primSpec P.w (linkProg1 P R p_A) T_H (P.caps₁ 0) P.memTop
      primAnsBudget (fun _ => True)
      (fun out σ =>
        (∃ c rem, BitCodec.decode (α := Ch) out = some (c, rem) ∧ chOK c) ∧
        ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
          RAMPhaseHaltsStepAt primSpec P.w (linkProg2 P R p_A) T_H (P.caps₁ 0) P.memTop
            primAnsBudget (fun _ => True)
            (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
            σ (BitCodec.encode x₂))
      (RAMSnapshot.empty _) (BitCodec.encode x₁) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup Rk2 hL hW hSB hWT hHaltsA hCanonA hChain
    hB_oaC hx₁ hQCapAll
  refine ramPhaseHaltsStepAt_of_coup hLoad1 hCoup1 fun res cm hRel1 => ?_
  obtain ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨ch, tail, hDecCh, _, hChOK⟩, hMid⟩ := hRel1
  refine ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨⟨ch, tail, hDecCh, hChOK⟩, fun x₂ hx₂ => ?_⟩⟩
  obtain ⟨c₀₂, hLoad2, hCoup2⟩ := stage2_exec_coup Rk2 hL hW hSB hMid hx₂
  refine ramPhaseHaltsStepAt_of_coup hLoad2 hCoup2 fun res₂ out₂ hRel2 => ?_
  obtain ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, y, tail2, hDec2, _⟩ := hRel2
  exact ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, ⟨y, tail2, hDec2⟩⟩

/-! ## 4. Honest-`primBaseImpl` transfer (`oa_C ↔ oa`) and `unifBridge` identity -/

/-- Under `CryptoWellFormedPrimitivesδ P_prim` and `SpqrOutBounded P_prim`, every outcome in
`support (simulateQ (primBaseImpl P_prim) M)` lies in `supportHonest PrimAnsHonest M`. -/
theorem support_primBaseImpl_subset_honest {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {α : Type} (M : OracleComp (unifSpec + primSpec) α) :
    support (simulateQ (primBaseImpl P_prim) M) ⊆ supportHonest PrimAnsHonest M := by
  induction M using OracleComp.inductionOn with
  | pure _ => simp [supportHonest]
  | query_bind i mx ih =>
      intro y hy
      dsimp only [primBaseImpl] at hy
      rw [simulateQ_bind] at hy
      rcases (mem_support_bind_iff _ _ _).1 hy with ⟨u, hu, hyu⟩
      dsimp only [supportHonest]
      rw [simulateQ_bind, mem_support_bind_iff]
      rcases i with n_u | pq
      · exact ⟨u, by simp [restrictHonest], ih u hyu⟩
      · have hQ : simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P_prim)
            (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P_prim pq := by simp
        rw [hQ] at hu
        have hHon : PrimAnsHonest pq u := ⟨P_prim, hP, ⟨hSpqr.1, hSpqr.2⟩, hu⟩
        refine ⟨u, ?_, ih u hyu⟩
        rw [simulateQ_spec_query]
        dsimp only [restrictHonest]
        rw [support_map]
        exact ⟨⟨u, hHon⟩, by simp, rfl⟩

/-- `simulateQ (unifBridge W).toQueryImpl` is the identity on `OracleComp (unifSpec + W) α`. -/
theorem simulateQ_unifBridge {ι : Type} {W : OracleSpec ι} {α : Type}
    (M : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl M = M := by
  induction M using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases i with u | q
      · change (query (spec := unifSpec + W) (.inl u) >>= fun r =>
            simulateQ (unifBridge W).toQueryImpl (mx r)) = _
        exact bind_congr ih
      · change (query (spec := unifSpec + W) (.inr q) >>= fun r =>
            simulateQ (unifBridge W).toQueryImpl (mx r)) = _
        exact bind_congr ih

/-- Intermediate Stage-1 → Stage-2 honest coupling relation between `oa₁` (`clampGameAns`-wrapped
`evalOracleRAM`) and `oa₂` (`oa`) along `primBaseImpl P_prim`. -/
def MidHonestRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w qFuel₂ n : ℕ)
    (honestIn₂ : Ch → In₂ → Prop) (ch : Ch) :
    RAMTransducerMid G Bool R.r → RAMTransducerMid G Bool R.r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ k₁, .paused t₂ s₂ k₂ =>
      ∃ (ht : t₁ = t₂) (rem₂ : Fin 2 → ℕ),
        s₁ = s₂ ∧
        (∀ a : G.Range t₁, ShortAnsAt G (fun _ => n) t₁ a →
          eqOnAnsAt (spec := G) (fun _ => n) (k₁ a) (k₂ (ht ▸ a))) ∧
        (∀ a : G.Range t₂,
          (∀ k : Fin 2, IsQueryBoundP (k₂ a) (fun q => isGameKind wire.game k.val q = true)
            (rem₂ k)) ∧
          AllGameQueriesFit n (k₂ a)) ∧
        RAMStage2PausedHonestResp wire R w RAMMacros.none 2 qFuel₂ rem₂ n honestIn₂
          PrimAnsHonest ch t₂ s₂
  | _, _ => False

private theorem shortAnsAt_of_resp {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {g : GameWireCodec G} {n : ℕ} {t : G.Domain} {respBits : List Bool}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hRespEnc : respBits = BitCodec.encode (g.decR t respBits))
    (hRespLen : respBits.length ≤ n) :
    ShortAnsAt G (fun _ => n) t (g.decR t respBits) := by
  dsimp only [ShortAnsAt]; rw [hSigG, List.length_append, ← hRespEnc]; omega

private theorem stage2PostLoop_honest_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w n : ℕ}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2) (x₂ : In₂) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage2PostLoopHonestResp wire R w RAMMacros.none 2 n PrimAnsHonest fuel rem snap →
      simulateQ (primBaseImpl P_prim)
        (do
          let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa₁ fuel snap
          let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
            snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
          pure (wire.cOut.decodeOut outBits)) =
      simulateQ (primBaseImpl P_prim)
        (do
          let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa₂ fuel snap
          let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
            snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
          pure (wire.cOut.decodeOut outBits))
  | _, .pure _, _, _, _, hEq, _, _, _ => by obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hStepL : ∀ k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool,
          simulateQ (primBaseImpl P_prim) (do
              let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut (OracleComp.queryBind (.inl u) k_oa) fuel snap
              let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
                snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
              pure (wire.cOut.decodeOut outBits)) =
          ((query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>= fun r =>
            simulateQ (primBaseImpl P_prim) (do
                let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut (k_oa r) fuel snap
                let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
                  snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
                pure (wire.cOut.decodeOut outBits))) := fun k_oa => by
        change simulateQ (primBaseImpl P_prim) ((query (spec := unifSpec + primSpec) (.inl u) >>= _) >>= _) = _
        dsimp only [primBaseImpl]; rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hStepL k₁, hStepL k₂]
      exact bind_congr fun r => stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ fuel
        (k₁ r) (k₂ r) rem snap (hK r) (remInl_of_querySite rfl hRem r) (hFit r) hHon
  | 0, .queryBind (.inr _) _, _, _, _, hEq, _, _, _ => by obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq; rfl
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hUnf : ∀ k_oa : G.Range t → OracleComp (unifSpec + G) Bool,
          simulateQ (primBaseImpl P_prim) (do
              let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut (OracleComp.queryBind (.inr t) k_oa) (fuel + 1) snap
              let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
                snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
              pure (wire.cOut.decodeOut outBits)) =
          (simulateQ (primBaseImpl P_prim) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t)) >>= fun p =>
            simulateQ (primBaseImpl P_prim) (do
                let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut (k_oa (wire.game.decR t p.1)) fuel p.2
                let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
                  snap₂ (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)
                pure (wire.cOut.decodeOut outBits))) := fun k_oa => by
        change simulateQ (primBaseImpl P_prim) ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t) >>= fun ⟨o, s⟩ =>
              runRAMHandleLoop w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK wire.game)
                wire.game wire.cAOut (k_oa (wire.game.decR t o)) fuel s) >>= _) = _
        rw [bind_assoc, simulateQ_bind]
      rw [hUnf k₁, hUnf k₂]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
      obtain ⟨hRespEnc, hRespLen, hHonNext⟩ :=
        hHon t k rfl hkPos (by rw [hEncQ]; exact hFit.1) p (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      exact stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ fuel
        (k₁ (wire.game.decR t p.1)) (k₂ (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
        (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext

/-- Honest Stage-2 equality on `simulateQ (primBaseImpl P_prim)` from `MidHonestRel`. -/
theorem eval2Kernel_honest_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ}
    {honestIn₂ : Ch → In₂ → Prop} {ch : Ch} {x₂ : In₂}
    {mid₁ mid₂ : RAMTransducerMid G Bool R.r}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hIn₂ : honestIn₂ ch x₂)
    (hMid : MidHonestRel wire R w qFuel₂ n honestIn₂ ch mid₁ mid₂) :
    simulateQ (primBaseImpl P_prim) (R.eval2Kernel w RAMMacros.none wire mid₁ x₂ qFuel₂) =
      simulateQ (primBaseImpl P_prim) (R.eval2Kernel w RAMMacros.none wire mid₂ x₂ qFuel₂) := by
  cases mid₁ with
  | done b₁ s₁ => cases mid₂ with | done b₂ s₂ => obtain ⟨rfl, rfl⟩ := hMid; rfl | paused _ _ _ => exact False.elim hMid
  | paused t₁ s₁ k₁ =>
      cases mid₂ with
      | done _ _ => exact False.elim hMid
      | paused t₂ s₂ k₂ =>
          obtain ⟨ht, rem₂, rfl, hK, hBounds, hPaused⟩ := hMid; subst ht
          dsimp only [TwoStageRAMTransducer.eval2Kernel]; rw [simulateQ_bind, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨respBits, snap₁⟩ hp => ?_
          obtain ⟨hRespEnc, hRespLen, hPostHon⟩ :=
            hPaused x₂ hIn₂ (respBits, snap₁) (support_primBaseImpl_subset_honest hP hSpqr _ hp)
          exact stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ qFuel₂
            (k₁ (wire.game.decR t₁ respBits)) (k₂ (wire.game.decR t₁ respBits))
            rem₂ snap₁ (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hBounds _).1 (hBounds _).2 hPostHon

private theorem chDone_honest_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ} {honestIn₂ : Ch → In₂ → Prop}
    (snap : RAMSnapshot R.r) (b : Bool) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
      (simulateQ (primBaseImpl P_prim)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>=
          fun ⟨chBits, snap'⟩ => pure (wire.cCh.decodeOut chBits, .done b snap')))
      (simulateQ (primBaseImpl P_prim)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>=
          fun ⟨chBits, snap'⟩ => pure (wire.cCh.decodeOut chBits, .done b snap'))) := by
  refine CoupPure.mono (CoupPure.refl_mem _) ?_
  rintro ⟨ch, mid⟩ _ ⟨rfl, hMem⟩
  rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨⟨chBits, snap'⟩, _, hEqP⟩ := hMem
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEqP
  rw [hEqP]; exact ⟨rfl, rfl, rfl⟩

private theorem stage1Loop_honest_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ}
    {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage1LoopHonestResp wire R w RAMMacros.none 2 qFuel₂ n honestIn₂
        PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
        (simulateQ (primBaseImpl P_prim)
          (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa₁ fuel snap))
        (simulateQ (primBaseImpl P_prim)
          (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa₂ fuel snap))
  | _, .pure b, _, _, snap, hEq, _, _, _ => by
      rw [eqOnAnsAt_pure_left hEq]; exact chDone_honest_coup snap b
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hStepL : ∀ k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool,
          simulateQ (primBaseImpl P_prim) (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
              (OracleComp.queryBind (.inl u) k_oa) fuel snap) =
          ((query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>= fun r =>
            simulateQ (primBaseImpl P_prim) (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (k_oa r) fuel snap)) :=
        fun k_oa => by
          change simulateQ (primBaseImpl P_prim) (query (spec := unifSpec + primSpec) (.inl u) >>= _) = _
          dsimp only [primBaseImpl]; rw [simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hStepL k₁, hStepL k₂]
      refine CoupPure.bind (CoupPure.refl _) fun r₁ r₂ hr => ?_; subst hr
      exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt fuel (k₁ r₁) (k₂ r₁) rem snap
        (hK r₁) (remInl_of_querySite rfl hRem r₁) (hFit r₁) hHon
  | 0, .queryBind (.inr _) _, _, _, snap, hEq, _, _, _ => by
      obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact chDone_honest_coup snap wire.cAOut.defaultVal
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hUnf : ∀ k_oa : G.Range t → OracleComp (unifSpec + G) Bool,
          simulateQ (primBaseImpl P_prim) (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
              (OracleComp.queryBind (.inr t) k_oa) (fuel + 1) snap) =
          (simulateQ (primBaseImpl P_prim) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t)) >>= fun ⟨outBits, snap'⟩ =>
              simulateQ (primBaseImpl P_prim) (match outBits with
                | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t snap' k_oa)
                | false :: respBits => runRAMStage1Loop w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
                    (k_oa (wire.game.decR t respBits)) fuel snap'
                | [] => runRAMStage1Loop w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
                    (k_oa (wire.game.decR t [])) fuel snap')) := fun k_oa => by
        change simulateQ (primBaseImpl P_prim) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t) >>= _) = _
        rw [simulateQ_bind]; exact bind_congr fun ⟨_, _⟩ => rfl
      rw [hUnf k₁, hUnf k₂]
      refine CoupPure.bind (CoupPure.refl_mem _) ?_
      rintro ⟨outBits, snap'⟩ _ ⟨rfl, hp⟩
      have hStepHon := hHon.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1)
        (outBits, snap') (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      rcases outBits with _ | ⟨tag, payload⟩
      · exact False.elim hStepHon
      · cases tag
        · obtain ⟨hRespEnc, hRespLen, hHonNext⟩ := hStepHon
          exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt fuel
            (k₁ (wire.game.decR t payload)) (k₂ (wire.game.decR t payload))
            (Function.update rem k (rem k - 1)) snap'
            (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext
        · obtain ⟨_, hPausedHon⟩ := hStepHon
          dsimp only; rw [simulateQ_pure, simulateQ_pure]
          exact CoupPure.pure ⟨rfl, rfl, Function.update rem k (rem k - 1), rfl, hK,
            fun a => ⟨hRemNext a, hFit.2 a⟩, hPausedHon⟩

/-- Honest Stage-1 `CoupPure` coupling on `simulateQ (primBaseImpl P_prim)` from `eqOnAnsAt` and
`RAMStage1ChainHonestResp`. -/
theorem eval1Kernel_honest_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₁ qFuel₂ n : ℕ} {counts : Fin 2 → ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} {x₁ : In₁}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hEq : eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂)
    (hB : AdvGameBounded wire.game qFuel₁ counts n oa₂)
    (hChainHon : RAMStage1ChainHonestResp wire R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (hIn₁ : honestIn₁ x₁) :
    CoupPure
      (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
      (simulateQ (primBaseImpl P_prim)
        (R.eval1Kernel w RAMMacros.none wire (fun _ => oa₁) x₁ qFuel₁))
      (simulateQ (primBaseImpl P_prim)
        (R.eval1Kernel w RAMMacros.none wire (fun _ => oa₂) x₁ qFuel₁)) := by
  dsimp only [TwoStageRAMTransducer.eval1Kernel]
  rw [simulateQ_bind, simulateQ_bind]
  refine CoupPure.bind (CoupPure.refl_mem _) ?_
  rintro ⟨aBits, snap₀⟩ _ ⟨rfl, hp₀⟩
  have hp₀Hon := support_primBaseImpl_subset_honest hP hSpqr _ hp₀
  have hLoopHon := hChainHon x₁ hIn₁ (aBits, snap₀) hp₀Hon
  exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt qFuel₁ oa₁ oa₂ counts snap₀
    hEq hB.2.1 hB.2.2 hLoopHon

end Computational.Proofs.WordRAM.Link.TransducerLink2Coupling
