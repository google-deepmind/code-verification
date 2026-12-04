/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2Coupling  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Per-Query Answer-Budget Extension of `TransducerLink2` (`Link2At`)

Untrusted, proof-side only (`std3` axioms only). Extends `TransducerLink2Coupling` and
`PqxdhLink2Witness.shcr_exec_thm` (keeping `0 B` diff across all of
`Computational/Proofs/WordRAM/Link/**`) from a uniform scalar answer cap `fun _ => P.n` to an
arbitrary per-query answer-bit budget `ansA : G.Domain → ℕ` with `∀ t, ansA t ≤ P.n` and
`∀ t, P.dAnsBits.length ≤ ansA t`:

1. **§1. Monotonicity across answer budgets (`shortAnsAt_mono`, `ramPhaseHaltsStepAt_mono_ans`,
   `ramPhaseCanonQueriesWhere_mono_ans`, `eqOnAnsAt_mono_ans`):** narrows any adversary satisfying
   `hndlKeyIndAnsBudget S b n` down to any tighter per-query cap `ansA ≤ hndlKeyIndAnsBudget S b n`.
2. **§2. Per-query two-stage certificates (`RAMStage1ChainHaltsByKindAt`,
   `RAMStage1ChainHonestRespAt`):** strengthens the response-emitting phases (`handlePreP` continue,
   `resumeP`, `handlePostP`) with `respBits.length ≤ ansA t` while forgetting cleanly to
   `RAMStage1ChainHaltsByKind` (`.toPlain`) so `TransducerLink2Coupling.eval12_isQueryBoundP_min`
   and `relocPhase_coup_step` apply directly.
3. **§3. Per-query clamped adversary tree (`clampGameAnsAt`):** clamps oversized responses against
   `ansA t` instead of `P.n`, preserving `eqOnAnsAt ansA`, `IsQueryBoundP`, `AllGameQueriesFit`,
   `AdvGameBounded`, and step lemmas.
4. **§4. Stage-1 & Stage-2 `CoupPure` simulation and honest coupling at `ansA`
   (`stage1_exec_coup_at`, `stage2_exec_coup_at`, `link12_haltsStepAt_at`,
   `eval1Kernel_honest_coup_at`, `eval2Kernel_honest_eq_at`, `shcr_exec_thm_at`):** reuses
   `linkProg1` / `linkProg2` verbatim whenever `R` guarantees `respBits.length ≤ ansA t ≤ P.n` on
   all `supportAnsAt pqPrimAnsBudget` runs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec capQ₀ decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesAt ramCanonQueriesWhere ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax restrictAnsAt runRAMHandleLoop
  runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv PrimBaseSpec
  Primitives QueryBudget Setup isPrimQuery₀ kemShCrExp kyberCtLen kyberPkLen primBaseImpl
  primImpl primQueryBudget primSpec sampleCoins32 sampleKemKeyGen)
open _root_.SignalPqxdh.Security.RAM (shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget pqxdhTimeH primAnsBudget
  ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_prod_len
  primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded PrimAnsHonest
  RAMPhaseHaltsAt RAMStage1ChainHaltsByKind RAMStage1LoopHaltsByKind RAMStage2DoneHaltsByKind
  RAMStage2PausedHaltsByKind RAMStage2PostLoopHaltsByKind ShcrIn₁Honest ShcrIn₂Honest isGameKind
  isQueryBoundP_mono_pred pqPrimAnsBudget restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ramExec ramExec_step ramRunPhase_eq_ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (IsRelocPreservedReg RAMDataFits capReg
  capReg_ne_fA capReg_ne_other_sys fR fR_ne_fA isRelocPreservedReg_fA isRelocPreservedReg_sys
  linkRegs packBits_length packBits_nil ramDataFits_empty ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regBankSz regCap0 regCur regOne regOutLen regOutPtr regPaused regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AnswersFitAt CoupPure Link2Params
  advQuerySitesAux adv_step_classify_at allQueriesShortUnderAt_of_answersFitAt copyMemRange
  coupPure_simulateQ_of_ansAt embA2 embA2_injective embA2_ne_abortLen embA2_ne_abortPtr
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left linkProg1
  linkProg1_segments linkProg2 linkProg2_segments np_ramRunHaltsAt_iff ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand regAbortLen regAbortPtr)
open Computational.Proofs.WordRAM.Link.TransducerLink2Exec (PrimLink2Layout PrimStepBudget
  advCompOfCfg bootAndPre2_done_exec bootAndPre2_paused_exec bootAndPreInit1_exec chDoneExit1_exec
  decodeAdvRes evalOracleRAM_eq_advCompOfCfg finExit2_exec mkPrimLink2Layout mkPrimStepBudget
  ramPhaseHaltsAt_to_ramRunHaltsAt segFinPrep2_exec segHAndFinPrep2_from_h_exec segHPre1_exec
  segPostInit1_exec segPostPost2_exec segPostPre1_cont_exec segPostPre1_pause_exec segPostRes2_exec
  segQPre1_pos_exec segQPre2_pos_exec stepFuel_le_unif)
open Computational.Proofs.WordRAM.Link.TransducerLink2Coupling (MidRelDone Stage2ExitRel
  TwoStageNativeWire eval12_isQueryBoundP_min nextAdvCfg relocPhase_coup_step
  shortAnsNonemptyAt_pqPrim simulateQ_unifBridge support_primBaseImpl_subset_honest)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup linkChooseW linkFindW
  mkPrimLink2Params mkShcrNat pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)

local macro "tl2a_nmem" : tactic =>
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

/-! ## §1. Monotonicity across Per-Query Answer Budgets (`ans₁ ≤ ans₂`) -/

theorem shortAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    (q : G.Domain) (a : G.Range q) (h : ShortAnsAt G ans₁ q a) :
    ShortAnsAt G ans₂ q a := by
  unfold ShortAnsAt at h ⊢
  have := hLe q
  omega

theorem supportAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} (M : OracleComp (unifSpec + G) α) :
    supportAnsAt (spec := G) ans₁ M ⊆ supportAnsAt (spec := G) ans₂ M := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ hx; exact hx
  | query_bind i mx ih =>
      intro y hy
      dsimp only [supportAnsAt] at hy ⊢
      rw [simulateQ_bind, mem_support_bind_iff] at hy ⊢
      obtain ⟨u, hu, hyu⟩ := hy
      refine ⟨u, ?_, ih u hyu⟩
      rcases i with n_u | gq
      · simp [restrictAnsAt]
      · rw [simulateQ_spec_query] at hu ⊢
        dsimp only [restrictAnsAt] at hu ⊢
        rw [support_map] at hu ⊢
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hu
        exact ⟨⟨a, shortAnsAt_mono hLe gq a ha⟩, by simp, rfl⟩

theorem ramRunHaltsAt_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ans₁ ans₂ : G.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt G w p maxT Q Sp ans₂ memOK post fuel c →
      ramRunHaltsAt G w p maxT Q Sp ans₁ memOK post fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := hStep st (supportAnsAt_mono hLe _ hst)
        cases st with
        | fault => exact hst'
        | halt _ _ => exact hst'
        | next c' => exact ramRunHaltsAt_mono_ans hLe fuel c' hst'⟩

theorem ramPhaseHaltsStepAt_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ans₁ ans₂ : G.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    (h : RAMPhaseHaltsStepAt G w p T Q Sp ans₂ memOK post snap bs) :
    RAMPhaseHaltsStepAt G w p T Q Sp ans₁ memOK post snap bs :=
  let ⟨c₀, hLoad, hRun⟩ := h
  ⟨c₀, hLoad, ramRunHaltsAt_mono_ans hLe T c₀ hRun⟩

theorem ramCanonQueriesWhere_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w maxT : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere G w qBufOK p maxT ans₂ fuel c →
      ramCanonQueriesWhere G w qBufOK p maxT ans₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hQ, hStep⟩ =>
      ⟨hQ, fun st hst => by
        have hst' := hStep st (supportAnsAt_mono hLe _ hst)
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_ans hLe fuel c' hst'
        | _ => trivial⟩

theorem ramPhaseCanonQueriesWhere_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : G.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    (h : RAMPhaseCanonQueriesWhere G w qBufOK p T ans₂ snap bs) :
    RAMPhaseCanonQueriesWhere G w qBufOK p T ans₁ snap bs :=
  fun c₀ hLoad => ramCanonQueriesWhere_mono_ans hLe T c₀ (h c₀ hLoad)

theorem eqOnAnsAt_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) {α : Type} :
    ∀ {oa₁ oa₂ : OracleComp (unifSpec + G) α},
      eqOnAnsAt (spec := G) ans₂ oa₁ oa₂ →
      eqOnAnsAt (spec := G) ans₁ oa₁ oa₂
  | .pure x, oa₂, hEq => by
      obtain rfl := (eqOnAnsAt_pure_left hEq).symm
      rfl
  | .queryBind (.inl u) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt
      change simulateQ (restrictAnsAt (spec := G) ans₁)
          (liftM ((unifSpec + G).query (.inl u)) >>= k₁) =
        simulateQ (restrictAnsAt (spec := G) ans₁)
          (liftM ((unifSpec + G).query (.inl u)) >>= k₂)
      rw [simulateQ_bind, simulateQ_bind]
      exact bind_congr fun r => eqOnAnsAt_mono_ans hLe (hk r)
  | .queryBind (.inr t) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt
      change simulateQ (restrictAnsAt (spec := G) ans₁)
          (liftM ((unifSpec + G).query (.inr t)) >>= k₁) =
        simulateQ (restrictAnsAt (spec := G) ans₁)
          (liftM ((unifSpec + G).query (.inr t)) >>= k₂)
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
      change (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G ans₁) (.inr t) :
            OracleComp (unifSpec + specAnsAt G ans₁) ((specAnsAt G ans₁).Range t))) >>= _ =
        (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G ans₁) (.inr t) :
            OracleComp (unifSpec + specAnsAt G ans₁) ((specAnsAt G ans₁).Range t))) >>= _
      rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      refine bind_congr fun ⟨a, ha₁⟩ => ?_
      simp only [Function.comp, pure_bind]
      exact eqOnAnsAt_mono_ans hLe (hk a (shortAnsAt_mono hLe t a ha₁))

private theorem ramRunHaltsAt_mono_post {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, post₁ out snap → post₂ out snap) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt W w p maxT Q Sp ansBudget memOK post₁ fuel c →
      ramRunHaltsAt W w p maxT Q Sp ansBudget memOK post₂ fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := hStep st hst
        cases st with
        | fault => exact hst'
        | next c' => exact ramRunHaltsAt_mono_post hImp fuel c' hst'
        | halt out c' => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hImp out _ hst'.2.2.2.2⟩⟩

/-! ## §2. Per-Query Two-Stage Certificates (`RAMStage*HaltsByKindAt` & `RAMStage*HonestRespAt`) -/

/-- Stage-2 post-resume worst-case halting certificate strengthened with `outBits.length ≤ ansA t`. -/
@[expose] def RAMStage2PostLoopHaltsByKindAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)
    (qPostK : Fin K → ℕ) (qFin n S : ℕ)
    (ansA : G.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ) (x₂ : In₂) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
          (qPostK k) S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            outBits = BitCodec.encode (w.game.decR t outBits) ∧
            outBits.length ≤ ansA t ∧
            RAMStage2PostLoopHaltsByKindAt w R wd M K qPostK qFin n S ansA ansW₂ x₂ fuel
              (Function.update rem k (rem k - 1)) snap')
          snap (w.game.encQ t))

/-- Stage-2 `resumeP` + post-loop halting certificate strengthened with `respBits.length ≤ ansA t`. -/
@[expose] def RAMStage2PausedHaltsByKindAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (qRes : ℕ) (qPostK : Fin K → ℕ) (qFin n nIO S : ℕ)
    (ansA : G.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ) (t : G.Domain) (snap : RAMSnapshot R.r) :
    Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₂ wd M R.resumeP R.tRes qRes S ansW₂
      (fun respBits snap₁ =>
        (∀ a ∈ snap₁.touched, a < S) ∧
        respBits = BitCodec.encode (w.game.decR t respBits) ∧
        respBits.length ≤ ansA t ∧
        RAMStage2PostLoopHaltsByKindAt w R wd M K qPostK qFin n S ansA ansW₂ x₂ qFuel₂ rem snap₁)
      snap (w.cIn₂.encode x₂)

/-- Coupled Stage-1 + Stage-2 halting certificate strengthened with `respBits.length ≤ ansA t`. -/
@[expose] def RAMStage1LoopHaltsByKindAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ) (ansA : G.Domain → ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
          (qPreK k) S ansW₁
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            match outBits with
            | true :: chBits =>
                (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
                RAMStage2PausedHaltsByKindAt w R wd M K qFuel₂
                  (Function.update rem k (rem k - 1)) qRes qPostK qFin n nIO S ansA ansW₂ t snap'
            | false :: respBits =>
                respBits = BitCodec.encode (w.game.decR t respBits) ∧
                respBits.length ≤ ansA t ∧
                RAMStage1LoopHaltsByKindAt w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
                  n nIO S ansA ansW₁ ansW₂ chOK fuel (Function.update rem k (rem k - 1)) snap'
            | [] => False)
          snap (w.game.encQ t))

/-- End-to-end 2-stage worst-case per-kind halting certificate with per-query answer bound `ansA`. -/
@[expose] def RAMStage1ChainHaltsByKindAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin K → ℕ)
    (n nIO S : ℕ) (ansA : G.Domain → ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₁ wd M R.initP R.tInit qInit S ansW₁
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < S) ∧
        (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKindAt w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
          n nIO S ansA ansW₁ ansW₂ chOK qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)

private theorem ramPhaseHaltsAt_mono {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r wd T Q S : ℕ} {M : RAMMacros} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hImp : ∀ out snap', post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsAt W wd M p T Q S ansW post₁ snap bs) :
    RAMPhaseHaltsAt W wd M p T Q S ansW post₂ snap bs := fun o ho =>
  let ⟨out, c, hEq, hT, hQ, hSp, hP⟩ := h o ho
  ⟨out, c, hEq, hT, hQ, hSp, hImp out ⟨c.data, c.touched⟩ hP⟩

theorem RAMStage2PostLoopHaltsByKindAt.toPlain {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K : ℕ}
    {qPostK : Fin K → ℕ} {qFin n S : ℕ} {ansA : G.Domain → ℕ}
    {ansW₂ : W_chal₂.Domain → ℕ} {x₂ : In₂} :
    ∀ {fuel : ℕ} {rem : Fin K → ℕ} {snap : RAMSnapshot R.r},
      RAMStage2PostLoopHaltsByKindAt w R wd M K qPostK qFin n S ansA ansW₂ x₂ fuel rem snap →
      RAMStage2PostLoopHaltsByKind w R wd M K qPostK qFin n S ansW₂ x₂ fuel rem snap
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨hFin, hStep⟩ =>
      ⟨hFin, fun t k hk hPos hLen =>
        ramPhaseHaltsAt_mono (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4.toPlain⟩)
          (hStep t k hk hPos hLen)⟩

theorem RAMStage2PausedHaltsByKindAt.toPlain {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K qFuel₂ : ℕ} {rem : Fin K → ℕ}
    {qRes : ℕ} {qPostK : Fin K → ℕ} {qFin n nIO S : ℕ} {ansA : G.Domain → ℕ}
    {ansW₂ : W_chal₂.Domain → ℕ} {t : G.Domain} {snap : RAMSnapshot R.r}
    (h : RAMStage2PausedHaltsByKindAt w R wd M K qFuel₂ rem qRes qPostK qFin n nIO S ansA ansW₂ t snap) :
    RAMStage2PausedHaltsByKind w R wd M K qFuel₂ rem qRes qPostK qFin n nIO S ansW₂ t snap :=
  fun x₂ hx₂ => ramPhaseHaltsAt_mono (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4.toPlain⟩) (h x₂ hx₂)

theorem RAMStage1LoopHaltsByKindAt.toPlain {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K qFuel₂ qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin K → ℕ} {n nIO S : ℕ} {ansA : G.Domain → ℕ}
    {ansW₁ : W_chal₁.Domain → ℕ} {ansW₂ : W_chal₂.Domain → ℕ} {chOK : Ch → Prop} :
    ∀ {fuel : ℕ} {rem : Fin K → ℕ} {snap : RAMSnapshot R.r},
      RAMStage1LoopHaltsByKindAt w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S ansA ansW₁ ansW₂ chOK fuel rem snap →
      RAMStage1LoopHaltsByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S ansW₁ ansW₂ chOK fuel rem snap
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨hCD, hStep⟩ =>
      ⟨hCD, fun t k hk hPos hLen =>
        ramPhaseHaltsAt_mono (fun out _ ⟨h1, h2⟩ => ⟨h1, by
          cases out with
          | nil => exact h2
          | cons b tl => cases b with
            | false => exact ⟨h2.1, h2.2.2.toPlain⟩
            | true => exact ⟨h2.1, h2.2.toPlain⟩⟩)
          (hStep t k hk hPos hLen)⟩

theorem RAMStage1ChainHaltsByKindAt.toPlain {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K qFuel₁ qFuel₂ : ℕ}
    {counts : Fin K → ℕ} {qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin K → ℕ}
    {n nIO S : ℕ} {ansA : G.Domain → ℕ}
    {ansW₁ : W_chal₁.Domain → ℕ} {ansW₂ : W_chal₂.Domain → ℕ} {chOK : Ch → Prop}
    (h : RAMStage1ChainHaltsByKindAt w R wd M K qFuel₁ qFuel₂ counts qInit qCD qRes qFin
      qPreK qPostK n nIO S ansA ansW₁ ansW₂ chOK) :
    RAMStage1ChainHaltsByKind w R wd M K qFuel₁ qFuel₂ counts qInit qCD qRes qFin
      qPreK qPostK n nIO S ansW₁ ansW₂ chOK :=
  fun x₁ hx₁ => ramPhaseHaltsAt_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.toPlain⟩) (h x₁ hx₁)

/-- Honest-challenger Stage-2 post-resume canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage2PostLoopHonestRespAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (ansA : G.Domain → ℕ)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₂
            (evalRAMPhase (spec := W_chal₂) wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ ansA t ∧
          RAMStage2PostLoopHonestRespAt w R wd M K n ansA honestW₂ fuel
            (Function.update rem k (rem k - 1)) p.2

/-- Honest-challenger Stage-2 `resumeP` + post-loop canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage2PausedHonestRespAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (n : ℕ) (ansA : G.Domain → ℕ) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (ch : Ch) (t : G.Domain) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, honestIn₂ ch x₂ →
    ∀ p₁ ∈ supportHonest honestW₂
        (evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
      p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧
      p₁.1.length ≤ ansA t ∧
      RAMStage2PostLoopHonestRespAt w R wd M K n ansA honestW₂ qFuel₂ rem p₁.2

/-- Honest-challenger Stage-1 + Stage-2 canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage1LoopHonestRespAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ n : ℕ)
    (ansA : G.Domain → ℕ)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.handlePreP
              (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
          match p.1 with
          | true :: chBits =>
              chOK (w.cCh.decodeOut chBits) ∧
              RAMStage2PausedHonestRespAt w R wd M K qFuel₂ (Function.update rem k (rem k - 1))
                n ansA honestIn₂ honestW₂ (w.cCh.decodeOut chBits) t p.2
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              respBits.length ≤ ansA t ∧
              RAMStage1LoopHonestRespAt w R wd M K qFuel₂ n ansA honestIn₂ honestW₁ honestW₂ chOK
                fuel (Function.update rem k (rem k - 1)) p.2
          | [] => False)

/-- End-to-end honest-challenger 2-stage game-response canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage1ChainHonestRespAt {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (n : ℕ) (ansA : G.Domain → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, honestIn₁ x₁ →
    ∀ p₀ ∈ supportHonest honestW₁
        (evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn₁.encode x₁)),
      RAMStage1LoopHonestRespAt w R wd M K qFuel₂ n ansA honestIn₂ honestW₁ honestW₂ chOK
        qFuel₁ counts p₀.2

/-! ## §3. Per-Query Clamped Adversary Tree (`clampGameAnsAt`) -/

/-- Clamp every game-query response `a : G.Range t` exceeding `ansA t` encoded bits to `ans₀ t`. -/
@[expose] def clampGameAnsAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t) {α : Type} :
    OracleComp (unifSpec + G) α → OracleComp (unifSpec + G) α
  | .pure x => .pure x
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => clampGameAnsAt ansA ans₀ (k r)
  | .queryBind (.inr t) k =>
      .queryBind (.inr t) fun (a : G.Range t) =>
        clampGameAnsAt ansA ans₀ (k (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))

private theorem queryBind_eq_liftM_bind {ι : Type} {S : OracleSpec ι} {α : Type}
    (i : S.Domain) (k : S.Range i → OracleComp S α) :
    OracleComp.queryBind i k = (liftM (S.query i) >>= k) := rfl

theorem clampGameAnsAt_shortAns {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    (t : G.Domain) (a : G.Range t) :
    ShortAnsAt G ansA t (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t) := by
  unfold ShortAnsAt
  rw [hSig, List.length_append]
  split_ifs with hle
  · omega
  · have hlen0 : (BitCodec.encode (ans₀ t)).length ≤ ansA t := by rw [← hAns₀ t]; exact hFbAns t
    omega

theorem clampGameAnsAt_eqOnAnsAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ →
      eqOnAnsAt (spec := G) ansA (clampGameAnsAt ansA ans₀ oa₁) oa₂
  | .pure x, oa₂, hEq => by
      obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | .queryBind (.inl u) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt
      simp only [clampGameAnsAt, queryBind_eq_liftM_bind, simulateQ_bind]
      exact bind_congr fun r => clampGameAnsAt_eqOnAnsAt hSig (k₁ r) (k₂ r) (hk r)
  | .queryBind (.inr t) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt
      dsimp only [clampGameAnsAt]
      change simulateQ (restrictAnsAt (spec := G) ansA)
          (liftM ((unifSpec + G).query (.inr t)) >>= fun (a : G.Range t) =>
            clampGameAnsAt ansA ans₀ (k₁ (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))) =
        simulateQ (restrictAnsAt (spec := G) ansA)
          (liftM ((unifSpec + G).query (.inr t)) >>= k₂)
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
      change (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G ansA) (.inr t) :
            OracleComp (unifSpec + specAnsAt G ansA) ((specAnsAt G ansA).Range t))) >>= _ =
        (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G ansA) (.inr t) :
            OracleComp (unifSpec + specAnsAt G ansA) ((specAnsAt G ansA).Range t))) >>= _
      rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      refine bind_congr fun ⟨a, ha⟩ => ?_
      simp only [Function.comp, pure_bind]
      have hle : (BitCodec.encode a).length ≤ ansA t := by
        unfold ShortAnsAt at ha; rw [hSig, List.length_append] at ha; omega
      rw [ite_eq_left_iff.2 fun h => absurd hle h]
      exact clampGameAnsAt_eqOnAnsAt hSig (k₁ a) (k₂ a) (hk a ha)

theorem clampGameAnsAt_isQueryBoundP {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    (P : (unifSpec + G).Domain → Prop) [DecidablePred P] {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α) {m : ℕ},
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ →
      IsQueryBoundP oa₂ P m →
      IsQueryBoundP (clampGameAnsAt ansA ans₀ oa₁) P m
  | .pure _, _, _, _, _ => isQueryBoundP_pure _ _ _
  | .queryBind (.inl u) k₁, oa₂, m, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      simp only [clampGameAnsAt, queryBind_eq_liftM_bind] at hB ⊢
      rw [isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun r =>
        clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns P (k₁ r) (k₂ r) (hk r) (hB.2 r)⟩
  | .queryBind (.inr t) k₁, oa₂, m, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      simp only [clampGameAnsAt, queryBind_eq_liftM_bind] at hB ⊢
      rw [isQueryBoundP_query_bind_iff] at hB ⊢
      refine ⟨hB.1, fun (a : G.Range t) => ?_⟩
      have hShort := clampGameAnsAt_shortAns hSig hAns₀ hFbAns t a
      exact clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns P
        (k₁ (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))
        (k₂ (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))
        (hk _ hShort) (hB.2 _)

theorem clampGameAnsAt_allGameQueriesFit {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t) {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ →
      AllGameQueriesFit n oa₂ →
      AllGameQueriesFit n (clampGameAnsAt ansA ans₀ oa₁)
  | .pure _, _, _, _ => trivial
  | .queryBind (.inl _) k₁, oa₂, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      exact fun r => clampGameAnsAt_allGameQueriesFit hSig hAns₀ hFbAns (k₁ r) (k₂ r) (hk r) (hFit r)
  | .queryBind (.inr t) k₁, oa₂, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      refine ⟨hFit.1, fun (a : G.Range t) => ?_⟩
      have hShort := clampGameAnsAt_shortAns hSig hAns₀ hFbAns t a
      exact clampGameAnsAt_allGameQueriesFit hSig hAns₀ hFbAns
        (k₁ (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))
        (k₂ (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))
        (hk _ hShort) (hFit.2 _)

theorem clampGameAnsAt_advGameBounded {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {g : GameWireCodec G} {qFuel : ℕ} {counts : Fin 2 → ℕ} {n : ℕ}
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool}
    (hEq : eqOnAnsAt (spec := G) ansA oa₁ oa₂)
    (hB : AdvGameBounded g qFuel counts n oa₂) :
    AdvGameBounded g qFuel counts n (clampGameAnsAt ansA ans₀ oa₁) :=
  ⟨clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns _ oa₁ oa₂ hEq hB.1,
   fun k => clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns _ oa₁ oa₂ hEq (hB.2.1 k),
   clampGameAnsAt_allGameQueriesFit hSig hAns₀ hFbAns oa₁ oa₂ hEq hB.2.2⟩

theorem clampAdvCompAt_detStep {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w T_A : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A'))
    (htLt : c_A.time < T_A) :
    clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A c_A') := by
  have hEx : ramExec (spec := G) w p_A T_A c_A = ramExec (spec := G) w p_A T_A c_A' := by
    rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind]
  unfold advCompOfCfg
  rw [hEx]

theorem clampAdvCompAt_randStep {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w T_A : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A : RAMCfg r_A}
    {s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (htLt : c_A.time < T_A) :
    clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) =>
          clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A (c_A_next v)) := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) =>
          advCompOfCfg w p_A dAOut T_A (c_A_next v) := by
    unfold advCompOfCfg
    rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, bind_assoc, map_bind]
    simp only [pure_bind]
    rfl
  rw [hEx]
  rfl

theorem clampAdvCompAt_haltSite {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w T_A : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut b : Bool} {rem : List Bool}
    {outBits : List Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (htLt : c_A.time < T_A)
    (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem)) :
    clampGameAnsAt ansA ans₀ (advCompOfCfg (G := G) w p_A dAOut T_A c_A) = .pure b := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A = .pure b := by
    unfold advCompOfCfg
    rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind,
      map_eq_bind_pure_comp, pure_bind]
    simp only [Function.comp, decodeAdvRes, hDec]
    rfl
  rw [hEx]
  rfl

theorem clampAdvCompAt_querySite {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {r_A : ℕ} {w T_A : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧
      Fits w (c_A.data.regs outR + ws.length) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A) :
    clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) fun (a : G.Range gq) =>
        clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A
          (nextAdvCfg w c_A ptr len outR outLen gq
            (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq))) := by
  have htLt : c_A.time < T_A := by omega
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  let rawCont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
    let wL := packBits w b
    if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
      if c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A then
        advCompOfCfg w p_A dAOut T_A (nextAdvCfg w c_A ptr len outR outLen gq a)
      else pure dAOut
    else pure dAOut
  have hAdvEq : advCompOfCfg w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) rawCont := by
    unfold advCompOfCfg
    rw [ramExec_step (spec := G) w p_A T_A c_A htLt]
    unfold ramStepWithin ramStep
    simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc, map_bind]
    rw [queryBind_eq_liftM_bind]
    refine bind_congr fun (a : G.Range gq) => ?_
    dsimp only [rawCont, nextAdvCfg]
    by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
    · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
      · simp [h1, h2, advCompOfCfg, Finset.union_assoc]
      · simp [h1, h2, decodeAdvRes]
    · simp [h1, decodeAdvRes]
  rw [hAdvEq]
  dsimp only [clampGameAnsAt]
  congr 1
  funext a
  let a' := if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq
  have hShort := clampGameAnsAt_shortAns hSig hAns₀ hFbAns gq a
  obtain ⟨hF1, hF2, hT⟩ := hShortStep a' hShort
  have hRaw : rawCont a' = advCompOfCfg w p_A dAOut T_A
      (nextAdvCfg w c_A ptr len outR outLen gq a') := by
    dsimp only [rawCont]
    rw [ite_eq_left_iff.2 fun h => absurd ⟨hF1, hF2⟩ h,
      ite_eq_left_iff.2 fun h => absurd hT h]
  exact congrArg (clampGameAnsAt ansA ans₀) hRaw

/-! ## §4. Stage-1 & Stage-2 `CoupPure` Simulation and Honest Coupling at `ansA` -/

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
    rw [writeWords_in _ _ _ idx hidx, writeWords_in _ _ _ idx hidx]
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

private theorem cAOut_len_le_n {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (b : Bool) : (wire.cAOut.encode b).length ≤ P.n := by
  rw [hW.cAOut_eq]; change 1 ≤ P.n; have := hL.hnMin; unfold ramWireMin at this; omega

private theorem stepFuel_le_split {ιG : Type} {G : OracleSpec ιG}
    {w tStep n : ℕ} {tStepK : List ℕ} {g : GameWireCodec G} {t : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind t = k.val) (hEnc : (g.encQ t).length ≤ n) :
    stepFuel w tStep tStepK g t ≤ tStepK.getD k.val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO
  cases hL : tStepK with
  | nil => simp [hL] at hLen
  | cons a rest =>
      dsimp only; rw [← hL, hKind]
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
    rw [packBits_length hwPos]; exact le_trans (wordsFor_le_self P.w bs.length) hbs
  have hFit1 : Fits P.w bs.length := by have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  have hFit2 : Fits P.w ((packBits P.w bs).length + 1) := by have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  let c₀ : RAMCfg r :=
    { pc := 0, data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits P.w bs)⟩,
      time := 0, queries := 0, touched := snap.touched ∪ Finset.range ((packBits P.w bs).length + 1) }
  refine ⟨c₀, ?_, rfl, rfl, ?_⟩
  · unfold ramLoad; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd ⟨hFit1, hFit2⟩ h]
  · intro x hx
    rcases Finset.mem_union.1 hx with hxS | hxR
    · exact hTc hxS
    · have := Finset.mem_range.1 hxR
      have hWLe : (packBits P.w bs).length + 1 ≤ P.saveWords := by
        rw [packBits_length hwPos]; have := wordsFor_mono P.w hbs; dsimp [Link2Params.saveWords]; omega
      have := (params_geom P).2.2.1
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
    rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  unfold ramStepWithin ramStep at hMem; rw [hpA] at hMem
  simp only [ramInstrPreCost, htA, ↓reduceIte] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hst, hcont⟩
  rcases (mem_support_bind_iff _ _ _).1 hst with ⟨r, _, hr⟩
  simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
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
    rw [h1, h2, hSumEq]; dsimp [qPot] at hqS; exact ⟨htS, by omega, hnwS⟩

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

/-- Key per-query response-alignment lemma: when `respBits.length ≤ ansA gq ≤ P.n`, both the
machine-level `≤ P.n` check and `clampGameAnsAt ansA` keep `respBits` / `decR gq respBits` verbatim
without triggering any fallback, and `ShortAnsAt G ansA gq a_eff` holds. -/
private theorem effResp_step_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A} {T_A Sp_A fuel_A : ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {gq : G.Domain} {respBits : List Bool}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n)
    (hRespEnc : respBits = BitCodec.encode (wire.game.decR gq respBits))
    (hRespLenAt : respBits.length ≤ ansA gq)
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
        (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A') :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    let a_dec := wire.game.decR gq respBits
    let a_eff := if (BitCodec.encode a_dec).length ≤ ansA gq then a_dec else ans₀ gq
    let bits := BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q')
    let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
    ShortAnsAt G ansA gq a_eff ∧
    bits = BitCodec.encode gq ++ effResp ∧
    c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + effResp.length) ≤ P.bankBase ∧
    Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + (packBits P.w bits).length) ∧
    c_A'.time ≤ T_A ∧
    ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A' := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  have hLeN : respBits.length ≤ P.n := le_trans hRespLenAt (hAnsLeN gq)
  let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
  let a_dec := wire.game.decR gq respBits
  let a_eff := if (BitCodec.encode a_dec).length ≤ ansA gq then a_dec else ans₀ gq
  have hEncLen : (BitCodec.encode a_dec).length ≤ ansA gq := by
    rw [← hRespEnc]; exact hRespLenAt
  have hEffEq : effResp = respBits := ite_eq_left_iff.2 fun h => absurd hLeN h
  have hAEffEq : a_eff = a_dec := ite_eq_left_iff.2 fun h => absurd hEncLen h
  have hEffEnc : BitCodec.encode a_eff = effResp := by
    rw [hAEffEq, hEffEq, ← hRespEnc]
  have hShortEff : ShortAnsAt G ansA gq a_eff := by
    unfold ShortAnsAt; rw [hW.sigG, List.length_append, hAEffEq]; omega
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

/-- Snapshot relation for `.paused gq snap_R k_oa` exiting Stage 1 at per-query `ansA`. -/
structure MidRelPausedAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t)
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
      (∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let ws := packBits P.w bits
        let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
        Fits P.w bits.length ∧
        Fits P.w (c_A.data.regs outR + ws.length) ∧
        c_A'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length),
          x < P.bankBase) ∧
        ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
          (fun s => ∀ x ∈ s, x < P.bankBase)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          fuel_A c_A' ∧
        ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A') ∧
      (k_oa = fun a => clampGameAnsAt ansA ans₀
        (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq
            (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))) ∧
      (∀ k : Fin 2, rem_k k ≤ counts k) ∧
      (∀ a : G.Range gq,
        (∀ k : Fin 2, IsQueryBoundP (k_oa a) (fun q => isGameKind wire.game k.val q = true)
          (rem_k k)) ∧
        AllGameQueriesFit P.n (k_oa a)) ∧
      RAMStage2PausedHaltsByKindAt wire R P.w RAMMacros.none 2 P.qFuel₂ rem_k qRes qPostK qFin
        P.n P.nIO S_R ansA pqPrimAnsBudget gq snap_R
  eval2_cap : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel P.w RAMMacros.none wire (.paused gq snap_R k_oa) x₂ P.qFuel₂))
      (fun t => t.isRight = true) (snap₁.data.regs regCap0)

/-- Combined Stage-1 → Stage-2 snapshot coupling invariant at per-query `ansA`. -/
@[expose] def MidRelAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))) :
    RAMTransducerMid G Bool R.r → Prop
  | .done b snap_R => MidRelDone P R r_A wire qFin S_R snap₁ b snap_R
  | .paused gq snap_R k_oa =>
      MidRelPausedAt P R p_A T_A Sp_A counts wire ansA ans₀ qRes qFin S_R qPostK snap₁ gq snap_R k_oa

/-- Stage-1 exit coupling relation at per-query `ansA`. -/
@[expose] def Stage1ExitRelAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec Ch] [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A T_H : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (res : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))))
    (cm : Ch × RAMTransducerMid G Bool R.r) : Prop :=
  ∃ out_L c_end,
    res = some (out_L, c_end) ∧
    c_end.time ≤ T_H ∧
    c_end.queries ≤ P.caps₁ 0 ∧
    c_end.touched ⊆ Finset.Ico 0 P.memTop ∧
    (∃ ch tail, BitCodec.decode (α := Ch) out_L = some (ch, tail) ∧ ch = cm.1 ∧ chOK ch) ∧
    MidRelAt P R p_A T_A Sp_A counts wire ansA ans₀ qRes qFin S_R qPostK ⟨c_end.data, c_end.touched⟩ cm.2

private structure Stage1LoopInvAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (R_k2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  pc_eq : c_L.pc = P.advBasePC₁ R + c_A.pc
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
    (fun s => ∀ x ∈ s, x < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A
  canon_A : ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ counts k
  rem_qb : ∀ k : Fin 2,
    IsQueryBoundP (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
      (fun q => isGameKind wire.game k.val q = true) (rem k)
  fit_oa : AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ u : Fin R.r, c_L.data.regs (fR u) = snap_R.data.regs u
  mem_R : ∀ a < P.bankSize, c_L.data.mem (P.bankBase + a) = snap_R.data.mem a
  loop_R : RAMStage1LoopHaltsByKindAt wire R P.w RAMMacros.none 2 P.qFuel₂ qCD qRes qFin qPreK qPostK
    P.n P.nIO S_R ansA pqPrimAnsBudget pqPrimAnsBudget chOK (c_L.data.regs regStage) rem snap_R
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
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun cm =>
          R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

section Stage1PrivAt

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} [BitCodec In₂]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
  {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
  {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
  {Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2}

private theorem stage1_budget_0_at
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq : ℕ}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hdt : dt ≤ R.tCD) (hdq : dq ≤ qCD) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hmLe : P.qFuel₁ - c_L.data.regs regStage ≤ P.qFuel₁ := Nat.sub_le _ _
  refine stage_time_bound_apply hL hSB
    (by have := hInv.t_unif; have := Nat.mul_le_mul hmLe (Nat.le_max_left R.tPre R.tPost); omega)
    (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPreK 0) (qPreK 1)) hmLe; omega)
    (Nat.zero_le _) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega) (Nat.zero_le _)

private theorem stage1_budget_step_at
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq nw : ℕ}
    {k : Fin 2} {gq : G.Domain}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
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

private theorem Stage1LoopInvAt.of_advStep
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpc : c_L'.pc = P.advBasePC₁ R + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)), (∀ j : Fin r_A, rg ≠ embA2 j) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemR : ∀ a < P.bankSize, c_L'.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A')
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
        (fun q => isGameKind wire.game k.val q = true) (rem k))
    (hFit : AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A')))
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ Finset.Ico 0 P.memTop)
    (hCap : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
            (c_L.data.regs regStage) snap_R >>= fun cm =>
            R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
        (fun t => t.isRight = true) (c_L.data.regs regCap0)) :
    Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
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

section Stage1WireAt
variable [BitCodec In₁] [BitCodec Ch] [BitCodec Out] {dCh : Ch} {dOut : Out} {dIn₂ : In₂}

private theorem stage1_halt_coup_at
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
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
    CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
          (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
  obtain ⟨b, rem_b, hDecB⟩ := hPostA
  have hPureB := clampAdvCompAt_haltSite (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega) hDecB
  have hAPtrLt := aPtr_lt_of_halt hwPos hUnpL hDecB hRange
  have hBudgetCD := stage1_budget_0_at hL hSB hInv le_rfl le_rfl
  have hOvLe : (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 12 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound (Nat.sub_le _ _) (by decide)
  obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ :=
    hStepL (by have := hInv.time_L; omega)
  have hCDHalts := match c_L.data.regs regStage, hInv.loop_R with
    | 0, hL0 => hL0 b (cAOut_len_le_n hL hW b)
    | _ + 1, hLS => hLS.1 b (cAOut_len_le_n hL hW b)
  have hEncBEq : wire.cAOut.encode b = BitCodec.encode b := by rw [hW.cAOut_eq]; rfl
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunCD⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hCDHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b) = some c_R0 := by rwa [← hEncBEq]
  obtain ⟨c_cd, hExCD, hpcCD, hqCD, htCD, htcCD, hRelCD, hBSaveCD, _, _, hFrCD⟩ :=
    segHPre1_exec (W := primSpec) (maxTime := T_H) hL hLoadR0' c_h hpcH
      ((hFrH _ (by tl2a_nmem)).trans hInv.zero_ok) ((hFrH _ (by tl2a_nmem)).trans hInv.one_ok)
      ((hFrH _ (by tl2a_nmem)).trans hInv.bank_ok) ((hFrH _ (by tl2a_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrH (capReg j) (by tl2a_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrH (fR i) (by tl2a_nmem)]; exact hInv.regs_R i)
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
    (hFrCD _ (by tl2a_nmem)).trans (hFrH _ (by tl2a_nmem))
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

private theorem stage1_query_pause_at
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L c_q c_pre c_exit : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R snap_R' : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed t_pre q_pre : ℕ}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    {ptr len outR outLen : Fin r_A} {siteIdx : ℕ} {gq : G.Domain} {k_kind : Fin 2}
    {out_R payload : List Bool}
    (hkLt : siteIdx < (advQuerySitesAux 0 p_A).length)
    (hSiteEq : (advQuerySitesAux 0 p_A)[siteIdx] = (c_A.pc, ptr, len, outR, outLen))
    (hqALt : c_A.queries + 1 ≤ P.qFuel₁)
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hQLenEnc : (BitCodec.encode gq).length ≤ P.n)
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
        (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanonNext : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length → Fits P.w (c_A.data.regs outR + ws.length) → c_A'.time ≤ T_A →
      ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A')
    (hRemUpd : ∀ (a : G.Range gq) (k' : Fin 2),
      IsQueryBoundP (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
        (nextAdvCfg P.w c_A ptr len outR outLen gq
          (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq))))
        (fun q => isGameKind wire.game k'.val q = true) (Function.update rem k_kind (rem k_kind - 1) k'))
    (hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq
        (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))))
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
    (hk_cont_def : k_cont = fun a => clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq))))
    (branchPre : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r))
    (hBranchTrue : ∀ chBits s, branchPre (true :: chBits, s) = pure (wire.cCh.decodeOut chBits, .paused gq s k_cont))
    (hpcEx : c_exit.pc = P.postPrePC₁ R)
    (htPre_le : t_pre ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) (hqPre_le : q_pre ≤ qPreK k_kind)
    (hPostPre : (∀ a ∈ snap_R'.touched, a < S_R) ∧
      (∃ ch tail, wire.cCh.decode payload = some (ch, tail) ∧ chOK ch) ∧
      RAMStage2PausedHaltsByKindAt wire R P.w RAMMacros.none 2 P.qFuel₂
        (Function.update rem k_kind (rem k_kind - 1)) qRes qPostK qFin P.n P.nIO S_R
        ansA pqPrimAnsBudget gq snap_R')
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
    CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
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
  have hPauseBudget := stage1_budget_step_at (nw := wordsFor P.w (c_exit.data.regs regOutLen)) hL hSB hInv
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
  have hCapPause : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrPause regCap0 (by tl2a_nmem)
  have hQSumPause : c_end.queries + c_end.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) := by
    rw [hqPause, hCapPause, hQCapEx, hqPre, hqQ, hCapPre]; exact hInv.qcap_sum
  have hTcPauseAll : c_end.touched ⊆ Finset.Ico 0 P.memTop :=
    tc_sub_step htcPause (tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hInv.tc_sub)))
  have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
    (hMemOutEx a (Or.inl ha)).trans ((hMemPreLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
  have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
    (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
      ((hFrPre (embA2 j) (by tl2a_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
  refine ⟨payload, c_end, rfl, by have := hInv.time_L; omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); omega,
    hTcPauseAll, ⟨ch, tail, hDecCh, hDecOutEq.symm, hChOK⟩, ?_⟩
  exact
    { tc_sub := hTcPauseAll, paused_one := hPaused1, cap0_le := by dsimp only; omega,
      fits_R := hFitsEnd, regs_R := fun i => (hFrPause (fR i) (by tl2a_nmem)).trans (hRegsEnd i),
      witness := ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen,
        Function.update rem k_kind (rem k_kind - 1), hMemPause,
        fun a ha => (hMidLo (P.bankBase + a) (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
        fun j => (hFrPause (embA2 j) (by tl2a_nmem)).trans (hExRegsA j),
        fun a ha => (hMidLo a (by dsimp [Link2Params.ioOutBase]; omega)).trans (hExBank0 a ha),
        (hFrPause regALen (by tl2a_nmem)).trans hALenEx,
        (hFrPause regAOut (by tl2a_nmem)).trans hAOutEx,
        (hFrPause regRetIdx (by tl2a_nmem)).trans hRetEx,
        (unpackWords_congr P.w _ _ fun q _ => hMidHi (P.qSaveBase + q) (by omega)).trans hQSaveEx,
        hQLenEnc, hkLt, by rw [List.getElem?_eq_getElem hkLt, hSiteEq], hqALt,
        fun ans hShort => let ⟨h1, h2, h3, h4, h5⟩ := hShortStep ans hShort; ⟨h1, h2, h3, h4, h5, hCanonNext ans hShort h1 h2 h3⟩,
        rfl, rem_update_le hInv.rem_le k_kind, fun a => ⟨hRemUpd a, hFitUpd a⟩, hPaused2⟩,
      eval2_cap := fun x₂ hx₂ => by
        rw [hCapPause]; have hExX := hCapEx ⟨x₂, hx₂⟩
        rw [hOutCases, hBranchTrue] at hExX; simpa using hExX }

private theorem stage1_query_coup_at
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK Rk2 (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (ih : ∀ (c_A' : RAMCfg r_A) (c_L' : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R' : RAMSnapshot R.r) (rem' : Fin 2 → ℕ) (tUsed' qUsed' : ℕ),
      Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
        qPreK qPostK Rk2 fuel_A c_A' c_L' snap_R' rem' tUsed' qUsed' →
      CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L'))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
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
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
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
    CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
          (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  obtain ⟨_, _, _, _, _, hProgPre, _⟩ := linkProg1_segments P R p_A
  have hStgPos : 0 < c_L.data.regs regStage := by have := hInv.stg_sum; omega
  obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by omega⟩
  obtain ⟨hqLenN, hUnpEnc, rfl, hCanonNext⟩ :=
    ramCanonQueriesAt_at_query hW.lawfulG hInv.canon_A hpA hPreT hFitQ hDecQ
  have hEqOA := clampAdvCompAt_querySite (dAOut := P.dAOut) hW.sigG hW.ans₀_enc hFbAns
    hpA hPreT hFitQ hDecQ fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
  let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
  obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k_kind) rfl hEqOA hInv.rem_qb
  have hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
    (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))) :=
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
  have hPreBudget := stage1_budget_step_at (nw := 0) hL hSB hInv hm1Le hStepFuelU htPotStep hqPotStep le_rfl le_rfl (Nat.zero_le _)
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
  have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2a_nmem)).trans hStgSucc
  have hFitStgQ : Fits P.w (c_q.data.regs regStage) := by
    rw [hStgQ]; have hQF := hL.hQFuelFits; have := hInv.stg_sum; unfold Fits at hQF ⊢; omega
  obtain ⟨c_pre, hExPre, hpcPre, hqPre, htPre, htcPre, hRelPre, hStgPre, hQSavePre,
      hMemPreLo, _, hFrPre⟩ :=
    segQPre1_pos_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hLoadR0' c_q hpcQ
      ((hFrQ _ (by tl2a_nmem)).trans hInv.zero_ok) ((hFrQ _ (by tl2a_nmem)).trans hInv.one_ok)
      ((hFrQ _ (by tl2a_nmem)).trans hInv.w_ok) ((hFrQ _ (by tl2a_nmem)).trans hInv.bank_ok)
      ((hFrQ _ (by tl2a_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrQ (capReg j) (by tl2a_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrQ (fR i) (by tl2a_nmem)]; exact hInv.regs_R i)
      (fun a ha => by rw [hmemQ]; exact hInv.mem_R a ha) (by rw [hStgQ]; omega) hFitStgQ
      (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hUnpEnc]) hQInBank0
      (by have := hInv.time_L; omega)
  let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))
  have hEqOA' : clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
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
    (hFrPre _ (by tl2a_nmem)).trans (hFrQ _ (by tl2a_nmem))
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
      ((hFrPre _ (by tl2a_nmem)).trans ((hFrQ _ (by tl2a_nmem)).trans hInv.w_ok))
  have hStgEx : c_exit.data.regs regStage = stg' := by
    rw [hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide)), hStgPre, hStgQ]; omega
  have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length := by
    rw [hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide)), hFrPre _ (by tl2a_nmem), hALenQ, hULen]
  have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR := by
    rw [hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide)), hFrPre _ (by tl2a_nmem), hAOutQ]
  have hRetEx : c_exit.data.regs regRetIdx = siteIdx := by
    rw [hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide)), hFrPre _ (by tl2a_nmem), hRetQ]
  have hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq :=
    (unpackWords_congr P.w _ _ fun q _ =>
      hMemOutEx (P.qSaveBase + q) (Or.inr (by have := (params_geom P).2.2.2.2.2.2.2; omega))).trans hQSavePre
  rcases hOutCases : out_R with _ | ⟨tag, payload⟩
  · rw [hOutCases] at hPostPre; exact False.elim hPostPre.2
  · cases tag
    · rw [hOutCases] at hPostPre hOutUnp
      obtain ⟨_, hRespEnc, hRespLenAt, hLoopNext⟩ := hPostPre
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
        effResp_step_at hL hW hAnsLeN hRespEnc hRespLenAt hShortStep
      let effResp := if payload.length ≤ P.n then payload else P.dAnsBits
      let a_dec := wire.game.decR gq payload
      let a_eff := if (BitCodec.encode a_dec).length ≤ ansA gq then a_dec else ans₀ gq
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
      have hStgCont : c_cont.data.regs regStage = stg' := (hFrCont regStage (by tl2a_nmem)).trans hStgEx
      have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2a_nmem)
      let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
      have hKContEq : k_cont (wire.game.decR gq payload) =
          clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
      rw [hKContEq, ← hStgCont]
      have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
        (hMemOutEx a (Or.inl ha)).trans ((hMemPreLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
      have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
        (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
          ((hFrPre (embA2 j) (by tl2a_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
      have hSubEq : P.qFuel₁ - stg' = P.qFuel₁ - c_L.data.regs regStage + 1 := by have := hInv.stg_sum; omega
      refine ih c_A_cont c_cont snap_R'
        (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_pre) (qUsed + q_pre)
        { pc_eq := hpcCont,
          regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont (fun _ => by tl2a_nmem) hExRegsA,
          mem_A := fun a ha => by
            rw [hMemContLo a ha, hAOutEx]; dsimp [c_A_cont, nextAdvCfg]; rw [hBitsEffEq]
            exact writeWords_congr_at (hExBank0 a ha),
          halts_A := hHaltsA_next, canon_A := hCanonA_next,
          rem_le := rem_update_le hInv.rem_le k_kind, rem_qb := hRemUpd a_dec, fit_oa := hFitUpd a_dec,
          fits_R := hFitsEnd,
          regs_R := fun u => (hFrCont (fR u) (by tl2a_nmem)).trans (hRegsEnd u),
          mem_R := fun a ha => (hMemContBank (P.bankBase + a) (by omega)
            (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
          loop_R := by rw [hStgCont]; exact hLoopNext,
          zero_ok := (hFrCont regZero (by tl2a_nmem)).trans hZeroEx,
          one_ok := (hFrCont regOne (by tl2a_nmem)).trans hOneEx,
          w_ok := (hFrCont regW (by tl2a_nmem)).trans hWEx,
          bank_ok := (hFrCont regBank (by tl2a_nmem)).trans hBankEx,
          banksz_ok := (hFrCont regBankSz (by tl2a_nmem)).trans hBankSzEx,
          caps_fit := fun j => by rw [hFrCont (capReg j) (by tl2a_nmem)]; exact hCapsEx j,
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
      exact stage1_query_pause_at hL hW hSB hWT hInv hkLt hSiteEq hqALt hPreT hQLenEnc
        hShortStep hCanonNext hRemUpd hFitUpd hStepFuelU hm1Le htPotStep hqPotStep
        hPreOv hPreExpand hmemQ hqQ htcQ htQ hFrQ hqPre htPre htcPre hMemPreLo hFrPre hCapPre
        k_cont rfl branchPre (fun _ _ => rfl) hpcEx htPre_le hqPre_le hPostPre
        hWordsPre hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hWEx hALenEx hAOutEx hRetEx hQSaveEx
        hWordsFitEx hOutUnp hOutRange hTEx hQCapEx hTcEx hMemOutEx hPrEx hCapEx hOutCases

private theorem stage1_loop_coup_at
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P.w * T_H < 2 ^ P.w) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage1LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ chOK qInit qCD qRes qFin S_R
        qPreK qPostK Rk2 fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
            (c_L.data.regs regStage) snap_R)) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hInv; exact False.elim hInv.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hInv
      obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAdvUnit, _⟩ := linkProg1_segments P R p_A
      have hIdleBudget := stage1_budget_0_at hL hSB hInv (Nat.zero_le _) (Nat.zero_le _)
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
        have hEqOA := clampAdvCompAt_detStep (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW hcA_lt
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
        have hEqOA := clampAdvCompAt_randStep (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simulateQ (restrictAnsAt pqPrimAnsBudget)
            (query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
              runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
                (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
                (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v))) (c_L.data.regs regStage) snap_R)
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
      · exact stage1_query_coup_at hL hW hAnsLeN hFbAns hSB hWT hInv ih hpA hkLt hSiteEq hqALt hPreT
          hFitQ hRangeIn hUnpEq hDecQ hShortStep hStepL
      · exact stage1_halt_coup_at hL hW hSB hInv hSW hUnpL hPreT hRangeIn hPostA hStepL

end Stage1WireAt
end Stage1PrivAt

/-- **Stage-1 full coupling at per-query `ansA` (`stage1_exec_coup_at`).** -/
theorem stage1_exec_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKindAt wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R ansA pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAnsAt ansA ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAnsAt ansA ans₀
              (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁
          R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)
        (fun q => q.isRight = true) (P.caps₁ 0)) :
    ∃ c₀ : RAMCfg (linkRegs R.r (r_A + 2)),
      ramLoad P.w (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) (BitCodec.encode x₁) = some c₀ ∧
      CoupPure (Stage1ExitRelAt P R p_A T_A Sp_A T_H counts wire ansA ans₀ chOK qRes qFin S_R qPostK)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c₀))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAnsAt ansA ans₀
              (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL
    (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) hx₁ (by simp [RAMSnapshot.empty])
  refine ⟨c₀, hLoadL, ?_⟩
  obtain ⟨c_A₀, hLoadA₀, hRunA₀⟩ := hHaltsA
  have hCanonA₀ : ramCanonQueriesAt G P.w P.n p_A T_A ansA T_A c_A₀ := hCanonA c_A₀ hLoadA₀
  have hcA₀_props : c_A₀.pc = 0 ∧ c_A₀.time = 0 ∧ c_A₀.queries = 0 ∧
      (∀ j : Fin r_A, c_A₀.data.regs j = 0) ∧ (∀ a < P.bankBase, c_A₀.data.mem a = 0) := by
    unfold ramLoad at hLoadA₀; dsimp only at hLoadA₀; split_ifs at hLoadA₀; cases hLoadA₀
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun a _ => ?_⟩
    change writeWords (fun _ => 0) 0 ((BitCodec.encode ()).length :: packBits P.w (BitCodec.encode ())) a = 0
    rw [show BitCodec.encode () = [] from rfl, List.length_nil, packBits_nil]
    by_cases ha0 : a < 1
    · obtain rfl : a = 0 := Nat.lt_one_iff.1 ha0; exact writeWords_in _ 0 [0] 0 (by simp)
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
        (fun _ => clampGameAnsAt ansA ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁ =
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
        (BitCodec.encode x₁) >>= fun p₀ =>
        runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
          R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2) := by
    unfold TwoStageRAMTransducer.eval1Kernel; rw [hW.cIn₁_enc, hOAEq]
  have hMinCapAll : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        ((evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
          (BitCodec.encode x₁) >>= fun p₀ =>
          runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
            R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2) >>= fun cm =>
          R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
        (fun t => t.isRight = true) (c_boot.data.regs regCap0) := fun x₂ => by
    rw [hCapBoot, ← hEval1Unf, hL.hQFuelEq]
    exact eval12_isQueryBoundP_min hwPos hSB hW.encQ_eq hW.kind_lt (cAOut_len_le_n hL hW)
      (by have h := hChain.toPlain; rwa [hL.hQFuelEq] at h) hB_oaC (by rw [hW.cIn₁_enc]; exact hx₁)
      (by rw [hW.cIn₂_enc]; exact x₂.2) (by have h := hQCapAll x₂.1 x₂.2; rwa [hL.hQFuelEq] at h)
  rw [hEval1Unf]
  refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO })
    ⟨dIn₂, hW.dIn₂_len⟩
    (K := fun x₂ p₀ => runRAMStage1Loop P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game)
        R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
        (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2 >>= fun cm =>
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
  refine stage1_loop_coup_at (Rk2 := Rk2) hL hW hAnsLeN hFbAns hSB hWT T_A c_A₀ c_loop snap_R0 counts t_init q_init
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

private structure Stage2LoopInvAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (x₂ : In₂)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  pc_eq : c_L.pc = P.advBasePC₂ R + c_A.pc
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
    (fun s => ∀ x ∈ s, x < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A
  canon_A : ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ counts k
  rem_qb : ∀ k : Fin 2,
    IsQueryBoundP (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
      (fun q => isGameKind wire.game k.val q = true) (rem k)
  fit_oa : AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ u : Fin R.r, c_L.data.regs (fR u) = snap_R.data.regs u
  mem_R : ∀ a < P.bankSize, c_L.data.mem (P.bankBase + a) = snap_R.data.mem a
  loop_R : RAMStage2PostLoopHaltsByKindAt wire R P.w RAMMacros.none 2 qPostK qFin P.n S_R
    ansA pqPrimAnsBudget x₂ (c_L.data.regs regStage) rem snap_R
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
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun bs =>
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
            (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1)))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

section Stage2PrivAt

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} [BitCodec In₂]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
  {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
  {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}

private theorem stage2_budget_0_at
    (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed dt dq : ℕ}
    (hInv : Stage2LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hdt : dt ≤ R.tFin) (hdq : dq ≤ qFin) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
  refine stage_time_bound_apply hL hSB
    (by have := hInv.t_unif; have := Nat.mul_le_mul hmLe (Nat.le_max_right R.tPre R.tPost); omega)
    (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPostK 0) (qPostK 1)) hmLe; omega)
    (Nat.zero_le _) (by have := hInv.t_split; omega) (by have := hInv.q_split; omega) (Nat.zero_le _)

private theorem Stage2LoopInvAt.of_advStep
    {x₂ : In₂} {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage2LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ qInit qCD qRes qFin S_R
      qPreK qPostK x₂ (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpc : c_L'.pc = P.advBasePC₂ R + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)), (∀ j : Fin r_A, rg ≠ embA2 j) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemHi : ∀ a, P.bankBase ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A ansA fuel_A c_A')
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
        (fun q => isGameKind wire.game k.val q = true) (rem k))
    (hFit : AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A')))
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ Finset.Ico 0 P.memTop)
    (hCap :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
            (c_L.data.regs regStage) snap_R >>= fun bs =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
              (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
              pure (wire.cOut.decodeOut p.1)))
        (fun t => t.isRight = true) (c_L.data.regs regCap0)) :
    Stage2LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ qInit qCD qRes qFin S_R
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

section Stage2WireAt
variable [BitCodec In₁] [BitCodec Ch] [BitCodec Out] {dCh : Ch} {dOut : Out} {dIn₂ : In₂}

private theorem stage2_halt_coup_at
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO)
    {fuel_A : ℕ} {c_A c_A' : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hInv : Stage2LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ qInit qCD qRes qFin S_R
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
          (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R >>= fun bs =>
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin bs.2
            (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
            pure (wire.cOut.decodeOut p.1))) := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  obtain ⟨hnIO_num, _, _, _⟩ := nIO_pos_large hL
  obtain ⟨b, rem_b, hDecB⟩ := hPostA
  have hPureB := clampAdvCompAt_haltSite (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega) hDecB
  have hAPtrLt := aPtr_lt_of_halt hwPos hUnpL hDecB hRange
  have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
  have hBudgetFin := stage2_budget_0_at hL hSB hInv le_rfl le_rfl
  have hOvLe : (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 100 * P.nIO ≤
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hmLe (by decide)
  obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ :=
    hStepL (by have := hInv.time_L; omega)
  have hFinHalts := match c_L.data.regs regStage, hInv.loop_R with
    | 0, hL0 => hL0 b (cAOut_len_le_n hL hW b)
    | _ + 1, hLS => hLS.1 b (cAOut_len_le_n hL hW b)
  have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
    rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunFin⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hFinHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0 := by rwa [← hEncB2Eq]
  obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
    segHAndFinPrep2_from_h_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadR0' c_h hpcH
      ((hFrH _ (by tl2a_nmem)).trans hInv.zero_ok) ((hFrH _ (by tl2a_nmem)).trans hInv.one_ok)
      ((hFrH _ (by tl2a_nmem)).trans hInv.w_ok) ((hFrH _ (by tl2a_nmem)).trans hInv.bank_ok)
      ((hFrH _ (by tl2a_nmem)).trans hInv.banksz_ok)
      (fun j => by rw [hFrH (capReg j) (by tl2a_nmem)]; exact hInv.caps_fit j)
      (fun i => by rw [hFrH (fR i) (by tl2a_nmem)]; exact hInv.regs_R i)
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
    (hFrFin _ (by tl2a_nmem)).trans (hFrH _ (by tl2a_nmem))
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
  have hFinalBudget := stage2_budget_0_at hL hSB hInv htFin_le hqFin_le
  refine ⟨out_R, c_end, rfl, by have := hInv.time_L; omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); have := hInv.qcap_le; omega,
    tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcFin (htcH ▸ hInv.tc_sub))),
    out, tail, hDecOut, hDecOutEq.symm⟩

private theorem stage2_loop_coup_at
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage2LoopInvAt P R p_A T_A Sp_A counts wire ansA ans₀ qInit qCD qRes qFin S_R
        qPreK qPostK x₂ fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage2ExitRel P R r_A T_H)
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
            (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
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
      obtain ⟨_, _, _, _, _, hProgPost, _, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
      have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
      have hIdleBudget := stage2_budget_0_at hL hSB hInv (Nat.zero_le _) (Nat.zero_le _)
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
        have hEqOA := clampAdvCompAt_detStep (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW hcA_lt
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
        have hEqOA := clampAdvCompAt_randStep (ansA := ansA) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simulateQ (restrictAnsAt pqPrimAnsBudget)
            ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
              runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
                (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
                (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v))) (c_L.data.regs regStage) snap_R) >>=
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
        have hEqOA := clampAdvCompAt_querySite (dAOut := P.dAOut) hW.sigG hW.ans₀_enc hFbAns
          hpA hPreT hFitQ hDecQ fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
        let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
        obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k_kind) rfl hEqOA hInv.rem_qb
        have hFitUpd : ∀ a : G.Range gq, AllGameQueriesFit P.n (clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))) :=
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
        have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2a_nmem)).trans hStgSucc
        have hFitStgQ : Fits P.w (c_q.data.regs regStage) := by
          rw [hStgQ]; have hQF := hL.hQFuelFits; have := hInv.stg_le; have := hL.hQFuelEq; unfold Fits at hQF ⊢; omega
        obtain ⟨c_post, hExPost, hpcPost, hqPost, htPost, htcPost, hRelPost, hStgPost,
            hQSavePost, hMemPostLo, hMemPostHi, hFrPost⟩ :=
          segQPre2_pos_exec (W := primSpec) (maxTime := T_H) hL hQLenEnc hLoadR0' c_q hpcQ
            ((hFrQ _ (by tl2a_nmem)).trans hInv.zero_ok) ((hFrQ _ (by tl2a_nmem)).trans hInv.one_ok)
            ((hFrQ _ (by tl2a_nmem)).trans hInv.w_ok) ((hFrQ _ (by tl2a_nmem)).trans hInv.bank_ok)
            ((hFrQ _ (by tl2a_nmem)).trans hInv.banksz_ok)
            (fun j => by rw [hFrQ (capReg j) (by tl2a_nmem)]; exact hInv.caps_fit j)
            (fun i => by rw [hFrQ (fR i) (by tl2a_nmem)]; exact hInv.regs_R i)
            (fun a ha => by rw [hmemQ]; exact hInv.mem_R a ha) (by rw [hStgQ]; omega) hFitStgQ
            (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hUnpEnc]) hQInBank0 (by have := hInv.time_L; omega)
        let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
          clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
            (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)))
        have hEqOA' : clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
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
          (hFrPost _ (by tl2a_nmem)).trans (hFrQ _ (by tl2a_nmem))
        refine relocPhase_coup_step (I := Unit) () (K := fun _ => contPost)
          hL (by rw [hL.hMode2] at hProgPost; exact hProgPost) hInv.fits_R hLoadR0' hcR0_t hcR0_q
          hRunPost hRelPost hpcPost (by have := hInv.time_L; omega)
          (fun _ => by have hCx := hInv.cap_rem; rw [hEqOA', hStgSucc, hLoopInr] at hCx; rwa [hCapPost])
          (fun respBits snap_R' t_post q_post c_exit hpcEx htPost_le hqPost_le hPostResp _
            hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _
            hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
        obtain ⟨_, hRespEnc, hRespLenAt, hLoopNext⟩ := hPostResp
        obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
          effResp_step_at hL hW hAnsLeN hRespEnc hRespLenAt hShortStep
        let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
        let a_dec := wire.game.decR gq respBits
        let a_eff := if (BitCodec.encode a_dec).length ≤ ansA gq then a_dec else ans₀ gq
        have hCanonA_next := hCanonNext a_eff hShortEff hFitBits hFitOutR htA_next
        have hWEx : c_exit.data.regs regW = P.w :=
          (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans
            ((hFrPost _ (by tl2a_nmem)).trans ((hFrQ _ (by tl2a_nmem)).trans hInv.w_ok))
        have hStgEx : c_exit.data.regs regStage = stg' := by
          rw [hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide)), hStgPost, hStgQ]; omega
        have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length := by
          rw [hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide)), hFrPost _ (by tl2a_nmem), hALenQ, hULen]
        have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR := by
          rw [hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide)), hFrPost _ (by tl2a_nmem), hAOutQ]
        have hRetEx : c_exit.data.regs regRetIdx = siteIdx := by
          rw [hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide)), hFrPost _ (by tl2a_nmem), hRetQ]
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
        have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2a_nmem)
        let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
        have hKContEq : k_cont (wire.game.decR gq respBits) =
            clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
        rw [hKContEq, ← hStgCont']
        have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
          (hMemOutEx a (Or.inl ha)).trans ((hMemPostLo a ha).trans (by rw [hmemQ]; exact hInv.mem_A a ha))
        have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
          (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
            ((hFrPost (embA2 j) (by tl2a_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hInv.regs_A j)))
        have ⟨_, _, _, _, hX2Io, hX2QSave, _, _⟩ := params_geom P
        have hSubEq : P.qFuel₂ - stg' = P.qFuel₂ - c_L.data.regs regStage + 1 := by have := hInv.stg_le; omega
        refine ih c_A_cont c_cont snap_R'
          (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_post) (qUsed + q_post)
          { pc_eq := hpcCont,
            regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont (fun _ => by tl2a_nmem) hExRegsA,
            mem_A := fun a ha => by
              rw [hMemContLo a ha, hAOutEx]; dsimp [c_A_cont, nextAdvCfg]; rw [hBitsEffEq]
              exact writeWords_congr_at (hExBank0 a ha),
            halts_A := hHaltsA_next, canon_A := hCanonA_next,
            rem_le := rem_update_le hInv.rem_le k_kind, rem_qb := hRemUpd a_dec, fit_oa := hFitUpd a_dec,
            fits_R := hFitsEnd,
            regs_R := fun u => (hFrCont (fR u) (by tl2a_nmem)).trans (hRegsEnd u),
            mem_R := fun a ha => (hMemContBank (P.bankBase + a) (by omega)
              (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
            loop_R := by rw [hStgCont']; exact hLoopNext,
            zero_ok := (hFrCont regZero (by tl2a_nmem)).trans hZeroEx,
            one_ok := (hFrCont regOne (by tl2a_nmem)).trans hOneEx,
            w_ok := (hFrCont regW (by tl2a_nmem)).trans hWEx,
            bank_ok := (hFrCont regBank (by tl2a_nmem)).trans hBankEx,
            banksz_ok := (hFrCont regBankSz (by tl2a_nmem)).trans hBankSzEx,
            caps_fit := fun j => by rw [hFrCont (capReg j) (by tl2a_nmem)]; exact hCapsEx j,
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
      · exact stage2_halt_coup_at hL hW hSB hx₂ hInv hSW hUnpL hPreT hRangeIn hPostA hStepL

end Stage2WireAt
end Stage2PrivAt

/-- **Stage-2 full coupling at per-query `ansA` (`stage2_exec_coup_at`).** -/
theorem stage2_exec_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))}
    {mid : RAMTransducerMid G Bool R.r}
    (hMid : MidRelAt P R p_A T_A Sp_A counts wire ansA ans₀ qRes qFin S_R qPostK snap₁ mid)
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
        rw [hFrFin regCap0 (by tl2a_nmem), hCapBP, show P.caps₂ 0 = P.caps₁ 0 by rw [hL.hCapsEq]]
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
      obtain ⟨_, hRespEnc, hRespLenAt, hLoopPost⟩ := hPostRes
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', _, _, htA_next, hHaltsA_next⟩ :=
        effResp_step_at hL hW hAnsLeN hRespEnc hRespLenAt fun ans hS =>
          let ⟨h1, h2, h3, h4, h5, _⟩ := hShortStep ans hS; ⟨h1, h2, h3, h4, h5⟩
      let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
      let a_dec := wire.game.decR gq respBits
      let a_eff := if (BitCodec.encode a_dec).length ≤ ansA gq then a_dec else ans₀ gq
      have hCanonA_next := (hShortStep a_eff hShortEff).2.2.2.2.2
      have hWEx : c_exit.data.regs regW = P.w :=
        (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBP
      have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length :=
        (hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide))).trans ((hFrBP regALen (by tl2a_nmem)).trans hALenSnap)
      have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR :=
        (hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide))).trans ((hFrBP regAOut (by tl2a_nmem)).trans hAOutSnap)
      have hRetEx : c_exit.data.regs regRetIdx = siteIdx :=
        (hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide))).trans ((hFrBP regRetIdx (by tl2a_nmem)).trans hRetSnap)
      have ⟨_, _, _, _, hX2Io, hX2QSave, _, _⟩ := params_geom P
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
          clampGameAnsAt ansA ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_res) := by rw [hk_oaEq]
      rw [hKOaEq, ← hStgLoop]
      have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (by tl2a_nmem)
      have hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a := fun a ha =>
        (hMemOutEx a (Or.inl ha)).trans ((hMemBPLo a ha).trans (hMemMidA a ha))
      have hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j := fun j =>
        (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
          ((hFrBP (embA2 j) (by tl2a_nmem)).trans (hRegsSnapA j))
      have hPotMonoT : tPot R P.w P.n rem_k ≤ tPot R P.w P.n counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      have hPotMonoQ : qPot qPreK qPostK rem_k ≤ qPot qPreK qPostK counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      refine stage2_loop_coup_at Rk2 hL hW hAnsLeN hFbAns hSB hx₂ fuel_A c_A_res c_loop snap_R1 rem_k t_res q_res
        { pc_eq := hpcLoop,
          regs_A := regsA_after_cont hBitsEffEq (by simpa only [List.length_append] using hOutLenLoop) hFrLoop (fun _ => by tl2a_nmem) hExRegsA,
          mem_A := fun a ha => by
            rw [hMemLoopLo a ha, hAOutEx]; dsimp [c_A_res, nextAdvCfg]; rw [hBitsEffEq]
            exact writeWords_congr_at (hExBank0 a ha),
          halts_A := hHaltsA_next, canon_A := hCanonA_next, rem_le := hRemLeCounts,
          rem_qb := fun k => by rw [← hKOaEq]; exact (hk_oaBounds a_dec).1 k,
          fit_oa := by rw [← hKOaEq]; exact (hk_oaBounds a_dec).2,
          fits_R := hFitsR1,
          regs_R := fun u => (hFrLoop (fR u) (by tl2a_nmem)).trans (hRegsR1 u),
          mem_R := fun a ha => (hMemLoopBank (P.bankBase + a) (by omega)
            (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemR1 a ha),
          loop_R := by rw [hStgLoop]; exact hLoopPost,
          zero_ok := (hFrLoop regZero (by tl2a_nmem)).trans hZeroEx,
          one_ok := (hFrLoop regOne (by tl2a_nmem)).trans hOneEx,
          w_ok := (hFrLoop regW (by tl2a_nmem)).trans hWEx,
          bank_ok := (hFrLoop regBank (by tl2a_nmem)).trans hBankEx,
          banksz_ok := (hFrLoop regBankSz (by tl2a_nmem)).trans hBankSzEx,
          caps_fit := fun j => by rw [hFrLoop (capReg j) (by tl2a_nmem)]; exact hCapsEx j,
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

private theorem np_restrictAnsAt_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    Computational.Proofs.WordRAM.Link.NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget =
      restrictAnsAt (spec := spec) ansBudget := by
  funext t; cases t <;> rfl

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
  rw [← pqPrimAnsBudget_eq_primAnsBudget]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff _ _ _ _ _ _ _ _ _ _ _).1 ?_⟩
  refine ramRunHaltsAt_of_supportAnsAt primSpec shortAnsNonemptyAt_pqPrim
    (fun _ _ => trivial) fun res hres => ?_
  have hExEq : ramRunWithin (spec := primSpec) w RAMMacros.none p T_H T_H c₀ =
      ramExec (spec := primSpec) w p T_H c₀ :=
    ramRunWithin_eq_ramExec w p T_H T_H c₀ (by omega)
  have hres' : res ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) w p T_H c₀)) := by
    rw [← hExEq, ← np_restrictAnsAt_eq]; exact hres
  obtain ⟨J, hJ1, _, hJR⟩ := hCoup
  rw [← hJ1, support_map, Set.mem_image] at hres'
  obtain ⟨⟨res₀, y₀⟩, hpJ, rfl⟩ := hres'
  obtain ⟨out_L, c_end, rfl, ht, hq, htc, hPost⟩ := hRel res₀ y₀ (hJR _ hpJ)
  have hCard : c_end.touched.card ≤ Sp :=
    le_trans (Finset.card_le_card htc) (by simp)
  exact ⟨out_L, c_end, rfl, ht, hq, hCard, hPost, trivial⟩

/-- **Combined worst-case halting theorem at per-query `ansA` (`link12_haltsStepAt_at`).** -/
theorem link12_haltsStepAt_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
    {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P.n) (hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKindAt wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R ansA pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAnsAt ansA ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
            (fun _ => clampGameAnsAt ansA ans₀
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
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup_at Rk2 hL hW hAnsLeN hFbAns hSB hWT hHaltsA
    hCanonA hChain hB_oaC hx₁ hQCapAll
  refine ramPhaseHaltsStepAt_of_coup hLoad1 hCoup1 fun res cm hRel1 => ?_
  obtain ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨ch, tail, hDecCh, _, hChOK⟩, hMid⟩ := hRel1
  refine ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨⟨ch, tail, hDecCh, hChOK⟩, fun x₂ hx₂ => ?_⟩⟩
  obtain ⟨c₀₂, hLoad2, hCoup2⟩ := stage2_exec_coup_at Rk2 hL hW hAnsLeN hFbAns hSB hMid hx₂
  refine ramPhaseHaltsStepAt_of_coup hLoad2 hCoup2 fun res₂ out₂ hRel2 => ?_
  obtain ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, y, tail2, hDec2, _⟩ := hRel2
  exact ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, ⟨y, tail2, hDec2⟩⟩

/-! ## §5. Honest-`primBaseImpl` Coupling & `shcr_exec_thm_at` -/

/-- Intermediate Stage-1 → Stage-2 honest coupling relation at per-query `ansA`. -/
@[expose] def MidHonestRelAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w qFuel₂ n : ℕ) (ansA : G.Domain → ℕ)
    (honestIn₂ : Ch → In₂ → Prop) (ch : Ch) :
    RAMTransducerMid G Bool R.r → RAMTransducerMid G Bool R.r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ k₁, .paused t₂ s₂ k₂ =>
      ∃ (ht : t₁ = t₂) (rem₂ : Fin 2 → ℕ),
        s₁ = s₂ ∧
        (∀ a : G.Range t₁, ShortAnsAt G ansA t₁ a →
          eqOnAnsAt (spec := G) ansA (k₁ a) (k₂ (ht ▸ a))) ∧
        (∀ a : G.Range t₂,
          (∀ k : Fin 2, IsQueryBoundP (k₂ a) (fun q => isGameKind wire.game k.val q = true)
            (rem₂ k)) ∧
          AllGameQueriesFit n (k₂ a)) ∧
        RAMStage2PausedHonestRespAt wire R w RAMMacros.none 2 qFuel₂ rem₂ n ansA honestIn₂
          PrimAnsHonest ch t₂ s₂
  | _, _ => False

private theorem shortAnsAt_of_resp_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {g : GameWireCodec G} {ansA : G.Domain → ℕ} {t : G.Domain} {respBits : List Bool}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hRespEnc : respBits = BitCodec.encode (g.decR t respBits))
    (hRespLen : respBits.length ≤ ansA t) :
    ShortAnsAt G ansA t (g.decR t respBits) := by
  dsimp only [ShortAnsAt]; rw [hSigG, List.length_append, ← hRespEnc]; omega

private theorem stage2PostLoop_honest_eq_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w n : ℕ} {ansA : G.Domain → ℕ}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2) (x₂ : In₂) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage2PostLoopHonestRespAt wire R w RAMMacros.none 2 n ansA PrimAnsHonest fuel rem snap →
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
      exact bind_congr fun r => stage2PostLoop_honest_eq_at hP hSpqr hSigG hEncQ hKindLt x₂ fuel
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
      exact stage2PostLoop_honest_eq_at hP hSpqr hSigG hEncQ hKindLt x₂ fuel
        (k₁ (wire.game.decR t p.1)) (k₂ (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
        (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext

theorem eval2Kernel_honest_eq_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ} {ansA : G.Domain → ℕ}
    {honestIn₂ : Ch → In₂ → Prop} {ch : Ch} {x₂ : In₂}
    {mid₁ mid₂ : RAMTransducerMid G Bool R.r}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hIn₂ : honestIn₂ ch x₂)
    (hMid : MidHonestRelAt wire R w qFuel₂ n ansA honestIn₂ ch mid₁ mid₂) :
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
          exact stage2PostLoop_honest_eq_at hP hSpqr hSigG hEncQ hKindLt x₂ qFuel₂
            (k₁ (wire.game.decR t₁ respBits)) (k₂ (wire.game.decR t₁ respBits))
            rem₂ snap₁ (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hBounds _).1 (hBounds _).2 hPostHon

private theorem chDone_honest_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ} {ansA : G.Domain → ℕ} {honestIn₂ : Ch → In₂ → Prop}
    (snap : RAMSnapshot R.r) (b : Bool) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRelAt wire R w qFuel₂ n ansA honestIn₂ x.1 x.2 y.2)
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

private theorem stage1Loop_honest_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ} {ansA : G.Domain → ℕ}
    {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage1LoopHonestRespAt wire R w RAMMacros.none 2 qFuel₂ n ansA honestIn₂
        PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRelAt wire R w qFuel₂ n ansA honestIn₂ x.1 x.2 y.2)
        (simulateQ (primBaseImpl P_prim)
          (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa₁ fuel snap))
        (simulateQ (primBaseImpl P_prim)
          (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa₂ fuel snap))
  | _, .pure b, _, _, snap, hEq, _, _, _ => by
      rw [eqOnAnsAt_pure_left hEq]; exact chDone_honest_coup_at snap b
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
      exact stage1Loop_honest_coup_at hP hSpqr hSigG hEncQ hKindLt fuel (k₁ r₁) (k₂ r₁) rem snap
        (hK r₁) (remInl_of_querySite rfl hRem r₁) (hFit r₁) hHon
  | 0, .queryBind (.inr _) _, _, _, snap, hEq, _, _, _ => by
      obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact chDone_honest_coup_at snap wire.cAOut.defaultVal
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
          exact stage1Loop_honest_coup_at hP hSpqr hSigG hEncQ hKindLt fuel
            (k₁ (wire.game.decR t payload)) (k₂ (wire.game.decR t payload))
            (Function.update rem k (rem k - 1)) snap'
            (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext
        · obtain ⟨_, hPausedHon⟩ := hStepHon
          dsimp only; rw [simulateQ_pure, simulateQ_pure]
          exact CoupPure.pure ⟨rfl, rfl, Function.update rem k (rem k - 1), rfl, hK,
            fun a => ⟨hRemNext a, hFit.2 a⟩, hPausedHon⟩

theorem eval1Kernel_honest_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {w qFuel₁ qFuel₂ n : ℕ} {counts : Fin 2 → ℕ}
    {ansA : G.Domain → ℕ} {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} {x₁ : In₁}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hEq : eqOnAnsAt (spec := G) ansA oa₁ oa₂)
    (hB : AdvGameBounded wire.game qFuel₁ counts n oa₂)
    (hChainHon : RAMStage1ChainHonestRespAt wire R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n ansA
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (hIn₁ : honestIn₁ x₁) :
    CoupPure
      (fun x y => x.1 = y.1 ∧ MidHonestRelAt wire R w qFuel₂ n ansA honestIn₂ x.1 x.2 y.2)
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
  exact stage1Loop_honest_coup_at hP hSpqr hSigG hEncQ hKindLt qFuel₁ oa₁ oa₂ counts snap₀
    hEq hB.2.1 hB.2.2 hLoopHon

private theorem w_mul_pqxdhTimeH_lt_pow {S : Setup} {b : QueryBudget} {w q_off T_A nIO : ℕ}
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) : w * pqxdhTimeH S b q_off T_A nIO < 2 ^ w := by
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have hTimeLe : pqxdhTimeH S b q_off T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget
      S b hqOff T_A nIO
  calc w * pqxdhTimeH S b q_off T_A nIO ≤ (w + 1) * pqxdhAddrBudget S b T_A nIO := Nat.mul_le_mul (Nat.le_succ w) hTimeLe
    _ ≤ (w + 1) * (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) := Nat.mul_comm _ _
    _ < 2 ^ w := hW_lt

private theorem support_primBaseImpl_subset_restrictAnsAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type} (M : OracleComp (unifSpec + primSpec) α) :
    support (simulateQ (primBaseImpl P) M) ⊆ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) M) := by
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q), a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  induction M using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i _ ih =>
      intro y hy; dsimp only [primBaseImpl] at hy; rw [simulateQ_bind, mem_support_bind_iff] at hy
      obtain ⟨u, hu, hyu⟩ := hy; rw [simulateQ_bind, mem_support_bind_iff]
      rcases i with _ | pq
      · exact ⟨u, by simp [restrictAnsAt], ih u hyu⟩
      · rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P) (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P pq by simp] at hu
        exact ⟨u, by rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [support_map]; exact ⟨⟨u, hFit pq u hu⟩, by simp, rfl⟩, ih u hyu⟩

private theorem simulateQ_capQ0_prim_eq {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {q_prim : ℕ} {α : Type}
    (X : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) X) (fun q => q.isRight = true) q_prim) :
    simulateQ (primBaseImpl P) (capQ₀ ![isPrimQuery₀] ![q_prim] X) = simulateQ (primBaseImpl P) X := by
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q), a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  exact simulateQ_capQ_eq_of_restrictAnsAt ![isPrimQuery₀] ![q_prim] (fun _ => default) hFit X fun ⟨k, hk⟩ => by
    cases k; exact isQueryBoundP_mono_pred _ (fun i hi => by cases i <;> exact hi) hB; omega

private theorem simQ_capQ0_bridge_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) {k : ℕ} {α : Type} (c : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) c) (fun q => q.isRight = true) k) :
    simulateQ (primBaseImpl P) (capQ₀ ![isPrimQuery₀] ![k]
      (simulateQ (unifBridge primSpec).toQueryImpl c)) = simulateQ (primBaseImpl P) c := by
  rw [simulateQ_unifBridge]; exact simulateQ_capQ0_prim_eq hP hSpqr _ hB

private theorem evalRAMPhase_eq_map_ramExec {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs =
      (fun o : Option (List Bool × RAMCfg r) => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      ramExec (spec := primSpec) w p T c₀ := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [map_eq_bind_pure_comp]
  exact bind_congr fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl

private theorem linkChooseW_primBaseImpl_coup_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {P_lk : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P_lk p_A)
    (hW : TwoStageNativeWire P_lk wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P_lk.n) (hFbAns : ∀ t, P_lk.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P_lk.w P_lk.n P_lk.nIO T_A T_H P_lk.bankSize P_lk.qFuel₁
      counts qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P_lk.w * T_H < 2 ^ P_lk.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P_lk.w p_A T_A P_lk.qFuel₁ Sp_A ansA
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P_lk.w (fun rawLen bs => rawLen ≤ P_lk.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKindAt wire R P_lk.w RAMMacros.none 2 P_lk.qFuel₁ P_lk.qFuel₂
      counts qInit qCD qRes qFin qPreK qPostK P_lk.n P_lk.nIO S_R ansA pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P_lk.qFuel₁ counts P_lk.n (clampGameAnsAt ansA ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P_lk.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P_lk.nIO →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P_lk.w RAMMacros.none wire (fun _ => clampGameAnsAt ansA ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())) x₁ P_lk.qFuel₁
          R.eval2Kernel P_lk.w RAMMacros.none wire mid x₂ P_lk.qFuel₂) (fun q => q.isRight = true) (P_lk.caps₁ 0)) :
    CoupPure (fun (cm : Ch × RAMTransducerMid G Bool R.r) (cs : Ch × RAMSnapshot (linkRegs R.r (r_A + 2))) =>
        cm.1 = cs.1 ∧ chOK cm.1 ∧ MidRelAt P_lk R p_A T_A Sp_A counts wire ansA ans₀ qRes qFin S_R qPostK cs.2 cm.2)
      (simulateQ (primBaseImpl P_prim) (R.eval1Kernel P_lk.w RAMMacros.none wire (fun _ => clampGameAnsAt ansA ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())) x₁ P_lk.qFuel₁))
      (simulateQ (primBaseImpl P_prim) (linkChooseW (W := primSpec) P_lk R p_A dCh T_H x₁)) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup_at Rk2 hL hW hAnsLeN hFbAns hSB hWT hHaltsA hCanonA hChain hB_oaC hx₁ hQCapAll
  have hFit : AnswersFitAt pqPrimAnsBudget (primImpl P_prim) := by rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  have hSimCoup := coupPure_simulateQ_of_ansAt (primImpl P_prim) hCoup1 (allQueriesShortUnderAt_of_answersFitAt hFit _)
  let fChoose : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → Ch × RAMSnapshot (linkRegs R.r (r_A + 2)) :=
    fun o => match o with | some (out, c') => (decodeOrDefault dCh out, ⟨c'.data, c'.touched⟩) | none => (decodeOrDefault dCh [], RAMSnapshot.empty _)
  have hChooseEq : simulateQ (primBaseImpl P_prim) (linkChooseW (W := primSpec) P_lk R p_A dCh T_H x₁) =
      fChoose <$> simulateQ (primBaseImpl P_prim) (ramExec (spec := primSpec) P_lk.w (linkProg1 P_lk R p_A) T_H c₀) := by
    unfold linkChooseW; rw [evalRAMPhase_eq_map_ramExec hLoad1, Functor.map_map, simulateQ_map]
    exact congrArg (· <$> _) (funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl)
  rw [hChooseEq]; unfold primBaseImpl
  simpa only [id_map] using CoupPure.map id fChoose hSimCoup.symm fun cm res hRel => by
    obtain ⟨out_L, c_end, rfl, _, _, _, ⟨ch, tail, hDecCh, hChEq, hChOK⟩, hMid⟩ := hRel
    dsimp only [fChoose, id_eq]; rw [show decodeOrDefault dCh out_L = ch by simp [decodeOrDefault, hDecCh], hChEq]
    exact ⟨rfl, hChEq ▸ hChOK, hMid⟩

private theorem linkFindW_primBaseImpl_eq_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {P_lk : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P_lk p_A)
    (hW : TwoStageNativeWire P_lk wire dCh dOut dIn₂ ans₀)
    (hAnsLeN : ∀ t, ansA t ≤ P_lk.n) (hFbAns : ∀ t, P_lk.dAnsBits.length ≤ ansA t)
    (hSB : PrimStepBudget wire.game R P_lk.w P_lk.n P_lk.nIO T_A T_H P_lk.bankSize P_lk.qFuel₁
      counts qInit qCD qRes qFin qPreK qPostK S_R)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {mid : RAMTransducerMid G Bool R.r}
    (hMid : MidRelAt P_lk R p_A T_A Sp_A counts wire ansA ans₀ qRes qFin S_R qPostK snap₁ mid)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P_lk.nIO) :
    simulateQ (primBaseImpl P_prim) (R.eval2Kernel P_lk.w RAMMacros.none wire mid x₂ P_lk.qFuel₂) =
      simulateQ (primBaseImpl P_prim) (linkFindW (W := primSpec) P_lk R p_A dOut T_H snap₁ x₂) := by
  obtain ⟨c₀, hLoad2, hCoup2⟩ := stage2_exec_coup_at Rk2 hL hW hAnsLeN hFbAns hSB hMid hx₂
  have hFit : AnswersFitAt pqPrimAnsBudget (primImpl P_prim) := by rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  have hSimCoup := coupPure_simulateQ_of_ansAt (primImpl P_prim) hCoup2 (allQueriesShortUnderAt_of_answersFitAt hFit _)
  let fFind : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → Out :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => decodeOrDefault dOut []
  have hFindEq : simulateQ (primBaseImpl P_prim) (linkFindW (W := primSpec) P_lk R p_A dOut T_H snap₁ x₂) =
      fFind <$> simulateQ (primBaseImpl P_prim) (ramExec (spec := primSpec) P_lk.w (linkProg2 P_lk R p_A) T_H c₀) := by
    unfold linkFindW; rw [evalRAMPhase_eq_map_ramExec hLoad2, Functor.map_map, simulateQ_map]
    exact congrArg (· <$> _) (funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl)
  rw [hFindEq]; unfold primBaseImpl; refine CoupPure.eq ?_
  simpa only [id_map] using CoupPure.map id fFind hSimCoup.symm fun out res hRel => by
    obtain ⟨out_L, _, rfl, _, _, _, y, _, hDecOut, hyEq⟩ := hRel
    dsimp only [fFind, id_eq]; rw [show decodeOrDefault dOut out_L = y by simp [decodeOrDefault, hDecOut], hyEq]

private def shcrUncapped {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (q q_prim : ℕ) : KemShCrAdv where
  State := RAMTransducerMid G Bool R.r
  choosePk pk sk := R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa) (pk, sk) q
  findCollision st ss ct := R.eval2Kernel w RAMMacros.none (shcrWire g) st (ss, ct) q
  q_prim := q_prim

private theorem shcr_in1_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk sk : Bytes}
    (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) : ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  unfold sampleKemKeyGen at hks; rcases (mem_support_bind_iff _ _ _).1 hks with ⟨seed, _, hEq⟩
  simp only [support_pure, Set.mem_singleton_iff] at hEq; have hk := hP.kemKeyGen_valid seed
  have hpk : pk.length = kyberPkLen := by have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact hk.1
  have hsk : sk.length = 3168 := by have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [h2]; exact hk.2
  dsimp only [kyberPkLen] at hpk; refine ⟨⟨hpk.le, hsk.le⟩, ?_⟩
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hpk, hsk]; decide

private theorem shcr_in2_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk' r ss ct : Bytes}
    (hEnc : P.kemEncaps pk' r = some (ss, ct)) : ShcrIn₂Honest pk' (ss, ct) ∧ (BitCodec.encode (ss, ct)).length ≤ ramWireMin := by
  have hk := hP.kemEncaps_len pk' r ss ct hEnc
  exact ⟨⟨hk.1, hk.2⟩, by rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]; decide⟩

/-- **Per-query `KemShCr` 2-stage native execution theorem (`shcr_exec_thm_at`):**
links `(linkProg1, linkProg2)` for any `TwoStageRAMTransducer` `R` whose response-emitting phases
satisfy `respBits.length ≤ ansA t ≤ n` along `supportAnsAt pqPrimAnsBudget` and `supportHonest
PrimAnsHonest`, against an adversary `p_A` certified at per-query answer budget `ansA`. -/
theorem shcr_exec_thm_at (S : Setup)
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)] {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
    {g : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
    (dAnsBits : List Bool) (ansA : G.Domain → ℕ) {R : TwoStageRAMTransducer}
    (hLawG : LawfulBitCodec G.Domain) (hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length)
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : g.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, g.kind t < 2)
    (hAns0 : ∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hAnsLeN : ∀ t : G.Domain, ansA t ≤ n) (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax) (hnIO : n + 2 ^ 18 ≤ nIO)
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hPLen : p_A.length < 2 ^ w)
    (hdAns8 : dAnsBits.length ≤ 8)
    (hA : RAMPhaseHaltsStepAt G w p_A T_A b.q_total Sp_A ansA
        (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
      eqOnAnsAt (spec := G) ansA (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
      AdvGameBounded g b.q_total counts n oa ∧ advOK oa ∧
      (∀ oa' : OracleComp (unifSpec + G) Bool,
        (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
          oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa'))
    {T_unif T_split qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hUnifB : 2 * T_unif + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO)
    (hSplitB : 2 * T_split + 16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO)
    (htPreLe : R.tPre ≤ T_unif)
    (hTotUnif : R.tInit + R.tCD + R.tRes + R.tFin + b.q_total * max R.tPre R.tPost ≤ T_unif)
    (hKind2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 ∧
      R.tInit + R.tCD + R.tRes + R.tFin +
        ∑ k : Fin 2, counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n) ≤
        T_split)
    (hChainAt : RAMStage1ChainHaltsByKindAt (shcrWire g) R w RAMMacros.none 2 b.q_total b.q_total
      counts qInit qCD qRes qFin qPreK qPostK n nIO (min T_unif T_split + nIO + 2)
      ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True))
    (hHonRespAt : RAMStage1ChainHonestRespAt (shcrWire g) R w RAMMacros.none 2 b.q_total b.q_total
      counts n ansA ShcrIn₁Honest ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True))
    (hQCap : ∀ (x₁ : Bytes × Bytes) (x₂ : Bytes × Bytes),
      (BitCodec.encode x₁).length ≤ nIO → (BitCodec.encode x₂).length ≤ nIO →
      ∀ (oa' : OracleComp (unifSpec + G) Bool),
        AdvGameBounded (shcrWire g).game b.q_total counts n oa' → advOK oa' →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
            let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa') x₁ b.q_total
            R.eval2Kernel w RAMMacros.none (shcrWire g) mid x₂ b.q_total)
          (fun q => q.isRight = true) (primQueryBudget S b)) :
    let T_H := pqxdhTimeH S b q_off T_A nIO
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
      (BitCodec.encode ([] : Bytes)) (BitCodec.encode ([] : Bytes))
    (∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
      RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
        primAnsBudget (fun _ => True)
        (fun out σ =>
          (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
          ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
            RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
              primAnsBudget (fun _ => True)
              (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
              σ (BitCodec.encode x₂))
        (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
    KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) ≤
      KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b)) := by
  obtain ⟨ans₀, hAns0'⟩ := hAns0
  obtain ⟨hHaltsA, hCanonA, hEqOA, hBoundedOA, hAdvOK_oa, hAdvOK_mono⟩ := hA
  intro T_H P_lk
  have Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 := ⟨hKind2.1, hKind2.2.1⟩
  have hL : PrimLink2Layout P_lk p_A :=
    mkPrimLink2Layout p_A hw hnMin hnMax hnIO hOK hPLen hdAns8 (by decide) (by decide)
  have hSB := mkPrimStepBudget (wire := shcrWire g) hw hnMin hnIO hqOff hOK hUnifB hSplitB htPreLe hTotUnif hKind2
  have hdIn2 : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ P_lk.nIO :=
    le_trans (by decide : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ ramWireMin)
      (by dsimp [P_lk, mkPrimLink2Params]; omega)
  have hW : TwoStageNativeWire P_lk (shcrWire g) ([] : Bytes) ([] : Bytes) (([] : Bytes), ([] : Bytes)) ans₀ :=
    ⟨hLawG, hEncPos, hSigG, hEncQ, hKindLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdIn2, hAns0'⟩
  have hWT : P_lk.w * T_H < 2 ^ P_lk.w := w_mul_pqxdhTimeH_lt_pow hqOff hOK
  let oa_C := clampGameAnsAt ansA ans₀ (evalOracleRAM w RAMMacros.none p_A dAOut T_A ())
  have hEqOAC := clampGameAnsAt_eqOnAnsAt hSigG (ans₀ := ans₀) _ oa hEqOA
  have hB_oaC : AdvGameBounded (shcrWire g).game b.q_total counts n oa_C :=
    clampGameAnsAt_advGameBounded hSigG hAns0' hFbAns hEqOA hBoundedOA
  have hOK_oaC : advOK oa_C := hAdvOK_mono oa_C fun p _ k h =>
    clampGameAnsAt_isQueryBoundP hSigG hAns0' hFbAns p _ _ hEqOA h
  have hHaltsA' : RAMPhaseHaltsStepAt G P_lk.w p_A T_A P_lk.qFuel₁ Sp_A ansA
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := by rwa [hL.hBankBaseEq]
  have hWireLeNIO : ∀ {bs : List Bool}, bs.length ≤ ramWireMin → bs.length ≤ nIO := fun h => by omega
  refine ⟨⟨P_lk.memTop, fun x₁ hx₁ => ?_⟩, le_of_eq ?_⟩
  · obtain ⟨c₀, hLoad1, hRun1⟩ := link12_haltsStepAt_at Rk2 hL hW hAnsLeN hFbAns hSB hWT hHaltsA'
      hCanonA hChainAt hB_oaC (hWireLeNIO hx₁)
      (fun x₂ hx₂ => hQCap x₁ x₂ (hWireLeNIO hx₁) hx₂ oa_C hB_oaC hOK_oaC)
    exact ⟨c₀, hLoad1, ramRunHaltsAt_mono_post
      (fun _ _ hp => ⟨let ⟨c, rem, hD, _⟩ := hp.1; ⟨c, rem, hD⟩, fun x₂ hx₂ => hp.2 x₂ (hWireLeNIO hx₂)⟩)
      T_H c₀ hRun1⟩
  · have hEq1 : KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) =
        KemShCr P (shcrUncapped w R g oa b.q_total (primQueryBudget S b)) := by
      refine kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ s₁ s₂ => s₁ = s₂) (fun pk sk hks => ?_)
        (fun pk sk _ st₁ st₂ _ ss ct hks hMem₂ hStEq _ hEnc => ?_)
      · have hCap12 := hQCap (pk, sk) (([], []) : Bytes × Bytes)
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) hdIn2 oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        refine CoupPure.mono (CoupPure.of_eq ?_) (fun _ _ h => by subst h; exact ⟨rfl, rfl⟩)
        exact simQ_capQ0_bridge_eq hP hSpqr _ (isQueryBoundP_of_bind_left _ _ _ hCap12)
      · subst hStEq
        have hCap12 := hQCap (pk, sk) (ss, ct)
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) (hWireLeNIO (shcr_in2_honest_and_len hP hEnc).2)
          oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        have hCap2 := isQueryBoundP_of_bind_right_mem_support _ _ _
          (support_primBaseImpl_subset_restrictAnsAt hP hSpqr _ hMem₂) hCap12
        exact simQ_capQ0_bridge_eq hP hSpqr _ hCap2
    have hEq2 : KemShCr P (shcrUncapped w R g oa_C b.q_total (primQueryBudget S b)) =
        KemShCr P (shcrUncapped w R g oa b.q_total (primQueryBudget S b)) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _ (MidHonestRelAt (shcrWire g) R w b.q_total n ansA ShcrIn₂Honest)
        (fun pk sk hks => eval1Kernel_honest_coup_at hP hSpqr hSigG hEncQ hKindLt hEqOAC hBoundedOA
          hHonRespAt (shcr_in1_honest_and_len hP hks).1)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          eval2Kernel_honest_eq_at hP hSpqr hSigG hEncQ hKindLt (shcr_in2_honest_and_len hP hEnc).1 hMid)
    have hEq3 : KemShCr P (shcrUncapped w R g oa_C b.q_total (primQueryBudget S b)) =
        KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b)) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _
        (fun _ mid snap₁ => MidRelAt P_lk R p_A T_A Sp_A counts (shcrWire g) ansA ans₀ qRes qFin
          (min T_unif T_split + nIO + 2) qPostK snap₁ mid)
        (fun pk sk hks => CoupPure.mono (linkChooseW_primBaseImpl_coup_at hP hSpqr Rk2 hL hW
          hAnsLeN hFbAns hSB hWT hHaltsA' hCanonA hChainAt hB_oaC
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2)
          (fun x₂ hx₂ => hQCap (pk, sk) x₂ (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) hx₂ oa_C hB_oaC hOK_oaC))
          fun _ _ h => ⟨h.1, h.2.2⟩)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          linkFindW_primBaseImpl_eq_at hP hSpqr Rk2 hL hW hAnsLeN hFbAns hSB hMid
            (hWireLeNIO (shcr_in2_honest_and_len hP hEnc).2))
    exact hEq1.trans (hEq2.symm.trans hEq3)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At
