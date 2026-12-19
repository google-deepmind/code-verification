/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# Direct Simulation, Query-Budget Compliance, and Clamping Transfers for `ckSend` and `mkSend`

Proves:
- `prfCkSend1KeyKind_eval_eq`: exact equivalence of `prfCkSend1KeyKindProg.eval` with the
  clamped-index `PrfChainKey` send-side reduction (`min b.q_total S.N_send_tot`),
- `prfCkSend1KeyKind_bounded` and `prfCkSend1KeyKind_le`: semantic query-budget compliance and
  `PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤ PrfChainKey P (dslAdv)`,
- `prfMkSend1KeyKind_eval_eq`: exact equivalence of `prfMkSend1KeyKindProg.eval` with the
  clamped-index `PrfMsgKeys` send-side reduction (`min b.q_total S.N_send_tot`),
- `prfMkSend1KeyKind_bounded` and `prfMkSend1KeyKind_le`: semantic query-budget compliance and
  `PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤ PrfMsgKeys P (dslAdv)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendSim

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open MeasureTheory (Measure)
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg MessageKeys Primitives authMaxWireLen
  authSpec PrimBaseSpec primBaseImpl isPrimQuery₀ isPrimQuery
  PrfCkAdv PrfChainKey prfCkExp PrfMsgKeysAdv PrfMsgKeys prfMsgKeysExp prfMsgKeysSpec
  effectiveHkdfSaltBytes sampleBytes32 sampleMessageKeys80 firstMsgAD)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface B PTag PSamp msgKeyPrfOracle)
open _root_.SignalPqxdh.Security (IdealAuthSession primQ embedUnif embedPrim primQueryBudget sameSaltKey)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State PreparedAuthM5Send PreparedAuthM5Recv AuthM5RecvTag AuthM5RecvScheduleRes
  evalMkSaltCache
  runWithPrimStepM5 runWithChalStepM5
  runWithPrimStepM5_pure runWithPrimStepM5_query_bind_inl runWithPrimStepM5_query_bind_inr
  runWithChalStepM5_pure runWithChalStepM5_query_bind_inl runWithChalStepM5_query_bind_inr
  finalizeAuthM5Prim stepAuthM5OtherPrim prepareAuthM5SendPrim finishAuthM5SendNoP
  prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim
  evalAuthM5RecvScheduleG3_7Prim
  evalDist_bool_coin_eq_abs_sub evalDist_sampleIndexRange_bind_true
  AuthM5CkState sampleCkSendPrim finishPreparedSendCkPrim prfCkSendStepPrim
  prfCkSendReductionAuth1Key prfCkSendReductionAuth1Key_bounded
  AuthM5MkState mkChalQ lookupMkSlot sampleCkG3_7Prim sampleMkSendChal
  finishPreparedSendMkChal evalTypeAMkChal evalTypeARecvMkChal evalAuthM5RecvScheduleMkChal
  prfMkSendStepChal prfMkSendReductionAuth1Key prfMkSendReductionAuth1Key_bounded)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (isGamePred bumpPred bumpPred_apply
  mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal projVal_embedVal
  mapComp mapComp_eval tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eFind natEq natLt sidEq isSomeE firstMsgADE saltBytesE sameSaltKeyE
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp
  sessionIdTy sessionIdToVal preKeyBundleTy preKeyBundleToVal preKeyMsgToVal
  msgKeysTy msgKeysToVal authRespTy authRespToVal
  drKeyToVal idealAuthSessionTy idealAuthSessionToVal
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasMsgKeys
  asRoCache asRootRoCache ahsBase aNone emptyAuthHybridStE emptyAuthStE ahsMk stMk
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero queryPrim_eval evalPrimQ evalPrimOp
  valToMsgKeys_msgKeysToVal eval_liftPrimComp sampleChal_eval embedPrim_map embedPrim_bind
  pqChalIface_liftP_eq
  natEq_eval natLt_expr_eval sidEq_eval isSomeE_eval firstMsgADE_eval saltBytesE_eval
  sameSaltKeyE_eval samplePrim_bool_eval samplePrim_index_eval samplePrim_bytes32_eval
  samplePrim_msgKeys80_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
  authRespAtomicTy aNoneAtomicE syncRoBothC dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds instDecidablePredAuthSimPred AuthCounterInv
  atomRoCache atomRootRoCache RoBothShadowRel CacheStepAtMostOne
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo (
  syncRoBothC_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 m5Hyb m5Base m5Irc m5Mkc m5Upd emptyAuthM5StateE
  authM5AtomicTy authM5ShadowStTy m5RoCacheE m5RootRoCacheE
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy preparedM5SendToVal pmsSid pmsUEntry pmsFlags pmsIsIdeal pmsBundle pmsKeys7 pmsEphAPk
  pmsSpqrCoins pmsDrKey pmsRkCk pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE finishAuthM5SendNoPE
  prepareAuthM5SendKC m5RecvSchedResTy preparedM5RecvTy m5RecvTagToVal preparedM5RecvToVal
  m5RecvSchedResToVal pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalMkSaltCacheKC evalRecvScheduleG3_7KC
  finalizeAuthM5ClosedKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  rdec_embed_authResp boundedAdv_isQueryBoundP_auth
  simulateQ_handlerImpl_eq_runWithPrimStepM5 simulateQ_handlerImpl_eq_runWithChalStepM5
  liftM5Comp1_eval liftM5PrimChal1_eval
  embedVal_authM5_roCache embedVal_authM5_rootRoCache m5RoCacheE_eval m5RootRoCacheE_eval
  AuthM5ListsBounded AuthM5ShadowInv
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind syncM5ShadowRespC_eval_pure
  m5PersistPreparedSendE_eval finishAuthM5SendNoPE_eval
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  prepareAuthM5SendKC_eval prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk
  finishAuthM5RecvKC_eval evalMkSaltCacheKC_eval evalRecvScheduleG3_7KC_eval
  finalizeAuthM5ClosedKC_eval
  stepAuthM5OtherPrim_online_bounded prepareAuthM5SendPrim_cacheStep
  finishAuthM5SendNoP_bounded prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalMkSaltCache_length_le evalAuthM5RecvScheduleG3_7Prim_bounded
  authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckSendStToVal
  ckStSecb ckStIdx ckStCount ckStChal ckStMst ckStMk
  ckAtomMstE ckAtomSetMstE ckAtomRebuildShadowE
  sampleCkSendKC finishPreparedSendCkKC ckSendLegSendC ckSendLegRecvC ckSendInitDslK
  ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_send ckSendArm_recv ckSendArm_roQuery ckSendArm_roRootQuery
  ckSendKindHandleC ckSendKindFinishC prfCkSend1KeyKindProg
  slotOfSidTy slotOfSidToVal mkSendStTy mkSendShadowStTy mkSendStToVal
  mkStSecb mkStIdx mkStCount mkStSlots mkStMst mkStMk
  mkAtomMstE mkAtomSetMstE mkAtomRebuildShadowE
  sampleCkG3_7KC sampleMkSendChalKC finishPreparedSendMkChalKC
  evalTypeAMkChalKC evalTypeARecvMkChalKC evalRecvScheduleMkChalKC
  mkSendLegSendC mkSendLegRecvC mkSendInitDslK
  mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_send mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery
  mkSendKindHandleC mkSendKindFinishC prfMkSend1KeyKindProg)

/-! ## Section 0: Shared Clamping, Query-Bound Extraction, and Cache Helpers -/

/-- Generic `boolBias` clamping inequality: if `𝒟[E_real idx] {true} = 𝒟[E_rand idx] {true}` for
    all `idx ≥ K`, then sampling `idx` from `sampleIndexRange N` has at most the distinguishing
    advantage of sampling from `sampleIndexRange (min K N)`. -/
theorem boolBias_sampleIndexRange_le_min (K N : ℕ) (E_real E_rand : ℕ → ProbComp Bool)
    (hZero : ∀ idx ≥ K, 𝒟[E_real idx] {true} = 𝒟[E_rand idx] {true}) :
    𝒟[do let b ← $ᵗ Bool; let idx ← sampleIndexRange N
         let b' ← (if b then E_real idx else E_rand idx); return (b' == b)].boolBias ≤
    𝒟[do let b ← $ᵗ Bool; let idx ← sampleIndexRange (min K N)
         let b' ← (if b then E_real idx else E_rand idx); return (b' == b)].boolBias := by
  by_cases hNK : N ≤ K
  · rw [Nat.min_eq_right hNK]
  · push Not at hNK
    rw [Nat.min_eq_left (le_of_lt hNK)]
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le K) hNK
    rw [← ENNReal.toReal_le_toReal (Measure.boolBias_ne_top _) (Measure.boolBias_ne_top _)]
    let fN : Bool → ProbComp Bool := fun b =>
      sampleIndexRange N >>= fun idx => if b then E_real idx else E_rand idx
    let fK : Bool → ProbComp Bool := fun b =>
      sampleIndexRange K >>= fun idx => if b then E_real idx else E_rand idx
    have hEqN : (($ᵗ Bool) >>= fun b => sampleIndexRange N >>= fun idx =>
        (if b then E_real idx else E_rand idx) >>= fun b' => pure (b' == b)) =
        (($ᵗ Bool) >>= fun b => fN b >>= fun b' => pure (b' == b)) := by
      simp only [fN, bind_assoc]
    have hEqK : (($ᵗ Bool) >>= fun b => sampleIndexRange K >>= fun idx =>
        (if b then E_real idx else E_rand idx) >>= fun b' => pure (b' == b)) =
        (($ᵗ Bool) >>= fun b => fK b >>= fun b' => pure (b' == b)) := by
      simp only [fK, bind_assoc]
    rw [hEqN, hEqK, evalDist_bool_coin_eq_abs_sub fN, evalDist_bool_coin_eq_abs_sub fK]
    by_cases hK0 : K = 0
    · subst hK0
      simp only [fN, ↓reduceIte, Bool.false_eq_true]
      rw [evalDist_sampleIndexRange_bind_true N hNPos E_real,
        evalDist_sampleIndexRange_bind_true N hNPos E_rand]
      have hEqSum : (∑ i ∈ Finset.range N, (𝒟[E_real i] {true}).toReal) =
          ∑ i ∈ Finset.range N, (𝒟[E_rand i] {true}).toReal :=
        Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hZero i (Nat.zero_le i))
      rw [hEqSum, sub_self, abs_zero]
      exact abs_nonneg _
    · have hKPos : 0 < K := Nat.pos_of_ne_zero hK0
      simp only [fN, fK, ↓reduceIte, Bool.false_eq_true]
      rw [evalDist_sampleIndexRange_bind_true N hNPos E_real,
        evalDist_sampleIndexRange_bind_true N hNPos E_rand,
        evalDist_sampleIndexRange_bind_true K hKPos E_real,
        evalDist_sampleIndexRange_bind_true K hKPos E_rand,
        ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hSumEq : ∑ i ∈ Finset.range N, ((𝒟[E_real i] {true}).toReal - (𝒟[E_rand i] {true}).toReal) =
          ∑ i ∈ Finset.range K, ((𝒟[E_real i] {true}).toReal - (𝒟[E_rand i] {true}).toReal) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_of_lt hNK)) fun i _ hi => ?_
        have hGe : K ≤ i := by
          simp only [Finset.mem_range] at hi; omega
        rw [hZero i hGe, sub_self]
      rw [hSumEq, abs_div, abs_div,
        abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr hNPos),
        abs_of_pos (a := (K : ℝ)) (Nat.cast_pos.mpr hKPos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (Nat.cast_pos.mpr hKPos) (Nat.cast_le.mpr (le_of_lt hNK))

private theorem embedUnif_query_bind {α : Type}
    (uq : unifSpec.Domain) (k : unifSpec.Range uq → ProbComp α) :
    embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq) >>= k) =
      liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl uq)) >>= fun u => embedUnif (k u) := by
  unfold embedUnif
  rw [liftComp_bind, liftComp_query]
  rfl

private theorem embedPrim_query_bind' {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    embedPrim (spec := CSpec) (liftM (OracleSpec.query (spec := PrimBaseSpec) q) >>= k) =
      liftM (OracleSpec.query (spec := PrimBaseSpec + CSpec) (.inl q)) >>=
        fun u => embedPrim (spec := CSpec) (k u) := rfl

private theorem simulateQ_primBaseImpl_embedUnif {α : Type} (P : Primitives) (m : ProbComp α) :
    simulateQ (primBaseImpl P) (embedUnif m) = m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [embedUnif]
  | query_bind uq k ih =>
    rw [embedUnif_query_bind, simulateQ_query_bind]
    simp only [primBaseImpl, QueryImpl.add_apply, OracleQuery.input_query, OracleQuery.cont_query]
    exact bind_congr fun u => ih u

/-- Extracting per-branch `IsQueryBoundP` from `embedUnif m >>= f` when `p` ignores `unifSpec`. -/
private theorem isQueryBoundP_of_bind_embedUnif {α β : Type}
    {p : (ℕ ⊕ _root_.SignalPqxdh.PrimQuery) → Prop} [DecidablePred p]
    (hp : ∀ uq, ¬ p (.inl uq))
    (m : ProbComp α) (f : α → OracleComp PrimBaseSpec β) (n : ℕ)
    (h : (embedUnif m >>= f).IsQueryBoundP p n) :
    ∀ x ∈ support m, (f x).IsQueryBoundP p n := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa [embedUnif] using h
  | query_bind uq k ih =>
    intro x hx
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hu⟩
    rw [embedUnif_query_bind, bind_assoc, isQueryBoundP_query_bind_iff] at h
    have hNext := h.2 u
    simp only [hp uq, ↓reduceIte] at hNext
    exact ih u hNext x hu

/-- Extracting per-branch `IsQueryBoundP` from `embedPrim (embedUnif m) >>= f` when `p` ignores
    `unifSpec`. -/
private theorem isQueryBoundP_of_bind_embedPrim_embedUnif {Chal : Type}
    {CSpec : OracleSpec.{0, 0} Chal} {α β : Type}
    {p : ((ℕ ⊕ _root_.SignalPqxdh.PrimQuery) ⊕ Chal) → Prop} [DecidablePred p]
    (hp : ∀ uq, ¬ p (.inl (.inl uq)))
    (m : ProbComp α) (f : α → OracleComp (PrimBaseSpec + CSpec) β) (n : ℕ)
    (h : (embedPrim (embedUnif m) >>= f).IsQueryBoundP p n) :
    ∀ x ∈ support m, (f x).IsQueryBoundP p n := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa [embedPrim, embedUnif] using h
  | query_bind uq k ih =>
    intro x hx
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hu⟩
    rw [embedUnif_query_bind, embedPrim_query_bind', bind_assoc, isQueryBoundP_query_bind_iff] at h
    have hNext := h.2 u
    simp only [hp uq, ↓reduceIte] at hNext
    exact ih u hNext x hu

/-- Rebuilding `IsQueryBoundP` on `embedUnif m >>= f` from pointwise bounds on `support m`. -/
private theorem isQueryBoundP_bind_embedUnif_of_support {α β : Type}
    {p : (ℕ ⊕ _root_.SignalPqxdh.PrimQuery) → Prop} [DecidablePred p]
    (hp : ∀ uq, ¬ p (.inl uq))
    (m : ProbComp α) (f : α → OracleComp PrimBaseSpec β) (n : ℕ)
    (hf : ∀ x ∈ support m, (f x).IsQueryBoundP p n) :
    (embedUnif m >>= f).IsQueryBoundP p n := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simpa [embedUnif] using hf a (by simp)
  | query_bind uq k ih =>
    rw [embedUnif_query_bind, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hp uq), fun u => ?_⟩
    simp only [hp uq, ↓reduceIte]
    exact ih u (fun x hx => hf x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩))

/-- Rebuilding `IsQueryBoundP` on `embedPrim (embedUnif m) >>= f` from pointwise bounds on `support m`. -/
private theorem isQueryBoundP_bind_embedPrim_embedUnif_of_support {Chal : Type}
    {CSpec : OracleSpec.{0, 0} Chal} {α β : Type}
    {p : ((ℕ ⊕ _root_.SignalPqxdh.PrimQuery) ⊕ Chal) → Prop} [DecidablePred p]
    (hp : ∀ uq, ¬ p (.inl (.inl uq)))
    (m : ProbComp α) (f : α → OracleComp (PrimBaseSpec + CSpec) β) (n : ℕ)
    (hf : ∀ x ∈ support m, (f x).IsQueryBoundP p n) :
    (embedPrim (embedUnif m) >>= f).IsQueryBoundP p n := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simpa [embedPrim, embedUnif] using hf a (by simp)
  | query_bind uq k ih =>
    rw [embedUnif_query_bind, embedPrim_query_bind', bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hp uq), fun u => ?_⟩
    simp only [hp uq, ↓reduceIte]
    exact ih u (fun x hx => hf x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩))

/-- `support (sampleIndexRange (min K N)) ⊆ support (sampleIndexRange N)`. -/
private theorem mem_support_sampleIndexRange_of_min (K N idx : ℕ)
    (h : idx ∈ support (sampleIndexRange (min K N))) :
    idx ∈ support (sampleIndexRange N) := by
  by_cases hN : N = 0
  · subst hN; simpa using h
  · have hNPos : 0 < N := Nat.pos_of_ne_zero hN
    unfold sampleIndexRange at h ⊢
    simp only [hNPos, ↓reduceDIte]
    by_cases hK : K = 0
    · subst hK
      simp only [Nat.zero_min, lt_self_iff_false, ↓reduceDIte, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      exact ⟨⟨0, hNPos⟩, by simp, rfl⟩
    · have hMinPos : 0 < min K N := lt_min (Nat.pos_of_ne_zero hK) hNPos
      simp only [hMinPos, ↓reduceDIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at h ⊢
      rcases h with ⟨i, _, rfl⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right K N)⟩, by simp, rfl⟩

private theorem cacheStepAtMostOne_roCache_map_send {l l' : List (Bytes × _root_.SignalPqxdh.DRKey)}
    (h : CacheStepAtMostOne l l') :
    CacheStepAtMostOne (l.map (Prod.map id drKeyToVal)) (l'.map (Prod.map id drKeyToVal)) := by
  rcases h with rfl | ⟨k, v, hNone, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k, drKeyToVal v, ?_, rfl⟩
    simp only [List.find?_map, Function.comp_def, Prod.map, id_eq, Option.isNone_map]
    exact hNone

private theorem tlAuthPrim_unsupportedW_zero : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl
private theorem tlPrfMk_unsupportedW_zero : ∀ g, tlPrfMk.unsupportedW g = 0 := fun _ => rfl

private theorem isQueryBoundP_embedPrim_zero_right {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal}
    {α : Type} (m : OracleComp PrimBaseSpec α) :
    (embedPrim (spec := CSpec) m).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simp [embedPrim]
  | query_bind q k ih =>
    rw [embedPrim_query_bind', isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

private theorem simulateQ_eq_of_isQueryBoundP_right_zero
    {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {CSt α : Type}
    (P : Primitives) (impl1 impl2 : QueryImpl CSpec (StateT CSt ProbComp))
    (oa : OracleComp (PrimBaseSpec + CSpec) α)
    (h0 : oa.IsQueryBoundP (fun q => q.isRight = true) 0) (st : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl1) oa).run st =
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl2) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => rfl
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases q with pq | cq
    · simp only [simulateQ_query_bind, QueryImpl.add_apply, OracleQuery.input_query,
        OracleQuery.cont_query, QueryImpl.liftTarget_apply, StateT.run_bind]
      change (primBaseImpl P pq >>= fun u => pure (u, st)) >>= _ =
        (primBaseImpl P pq >>= fun u => pure (u, st)) >>= _
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun u => ih u (by simpa using h0.2 u) st
    · exfalso
      rcases h0.1 with hNot | hPos
      · exact hNot rfl
      · exact Nat.lt_irrefl 0 hPos

private theorem simulateQ_bind_embedPrim_embedUnif
    {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {CSt α β : Type}
    (P : Primitives) (impl : QueryImpl CSpec (StateT CSt ProbComp))
    (m : ProbComp α) (f : α → OracleComp (PrimBaseSpec + CSpec) β) (st : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl)
      (embedPrim (embedUnif m) >>= f)).run st =
    (m >>= fun a => (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl) (f a)).run st) := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simp [embedPrim, embedUnif]
  | query_bind uq k ih =>
    rw [embedUnif_query_bind, embedPrim_query_bind', bind_assoc, simulateQ_query_bind]
    simp only [QueryImpl.add_apply, OracleQuery.input_query, OracleQuery.cont_query,
      QueryImpl.liftTarget_apply, StateT.run_bind, primBaseImpl]
    change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u => pure (u, st)) >>= _ = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

private theorem sendOpkCond_eval {Γ : List PT} (opk : Bool) (bu : PreKeyBundleInput) (env : Env Γ) :
    (if opk = true then (isSomeE (pkbOpkB? (.var .zero))).not
     else isSomeE (pkbOpkB? (.var .zero))).eval
      (.cons (t := preKeyBundleTy) (preKeyBundleToVal bu) env) =
    (if opk then bu.opkB?.isNone else bu.opkB?.isSome) := by
  cases bu with | mk _ _ _ _ opkB? _ _ _ =>
    cases opk <;> cases opkB? <;>
      simp [isSomeE_eval, pkbOpkB?, Expr.eval, preKeyBundleToVal,
        _root_.SignalPqxdh.LegacyCosted.bundleV]

private theorem fgEmbedPrim_eq {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {α : Type}
    (m : OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := CSpec) m =
      embedPrim (spec := CSpec) m := rfl

private theorem embedPrim_map' {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {α β : Type}
    (f : α → β) (m : OracleComp PrimBaseSpec α) :
    embedPrim (spec := CSpec) (f <$> m) = f <$> embedPrim (spec := CSpec) m :=
  embedPrim_map f m

private theorem projVal_prod {a b : PT} (x : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) x = (projVal a x.1, projVal b x.2) := rfl

private theorem authM5RecvTag_finishPrim_bounded_ut {S : Setup} (checkAuth : Bool) {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (tag : AuthM5RecvTag S)
    (res? : Option (_root_.SignalPqxdh.DRKey × Bytes × Bytes × Bytes))
    (rc' : List (Bytes × _root_.SignalPqxdh.DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hUt : match tag with
           | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
           | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1)
    (hBase : tag.hstDec.base = mst.hyb.base)
    (hRecvR : tag.hstDec.recvKemRecs.length ≤ nOn + 1)
    (hInitR : tag.hstDec.initKemRecs.length ≤ nOn + 1)
    (hIdeal : tag.hstDec.idealSessions.length ≤ nOn + 1)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache rc')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache rrc')
    (hIrc' : irc'.length ≤ nOn + 1) (hMkc' : mkc'.length ≤ nOn + 1)
    {out : AuthResponse × AuthM5State S}
    (hout : out ∈ support (tag.finishPrim checkAuth (res?, rc', rrc', irc', mkc'))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
  cases tag with
  | opk k j o kEntry bEntry oEntry ut msg hstDec =>
    exact authM5RecvTag_finishPrim_bounded checkAuth mst (.opk k j o kEntry bEntry oEntry ut msg hstDec)
      res? rc' rrc' irc' mkc' hB hBase hRecvR hInitR hIdeal
      (Nat.le_trans hUt (Nat.succ_le_succ hB.usedKyberTriples_le)) hRoS hRtS hIrc' hMkc' hout
  | noOpk k j l kEntry bEntry ut msg hstDec =>
    exact authM5RecvTag_finishPrim_bounded checkAuth mst (.noOpk k j l kEntry bEntry ut msg hstDec)
      res? rc' rrc' irc' mkc' hB hBase hRecvR hInitR hIdeal
      (Nat.le_trans hUt (Nat.succ_le_succ hB.usedKyberTriples_le)) hRoS hRtS hIrc' hMkc' hout

private theorem isQueryBoundP_bind_zero {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : spec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {k : α → OracleComp spec β}
    (h1 : oa.IsQueryBoundP p 0) (h2 : ∀ x ∈ support oa, (k x).IsQueryBoundP p 0) :
    (oa >>= k).IsQueryBoundP p 0 := by
  simpa using OracleComp.isQueryBoundP_bind h1 h2

private theorem stepAuthM5OtherPrim_preserves_caches {S : Setup} (checkAuth : Bool)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hNotRo : ∀ sec, q ≠ .roQuery sec) (hNotRt : ∀ rk dh, q ≠ .roRootQuery rk dh)
    {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim checkAuth S q mst)) :
    p.2.hyb.base.roCache = mst.hyb.base.roCache ∧
    p.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  unfold stepAuthM5OtherPrim at hp
  dsimp only at hp
  split_ifs at hp with hWon
  · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
  · cases q with
    | roQuery sec => exact absurd rfl (hNotRo sec)
    | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
    | revealDhSecrets | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    | initPrin u =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | corruptIK u =>
      dsimp only at hp
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp only [hF, support_pure, Set.mem_singleton_iff] at hp <;> subst hp <;> exact ⟨rfl, rfl⟩
    | genSPK u j =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [hF, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
        | some up =>
          simp only [hF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | genOPK u j o =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | registerKey sk =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## Section 1: Send-Side `PrfChainKey` (`prfCkSend1KeyKindProg`) Simulation & Clamping -/

section CkSendSim

/-- Clamped-index `PrfCkAdv` matching `prfCkSend1KeyKindProg`. -/
@[expose] def prfCkSendClampedAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist mkSeedChal ck1_1Chal := do
    let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
    let secb ← embedUnif ($ᵗ Bool)
    let (b', finalSt) ← runWithPrimStepM5
      (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal) A.1.run (AuthM5CkState.empty S secb)
    finalizeAuthM5Prim S true secb b' finalSt.mst
  q_prf := 1
  q_prim := primQueryBudget S b

private theorem sampleCkSendKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ]
    (env : Env Δ) (idxV scV : ℕ) (mkSeedChal ck1_1Chal : Bytes) (pv : PreparedAuthM5Send S)
    (hIdx : Env.get env (h₁.wk idx) = idxV)
    (hSc : Env.get env (h₂.wk sc) = scV)
    (hCh : Env.get env (h₃.wk chalP) = (mkSeedChal, ck1_1Chal))
    (hP : Env.get env (h₄.wk p) = preparedM5SendToVal pv) :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).eval env =
      sampleCkSendPrim idxV scV mkSeedChal ck1_1Chal pv := by
  unfold sampleCkSendKC sampleCkSendPrim
  simp only [pmsCk1_0, pmsRkCk, bindV, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, natLt_expr_eval, natEq_eval,
    samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    hIdx, hSc, hCh, hP, preparedM5SendToVal]
  cases pv.isIdealSend with
  | false => rw [hP]; rfl
  | true =>
    simp only [↓reduceIte]
    by_cases hLt : scV < idxV
    · simp [hLt]
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hEq : (scV == idxV) with
      | true => simp
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hP]; rfl

private theorem finishPreparedSendCkKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (pv : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (m : AuthM5State S)
    (hP : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hCk : Env.get env (h₂.wk ckPair) = (mkSeed, ck1_1))
    (hM : Env.get env (h₃.wk mst) = authM5StateToVal m) :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$> finishPreparedSendCkPrim pv mkSeed ck1_1 m := by
  unfold finishPreparedSendCkKC finishPreparedSendCkPrim
  simp only [letV, bindV, caseOptV, eval_letC, pmsDrKey, pmsSpqrCoins, pmsKeys7,
    v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    queryPrim_eval, evalPrimQ, evalPrimOp, map_bind]
  rw [hP]
  simp only [preparedM5SendToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none =>
    simp only [map_pure, Expr.eval, aNone]
    rw [m5PersistPreparedSendE_eval _ _ _ m pv
      (by simp [Expr.eval, Env.get_succ, hM])
      (by simp [Expr.eval, Env.get_succ, hP])]
    rfl
  | some sp =>
    rcases sp with ⟨pqrStA, spqrSalt?, pqMsg⟩
    simp only [bind_map_left, map_bind]
    rw [hCk]
    refine congrArg (_ >>= ·) (funext fun mk => ?_)
    have hAd : (firstMsgADE (peIkAPk (pmsUEntry (.var (h₁.wk p).succ.succ.succ.succ.succ)))
        (pkbIkB (pmsBundle (.var (h₁.wk p).succ.succ.succ.succ.succ)))
        (pmsEphAPk (.var (h₁.wk p).succ.succ.succ.succ.succ)) (.var (.succ .zero))).eval
        (.cons (t := msgKeysTy) (msgKeysToVal mk)
          (.cons (t := B authMaxWireLen) pqMsg
            (.cons (t := .opt (B 32)) spqrSalt?
              (.cons (t := .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen))) (pqrStA, spqrSalt?, pqMsg)
                (.cons (t := .opt (.prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen))))
                  (some (pqrStA, spqrSalt?, pqMsg)) env))))) =
        firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg := by
      rw [firstMsgADE_eval]
      simp only [peIkAPk, pmsUEntry, pkbIkB, pmsBundle, 
        Expr.eval, Env.get_succ, Env.get_zero, hP,
        preparedM5SendToVal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryToVal,
        preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
    simp only [valToMsgKeys_msgKeysToVal]
    rw [hAd]
    refine congrArg (_ >>= ·) (funext fun aeadCt => ?_)
    simp only [map_pure]
    congr 1
    exact finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv mkSeed ck1_1 spqrSalt? pqMsg
      mk (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain m
      (by simp [Expr.eval, Env.get_succ, hP])
      (by simp [Expr.eval, Env.get_succ, hCk])
      (by simp [Expr.eval, Env.get_succ, hCk])
      rfl rfl rfl rfl rfl
      (by simp [Expr.eval, Env.get_succ, hP, preparedM5SendToVal])
      (by simp [Expr.eval, Env.get_succ, hM])

private theorem ckSendLegSendC_eval_aux (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes) (ckSt : AuthM5CkState S)
    (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSid : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote)
             else Sum.inr (Sum.inl (u.val, iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro ckSt.mst) :
    (ckSendLegSendC S K_on K_ro opk).eval
      (.cons (ckSendStToVal secb idx chal ckSt, (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (ckSendStToVal secb idx chal) <$>
      (let ckSt' := { ckSt with sendCount := ckSt.sendCount + 1 }
       if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, ckSt')
       else
         prepareAuthM5SendPrim true false S sid u bu m0 m1 ckSt.mst >>= fun p? =>
           match p? with
           | none => pure (.noneResp, ckSt')
           | some p =>
             sampleCkSendPrim idx ckSt.sendCount chal.1 chal.2 p >>= fun pair =>
               finishPreparedSendCkPrim p pair.1 pair.2 ckSt.mst >>= fun res =>
                 pure (res.1, { mst := res.2, sendCount := ckSt.sendCount + 1 })) := by
  unfold ckSendLegSendC
  simp only [letV, eval_letC, ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk,
    v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, ckSendStToVal]
  rw [Comp.eval, sendOpkCond_eval]
  cases hG : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) with
  | true =>
    simp [Comp.eval, Expr.eval, aNone, ckSendStToVal, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval]
    rw [prepareAuthM5SendKC_eval true S K_on K_ro opk (.bool false) _ _ _ ckSt.mst false u iv sid
      bu m0 m1 rfl rfl rfl hSid hLists]
    simp only [bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun p? => ?_)
    cases p? with
    | none =>
      simp [Expr.eval, aNone, ckSendStToVal, authRespToVal,
        _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
    | some pv =>
      simp only [Option.map, Expr.eval, Env.get_zero]
      rw [sampleCkSendKC_eval _ _ _ _ _ idx ckSt.sendCount chal.1 chal.2 pv rfl rfl rfl rfl]
      simp only [map_bind]
      refine congrArg (_ >>= ·) (funext fun ckP => ?_)
      rw [finishPreparedSendCkKC_eval _ _ _ _ pv ckP.1 ckP.2 ckSt.mst rfl rfl rfl]
      simp only [bind_map_left]
      refine congrArg (_ >>= ·) (funext fun res => ?_)
      simp [ckSendStToVal, Prod.map]

private theorem ckSendLegSendC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes) (ckSt : AuthM5CkState S)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro ckSt.mst) :
    (ckSendLegSendC S K_on K_ro true).eval
      (.cons (ckSendStToVal secb idx chal ckSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (ckSendStToVal secb idx chal) <$>
      prfCkSendStepPrim S idx chal.1 chal.2 (.sendOPK u i bu m0 m1) ckSt :=
  ckSendLegSendC_eval_aux S K_on K_ro true secb idx chal ckSt u i.val (.sendOPK u i) bu m0 m1 rfl hLists

private theorem ckSendLegSendC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes) (ckSt : AuthM5CkState S)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro ckSt.mst) :
    (ckSendLegSendC S K_on K_ro false).eval
      (.cons (ckSendStToVal secb idx chal ckSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (ckSendStToVal secb idx chal) <$>
      prfCkSendStepPrim S idx chal.1 chal.2 (.sendNoOPK u i bu m0 m1) ckSt :=
  ckSendLegSendC_eval_aux S K_on K_ro false secb idx chal ckSt u i.val (.sendNoOPK u i) bu m0 m1 rfl hLists

private theorem ckSendLegRecvC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    (mst : AuthM5State S) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mst) :
    (ckSendLegRecvC S K_on K_ro true).eval
      (.cons (authM5StateToVal mst, (k.val, (j.val, (o.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal authM5StateToVal <$>
      (prepareAuthM5RecvOPKPrim true S k j o msg mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mst)
        | some p =>
          evalAuthM5RecvScheduleG3_7Prim { mst with hyb := p.hstDec } p >>= fun sr =>
            p.tag.finishPrim true sr) := by
  unfold ckSendLegRecvC
  simp only [letV, bindV, caseOptV, eval_letC, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero]
  rw [prepareAuthM5RecvKC_eval_opk true S K_on _ _ _ mst k j o msg rfl rfl hLists]
  simp only [bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  cases p? with
  | none =>
    simp [Expr.eval, aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvOPKPrim_props true k j o msg mst hp?
    simp only [Option.map]
    rw [evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _ { mst with hyb := p.hstDec } p
      rfl rfl
      rfl hLists.irc_le (by simpa [hBase] using hLists.roCache_le) (by simpa [hBase] using hLists.rootRoCache_le)]
    simp only [bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun sr => ?_)
    exact finishAuthM5RecvKC_eval true S K_on _ _ _ p.tag sr rfl rfl
      (by simpa [hTagHst, hBase] using hLists.principals_le)
      (by simpa [hTagHst, hBase] using hLists.opkEntries_le)
      (by simpa [hTagHst, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTagHst, hBase] using hLists.sentNoOPKEvents_le)

private theorem ckSendLegRecvC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    (mst : AuthM5State S) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mst) :
    (ckSendLegRecvC S K_on K_ro false).eval
      (.cons (authM5StateToVal mst, (k.val, (j.val, (l.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal authM5StateToVal <$>
      (prepareAuthM5RecvNoOPKPrim true S k j l msg mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mst)
        | some p =>
          evalAuthM5RecvScheduleG3_7Prim { mst with hyb := p.hstDec } p >>= fun sr =>
            p.tag.finishPrim true sr) := by
  unfold ckSendLegRecvC
  simp only [letV, bindV, caseOptV, eval_letC, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero]
  rw [prepareAuthM5RecvKC_eval_noOpk true S K_on _ _ _ mst k j l msg rfl rfl hLists]
  simp only [bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  cases p? with
  | none =>
    simp [Expr.eval, aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvNoOPKPrim_props true k j l msg mst hp?
    simp only [Option.map]
    rw [evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _ { mst with hyb := p.hstDec } p
      rfl rfl
      rfl hLists.irc_le (by simpa [hBase] using hLists.roCache_le) (by simpa [hBase] using hLists.rootRoCache_le)]
    simp only [bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun sr => ?_)
    exact finishAuthM5RecvKC_eval true S K_on _ _ _ p.tag sr rfl rfl
      (by simpa [hTagHst, hBase] using hLists.principals_le)
      (by simpa [hTagHst, hBase] using hLists.opkEntries_le)
      (by simpa [hTagHst, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTagHst, hBase] using hLists.sentNoOPKEvents_le)

private theorem finishPreparedSendCkPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mst : AuthM5State S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5State S}
    (hr : r ∈ support (finishPreparedSendCkPrim p mkSeed ck1_1 mst)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
  have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : p.rootRoCache'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  unfold finishPreparedSendCkPrim at hr; dsimp only at hr
  rw [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨mk, _, ct, _, rfl⟩
    refine ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

private theorem syncCkSendShadowRespC_eval_pure {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ) {nOn' nRo' nRoot' : ℕ}
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes)
    (ckSt : AuthM5CkState S) (avls : roBothAvlTy.denote)
    (resp : AuthResponse) (ckSt' : AuthM5CkState S)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy ckSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1 avls)
    (hRsE : rsE.eval ρ = (embedVal authRespTy (authRespToVal resp),
                          embedVal ckSendStTy (ckSendStToVal secb idx chal ckSt')))
    (hBothE : roBothE.eval ρ = avls)
    (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' ckSt'.mst)
    (hRoStep : CacheStepAtMostOne ckSt.mst.hyb.base.roCache ckSt'.mst.hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne ckSt.mst.hyb.base.rootRoCache ckSt'.mst.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (syncCkSendShadowRespC cap rsE roBothE).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp),
          (embedVal ckSendStTy (ckSendStToVal secb idx chal ckSt'), avls')) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' ckSt'.mst
        (embedVal authM5StateTy (authM5StateToVal ckSt'.mst), avls') := by
  have hRoStepAtom : CacheStepAtMostOne
      (atomRoCache (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1)
      (atomRoCache (embedVal authM5StateTy (authM5StateToVal ckSt'.mst)).1.1) := by
    rw [embedVal_authM5_roCache, embedVal_authM5_roCache]
    exact cacheStepAtMostOne_roCache_map_send hRoStep
  have hRtStepAtom : CacheStepAtMostOne
      (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1)
      (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal ckSt'.mst)).1.1) := by
    rw [embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache]
    exact hRtStep
  have hRoCap' : (atomRoCache (embedVal authM5StateTy (authM5StateToVal ckSt'.mst)).1.1).length ≤ cap := by
    rw [embedVal_authM5_roCache, List.length_map]; exact Nat.le_trans hLists'.roCache_le hRoCap
  have hRtCap' : (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal ckSt'.mst)).1.1).length ≤ cap := by
    rw [embedVal_authM5_rootRoCache]; exact Nat.le_trans hLists'.rootRoCache_le hRtCap
  dsimp only [syncCkSendShadowRespC, Comp.eval, Expr.eval]
  rw [hRsE, hBothE, pure_bind]
  obtain ⟨avls', hSync, hRel'⟩ :=
    syncRoBothC_sim (I := pqAuthPrimIface) cap
      (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1
      (embedVal authM5StateTy (authM5StateToVal ckSt'.mst)).1.1 avls
      (m5RoCacheE (ckAtomMstE (.snd (.fst .v0))))
      (m5RootRoCacheE (ckAtomMstE (.snd (.fst .v0)))) (.snd .v0)
      (.cons ((embedVal authRespTy (authRespToVal resp),
        embedVal ckSendStTy (ckSendStToVal secb idx chal ckSt')), avls) ρ)
      hRel hRoStepAtom hRtStepAtom hRoCap' hRtCap'
      (by rw [m5RoCacheE_eval]; rfl) (by rw [m5RootRoCacheE_eval]; rfl) rfl
  rw [hSync, pure_bind]
  exact ⟨avls', rfl, ⟨rfl, hLists', hRel'⟩⟩

/-- Combined shadow-indexed coupling invariant for `prfCkSend1KeyKindProg`. -/
private structure CkSendShadowInv (S : Setup) (b : QueryBudget)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes)
    (c : Fin 4 → ℕ) (sA : ckSendShadowStTy.denote) (ckSt : AuthM5CkState S) : Prop where
  val_eq  : sA.1 = embedVal ckSendStTy (ckSendStToVal secb idx chal ckSt)
  counter : AuthCounterInv b c
  m5_inv  : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
    (c 0) (c 0 + c 1) (c 0 + c 2) ckSt.mst (sA.1.2.2.2.2, sA.2)

private theorem embedVal_ckSendSt {S : Setup} (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes)
    (ckSt : AuthM5CkState S) :
    embedVal ckSendStTy (ckSendStToVal secb idx chal ckSt) =
      (secb, (idx, (ckSt.sendCount, (chal, embedVal authM5StateTy (authM5StateToVal ckSt.mst))))) := rfl

private theorem ckSendBaseArmC_sim {S : Setup} {b : QueryBudget}
    {secb : Bool} {idx : ℕ} {chal : Bytes × Bytes}
    {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (c : Fin 4 → ℕ) (sA : ckSendShadowStTy.denote) (ckSt : AuthM5CkState S)
    (t : AuthQuery S) (xAtom : (embedTy arg).denote) (qAtom : authQueryAtomicTy.denote)
    (hInv : CkSendShadowInv S b secb idx chal c sA ckSt)
    (hOn : authSimPred S 0 t) (hNotRo : ∀ sec, t ≠ .roQuery sec) (hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hStepEval : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).eval
      (.cons (projVal arg xAtom) (.cons (authM5StateToVal ckSt.mst)
        (.cons (authM5StateToVal ckSt.mst, projVal arg xAtom) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim true S t ckSt.mst)
    {β : Type}
    (kA : (authCodec S).R.denote × ckSendShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CkState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      CkSendShadowInv S b secb idx chal (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((ckSendBaseArmC S step).eval (.cons xAtom (.cons sA (.cons qAtom .nil))) >>= kA) =
      ((stepAuthM5OtherPrim true S t ckSt.mst >>= fun r =>
        pure (r.1, { ckSt with mst := r.2 })) >>= kS) := by
  have hBnd := hInv.counter.online_step_bounds hOn hroom
  have hC' := hInv.counter.bump t hroom
  have hBump0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hBump1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    have hF : ¬ authSimPred S 1 t := by
      cases t with
      | roQuery sec => exact absurd rfl (hNotRo sec)
      | _ => simp [authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    simp [bumpPred_apply, hF]
  have hBump2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    have hF : ¬ authSimPred S 2 t := by
      cases t with
      | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
      | _ => simp [authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp [bumpPred_apply, hF]
  unfold ckSendBaseArmC
  simp only [Comp.eval, bind_assoc, pure_bind]
  rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
  have hArgProj : projVal (.prod authM5StateTy arg)
      ((Expr.pair (ckAtomMstE (.fst .v1)) .v0).eval (.cons xAtom (.cons sA (.cons qAtom .nil)))) =
      (authM5StateToVal ckSt.mst, projVal arg xAtom) := by
    refine Prod.ext ?_ rfl
    have hM : (ckAtomMstE (.fst .v1)).eval (.cons xAtom (.cons sA (.cons qAtom .nil))) =
        embedVal authM5StateTy (authM5StateToVal ckSt.mst) := by
      simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt]
    change projVal authM5StateTy ((ckAtomMstE (.fst .v1)).eval (.cons xAtom (.cons sA (.cons qAtom .nil)))) = _
    rw [hM, projVal_embedVal]
  rw [hArgProj]
  simp only [letV, eval_letC, Expr.eval, Env.get_succ, Env.get_zero]
  rw [hStepEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  obtain ⟨hLists', _, _⟩ :=
    stepAuthM5OtherPrim_online_bounded true t ckSt.mst hNotRo hNotRt hInv.m5_inv.lists hpS
  obtain ⟨hRoSame, hRtSame⟩ :=
    stepAuthM5OtherPrim_preserves_caches true t ckSt.mst hNotRo hNotRt hpS
  have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRoCache sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_roCache, hRoSame, hInv.val_eq]
    exact (embedVal_authM5_roCache ckSt.mst).symm
  have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRootRoCache sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_rootRoCache, hRtSame, hInv.val_eq]
    exact (embedVal_authM5_rootRoCache ckSt.mst).symm
  have hInv' : CkSendShadowInv S b secb idx chal (bumpPred (authSimPred S) c t)
      ((ckAtomSetMstE (.fst .v2) (.snd .v0)).eval
          (.cons (embedVal authRespTy (authRespToVal pS.1),
            embedVal authM5StateTy (authM5StateToVal pS.2))
            (.cons xAtom (.cons sA (.cons qAtom .nil)))), sA.2)
      { ckSt with mst := pS.2 } := by
    have hVal' : (ckAtomSetMstE (.fst .v2) (.snd .v0)).eval
        (.cons (embedVal authRespTy (authRespToVal pS.1),
          embedVal authM5StateTy (authM5StateToVal pS.2))
          (.cons xAtom (.cons sA (.cons qAtom .nil)))) =
        embedVal ckSendStTy (ckSendStToVal secb idx chal { ckSt with mst := pS.2 }) := by
      simp only [Expr.v0, Expr.v2, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt]
    refine ⟨hVal', hC', ?_⟩
    rw [hVal', hBump0, hBump1, hBump2]
    exact ⟨rfl, hLists'.mono (le_refl _) (by omega) (by omega),
      ⟨⟨hRoA ▸ hInv.m5_inv.ro_shadow.both_valid.ro_valid,
        hRtA ▸ hInv.m5_inv.ro_shadow.both_valid.root_valid⟩,
        hRoA ▸ hInv.m5_inv.ro_shadow.ro_nodup,
        hRtA ▸ hInv.m5_inv.ro_shadow.root_nodup⟩⟩
  exact hK _ (pS.1, { ckSt with mst := pS.2 }) (rdec_embed_authResp S t pS.1) hInv'

private theorem projVal_bundleV (bu : PreKeyBundleInput) :
    projVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy
      (_root_.ReductionDsl.bundleV bu) = preKeyBundleToVal bu := by
  cases bu with | mk _ _ _ _ opkB? _ _ _ =>
    cases opkB? <;> rfl

private theorem projVal_preKeyMsgV (msg : PreKeyMsg) :
    projVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyMsgTy
      (_root_.SignalPqxdh.Costed.preKeyMsgV msg) = preKeyMsgToVal msg := by
  cases msg with | mk h _ _ _ =>
    cases h with | mk _ _ _ opkId? _ _ =>
      cases opkId? <;> rfl

private theorem eval_bind_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ A) (k : Comp pqAtomicOps I (A :: Γ) B) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = c.eval ρ >>= fun a => k.eval (.cons a ρ) := rfl

private theorem eval_bind_ret_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ A) (e : Expr pqAtomicOps (A :: Γ) B) (ρ : Env Γ) :
    (Comp.bind c (.ret e)).eval ρ = c.eval ρ >>= fun a => pure (e.eval (.cons a ρ)) := rfl

private theorem dispatchAuthQ_bind_eq_of_arms {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {S : Setup} {St Out : Ty pqAtomicSig} {β : Type}
    {a1 a2 : Comp pqAtomicOps I (.nat :: [St, authQueryAtomicTy]) Out}
    {a3 : Comp pqAtomicOps I (.prod .nat .nat :: [St, authQueryAtomicTy]) Out}
    {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [St, authQueryAtomicTy]) Out}
    {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: [St, authQueryAtomicTy]) Out}
    {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: [St, authQueryAtomicTy]) Out}
    {a9 : Comp pqAtomicOps I (PB 192 :: [St, authQueryAtomicTy]) Out}
    {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [St, authQueryAtomicTy]) Out}
    {a11 : Comp pqAtomicOps I (.unit :: [St, authQueryAtomicTy]) Out}
    {a12 : Comp pqAtomicOps I (PB 32 :: [St, authQueryAtomicTy]) Out}
    (sA : St.denote) (t : AuthQuery S) (kA : Out.denote → OracleComp T β)
    (rhs : AuthQuery S → OracleComp T β)
    (h1 : ∀ u, t = .initPrin u → a1.eval (.cons u.val (.cons sA (.cons ((authCodec S).qenc (.initPrin u)) .nil))) >>= kA = rhs (.initPrin u))
    (h2 : ∀ u, t = .corruptIK u → a2.eval (.cons u.val (.cons sA (.cons ((authCodec S).qenc (.corruptIK u)) .nil))) >>= kA = rhs (.corruptIK u))
    (h3 : ∀ u j, t = .genSPK u j → a3.eval (.cons (u.val, j.val) (.cons sA (.cons ((authCodec S).qenc (.genSPK u j)) .nil))) >>= kA = rhs (.genSPK u j))
    (h4 : ∀ u j o, t = .genOPK u j o → a4.eval (.cons (u.val, (j.val, o.val)) (.cons sA (.cons ((authCodec S).qenc (.genOPK u j o)) .nil))) >>= kA = rhs (.genOPK u j o))
    (h5 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → a5.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons sA (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil))) >>= kA = rhs (.sendOPK u i bu m0 m1))
    (h6 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → a6.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons sA (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil))) >>= kA = rhs (.sendNoOPK u i bu m0 m1))
    (h7 : ∀ k j o msg, t = .recvOPK k j o msg → a7.eval (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons sA (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil))) >>= kA = rhs (.recvOPK k j o msg))
    (h8 : ∀ k j l msg, t = .recvNoOPK k j l msg → a8.eval (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons sA (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil))) >>= kA = rhs (.recvNoOPK k j l msg))
    (h9 : ∀ sec, t = .roQuery sec → a9.eval (.cons sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) >>= kA = rhs (.roQuery sec))
    (h10 : ∀ rk dh, t = .roRootQuery rk dh → a10.eval (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) >>= kA = rhs (.roRootQuery rk dh))
    (h11 : t = .revealDhSecrets → a11.eval (.cons () (.cons sA (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) >>= kA = rhs .revealDhSecrets)
    (h12 : ∀ sk, t = .registerKey sk → a12.eval (.cons sk (.cons sA (.cons ((authCodec S).qenc (.registerKey sk)) .nil))) >>= kA = rhs (.registerKey sk)) :
    (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).eval
      (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA = rhs t := by
  refine (congrArg (· >>= kA) (dispatchAuthQ_eval_qenc
    (qE := (.var (.succ .zero) : Expr pqAtomicOps [St, authQueryAtomicTy] authQueryAtomicTy))
    (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).trans ?_
  cases t with
  | initPrin u => exact h1 u rfl
  | corruptIK u => exact h2 u rfl
  | genSPK u j => exact h3 u j rfl
  | genOPK u j o => exact h4 u j o rfl
  | sendOPK u i bu m0 m1 => exact h5 u i bu m0 m1 rfl
  | sendNoOPK u i bu m0 m1 => exact h6 u i bu m0 m1 rfl
  | recvOPK k j o msg => exact h7 k j o msg rfl
  | recvNoOPK k j l msg => exact h8 k j l msg rfl
  | roQuery sec => exact h9 sec rfl
  | roRootQuery rk dh => exact h10 rk dh rfl
  | revealDhSecrets => exact h11 rfl
  | registerKey sk => exact h12 sk rfl

private theorem ckSendKindHandleC_sim (S : Setup) (b : QueryBudget)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes)
    (c : Fin 4 → ℕ) (sA : ckSendShadowStTy.denote) (ckSt : AuthM5CkState S) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : CkSendShadowInv S b secb idx chal c sA ckSt)
    {β : Type}
    (kA : (authCodec S).R.denote × ckSendShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CkState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      CkSendShadowInv S b secb idx chal (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((ckSendKindHandleC S (AuthKindFuels.ofBudget S b)).eval
      (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
    (prfCkSendStepPrim S idx chal.1 chal.2 t ckSt >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  have hF_on : (AuthKindFuels.ofBudget S b).K_on = F.K_on := rfl
  have hF_ro : (AuthKindFuels.ofBudget S b).K_ro = F.K_ro := rfl
  have hF_cap : (AuthKindFuels.ofBudget S b).K_cap = F.K_cap := rfl
  unfold ckSendKindHandleC
  refine (congrArg (· >>= kA) (dispatchAuthQ_eval_qenc
    (qE := (.var (.succ .zero) : Expr pqAtomicOps [ckSendShadowStTy, authQueryAtomicTy] authQueryAtomicTy))
    (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl _ _ _ _ _ _ _ _ _ _ _ _)).trans ?_
  cases t with
  | initPrin u =>
    have hOn : authSimPred S 0 (.initPrin u) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact ckSendBaseArmC_sim (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
      c sA ckSt (.initPrin u) u.val ((authCodec S).qenc (.initPrin u))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5InitPrin1KeyB_eval true S F.K_on _ _ _ ckSt.mst u rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))) kA kS hK
  | corruptIK u =>
    have hOn : authSimPred S 0 (.corruptIK u) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact ckSendBaseArmC_sim (fun mst u => m5CorruptB true F.K_on mst u)
      c sA ckSt (.corruptIK u) u.val ((authCodec S).qenc (.corruptIK u))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5CorruptB_eval true S F.K_on _ _ _ ckSt.mst u rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))) kA kS hK
  | genSPK u j =>
    have hOn : authSimPred S 0 (.genSPK u j) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact ckSendBaseArmC_sim (fun mst x => m5GenSpkB true F.K_on mst x)
      c sA ckSt (.genSPK u j) (u.val, j.val)
      ((authCodec S).qenc (.genSPK u j))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5GenSpkB_eval true S F.K_on _ _ _ ckSt.mst u j rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))
        (Nat.le_trans hInv.m5_inv.lists.spkBundles_le (by omega))) kA kS hK
  | genOPK u j o =>
    have hOn : authSimPred S 0 (.genOPK u j o) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact ckSendBaseArmC_sim (fun mst x => m5GenOpkB true F.K_on mst x)
      c sA ckSt (.genOPK u j o) (u.val, (j.val, o.val))
      ((authCodec S).qenc (.genOPK u j o))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5GenOpkB_eval true S F.K_on _ _ _ ckSt.mst u j o rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.opkEntries_le (by omega))) kA kS hK
  | registerKey sk =>
    have hOn : authSimPred S 0 (.registerKey sk) := trivial
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact ckSendBaseArmC_sim (fun mst sk => m5RegisterB true mst sk)
      c sA ckSt (.registerKey sk) sk
      ((authCodec S).qenc (.registerKey sk))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5RegisterB_eval true S _ _ _ ckSt.mst sk rfl rfl) kA kS hK
  | revealDhSecrets =>
    have hC' := hInv.counter.bump .revealDhSecrets hroom
    have hGe0 : c 0 ≤ bumpPred (authSimPred S) c .revealDhSecrets 0 := by
      simp [bumpPred_apply]
    have hGe1 : c 1 ≤ bumpPred (authSimPred S) c .revealDhSecrets 1 := by
      simp [bumpPred_apply]
    have hGe2 : c 2 ≤ bumpPred (authSimPred S) c .revealDhSecrets 2 := by
      simp [bumpPred_apply]
    have hStep : prfCkSendStepPrim S idx chal.1 chal.2 .revealDhSecrets ckSt = pure (.noneResp, ckSt) := by
      simp [prfCkSendStepPrim, stepAuthM5OtherPrim]
    rw [hStep, pure_bind]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, Comp.eval,
      Expr.eval]
    exact hK _ (.noneResp, ckSt) rfl
      ⟨hInv.val_eq, hC', hInv.m5_inv.mono hGe0 (by omega) (by omega)⟩
  | roQuery sec =>
    have hRo : authSimPred S 1 (.roQuery sec) := trivial
    have hBnd := hInv.counter.ro_step_bounds hRo hroom
    have hC' := hInv.counter.bump (.roQuery sec) hroom
    have hBump0 : bumpPred (authSimPred S) c (.roQuery sec) 0 = c 0 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
    have hBump1 : bumpPred (authSimPred S) c (.roQuery sec) 1 = c 1 + 1 := by
      simp [bumpPred_apply, hRo]
    have hBump2 : bumpPred (authSimPred S) c (.roQuery sec) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, ckSendArm_roQuery, Comp.eval]
    refine (bind_assoc _ _ _).trans ?_
    refine (bind_congr fun pA => pure_bind _ _).trans ?_
    have hM5 : AuthM5ShadowInv F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) ckSt.mst
        (sA.1.2.2.2.2, sA.2) := hInv.m5_inv
    have hSim := roM5ShadowArmC_sim_bind (I := pqPrimIface) (A := aiAuthPrim) rfl
      (S := S) true F.K_cap (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
      ckSt.mst (sA.1.2.2.2.2, sA.2) sec rfl rfl hM5 (by omega)
      (fun pA => kA (pA.1, (ckAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
        (.cons pA (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil))))))
      (fun pS => kS (pS.1, { ckSt with mst := pS.2 }))
      (fun pA pS hR hInvM => by
        refine hK _ (pS.1, { ckSt with mst := pS.2 }) hR ?_
        have hVal' : (ckAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
            (.cons pA (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))) =
            (embedVal ckSendStTy (ckSendStToVal secb idx chal { ckSt with mst := pS.2 }), pA.2.2) := by
          simp only [Expr.v0, Expr.v2, Expr.eval, Env.get,
            hInv.val_eq, hInvM.val_eq, embedVal_ckSendSt]
        refine ⟨by rw [hVal'], hC', ?_⟩
        rw [hVal', hBump0, hBump1, hBump2]
        exact ⟨rfl, hInvM.lists.mono (le_refl _) (by omega) (le_refl _),
          by simpa only [embedVal_ckSendSt, hInvM.val_eq] using hInvM.ro_shadow⟩)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSim
    refine hSim.trans ?_
    simp only [prfCkSendStepPrim, stepAuthM5OtherPrim, pqPrimIface, _root_.ReductionDsl.Iface.liftP,
      bind_assoc, pure_bind]
    cases ckSt.mst.hyb.base.hasWonAuth <;> rfl
  | roRootQuery rk dh =>
    have hRt : authSimPred S 2 (.roRootQuery rk dh) := trivial
    have hBnd := hInv.counter.roRoot_step_bounds hRt hroom
    have hC' := hInv.counter.bump (.roRootQuery rk dh) hroom
    have hBump0 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 = c 0 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
    have hBump1 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 2 = c 2 + 1 := by
      simp [bumpPred_apply, hRt]
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, ckSendArm_roRootQuery, Comp.eval]
    refine (bind_assoc _ _ _).trans ?_
    refine (bind_congr fun pA => pure_bind _ _).trans ?_
    have hM5 : AuthM5ShadowInv F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) ckSt.mst
        (sA.1.2.2.2.2, sA.2) := hInv.m5_inv
    have hSim := roRootM5ShadowArmC_sim_bind (I := pqPrimIface) (A := aiAuthPrim) rfl
      (S := S) true F.K_cap (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
      ckSt.mst (sA.1.2.2.2.2, sA.2) rk dh rfl rfl hM5 (by omega)
      (fun pA => kA (pA.1, (ckAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
        (.cons pA (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))))))
      (fun pS => kS (pS.1, { ckSt with mst := pS.2 }))
      (fun pA pS hR hInvM => by
        refine hK _ (pS.1, { ckSt with mst := pS.2 }) hR ?_
        have hVal' : (ckAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
            (.cons pA (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) =
            (embedVal ckSendStTy (ckSendStToVal secb idx chal { ckSt with mst := pS.2 }), pA.2.2) := by
          simp only [Expr.v0, Expr.v2, Expr.eval, Env.get,
            hInv.val_eq, hInvM.val_eq, embedVal_ckSendSt]
        refine ⟨by rw [hVal'], hC', ?_⟩
        rw [hVal', hBump0, hBump1, hBump2]
        exact ⟨rfl, hInvM.lists.mono (le_refl _) (le_refl _) (by omega),
          by simpa only [embedVal_ckSendSt, hInvM.val_eq] using hInvM.ro_shadow⟩)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSim
    refine hSim.trans ?_
    simp only [prfCkSendStepPrim, stepAuthM5OtherPrim, pqPrimIface, _root_.ReductionDsl.Iface.liftP,
      bind_assoc, pure_bind]
    cases ckSt.mst.hyb.base.hasWonAuth <;> rfl
  | sendOPK u i bu m0 m1 =>
    have hOn : authSimPred S 0 (.sendOPK u i bu m0 m1) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.sendOPK u i bu m0 m1) hroom
    have hBump0 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      ckSendArm_send, Comp.eval]
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod ckSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
              (.cons sA (.cons qAtom .nil)))) =
        (ckSendStToVal secb idx chal ckSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (projVal_bundleV bu) rfl))
    rw [hProj, ckSendLegSendC_eval_opk S F.K_on F.K_ro secb idx chal ckSt u i bu m0 m1
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)), Functor.map_map, bind_map_left]
    refine (bind_assoc _ _ _).trans ?_
    refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfCkSendStepPrim at hpS; dsimp only at hpS
      split_ifs at hpS
      · rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Or.inl rfl, Or.inl rfl⟩
      · rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
            Or.inl rfl, Or.inl rfl⟩
        | some p =>
          obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep true false (.sendOPK u i) u bu m0 m1 ckSt.mst hp?
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
          rcases hpS with ⟨pair, _, res, hres, rfl⟩
          exact finishPreparedSendCkPrim_bounded p pair.1 pair.2 ckSt.mst hInv.m5_inv.lists hRoS hRtS hres
    obtain ⟨hLists', hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncCkSendShadowRespC_eval_pure F.K_cap secb idx chal ckSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy ckSendStTy) (Prod.map authRespToVal (ckSendStToVal secb idx chal) pS))
        (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
          (.cons sA (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSync
    rw [hSync]
    refine (pure_bind _ _).trans ?_
    refine hK _ pS (rdec_embed_authResp S (.sendOPK u i bu m0 m1) pS.1) ⟨rfl, hC', ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  | sendNoOPK u i bu m0 m1 =>
    have hOn : authSimPred S 0 (.sendNoOPK u i bu m0 m1) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.sendNoOPK u i bu m0 m1) hroom
    have hBump0 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      ckSendArm_send, Comp.eval]
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod ckSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
              (.cons sA (.cons qAtom .nil)))) =
        (ckSendStToVal secb idx chal ckSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (projVal_bundleV bu) rfl))
    rw [hProj, ckSendLegSendC_eval_noOpk S F.K_on F.K_ro secb idx chal ckSt u i bu m0 m1
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)), Functor.map_map, bind_map_left]
    refine (bind_assoc _ _ _).trans ?_
    refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfCkSendStepPrim at hpS; dsimp only at hpS
      split_ifs at hpS
      · rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Or.inl rfl, Or.inl rfl⟩
      · rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
            Or.inl rfl, Or.inl rfl⟩
        | some p =>
          obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep true false (.sendNoOPK u i) u bu m0 m1 ckSt.mst hp?
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
          rcases hpS with ⟨pair, _, res, hres, rfl⟩
          exact finishPreparedSendCkPrim_bounded p pair.1 pair.2 ckSt.mst hInv.m5_inv.lists hRoS hRtS hres
    obtain ⟨hLists', hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal ckSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncCkSendShadowRespC_eval_pure F.K_cap secb idx chal ckSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy ckSendStTy) (Prod.map authRespToVal (ckSendStToVal secb idx chal) pS))
        (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
          (.cons sA (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSync
    rw [hSync]
    refine (pure_bind _ _).trans ?_
    refine hK _ pS (rdec_embed_authResp S (.sendNoOPK u i bu m0 m1) pS.1) ⟨rfl, hC', ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  | recvOPK k j o msg =>
    have hOn : authSimPred S 0 (.recvOPK k j o msg) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.recvOPK k j o msg) hroom
    have hBump0 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      ckSendArm_recv, Comp.eval]
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod authM5StateTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
          ((Expr.pair (O := pqAtomicOps) (ckAtomMstE (.fst .v1)) .v0).eval
            (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
              (.cons sA (.cons qAtom .nil)))) =
        (authM5StateToVal ckSt.mst, (k.val, (j.val, (o.val, preKeyMsgToVal msg)))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        exact projVal_preKeyMsgV msg
    rw [hProj, ckSendLegRecvC_eval_opk S F.K_on F.K_ro ckSt.mst k j o msg
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)), Functor.map_map, bind_map_left]
    have hRhs : prfCkSendStepPrim S idx chal.1 chal.2 (.recvOPK k j o msg) ckSt =
        (prepareAuthM5RecvOPKPrim true S k j o msg ckSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, ckSt.mst)
          | some p =>
            evalAuthM5RecvScheduleG3_7Prim { ckSt.mst with hyb := p.hstDec } p >>= fun sr =>
              p.tag.finishPrim true sr) >>= fun r => pure (r.1, { ckSt with mst := r.2 }) := by
      unfold prfCkSendStepPrim; simp only [bind_assoc]
      refine bind_congr fun p? => ?_
      cases p? <;> simp
    rw [hRhs]
    refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
    refine bind_congr_of_forall_mem_support _ fun r hr => ?_
    refine Eq.trans ?_ (pure_bind _ _).symm
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) r.2 ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.roCache r.2.hyb.base.roCache ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Or.inl rfl, Or.inl rfl⟩
      | some p =>
        obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
          prepareAuthM5RecvOPKPrim_props true k j o msg ckSt.mst hp?
        rw [mem_support_bind_iff] at hr; rcases hr with ⟨sr, hsr, hr⟩
        have hsr' : sr ∈ support (evalAuthM5RecvScheduleG3_7Prim ckSt.mst p) := by
          unfold evalAuthM5RecvScheduleG3_7Prim at hsr ⊢; dsimp only at hsr ⊢; rwa [hBase] at hsr
        obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ :=
          evalAuthM5RecvScheduleG3_7Prim_bounded ckSt.mst p hInv.m5_inv.lists hsr'
        rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩
        exact authM5RecvTag_finishPrim_bounded_ut true ckSt.mst p.tag res? rc' rrc' irc' mkc'
          hInv.m5_inv.lists hUt (hTagHst ▸ hBase)
          (by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hInv.m5_inv.lists.recvKemRecs_le)
          (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hInv.m5_inv.lists.initKemRecs_le)
          (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hInv.m5_inv.lists.idealSessions_le)
          hRoS hRtS hIrc' hMkc' hr
    obtain ⟨hLists', hRoS, hRtS⟩ := hSup
    obtain ⟨avls', hSync, hM5'⟩ := syncM5ShadowRespC_eval_pure (I := pqAuthPrimIface) F.K_cap
      ckSt.mst (sA.1.2.2.2.2, sA.2) r.1 r.2 .v0 (.snd .v2)
      (.cons (embedVal RSM5 (Prod.map authRespToVal authM5StateToVal r))
        (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
          (.cons sA (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil))))
      hInv.m5_inv.ro_shadow hInv.m5_inv.val_eq rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSync
    refine (bind_assoc _ _ _).trans ?_
    rw [hSync]
    refine (pure_bind _ _).trans ?_
    refine (pure_bind _ _).trans ?_
    refine hK _ (r.1, { ckSt with mst := r.2 }) (rdec_embed_authResp S (.recvOPK k j o msg) r.1) ?_
    refine ⟨by simp only [Expr.v0, Expr.v3, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt],
      hC', ?_⟩
    simp only [Expr.v0, Expr.eval, Env.get, hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega),
      by simpa only [embedVal_ckSendSt] using hM5'.ro_shadow⟩
  | recvNoOPK k j l msg =>
    have hOn : authSimPred S 0 (.recvNoOPK k j l msg) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.recvNoOPK k j l msg) hroom
    have hBump0 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      ckSendArm_recv, Comp.eval]
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod authM5StateTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
          ((Expr.pair (O := pqAtomicOps) (ckAtomMstE (.fst .v1)) .v0).eval
            (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
              (.cons sA (.cons qAtom .nil)))) =
        (authM5StateToVal ckSt.mst, (k.val, (j.val, (l.val, preKeyMsgToVal msg)))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        exact projVal_preKeyMsgV msg
    rw [hProj, ckSendLegRecvC_eval_noOpk S F.K_on F.K_ro ckSt.mst k j l msg
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)), Functor.map_map, bind_map_left]
    have hRhs : prfCkSendStepPrim S idx chal.1 chal.2 (.recvNoOPK k j l msg) ckSt =
        (prepareAuthM5RecvNoOPKPrim true S k j l msg ckSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, ckSt.mst)
          | some p =>
            evalAuthM5RecvScheduleG3_7Prim { ckSt.mst with hyb := p.hstDec } p >>= fun sr =>
              p.tag.finishPrim true sr) >>= fun r => pure (r.1, { ckSt with mst := r.2 }) := by
      unfold prfCkSendStepPrim; simp only [bind_assoc]
      refine bind_congr fun p? => ?_
      cases p? <;> simp
    rw [hRhs]
    refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
    refine bind_congr_of_forall_mem_support _ fun r hr => ?_
    refine Eq.trans ?_ (pure_bind _ _).symm
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) r.2 ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.roCache r.2.hyb.base.roCache ∧
        CacheStepAtMostOne ckSt.mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Or.inl rfl, Or.inl rfl⟩
      | some p =>
        obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
          prepareAuthM5RecvNoOPKPrim_props true k j l msg ckSt.mst hp?
        rw [mem_support_bind_iff] at hr; rcases hr with ⟨sr, hsr, hr⟩
        have hsr' : sr ∈ support (evalAuthM5RecvScheduleG3_7Prim ckSt.mst p) := by
          unfold evalAuthM5RecvScheduleG3_7Prim at hsr ⊢; dsimp only at hsr ⊢; rwa [hBase] at hsr
        obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ :=
          evalAuthM5RecvScheduleG3_7Prim_bounded ckSt.mst p hInv.m5_inv.lists hsr'
        rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩
        exact authM5RecvTag_finishPrim_bounded_ut true ckSt.mst p.tag res? rc' rrc' irc' mkc'
          hInv.m5_inv.lists hUt (hTagHst ▸ hBase)
          (by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hInv.m5_inv.lists.recvKemRecs_le)
          (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hInv.m5_inv.lists.initKemRecs_le)
          (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hInv.m5_inv.lists.idealSessions_le)
          hRoS hRtS hIrc' hMkc' hr
    obtain ⟨hLists', hRoS, hRtS⟩ := hSup
    obtain ⟨avls', hSync, hM5'⟩ := syncM5ShadowRespC_eval_pure (I := pqAuthPrimIface) F.K_cap
      ckSt.mst (sA.1.2.2.2.2, sA.2) r.1 r.2 .v0 (.snd .v2)
      (.cons (embedVal RSM5 (Prod.map authRespToVal authM5StateToVal r))
        (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
          (.cons sA (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil))))
      hInv.m5_inv.ro_shadow hInv.m5_inv.val_eq rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    dsimp only [F, authCodec, _root_.SignalPqxdh.Costed.authQenc] at hSync
    refine (bind_assoc _ _ _).trans ?_
    rw [hSync]
    refine (pure_bind _ _).trans ?_
    refine (pure_bind _ _).trans ?_
    refine hK _ (r.1, { ckSt with mst := r.2 }) (rdec_embed_authResp S (.recvNoOPK k j l msg) r.1) ?_
    refine ⟨by simp only [Expr.v0, Expr.v3, Expr.eval, Env.get, hInv.val_eq, embedVal_ckSendSt],
      hC', ?_⟩
    simp only [Expr.v0, Expr.eval, Env.get, hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega),
      by simpa only [embedVal_ckSendSt] using hM5'.ro_shadow⟩

/-- Exact evaluation equivalence of `prfCkSend1KeyKindProg` with `prfCkSendClampedAdv`. -/
theorem prfCkSend1KeyKind_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1_1Chal : Bytes) :
    (prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal) =
    (prfCkSendClampedAdv S b A).dist mkSeedChal ck1_1Chal := by
  let F := AuthKindFuels.ofBudget S b
  unfold CostedReduction.eval prfCkSend1KeyKindProg prfCkSendClampedAdv
  dsimp only [ckSendKindInitC]
  have hMapInit := mapComp_eval tlAuthPrim (ckSendInitDslK S b.q_total)
    (by
      have h0 : ∀ g, tlAuthPrim.unsupportedW g = 0 := tlAuthPrim_unsupportedW_zero
      simp [ckSendInitDslK, bindV, samplePrim, Comp.queries])
    (.cons (t := .prod (B 32) (B 32)) (mkSeedChal, ck1_1Chal) .nil)
  have hEnvEq : _root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedEnv
      (.cons (t := .prod (B 32) (B 32)) (mkSeedChal, ck1_1Chal) .nil) =
      (.cons (t := .prod (PB 32) (PB 32)) (mkSeedChal, ck1_1Chal) .nil) := rfl
  rw [hEnvEq] at hMapInit
  rw [Comp.eval, hMapInit]
  simp only [ckSendInitDslK, bindV, Comp.eval, samplePrim_index_eval, samplePrim_bool_eval,
    map_bind, bind_map_left, bind_assoc, pure_bind]
  refine bind_congr fun idx => bind_congr fun secb => ?_
  have hEmpty : (emptyAuthM5StateE (.var .zero)).eval
      (.cons secb (.cons idx (.cons (t := .prod (B 32) (B 32)) (mkSeedChal, ck1_1Chal) .nil))) =
      authM5StateToVal (AuthM5State.empty S secb) := by
    simp [emptyAuthM5StateE, emptyAuthHybridStE, emptyAuthStE, ahsMk, stMk,
      AuthM5State.empty, _root_.SignalPqxdh.Security.AuthHybridState.empty,
      _root_.SignalPqxdh.AuthState.empty, authM5StateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateToVal, Expr.eval]
  have hInitSt : (embedVal (.prod .unit ckSendStTy)
      ((Expr.pair .unit (ckStMk
        (v (.zero : Var [.bool, .nat, .prod (B 32) (B 32)] .bool))
        (v (.zero : Var [.nat, .prod (B 32) (B 32)] .nat))
        (.nat 0) (.var (.succ (.succ .zero)))
        (emptyAuthM5StateE (v (.zero : Var [.bool, .nat, .prod (B 32) (B 32)] .bool))))).eval
          (.cons secb (.cons idx (.cons (t := .prod (B 32) (B 32)) (mkSeedChal, ck1_1Chal) .nil))))).2 =
      embedVal ckSendStTy (ckSendStToVal secb idx (mkSeedChal, ck1_1Chal) (AuthM5CkState.empty S secb)) := by
    simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
      hEmpty, AuthM5CkState.empty, ckSendStToVal, embedVal]
  have hInitInv : CkSendShadowInv S b secb idx (mkSeedChal, ck1_1Chal) 0
      (embedVal ckSendStTy (ckSendStToVal secb idx (mkSeedChal, ck1_1Chal) (AuthM5CkState.empty S secb)),
        emptyRoBothAvlE.eval (.nil : Env []))
      (AuthM5CkState.empty S secb) :=
    ⟨rfl, AuthCounterInv.zero b, AuthM5ShadowInv.empty S secb F.K_cap⟩
  have hSim := simulateQ_handlerImpl_eq_runWithPrimStepM5 (S := S) (b := b)
    (ckSendKindHandleC S F) (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal)
    (CkSendShadowInv S b secb idx (mkSeedChal, ck1_1Chal))
    (fun c sA ckSt t hc hroom hInv kA kS hK =>
      ckSendKindHandleC_sim S b secb idx (mkSeedChal, ck1_1Chal) c sA ckSt t hc hroom hInv kA kS hK)
    A.1.run 0 _ (AuthM5CkState.empty S secb)
    (fun _ => Nat.zero_le _)
    (fun j => by simpa using boundedAdv_isQueryBoundP_auth S b A j)
    hInitInv
    (fun pA => (ckSendKindFinishC S F).eval (.cons pA.2 (.cons pA.1 .nil)))
    (fun pS => finalizeAuthM5Prim S true secb pS.1 pS.2.mst)
    (fun c' b' sA' ckSt' _hc' hInv' => by
      unfold ckSendKindFinishC
      rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsupportedW_zero]
      have hArg : projVal (.prod authM5StateTy (.prod .bool .bool))
          ((Expr.pair (ckAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))).eval
            (.cons sA' (.cons b' .nil))) =
          (authM5StateToVal ckSt'.mst, (b', secb)) := by
        rw [projVal_prod]
        refine Prod.ext ?_ ?_
        · simp only [Expr.v0, Expr.eval, Env.get, hInv'.val_eq, embedVal_ckSendSt]
          exact projVal_embedVal _ _
        · simp only [Expr.v0, Expr.v1, Expr.eval, Env.get, hInv'.val_eq, embedVal_ckSendSt]; rfl
      rw [hArg, finalizeAuthM5ClosedKC_eval true S F.K_on secb b' ckSt'.mst
        (hInv'.m5_inv.lists.mono (by
          have := hInv'.counter.on_le; dsimp only [F, AuthKindFuels.ofBudget]; omega)
          (le_refl _) (le_refl _))]
      simp [embedVal])
  have hInitPair : ((Expr.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)).eval
      (.cons (embedVal (.prod .unit ckSendStTy)
        ((Expr.pair .unit (ckStMk
          (v (.zero : Var [.bool, .nat, .prod (B 32) (B 32)] .bool))
          (v (.zero : Var [.nat, .prod (B 32) (B 32)] .nat))
          (.nat 0) (.var (.succ (.succ .zero)))
          (emptyAuthM5StateE (v (.zero : Var [.bool, .nat, .prod (B 32) (B 32)] .bool))))).eval
            (.cons secb (.cons idx (.cons (t := .prod (B 32) (B 32)) (mkSeedChal, ck1_1Chal) .nil)))))
        (.cons (t := .prod (PB 32) (PB 32)) (mkSeedChal, ck1_1Chal) .nil))).2 =
      (embedVal ckSendStTy (ckSendStToVal secb idx (mkSeedChal, ck1_1Chal) (AuthM5CkState.empty S secb)),
        emptyRoBothAvlE.eval (.nil : Env [])) :=
    Prod.ext hInitSt rfl
  dsimp only [CostedReduction.impl]
  rw [hInitPair]
  exact hSim

/-- Semantic query-budget compliance for the kind-split `ckSend` reduction. -/
theorem prfCkSend1KeyKind_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ({ dist := fun mkSeedChal ck1_1Chal =>
         (prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal)
       q_prf := 1
       q_prim := primQueryBudget S b } : PrfCkAdv).Bounded := by
  intro mkSeedChal ck1_1Chal
  change ((prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal)).IsQueryBoundP
    (fun q => isPrimQuery₀ q = true) (primQueryBudget S b)
  rw [prfCkSend1KeyKind_eval_eq]
  have hOrig := prfCkSendReductionAuth1Key_bounded S b A mkSeedChal ck1_1Chal
  have hPerIdx := isQueryBoundP_of_bind_embedUnif (fun _ => by simp [isPrimQuery₀])
    (sampleIndexRange S.N_send_tot) _ (primQueryBudget S b) hOrig
  exact isQueryBoundP_bind_embedUnif_of_support (fun _ => by simp [isPrimQuery₀])
    (sampleIndexRange (min b.q_total S.N_send_tot)) _ (primQueryBudget S b)
    (fun idx hIdx => hPerIdx idx (mem_support_sampleIndexRange_of_min b.q_total S.N_send_tot idx hIdx))

private theorem prfCkSendStepPrim_sendCount_le (S : Setup) (idx : ℕ) (mk ck : Bytes)
    (t : AuthQuery S) (ckSt : AuthM5CkState S) {r : AuthResponse × AuthM5CkState S}
    (hr : r ∈ support (prfCkSendStepPrim S idx mk ck t ckSt)) :
    r.2.sendCount ≤ ckSt.sendCount + 1 := by
  unfold prfCkSendStepPrim at hr; dsimp only at hr
  cases t with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only at hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_refl _
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_refl _
      | some _ =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩; exact le_refl _
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
    cases p? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; dsimp only; omega
    | some _ =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, rfl⟩; dsimp only; omega
  | _ =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; dsimp only; omega

private theorem prfCkSendStepPrim_indep_of_lt (S : Setup) (idx : ℕ) (mk1 ck1 mk2 ck2 : Bytes)
    (t : AuthQuery S) (ckSt : AuthM5CkState S) (hLt : ckSt.sendCount < idx) :
    prfCkSendStepPrim S idx mk1 ck1 t ckSt = prfCkSendStepPrim S idx mk2 ck2 t ckSt := by
  have hSample : ∀ (p : PreparedAuthM5Send S), sampleCkSendPrim idx ckSt.sendCount mk1 ck1 p =
      sampleCkSendPrim idx ckSt.sendCount mk2 ck2 p := fun p => by
    unfold sampleCkSendPrim; simp [hLt]
  cases t <;> simp [prfCkSendStepPrim, hSample]

private theorem runWithPrimStepM5_ckSend_indep (S : Setup) (idx : ℕ) (mk1 ck1 mk2 ck2 : Bytes)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (rem : ℕ) (ckSt : AuthM5CkState S),
      oa.IsQueryBoundP (fun q => _root_.SignalPqxdh.isGameQuery q = true) rem →
      ckSt.sendCount + rem ≤ idx →
      runWithPrimStepM5 (prfCkSendStepPrim S idx mk1 ck1) oa ckSt =
      runWithPrimStepM5 (prfCkSendStepPrim S idx mk2 ck2) oa ckSt := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _; rfl
  | query_bind q k ih =>
    intro rem ckSt hRem hLe
    rw [isQueryBoundP_query_bind_iff] at hRem
    rcases q with uq | t
    · rw [runWithPrimStepM5_query_bind_inl, runWithPrimStepM5_query_bind_inl]
      refine bind_congr fun u => ?_
      have hNext := hRem.2 u
      simp only [_root_.SignalPqxdh.isGameQuery, Bool.false_eq_true, ↓reduceIte] at hNext
      exact ih u rem ckSt hNext hLe
    · have hPos : 0 < rem := hRem.1.resolve_left (by simp [_root_.SignalPqxdh.isGameQuery])
      have hStepEq := prfCkSendStepPrim_indep_of_lt S idx mk1 ck1 mk2 ck2 t ckSt (by omega)
      rw [runWithPrimStepM5_query_bind_inr, runWithPrimStepM5_query_bind_inr, hStepEq]
      refine bind_congr_of_forall_mem_support _ fun r hr => ?_
      have hSc := prfCkSendStepPrim_sendCount_le S idx mk2 ck2 t ckSt hr
      have hNext := hRem.2 r.1
      simp only [_root_.SignalPqxdh.isGameQuery, ↓reduceIte] at hNext
      exact ih r.1 (rem - 1) r.2 hNext (by omega)

/-- Clamping transfer for the send-side `PrfChainKey` reduction (`sampleIndexRange S.N_send_tot`
    advantage is bounded by `sampleIndexRange (min b.q_total S.N_send_tot)`). -/
theorem prfCkSend1KeyKind_le (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b) :
    PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤
    PrfChainKey P
      { dist := fun mkSeedChal ck1_1Chal =>
          (prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal)
        q_prf := 1
        q_prim := primQueryBudget S b } := by
  have hAdvEq :
      ({ dist := fun mkSeedChal ck1_1Chal =>
           (prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal)
         q_prf := 1
         q_prim := primQueryBudget S b } : PrfCkAdv) = prfCkSendClampedAdv S b A := by
    unfold prfCkSendClampedAdv
    congr 1
    funext m c
    exact prfCkSend1KeyKind_eval_eq S b A m c
  rw [hAdvEq]
  let body : ℕ → Bytes → Bytes → OracleComp PrimBaseSpec Bool := fun idx mk ck => do
    let secb ← embedUnif ($ᵗ Bool)
    let (b', finalSt) ← runWithPrimStepM5
      (prfCkSendStepPrim S idx mk ck) A.1.run (AuthM5CkState.empty S secb)
    finalizeAuthM5Prim S true secb b' finalSt.mst
  let E_real : ℕ → ProbComp Bool := fun idx => do
    let ck ← _root_.SignalPqxdh.sampleBytes32
    simulateQ (primBaseImpl P) (body idx (P.chainKdfSeed ck) (P.chainKdfNext ck))
  let E_rand : ℕ → ProbComp Bool := fun idx => do
    let r1 ← _root_.SignalPqxdh.sampleBytes32
    let r2 ← _root_.SignalPqxdh.sampleBytes32
    simulateQ (primBaseImpl P) (body idx r1 r2)
  have hDistEq : ∀ (N : ℕ) (adv : PrfCkAdv),
      (∀ mk ck, adv.dist mk ck = embedUnif (sampleIndexRange N) >>= fun idx => body idx mk ck) →
      𝒟[prfCkExp P adv] =
        𝒟[do let bit ← $ᵗ Bool; let idx ← sampleIndexRange N
             let b' ← (if bit then E_real idx else E_rand idx); return (b' == bit)] := by
    intro N adv hDist
    unfold prfCkExp
    have h1 : ∀ bit : Bool,
        𝒟[do
            let ck ← _root_.SignalPqxdh.sampleBytes32
            let pair ← if bit then pure (P.chainKdfSeed ck, P.chainKdfNext ck)
              else do let r1 ← _root_.SignalPqxdh.sampleBytes32
                      let r2 ← _root_.SignalPqxdh.sampleBytes32
                      pure (r1, r2)
            let b' ← simulateQ (primBaseImpl P) (adv.dist pair.1 pair.2)
            return (b' == bit)] =
        𝒟[do
            let idx ← sampleIndexRange N
            let b' ← (if bit then E_real idx else E_rand idx)
            return (b' == bit)] := by
      intro bit
      have hSim : ∀ mk ck,
          simulateQ (primBaseImpl P) (adv.dist mk ck) =
            sampleIndexRange N >>= fun idx => simulateQ (primBaseImpl P) (body idx mk ck) := by
        intro mk ck
        rw [hDist mk ck, simulateQ_bind, simulateQ_primBaseImpl_embedUnif]
      cases bit with
      | true =>
        simp only [↓reduceIte, pure_bind, hSim, E_real, bind_assoc]
        exact OracleComp.evalDist_bind_bind_swap _root_.SignalPqxdh.sampleBytes32
          (sampleIndexRange N) _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hSim, E_rand, bind_assoc]
        rw [OracleComp.evalDist_bind_const _root_.SignalPqxdh.sampleBytes32]
        have hSwap1 :
            𝒟[_root_.SignalPqxdh.sampleBytes32 >>= fun r1 =>
              _root_.SignalPqxdh.sampleBytes32 >>= fun r2 =>
              sampleIndexRange N >>= fun idx =>
              simulateQ (primBaseImpl P) (body idx r1 r2) >>= fun b' => pure (b' == false)] =
            𝒟[(do let r1 ← _root_.SignalPqxdh.sampleBytes32
                  let r2 ← _root_.SignalPqxdh.sampleBytes32
                  pure (r1, r2)) >>= fun p =>
              sampleIndexRange N >>= fun idx =>
              simulateQ (primBaseImpl P) (body idx p.1 p.2) >>= fun b' => pure (b' == false)] := by
          simp only [bind_assoc, pure_bind]
        rw [hSwap1, OracleComp.evalDist_bind_bind_swap
          (do let r1 ← _root_.SignalPqxdh.sampleBytes32
              let r2 ← _root_.SignalPqxdh.sampleBytes32
              pure (r1, r2)) (sampleIndexRange N)]
        simp only [bind_assoc, pure_bind]
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
    intro bit _; exact h1 bit
  have hZero : ∀ idx ≥ b.q_total, 𝒟[E_real idx] {true} = 𝒟[E_rand idx] {true} := by
    intro idx hIdx
    have hBodyEq : ∀ mk ck, body idx mk ck = body idx [] [] := fun mk ck => by
      dsimp only [body]
      refine bind_congr fun secb => ?_
      rw [runWithPrimStepM5_ckSend_indep S idx mk ck [] [] A.1.run b.q_total
        (AuthM5CkState.empty S secb) A.2.2.2.2.2.1 (by simpa [AuthM5CkState.empty] using hIdx)]
    have hER : 𝒟[E_real idx] = 𝒟[simulateQ (primBaseImpl P) (body idx [] [])] := by
      dsimp only [E_real]
      have hEq : (fun ck => simulateQ (primBaseImpl P) (body idx (P.chainKdfSeed ck) (P.chainKdfNext ck))) =
          (fun _ => simulateQ (primBaseImpl P) (body idx [] [])) := funext fun ck => by rw [hBodyEq]
      rw [hEq, OracleComp.evalDist_bind_const]
    have hEN : 𝒟[E_rand idx] = 𝒟[simulateQ (primBaseImpl P) (body idx [] [])] := by
      dsimp only [E_rand]
      have hEq : (fun r1 => _root_.SignalPqxdh.sampleBytes32 >>= fun r2 =>
          simulateQ (primBaseImpl P) (body idx r1 r2)) =
          (fun _ => _root_.SignalPqxdh.sampleBytes32 >>= fun _ =>
          simulateQ (primBaseImpl P) (body idx [] [])) := funext fun r1 =>
        bind_congr fun r2 => by rw [hBodyEq]
      rw [hEq, OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
    rw [hER, hEN]
  unfold PrfChainKey
  rw [hDistEq S.N_send_tot (prfCkSendReductionAuth1Key S b A) (fun _ _ => rfl),
    hDistEq (min b.q_total S.N_send_tot) (prfCkSendClampedAdv S b A) (fun _ _ => rfl)]
  exact boolBias_sampleIndexRange_le_min b.q_total S.N_send_tot E_real E_rand hZero

end CkSendSim

/-! ## Section 2: Send-Side `PrfMsgKeys` (`prfMkSend1KeyKindProg`) Simulation & Clamping -/

section MkSendSim

/-- Clamped-index `PrfMsgKeysAdv` matching `prfMkSend1KeyKindProg`. -/
@[expose] def prfMkSendClampedAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := do
    let idx ← embedPrim (embedUnif (sampleIndexRange (min b.q_total S.N_send_tot)))
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (b', finalSt) ← runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)
    embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst)
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

private theorem queryDeriveMk_eval_mkChalQ {Γ : List PT}
    (salt? : Expr pqxdhOps Γ (.opt (B 32))) (env : Env Γ) :
    (queryDeriveMk salt?).eval env =
      msgKeysToVal <$> mkChalQ (effectiveHkdfSaltBytes (salt?.eval env)) := by
  simp only [queryDeriveMk, Comp.eval, _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface,
    pqChalIface, msgKeyPrfOracle, _root_.SignalPqxdh.LegacyCosted.saltKeyEnc,
    mkChalQ, map_eq_bind_pure_comp]
  rfl

private theorem mem_support_embedUnif {α : Type}
    {m : ProbComp α} {x : α} (hx : x ∈ support (embedUnif m)) :
    x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => simpa [embedUnif] using hx
  | query_bind uq k ih =>
    rw [embedUnif_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hu⟩
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u hu⟩

private theorem mem_support_embedPrim {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {α : Type}
    {m : OracleComp PrimBaseSpec α} {x : α} (hx : x ∈ support (embedPrim (spec := CSpec) m)) :
    x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => simpa [embedPrim] using hx
  | query_bind q k ih =>
    rw [embedPrim_query_bind', mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hu⟩
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u hu⟩

private theorem sampleCkG3_7KC_eval {Γ₁ Γ₂ Δ : List PT}
    (isIdeal : Var Γ₁ .bool) (ck1_0 : Var Γ₂ (B 32)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (isIdV : Bool) (ck0V : Bytes)
    (hId : Env.get env (h₁.wk isIdeal) = isIdV)
    (hCk : Env.get env (h₂.wk ck1_0) = ck0V) :
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).eval env = sampleCkG3_7Prim isIdV ck0V := by
  unfold sampleCkG3_7KC sampleCkG3_7Prim
  simp only [bindV, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp, hId]
  cases isIdV with
  | true => simp
  | false => rw [hCk]

private theorem bind_congr_mk {α β : Type}
    {oa : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α}
    {f g : α → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β}
    (h : ∀ x, f x = g x) : (oa >>= f) = (oa >>= g) :=
  bind_congr h

private theorem bind_congr_of_forall_mem_support_mk {α β : Type}
    (oa : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α)
    {f g : α → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β}
    (h : ∀ x ∈ support oa, f x = g x) : (oa >>= f) = (oa >>= g) :=
  bind_congr_of_forall_mem_support oa h

private theorem bind_map_left_mk {α β γ : Type} (f : α → β)
    (oa : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α)
    (k : β → OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec) γ) :
    (Bind.bind (m := OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec))
      (Functor.map (f := OracleComp (PrimBaseSpec + prfMsgKeysSpec)) f oa) k) =
    (oa >>= fun a => k (f a)) := bind_map_left f oa k

private theorem sampleMkSendChalKC_eval {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (isIdeal : Var Γ₃ .bool)
    (mkSeed : Var Γ₄ (B 32)) (salt? : Var Γ₅ (.opt (B 32)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ]
    (env : Env Δ) (idxV scV : ℕ) (isIdV : Bool) (mkSeedV : Bytes) (saltV : Option Bytes)
    (hIdx : Env.get env (h₁.wk idx) = idxV)
    (hSc : Env.get env (h₂.wk sc) = scV)
    (hId : Env.get env (h₃.wk isIdeal) = isIdV)
    (hMk : Env.get env (h₄.wk mkSeed) = mkSeedV)
    (hSalt : Env.get env (h₅.wk salt?) = saltV) :
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).eval env =
      msgKeysToVal <$> sampleMkSendChal idxV scV isIdV mkSeedV saltV := by
  unfold sampleMkSendChalKC sampleMkSendChal
  simp only [v, Comp.eval, Expr.eval, natLt_expr_eval, natEq_eval,
    sampleChal_eval, samplePrim_msgKeys80_eval, eval_liftPrimComp, queryPrim_eval, evalPrimQ,
    evalPrimOp, queryDeriveMk_eval_mkChalQ, fgEmbedPrim_eq, embedPrim_map', hIdx, hSc, hId]
  cases isIdV with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMk, hSalt]; rfl
  | true =>
    simp only [↓reduceIte]
    by_cases hLt : scV < idxV
    · simp only [hLt, ↓reduceIte]; rfl
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hEq : (scV == idxV) with
      | true => simp only [↓reduceIte]; rw [hSalt]
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMk, hSalt]; rfl

private theorem finishPreparedSendMkChalKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (B 32)) (ck1_1 : Var Γ₄ (B 32))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ]
    (env : Env Δ) (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (pv : PreparedAuthM5Send S) (mkSeedV ck1_1V : Bytes)
    (hS : Env.get env (h₁.wk s) = mkSendStToVal secb idx mkSt)
    (hP : Env.get env (h₂.wk p) = preparedM5SendToVal pv)
    (hMk : Env.get env (h₃.wk mkSeed) = mkSeedV)
    (hCk : Env.get env (h₄.wk ck1_1) = ck1_1V) :
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).eval env =
      Prod.map authRespToVal (mkSendStToVal secb idx) <$>
        finishPreparedSendMkChal idx mkSt.sendCount pv mkSeedV ck1_1V mkSt := by
  unfold finishPreparedSendMkChalKC finishPreparedSendMkChal
  simp only [letV, bindV, caseOptV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst,
    mkStMk, pmsDrKey, pmsSpqrCoins, pmsKeys7, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval,
    Env.get_succ, Env.get_zero, eval_liftPrimComp, queryPrim_eval, evalPrimQ, evalPrimOp,
    fgEmbedPrim_eq, map_bind]
  rw [hP]
  simp only [preparedM5SendToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
  refine bind_congr_mk fun sp? => ?_
  cases sp? with
  | none =>
    simp only [map_pure, Expr.eval, aNone, Prod.map, hS, mkSendStToVal]
    rw [m5PersistPreparedSendE_eval _ _ _ mkSt.mst pv
      (by simp [Expr.eval, Env.get_succ])
      (by simp [Expr.eval, Env.get_succ, hP])]
    rfl
  | some sp =>
    rcases sp with ⟨pqrStA, spqrSalt?, pqMsg⟩
    dsimp only
    rw [sampleMkSendChalKC_eval _ _ _ _ _ _ idx mkSt.sendCount pv.isIdealSend mkSeedV spqrSalt?
      (by simp [Ext.step_wk, Env.get_succ, hS])
      (by simp [Ext.step_wk, Env.get_succ, hS])
      (by simp)
      (by simp [Ext.step_wk, Env.get_succ, hMk])
      (by simp [Ext.step_wk, Env.get_succ])]
    simp only [bind_map_left_mk, map_bind]
    refine bind_congr_mk fun mk => ?_
    have hAd : ∀ {Γ' : List PT} (e : Env Γ') (pV : Var Γ' preparedM5SendTy)
        (pqV : Var Γ' (B authMaxWireLen)),
        e.get pV = preparedM5SendToVal pv → e.get pqV = pqMsg →
        (firstMsgADE (peIkAPk (pmsUEntry (.var pV))) (pkbIkB (pmsBundle (.var pV)))
          (pmsEphAPk (.var pV)) (.var pqV)).eval e =
        firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg := by
      intro Γ' e pV pqV hpV hpqV
      rw [firstMsgADE_eval]
      simp only [peIkAPk, pmsUEntry, pkbIkB, pmsBundle, 
        Expr.eval, hpV, hpqV, preparedM5SendToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryToVal,
        preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
    simp only [valToMsgKeys_msgKeysToVal]
    rw [hAd _ _ _ (by simp [Env.get_succ, hP]) rfl]
    refine bind_congr_mk fun aeadCt => ?_
    simp only [map_pure]
    rw [finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv mkSeedV ck1_1V spqrSalt? pqMsg
      mk (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain mkSt.mst
      (by simp [Expr.eval, Env.get_succ, hP])
      (by simp [Expr.eval, Env.get_succ, hMk])
      (by simp [Expr.eval, Env.get_succ, hCk])
      (by simp [Expr.eval, Env.get_succ])
      (by simp [Expr.eval, Env.get_succ])
      (by simp [Expr.eval, Env.get_succ])
      rfl
      rfl
      (by simp [Expr.eval, Env.get_succ, hP, preparedM5SendToVal])
      (by simp [Expr.eval, Env.get_succ, hS])]
    simp only [hS, 
      mkSendStToVal, slotOfSidToVal, Prod.map]
    split_ifs <;> rfl

private theorem evalTypeAMkChalKC_eval {S : Setup} (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (sess : Var Γ₄ idealAuthSessionTy) (salt? : Var Γ₅ (.opt (B 32)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ]
    (env : Env Δ) (idxV : ℕ) (mkSt : AuthM5MkState S) (sessV : IdealAuthSession S)
    (saltV : Option Bytes)
    (hIdx : Env.get env (h₁.wk idx) = idxV)
    (hSl : Env.get env (h₂.wk slots) = slotOfSidToVal mkSt.slotOfSid)
    (hM : Env.get env (h₃.wk mst) = authM5StateToVal mkSt.mst)
    (hSe : Env.get env (h₄.wk sess) = idealAuthSessionToVal sessV)
    (hSa : Env.get env (h₅.wk salt?) = saltV)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hMkcLe : mkSt.mst.mkSaltCache.length ≤ K_on) :
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).eval env =
      Prod.map msgKeysToVal _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5MkSaltCacheToVal <$>
        evalTypeAMkChal idxV mkSt sessV saltV := by
  unfold evalTypeAMkChalKC evalTypeAMkChal lookupMkSlot
  have hTake : (slotOfSidToVal mkSt.slotOfSid).take K_on = slotOfSidToVal mkSt.slotOfSid :=
    List.take_of_length_le (by simpa [slotOfSidToVal] using hSlotsLe)
  have hFind : (eFind K_on (v slots) fun e => sidEq (.fst (v e)) (iasSid (v sess))).eval env =
      (mkSt.slotOfSid.find? (fun e => e.1 == sessV.sid)).map
        (fun p => (sessionIdToVal p.1, p.2)) := by
    simp only [eFind, v, Ext.step_wk, Ext.refl_wk, Expr.eval, hSl, hTake]
    rw [slotOfSidToVal, List.find?_map]
    have hPred :
        (fun x : (Ty.prod sessionIdTy .nat).denote =>
          (sidEq (.fst (v (.zero : Var (.prod sessionIdTy .nat :: Δ) (.prod sessionIdTy .nat))))
            (iasSid (v sess))).eval
            (.cons (t := .prod sessionIdTy .nat) x env)) ∘
          (fun (sid, c) => (sessionIdToVal sid, c)) =
        fun e : SessionId S × ℕ => e.1 == sessV.sid := by
      funext ⟨sid, c⟩
      simp only [Function.comp_apply]
      rw [sidEq_eval _ _ _ sid sessV.sid rfl
        (by simp [iasSid, v, Ext.step_wk, Expr.eval, Env.get_succ, hSe, idealAuthSessionToVal])]
    dsimp only [v, Ext.step_wk, Ext.refl_wk] at hPred
    rw [hPred]
  simp only [caseOptV, Comp.eval, hFind]
  cases hLk : mkSt.slotOfSid.find? (fun e => e.1 == sessV.sid) with
  | none =>
    simp only [Option.map, bindV, Comp.eval, eval_liftPrimComp, queryPrim_eval, evalPrimQ,
      evalPrimOp, Expr.eval, fgEmbedPrim_eq, embedPrim_map', map_bind, bind_map_left]
    have hSeed : (iasMkSeed (v sess)).eval env = sessV.mkSeed := by
      simp [iasMkSeed, v, Expr.eval, hSe, idealAuthSessionToVal]
    have hSaE : (v salt?).eval env = saltV := by simp [v, Expr.eval, hSa]
    rw [hSeed, hSaE]
    refine bind_congr_mk fun mk => ?_
    simp [Expr.eval, v, Ext.step_wk, Env.get_succ, hM, authM5StateToVal, Prod.map]; rfl
  | some p =>
    rcases p with ⟨sid, c⟩
    let envP : Env (.nat :: .prod sessionIdTy .nat :: Δ) :=
      .cons c (.cons (t := .prod sessionIdTy .nat) (sessionIdToVal sid, c) env)
    simp only [Option.map, letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      natLt_expr_eval, natEq_eval, v, Ext.step_wk, Ext.refl_wk, hIdx]
    by_cases hLt : c < idxV
    · simp only [hLt, ↓reduceIte]
      have hSame : (sameSaltKeyE (v salt?) (iasSpqrSalt? (v sess))).eval envP =
          sameSaltKey saltV sessV.spqrSalt? := by
        rw [sameSaltKeyE_eval]
        simp [envP, iasSpqrSalt?, v, Expr.eval, Ext.step_wk, Env.get_succ, hSa, hSe, idealAuthSessionToVal]
      change (if (sameSaltKeyE (v salt?) (iasSpqrSalt? (v sess))).eval envP = true then _ else _) = _
      rw [hSame]
      cases sameSaltKey saltV sessV.spqrSalt? with
      | true =>
        simp [Expr.eval, iasMsgKeys, Env.get_succ,
          hSe, hM, idealAuthSessionToVal, authM5StateToVal, Prod.map]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eval_liftPrimComp]
        rw [evalMkSaltCacheKC_eval K_on _ _ _ envP mkSt.mst.mkSaltCache sessV.sid
          (effectiveHkdfSaltBytes saltV)
          (by simp [envP, Expr.eval, Env.get_succ, hM, authM5StateToVal])
          (by simp [envP, iasSid, Expr.eval, Env.get_succ, hSe, idealAuthSessionToVal])
          (by rw [saltBytesE_eval]; simp [envP, Expr.eval, Env.get_succ, hSa])
          hMkcLe, fgEmbedPrim_eq, embedPrim_map']
        rfl
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hEq : (c == idxV) with
      | true =>
        simp only [↓reduceIte, bindV, Comp.eval, queryDeriveMk_eval_mkChalQ]
        simp only [bind_map_left_mk, map_bind]
        have hSaE : (v salt?).eval envP = saltV := by
          simp [envP, v, Expr.eval, Ext.step_wk, Env.get_succ, hSa]
        change (mkChalQ (effectiveHkdfSaltBytes ((v salt?).eval envP)) >>= _) = _
        rw [hSaE]
        refine bind_congr_mk fun mk => ?_
        simp [Expr.eval, Env.get_succ, hM, authM5StateToVal, Prod.map]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, eval_liftPrimComp,
          queryPrim_eval, evalPrimQ, evalPrimOp, Expr.eval, fgEmbedPrim_eq, embedPrim_map',
          map_bind, bind_map_left]
        have hSeed : (iasMkSeed (v sess)).eval envP = sessV.mkSeed := by
          simp [envP, iasMkSeed, v, Expr.eval, Ext.step_wk, Env.get_succ, hSe, idealAuthSessionToVal]
        have hSaE : (v salt?).eval envP = saltV := by
          simp [envP, v, Expr.eval, Ext.step_wk, Env.get_succ, hSa]
        change (embedPrim (primQ (.deriveMsgKeys ((iasMkSeed (v sess)).eval envP) ((v salt?).eval envP))) >>= _) = _
        rw [hSeed, hSaE]
        refine bind_congr_mk fun mk => ?_
        simp [Env.get_succ, hM, authM5StateToVal, Prod.map]; rfl

private theorem evalTypeARecvMkChalKC_eval {S : Setup} (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (p : Var Γ₄ preparedM5RecvTy) (sess : Var Γ₅ idealAuthSessionTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ]
    (env : Env Δ) (idxV : ℕ) (mkSt : AuthM5MkState S) (pv : PreparedAuthM5Recv S)
    (sessV : IdealAuthSession S)
    (hIdx : Env.get env (h₁.wk idx) = idxV)
    (hSl : Env.get env (h₂.wk slots) = slotOfSidToVal mkSt.slotOfSid)
    (hM : Env.get env (h₃.wk mst) = authM5StateToVal mkSt.mst)
    (hP : Env.get env (h₄.wk p) = preparedM5RecvToVal pv)
    (hSe : Env.get env (h₅.wk sess) = idealAuthSessionToVal sessV)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hMkcLe : mkSt.mst.mkSaltCache.length ≤ K_on) :
    (evalTypeARecvMkChalKC K_on idx slots mst p sess (Δ := Δ)).eval env =
      m5RecvSchedResToVal <$> evalTypeARecvMkChal idxV mkSt pv sessV := by
  unfold evalTypeARecvMkChalKC evalTypeARecvMkChal
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, eval_liftPrimComp, queryPrim_eval,
    evalPrimQ, evalPrimOp, iasDrKey, pkmPqRatchetMsg, pmrMsg, v, Ext.step_wk, Ext.refl_wk,
    Expr.eval, Env.get_succ, Env.get_zero, fgEmbedPrim_eq, map_bind]
  rw [hSe, hP]
  simp only [idealAuthSessionToVal, preparedM5RecvToVal, drKeyToVal,
    _root_.SignalPqxdh.LegacyCosted.drKeyV, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
  refine bind_congr_mk fun sp? => ?_
  cases sp? with
  | none =>
    simp [Option.map, Expr.eval, asRoCache, asRootRoCache, m5Base, m5Hyb, ahsBase,
      Env.get_succ, hM, authM5StateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateToVal, m5RecvSchedResToVal]; rfl
  | some sp =>
    rcases sp with ⟨pqrStB, spqrSalt?⟩
    dsimp only
    rw [evalTypeAMkChalKC_eval K_on _ _ _ _ _ _ idxV mkSt sessV spqrSalt?
      (by simp [Ext.step_wk, Env.get_succ, hIdx])
      (by simp [Ext.step_wk, Env.get_succ, hSl])
      (by simp [Ext.step_wk, Env.get_succ, hM])
      (by simp [Ext.step_wk, Env.get_succ, hSe])
      rfl hSlotsLe hMkcLe]
    simp only [bind_map_left_mk, map_bind]
    refine bind_congr_mk fun mkPair => ?_
    simp only [pkmAeadCt, Expr.eval, Env.get_succ,
      valToMsgKeys_msgKeysToVal, Prod.map]
    rw [hP]
    simp only [preparedM5RecvToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
    refine bind_congr_mk fun pt? => ?_
    cases pt? <;>
      (simp [Option.map, Expr.eval, asRoCache, asRootRoCache, m5Base, m5Hyb, ahsBase,
        iasRk1, iasCk1_1, Env.get_succ, hM, hSe,
        authM5StateToVal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateToVal,
        idealAuthSessionToVal, m5RecvSchedResToVal]; rfl)

private theorem evalRecvScheduleMkChalKC_eval {S : Setup} (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (p : Var Γ₄ preparedM5RecvTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ]
    (env : Env Δ) (idxV : ℕ) (mkSt : AuthM5MkState S) (pv : PreparedAuthM5Recv S)
    (hIdx : Env.get env (h₁.wk idx) = idxV)
    (hSl : Env.get env (h₂.wk slots) = slotOfSidToVal mkSt.slotOfSid)
    (hM : Env.get env (h₃.wk mst) = authM5StateToVal mkSt.mst)
    (hP : Env.get env (h₄.wk p) = preparedM5RecvToVal pv)
    (hBase : pv.hstDec.base = mkSt.mst.hyb.base)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).eval env =
      m5RecvSchedResToVal <$> evalAuthM5RecvScheduleMkChal idxV mkSt pv := by
  unfold evalRecvScheduleMkChalKC evalAuthM5RecvScheduleMkChal
  simp only [letV, caseOptV, eval_letC, Comp.eval, pmrMatched?, v, Ext.step_wk, 
    Expr.eval, Env.get_succ, hP, preparedM5RecvToVal]
  cases hMch : pv.matchedSess? with
  | none =>
    simp only [Option.map, eval_liftPrimComp]
    rw [evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _ { mkSt.mst with hyb := pv.hstDec } pv
      (by simp [hM, authM5StateToVal])
      (by simp [Ext.step_wk, Env.get_succ, hP])
      rfl hLists.irc_le (by simpa [hBase] using hLists.roCache_le)
      (by simpa [hBase] using hLists.rootRoCache_le), fgEmbedPrim_eq, embedPrim_map']
    rfl
  | some sessV =>
    simp only [Option.map]
    cases pv.sameEph with
    | true =>
      simp only [↓reduceIte]
      exact evalTypeARecvMkChalKC_eval K_on _ _ _ _ _ _ idxV mkSt pv sessV
        (by simp [Ext.step_wk, Env.get_succ, hIdx])
        (by simp [Ext.step_wk, Env.get_succ, hSl])
        (by simp [Ext.step_wk, Env.get_succ, hM])
        (by simp [Ext.step_wk, Env.get_succ, hP])
        rfl hSlotsLe hLists.mkc_le
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, eval_liftPrimComp]
      rw [evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _ { mkSt.mst with hyb := pv.hstDec } pv
        (by simp [hM, authM5StateToVal])
        (by simp [Ext.step_wk, Env.get_succ, hP])
        rfl hLists.irc_le (by simpa [hBase] using hLists.roCache_le)
        (by simpa [hBase] using hLists.rootRoCache_le), fgEmbedPrim_eq, embedPrim_map']
      rfl

private theorem mkSendLegSendC_eval_aux (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSid : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote)
             else Sum.inr (Sum.inl (u.val, iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegSendC S K_on K_ro opk).eval
      (.cons (mkSendStToVal secb idx mkSt, (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      (let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
       if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, mkSt')
       else
         embedPrim (prepareAuthM5SendPrim true false S sid u bu m0 m1 mkSt.mst) >>= fun p? =>
           match p? with
           | none => pure (.noneResp, mkSt')
           | some p =>
             embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
               finishPreparedSendMkChal idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt) := by
  unfold mkSendLegSendC
  simp only [letV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
    v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, mkSendStToVal]
  rw [Comp.eval, sendOpkCond_eval]
  cases hG : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) with
  | true =>
    simp [Comp.eval, Expr.eval, aNone, mkSendStToVal, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval, eval_liftPrimComp, fgEmbedPrim_eq]
    rw [prepareAuthM5SendKC_eval true S K_on K_ro opk (.bool false) _ _ _ mkSt.mst false u iv sid
      bu m0 m1 rfl rfl rfl hSid hLists, embedPrim_map']
    simp only [bind_map_left, map_bind]
    refine bind_congr_mk fun p? => ?_
    cases p? with
    | none =>
      simp [Expr.eval, aNone, mkSendStToVal, authRespToVal,
        _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]; rfl
    | some pv =>
      simp only [Option.map, eval_letC, Comp.eval, eval_liftPrimComp, pmsIsIdeal, pmsFlags,
        pmsCk1_0, pmsRkCk, Expr.eval, Env.get_succ, Env.get_zero,
        preparedM5SendToVal, fgEmbedPrim_eq, map_bind]
      rw [sampleCkG3_7KC_eval _ _ _ pv.isIdealSend pv.ck1_0 rfl rfl]
      refine bind_congr_mk fun ckP => ?_
      exact finishPreparedSendMkChalKC_eval _ _ _ _ _ secb idx mkSt pv ckP.1 ckP.2
        rfl (by simp [Ext.step_wk, Env.get_succ]; rfl) rfl rfl

private theorem mkSendLegSendC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegSendC S K_on K_ro true).eval
      (.cons (mkSendStToVal secb idx mkSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (.sendOPK u i bu m0 m1) mkSt :=
  mkSendLegSendC_eval_aux S K_on K_ro true secb idx mkSt u i.val (.sendOPK u i) bu m0 m1 rfl hLists

private theorem mkSendLegSendC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegSendC S K_on K_ro false).eval
      (.cons (mkSendStToVal secb idx mkSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (.sendNoOPK u i bu m0 m1) mkSt :=
  mkSendLegSendC_eval_aux S K_on K_ro false secb idx mkSt u i.val (.sendNoOPK u i) bu m0 m1 rfl hLists

private theorem mkSendLegRecvC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegRecvC S K_on K_ro true).eval
      (.cons (mkSendStToVal secb idx mkSt, (k.val, (j.val, (o.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (.recvOPK k j o msg) mkSt := by
  unfold mkSendLegRecvC prfMkSendStepChal
  simp only [letV, bindV, caseOptV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst,
    mkStMk, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    mkSendStToVal, eval_liftPrimComp, fgEmbedPrim_eq]
  rw [prepareAuthM5RecvKC_eval_opk true S K_on _ _ _ mkSt.mst k j o msg rfl rfl hLists, embedPrim_map']
  simp only [bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  have hp?' := mem_support_embedPrim hp?
  cases p? with
  | none =>
    simp [Expr.eval, 
      aNone, mkSendStToVal, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]; rfl
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvOPKPrim_props true k j o msg mkSt.mst hp?'
    simp only [Option.map]
    rw [evalRecvScheduleMkChalKC_eval K_on K_ro _ _ _ _ _ idx mkSt p
      rfl rfl rfl rfl hBase hSlotsLe hLists]
    simp only [bind_map_left_mk, map_bind]
    refine bind_congr_mk fun sr => ?_
    rw [finishAuthM5RecvKC_eval true S K_on _ _ _ p.tag sr
      (by simp [preparedM5RecvToVal])
      rfl
      (by simpa [hTagHst, hBase] using hLists.principals_le)
      (by simpa [hTagHst, hBase] using hLists.opkEntries_le)
      (by simpa [hTagHst, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTagHst, hBase] using hLists.sentNoOPKEvents_le), embedPrim_map']
    simp only [bind_map_left]
    refine bind_congr_mk fun res => ?_
    simp [mkSendStToVal, Prod.map]; rfl

private theorem mkSendLegRecvC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegRecvC S K_on K_ro false).eval
      (.cons (mkSendStToVal secb idx mkSt, (k.val, (j.val, (l.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (.recvNoOPK k j l msg) mkSt := by
  unfold mkSendLegRecvC prfMkSendStepChal
  simp only [letV, bindV, caseOptV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst,
    mkStMk, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    mkSendStToVal, eval_liftPrimComp, fgEmbedPrim_eq]
  rw [prepareAuthM5RecvKC_eval_noOpk true S K_on _ _ _ mkSt.mst k j l msg rfl rfl hLists, embedPrim_map']
  simp only [bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  have hp?' := mem_support_embedPrim hp?
  cases p? with
  | none =>
    simp [Expr.eval, 
      aNone, mkSendStToVal, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]; rfl
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvNoOPKPrim_props true k j l msg mkSt.mst hp?'
    simp only [Option.map]
    rw [evalRecvScheduleMkChalKC_eval K_on K_ro _ _ _ _ _ idx mkSt p
      rfl rfl rfl rfl hBase hSlotsLe hLists]
    simp only [bind_map_left_mk, map_bind]
    refine bind_congr_mk fun sr => ?_
    rw [finishAuthM5RecvKC_eval true S K_on _ _ _ p.tag sr
      (by simp [preparedM5RecvToVal])
      rfl
      (by simpa [hTagHst, hBase] using hLists.principals_le)
      (by simpa [hTagHst, hBase] using hLists.opkEntries_le)
      (by simpa [hTagHst, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTagHst, hBase] using hLists.sentNoOPKEvents_le), embedPrim_map']
    simp only [bind_map_left]
    refine bind_congr_mk fun res => ?_
    simp [mkSendStToVal, Prod.map]; rfl

private theorem finishPreparedSendMkChal_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (idx sc : ℕ) (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mkSt.mst)
    (hRoS : CacheStepAtMostOne mkSt.mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5MkState S}
    (hr : r ∈ support (finishPreparedSendMkChal idx sc p mkSeed ck1_1 mkSt)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    r.2.slotOfSid.length ≤ mkSt.slotOfSid.length + 1 ∧
    CacheStepAtMostOne mkSt.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache := by
  have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : p.rootRoCache'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  unfold finishPreparedSendMkChal at hr; dsimp only at hr
  rw [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _),
      Nat.le_succ _, hRoS, hRtS⟩
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨mk, _, ct, _, rfl⟩
    refine ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
      by cases p.isIdealSend <;> simp,
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

private theorem evalAuthM5RecvScheduleMkChal_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (idx : ℕ) (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S)
    (hBase : p.hstDec.base = mkSt.mst.hyb.base)
    (hB : AuthM5ListsBounded nOn nRo nRoot mkSt.mst)
    {sr : AuthM5RecvScheduleRes S}
    (hsr : sr ∈ support (evalAuthM5RecvScheduleMkChal idx mkSt p)) :
    CacheStepAtMostOne mkSt.mst.hyb.base.roCache sr.2.1 ∧
    CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache sr.2.2.1 ∧
    sr.2.2.2.1.length ≤ nOn + 1 ∧ sr.2.2.2.2.length ≤ nOn + 1 := by
  unfold evalAuthM5RecvScheduleMkChal at hsr
  cases hM : p.matchedSess? with
  | none =>
    rw [hM] at hsr
    have hsr' : sr ∈ support (evalAuthM5RecvScheduleG3_7Prim mkSt.mst p) := by
      have h1 := mem_support_embedPrim hsr
      unfold evalAuthM5RecvScheduleG3_7Prim at h1 ⊢; dsimp only at h1 ⊢; rwa [hBase] at h1
    exact evalAuthM5RecvScheduleG3_7Prim_bounded mkSt.mst p hB hsr'
  | some s =>
    rw [hM] at hsr
    cases hE : p.sameEph with
    | false =>
      simp only [hE, Bool.false_eq_true, ↓reduceIte] at hsr
      have hsr' : sr ∈ support (evalAuthM5RecvScheduleG3_7Prim mkSt.mst p) := by
        have h1 := mem_support_embedPrim hsr
        unfold evalAuthM5RecvScheduleG3_7Prim at h1 ⊢; dsimp only at h1 ⊢; rwa [hBase] at h1
      exact evalAuthM5RecvScheduleG3_7Prim_bounded mkSt.mst p hB hsr'
    | true =>
      simp only [hE, ↓reduceIte] at hsr
      unfold evalTypeARecvMkChal at hsr; dsimp only at hsr
      rw [mem_support_bind_iff] at hsr; rcases hsr with ⟨sp?, _, hsr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hsr; subst hsr
        exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩
      | some sp =>
        simp only [mem_support_bind_iff] at hsr; rcases hsr with ⟨mkP, hmkP, pt?, _, hsr⟩
        have hMkc' : mkP.2.length ≤ nOn + 1 := by
          unfold evalTypeAMkChal at hmkP
          cases hLk : lookupMkSlot mkSt.slotOfSid s.sid with
          | none =>
            rw [hLk] at hmkP
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmkP
            rcases hmkP with ⟨_, _, rfl⟩; exact Nat.le_succ_of_le hB.mkc_le
          | some c =>
            rw [hLk] at hmkP
            dsimp only at hmkP; split_ifs at hmkP
            · rw [support_pure, Set.mem_singleton_iff] at hmkP; subst hmkP
              exact Nat.le_succ_of_le hB.mkc_le
            · exact evalMkSaltCache_length_le _ _ _ hB.mkc_le
                (mem_support_embedUnif (mem_support_embedPrim hmkP))
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmkP
              rcases hmkP with ⟨_, _, rfl⟩; exact Nat.le_succ_of_le hB.mkc_le
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmkP
              rcases hmkP with ⟨_, _, rfl⟩; exact Nat.le_succ_of_le hB.mkc_le
        cases pt? <;> (
          rw [support_pure, Set.mem_singleton_iff] at hsr
          subst hsr
          exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, hMkc'⟩)

private theorem syncMkSendShadowRespC_eval_pure {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ) {nOn' nRo' nRoot' : ℕ}
    (secb : Bool) (idx : ℕ)
    (mkSt : AuthM5MkState S) (avls : roBothAvlTy.denote)
    (resp : AuthResponse) (mkSt' : AuthM5MkState S)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1 avls)
    (hRsE : rsE.eval ρ = (embedVal authRespTy (authRespToVal resp),
                          embedVal mkSendStTy (mkSendStToVal secb idx mkSt')))
    (hBothE : roBothE.eval ρ = avls)
    (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' mkSt'.mst)
    (hRoStep : CacheStepAtMostOne mkSt.mst.hyb.base.roCache mkSt'.mst.hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache mkSt'.mst.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (syncMkSendShadowRespC cap rsE roBothE).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp),
          (embedVal mkSendStTy (mkSendStToVal secb idx mkSt'), avls')) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' mkSt'.mst
        (embedVal authM5StateTy (authM5StateToVal mkSt'.mst), avls') := by
  have hRoStepAtom : CacheStepAtMostOne
      (atomRoCache (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1)
      (atomRoCache (embedVal authM5StateTy (authM5StateToVal mkSt'.mst)).1.1) := by
    rw [embedVal_authM5_roCache, embedVal_authM5_roCache]
    exact cacheStepAtMostOne_roCache_map_send hRoStep
  have hRtStepAtom : CacheStepAtMostOne
      (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1)
      (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mkSt'.mst)).1.1) := by
    rw [embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache]
    exact hRtStep
  have hRoCap' : (atomRoCache (embedVal authM5StateTy (authM5StateToVal mkSt'.mst)).1.1).length ≤ cap := by
    rw [embedVal_authM5_roCache, List.length_map]; exact Nat.le_trans hLists'.roCache_le hRoCap
  have hRtCap' : (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mkSt'.mst)).1.1).length ≤ cap := by
    rw [embedVal_authM5_rootRoCache]; exact Nat.le_trans hLists'.rootRoCache_le hRtCap
  dsimp only [syncMkSendShadowRespC, Comp.eval, Expr.eval]
  rw [hRsE, hBothE, pure_bind]
  obtain ⟨avls', hSync, hRel'⟩ :=
    syncRoBothC_sim (I := pqPrfMkIface) cap
      (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1
      (embedVal authM5StateTy (authM5StateToVal mkSt'.mst)).1.1 avls
      (m5RoCacheE (mkAtomMstE (.snd (.fst .v0))))
      (m5RootRoCacheE (mkAtomMstE (.snd (.fst .v0)))) (.snd .v0)
      (.cons ((embedVal authRespTy (authRespToVal resp),
        embedVal mkSendStTy (mkSendStToVal secb idx mkSt')), avls) ρ)
      hRel hRoStepAtom hRtStepAtom hRoCap' hRtCap'
      (by rw [m5RoCacheE_eval]; rfl) (by rw [m5RootRoCacheE_eval]; rfl) rfl
  rw [hSync, pure_bind]
  exact ⟨avls', rfl, ⟨rfl, hLists', hRel'⟩⟩

/-- Combined shadow-indexed coupling invariant for `prfMkSend1KeyKindProg`. -/
private structure MkSendShadowInv (S : Setup) (b : QueryBudget)
    (secb : Bool) (idx : ℕ)
    (c : Fin 4 → ℕ) (sA : mkSendShadowStTy.denote) (mkSt : AuthM5MkState S) : Prop where
  val_eq   : sA.1 = embedVal mkSendStTy (mkSendStToVal secb idx mkSt)
  counter  : AuthCounterInv b c
  slots_le : mkSt.slotOfSid.length ≤ c 0
  m5_inv   : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
    (c 0) (c 0 + c 1) (c 0 + c 2) mkSt.mst (sA.1.2.2.2.2, sA.2)

private theorem embedVal_mkSendSt {S : Setup} (secb : Bool) (idx : ℕ)
    (mkSt : AuthM5MkState S) :
    embedVal mkSendStTy (mkSendStToVal secb idx mkSt) =
      (secb, (idx, (mkSt.sendCount,
        (embedVal slotOfSidTy (slotOfSidToVal mkSt.slotOfSid),
          embedVal authM5StateTy (authM5StateToVal mkSt.mst))))) := rfl

private theorem liftM5Comp1_eval_tlPrfMk {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthM5KBase.liftM5Comp1 tlPrfMk c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) :=
  liftM5Comp1_eval tlPrfMk tlPrfMk_unsupportedW_zero c e ρ

private theorem liftM5PrimChal1_eval_tlPrfMk {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthM5KBase.liftM5PrimChal1 tlPrfMk c e).eval ρ =
      embedVal r <$> embedPrim (c.eval (.cons (projVal a (e.eval ρ)) .nil)) :=
  liftM5PrimChal1_eval tlPrfMk tlPrfMk_unsupportedW_zero c e ρ

private theorem mkSendBaseArmC_sim {S : Setup} {b : QueryBudget}
    {secb : Bool} {idx : ℕ} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (c : Fin 4 → ℕ) (sA : mkSendShadowStTy.denote) (mkSt : AuthM5MkState S)
    (t : AuthQuery S) (xAtom : (embedTy arg).denote) (qAtom : authQueryAtomicTy.denote)
    (hInv : MkSendShadowInv S b secb idx c sA mkSt)
    (hOn : authSimPred S 0 t) (hNotRo : ∀ sec, t ≠ .roQuery sec) (hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hStepEval : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).eval
      (.cons (projVal arg xAtom) (.cons (authM5StateToVal mkSt.mst)
        (.cons (authM5StateToVal mkSt.mst, projVal arg xAtom) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim true S t mkSt.mst)
    {β : Type}
    (kA : (authCodec S).R.denote × mkSendShadowStTy.denote → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (kS : AuthResponse × AuthM5MkState S → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      MkSendShadowInv S b secb idx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((mkSendBaseArmC S step).eval (.cons xAtom (.cons sA (.cons qAtom .nil))) >>= kA) =
      ((embedPrim (stepAuthM5OtherPrim true S t mkSt.mst) >>= fun r =>
        pure (r.1, { mkSt with mst := r.2 })) >>= kS) := by
  have hC' := hInv.counter.bump t hroom
  have hBump0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hBump1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    have hF : ¬ authSimPred S 1 t := by
      cases t with
      | roQuery sec => exact absurd rfl (hNotRo sec)
      | _ => simp [authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    simp [bumpPred_apply, hF]
  have hBump2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    have hF : ¬ authSimPred S 2 t := by
      cases t with
      | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
      | _ => simp [authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    simp [bumpPred_apply, hF]
  unfold mkSendBaseArmC
  dsimp only [Comp.eval]
  refine (bind_assoc _ _ _).trans ?_
  refine (congrArg (fun m => m >>= _) (liftM5PrimChal1_eval_tlPrfMk _ _ _)).trans ?_
  have hArgProj : projVal (.prod authM5StateTy arg)
      ((Expr.pair (mkAtomMstE (.fst .v1)) .v0).eval (.cons xAtom (.cons sA (.cons qAtom .nil)))) =
      (authM5StateToVal mkSt.mst, projVal arg xAtom) := by
    refine Prod.ext ?_ rfl
    have hM : (mkAtomMstE (.fst .v1)).eval (.cons xAtom (.cons sA (.cons qAtom .nil))) =
        embedVal authM5StateTy (authM5StateToVal mkSt.mst) := by
      simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq, embedVal_mkSendSt]
    change projVal authM5StateTy ((mkAtomMstE (.fst .v1)).eval (.cons xAtom (.cons sA (.cons qAtom .nil)))) = _
    rw [hM, projVal_embedVal]
  rw [hArgProj]
  simp only [letV, eval_letC, Expr.eval, Env.get_succ, Env.get_zero]
  rw [hStepEval, embedPrim_map', Functor.map_map]
  refine (bind_map_left _ _ _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine bind_congr_of_forall_mem_support_mk _ fun pS hpS => ?_
  refine (pure_bind _ _).trans ?_
  have hpS' := mem_support_embedPrim hpS
  obtain ⟨hLists', _, _⟩ :=
    stepAuthM5OtherPrim_online_bounded true t mkSt.mst hNotRo hNotRt hInv.m5_inv.lists hpS'
  obtain ⟨hRoSame, hRtSame⟩ :=
    stepAuthM5OtherPrim_preserves_caches true t mkSt.mst hNotRo hNotRt hpS'
  have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRoCache sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_roCache, hRoSame, hInv.val_eq]
    exact (embedVal_authM5_roCache mkSt.mst).symm
  have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRootRoCache sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_rootRoCache, hRtSame, hInv.val_eq]
    exact (embedVal_authM5_rootRoCache mkSt.mst).symm
  have hVal' : (mkAtomSetMstE (.fst .v2) (.snd .v0)).eval
      (.cons (embedVal authRespTy (authRespToVal pS.1),
        embedVal authM5StateTy (authM5StateToVal pS.2))
        (.cons xAtom (.cons sA (.cons qAtom .nil)))) =
      embedVal mkSendStTy (mkSendStToVal secb idx { mkSt with mst := pS.2 }) := by
    simp only [Expr.v0, Expr.v2, Expr.eval, Env.get, hInv.val_eq, embedVal_mkSendSt]
  refine hK _ (pS.1, { mkSt with mst := pS.2 }) (rdec_embed_authResp S t pS.1)
    ⟨hVal', hC', by rw [hBump0]; exact Nat.le_succ_of_le hInv.slots_le, ?_⟩
  simp only [Expr.v0, Expr.v2, Expr.eval, Env.get, hBump0, hBump1, hBump2]
  refine ⟨rfl, hLists'.mono (le_refl _) (by omega) (by omega), ?_⟩
  exact ⟨⟨hRoA ▸ hInv.m5_inv.ro_shadow.both_valid.ro_valid,
      hRtA ▸ hInv.m5_inv.ro_shadow.both_valid.root_valid⟩,
      hRoA ▸ hInv.m5_inv.ro_shadow.ro_nodup,
      hRtA ▸ hInv.m5_inv.ro_shadow.root_nodup⟩

private theorem mkSendKindHandleC_sim (S : Setup) (b : QueryBudget)
    (secb : Bool) (idx : ℕ)
    (c : Fin 4 → ℕ) (sA : mkSendShadowStTy.denote) (mkSt : AuthM5MkState S) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : MkSendShadowInv S b secb idx c sA mkSt)
    {β : Type}
    (kA : (authCodec S).R.denote × mkSendShadowStTy.denote → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (kS : AuthResponse × AuthM5MkState S → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      MkSendShadowInv S b secb idx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((mkSendKindHandleC S (AuthKindFuels.ofBudget S b)).eval
      (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
    (prfMkSendStepChal S idx t mkSt >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  have hF_on : (AuthKindFuels.ofBudget S b).K_on = F.K_on := rfl
  have hF_ro : (AuthKindFuels.ofBudget S b).K_ro = F.K_ro := rfl
  have hF_cap : (AuthKindFuels.ofBudget S b).K_cap = F.K_cap := rfl
  unfold mkSendKindHandleC
  refine dispatchAuthQ_bind_eq_of_arms (I := aiPrfMk.toIface) (Out := .prod authRespAtomicTy mkSendShadowStTy)
    sA t kA (fun t => prfMkSendStepChal S idx t mkSt >>= kS)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u ht; subst ht
    have hOn : authSimPred S 0 (.initPrin u) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    exact mkSendBaseArmC_sim (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
      c sA mkSt (.initPrin u) u.val ((authCodec S).qenc (.initPrin u))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5InitPrin1KeyB_eval true S F.K_on _ _ _ mkSt.mst u rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))) kA kS hK
  · intro u ht; subst ht
    have hOn : authSimPred S 0 (.corruptIK u) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    exact mkSendBaseArmC_sim (fun mst u => m5CorruptB true F.K_on mst u)
      c sA mkSt (.corruptIK u) u.val ((authCodec S).qenc (.corruptIK u))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5CorruptB_eval true S F.K_on _ _ _ mkSt.mst u rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))) kA kS hK
  · intro u j ht; subst ht
    have hOn : authSimPred S 0 (.genSPK u j) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    exact mkSendBaseArmC_sim (fun mst x => m5GenSpkB true F.K_on mst x)
      c sA mkSt (.genSPK u j) (u.val, j.val)
      ((authCodec S).qenc (.genSPK u j))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5GenSpkB_eval true S F.K_on _ _ _ mkSt.mst u j rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.principals_le (by omega))
        (Nat.le_trans hInv.m5_inv.lists.spkBundles_le (by omega))) kA kS hK
  · intro u j o ht; subst ht
    have hOn : authSimPred S 0 (.genOPK u j o) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    exact mkSendBaseArmC_sim (fun mst x => m5GenOpkB true F.K_on mst x)
      c sA mkSt (.genOPK u j o) (u.val, (j.val, o.val))
      ((authCodec S).qenc (.genOPK u j o))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5GenOpkB_eval true S F.K_on _ _ _ mkSt.mst u j o rfl rfl
        (Nat.le_trans hInv.m5_inv.lists.opkEntries_le (by omega))) kA kS hK
  · intro u i bu m0 m1 ht; subst ht
    have hOn : authSimPred S 0 (.sendOPK u i bu m0 m1) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.sendOPK u i bu m0 m1) hroom
    have hBump0 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [mkSendArm_send]
    erw [eval_bind_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (congrArg (· >>= _) (liftM5Comp1_eval_tlPrfMk _ _ _)).trans ?_
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod mkSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
              (.cons sA (.cons qAtom .nil)))) =
        (mkSendStToVal secb idx mkSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (projVal_bundleV bu) rfl))
    erw [hProj]
    rw [mkSendLegSendC_eval_opk S F.K_on F.K_ro secb idx mkSt u i bu m0 m1
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega))]
    refine (bind_map_left _ _ _).trans ((bind_map_left _ _ _).trans ?_)
    refine bind_congr_of_forall_mem_support_mk _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        pS.2.slotOfSid.length ≤ mkSt.slotOfSid.length + 1 ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfMkSendStepChal at hpS; dsimp only at hpS
      split_ifs at hpS
      · rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Nat.le_succ _, Or.inl rfl, Or.inl rfl⟩
      · rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
            Nat.le_succ _, Or.inl rfl, Or.inl rfl⟩
        | some p =>
          obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep true false (.sendOPK u i) u bu m0 m1
            mkSt.mst (mem_support_embedPrim hp?)
          rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨ckPair, _, hres⟩
          exact finishPreparedSendMkChal_bounded idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
            hInv.m5_inv.lists hRoS hRtS hres
    obtain ⟨hLists', hSlots', hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncMkSendShadowRespC_eval_pure F.K_cap secb idx mkSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy mkSendStTy) (Prod.map authRespToVal (mkSendStToVal secb idx) pS))
        (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
          (.cons sA (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    refine (congrArg (· >>= kA) hSync).trans ((pure_bind _ _).trans ?_)
    refine hK _ pS (rdec_embed_authResp S (.sendOPK u i bu m0 m1) pS.1)
      ⟨rfl, hC', by rw [hBump0]; exact Nat.le_trans hSlots' (Nat.succ_le_succ hInv.slots_le), ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  · intro u i bu m0 m1 ht; subst ht
    have hOn : authSimPred S 0 (.sendNoOPK u i bu m0 m1) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.sendNoOPK u i bu m0 m1) hroom
    have hBump0 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [mkSendArm_send]
    erw [eval_bind_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (congrArg (· >>= _) (liftM5Comp1_eval_tlPrfMk _ _ _)).trans ?_
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod mkSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
              (.cons sA (.cons qAtom .nil)))) =
        (mkSendStToVal secb idx mkSt, (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (projVal_bundleV bu) rfl))
    erw [hProj]
    rw [mkSendLegSendC_eval_noOpk S F.K_on F.K_ro secb idx mkSt u i bu m0 m1
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega))]
    refine (bind_map_left _ _ _).trans ((bind_map_left _ _ _).trans ?_)
    refine bind_congr_of_forall_mem_support_mk _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        pS.2.slotOfSid.length ≤ mkSt.slotOfSid.length + 1 ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfMkSendStepChal at hpS; dsimp only at hpS
      split_ifs at hpS
      · rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          Nat.le_succ _, Or.inl rfl, Or.inl rfl⟩
      · rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
            Nat.le_succ _, Or.inl rfl, Or.inl rfl⟩
        | some p =>
          obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep true false (.sendNoOPK u i) u bu m0 m1
            mkSt.mst (mem_support_embedPrim hp?)
          rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨ckPair, _, hres⟩
          exact finishPreparedSendMkChal_bounded idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
            hInv.m5_inv.lists hRoS hRtS hres
    obtain ⟨hLists', hSlots', hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncMkSendShadowRespC_eval_pure F.K_cap secb idx mkSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy mkSendStTy) (Prod.map authRespToVal (mkSendStToVal secb idx) pS))
        (.cons (t := authSendQAtomicTy) (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
          (.cons sA (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    refine (congrArg (· >>= kA) hSync).trans ((pure_bind _ _).trans ?_)
    refine hK _ pS (rdec_embed_authResp S (.sendNoOPK u i bu m0 m1) pS.1)
      ⟨rfl, hC', by rw [hBump0]; exact Nat.le_trans hSlots' (Nat.succ_le_succ hInv.slots_le), ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  · intro k j o msg ht; subst ht
    have hOn : authSimPred S 0 (.recvOPK k j o msg) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.recvOPK k j o msg) hroom
    have hBump0 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.recvOPK k j o msg) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [mkSendArm_recv]
    erw [eval_bind_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (congrArg (· >>= _) (liftM5Comp1_eval_tlPrfMk _ _ _)).trans ?_
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod mkSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
              (.cons sA (.cons qAtom .nil)))) =
        (mkSendStToVal secb idx mkSt, (k.val, (j.val, (o.val, preKeyMsgToVal msg)))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (projVal_preKeyMsgV msg)))
    erw [hProj]
    rw [mkSendLegRecvC_eval_opk S F.K_on F.K_ro secb idx mkSt k j o msg
      (Nat.le_trans hInv.slots_le (by omega))
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega))]
    refine (bind_map_left _ _ _).trans ((bind_map_left _ _ _).trans ?_)
    refine bind_congr_of_forall_mem_support_mk _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        pS.2.slotOfSid = mkSt.slotOfSid ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfMkSendStepChal at hpS; dsimp only at hpS
      rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          rfl, Or.inl rfl, Or.inl rfl⟩
      | some p =>
        obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
          prepareAuthM5RecvOPKPrim_props true k j o msg mkSt.mst (mem_support_embedPrim hp?)
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
        rcases hpS with ⟨sr, hsr, r, hr, rfl⟩
        obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ :=
          evalAuthM5RecvScheduleMkChal_bounded idx mkSt p hBase hInv.m5_inv.lists hsr
        rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩
        obtain ⟨hL', hRo', hRt'⟩ := authM5RecvTag_finishPrim_bounded_ut true mkSt.mst p.tag res? rc' rrc' irc' mkc'
          hInv.m5_inv.lists hUt (hTagHst ▸ hBase)
          (by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hInv.m5_inv.lists.recvKemRecs_le)
          (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hInv.m5_inv.lists.initKemRecs_le)
          (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hInv.m5_inv.lists.idealSessions_le)
          hRoS hRtS hIrc' hMkc' (mem_support_embedPrim hr)
        exact ⟨hL', rfl, hRo', hRt'⟩
    obtain ⟨hLists', hSlEq, hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncMkSendShadowRespC_eval_pure F.K_cap secb idx mkSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy mkSendStTy) (Prod.map authRespToVal (mkSendStToVal secb idx) pS))
        (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
          (.cons sA (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    refine (congrArg (· >>= kA) hSync).trans ((pure_bind _ _).trans ?_)
    refine hK _ pS (rdec_embed_authResp S (.recvOPK k j o msg) pS.1)
      ⟨rfl, hC', by rw [hBump0, hSlEq]; exact Nat.le_succ_of_le hInv.slots_le, ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  · intro k j l msg ht; subst ht
    have hOn : authSimPred S 0 (.recvNoOPK k j l msg) := trivial
    have hBnd := hInv.counter.online_step_bounds hOn hroom
    have hC' := hInv.counter.bump (.recvNoOPK k j l msg) hroom
    have hBump0 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 0 = c 0 + 1 := by
      simp [bumpPred_apply, hOn]
    have hBump1 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.recvNoOPK k j l msg) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [mkSendArm_recv]
    erw [eval_bind_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (congrArg (· >>= _) (liftM5Comp1_eval_tlPrfMk _ _ _)).trans ?_
    have hProj : ∀ qAtom : authQueryAtomicTy.denote,
        projVal (.prod mkSendStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
          ((Expr.pair (O := pqAtomicOps) (.fst .v1) .v0).eval
            (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
              (.cons sA (.cons qAtom .nil)))) =
        (mkSendStToVal secb idx mkSt, (k.val, (j.val, (l.val, preKeyMsgToVal msg)))) := fun qAtom => by
      rw [projVal_prod]
      refine Prod.ext ?_ ?_
      · simp only [Expr.v1, Expr.eval, Env.get, hInv.val_eq]
        exact projVal_embedVal _ _
      · simp only [Expr.v0, Expr.eval, Env.get]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (projVal_preKeyMsgV msg)))
    erw [hProj]
    rw [mkSendLegRecvC_eval_noOpk S F.K_on F.K_ro secb idx mkSt k j l msg
      (Nat.le_trans hInv.slots_le (by omega))
      (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega))]
    refine (bind_map_left _ _ _).trans ((bind_map_left _ _ _).trans ?_)
    refine bind_congr_of_forall_mem_support_mk _ fun pS hpS => ?_
    have hSup : AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.2.mst ∧
        pS.2.slotOfSid = mkSt.slotOfSid ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.roCache pS.2.mst.hyb.base.roCache ∧
        CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache pS.2.mst.hyb.base.rootRoCache := by
      unfold prfMkSendStepChal at hpS; dsimp only at hpS
      rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact ⟨hInv.m5_inv.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          rfl, Or.inl rfl, Or.inl rfl⟩
      | some p =>
        obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
          prepareAuthM5RecvNoOPKPrim_props true k j l msg mkSt.mst (mem_support_embedPrim hp?)
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
        rcases hpS with ⟨sr, hsr, r, hr, rfl⟩
        obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ :=
          evalAuthM5RecvScheduleMkChal_bounded idx mkSt p hBase hInv.m5_inv.lists hsr
        rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩
        obtain ⟨hL', hRo', hRt'⟩ := authM5RecvTag_finishPrim_bounded_ut true mkSt.mst p.tag res? rc' rrc' irc' mkc'
          hInv.m5_inv.lists hUt (hTagHst ▸ hBase)
          (by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hInv.m5_inv.lists.recvKemRecs_le)
          (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hInv.m5_inv.lists.initKemRecs_le)
          (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hInv.m5_inv.lists.idealSessions_le)
          hRoS hRtS hIrc' hMkc' (mem_support_embedPrim hr)
        exact ⟨hL', rfl, hRo', hRt'⟩
    obtain ⟨hLists', hSlEq, hRoS, hRtS⟩ := hSup
    have hRel0 : RoBothShadowRel F.K_cap (embedVal authM5StateTy (authM5StateToVal mkSt.mst)).1.1 sA.2 := by
      have h1 := hInv.m5_inv.ro_shadow; rw [hInv.m5_inv.val_eq] at h1; exact h1
    obtain ⟨avls', hSync, hM5'⟩ := syncMkSendShadowRespC_eval_pure F.K_cap secb idx mkSt sA.2
      pS.1 pS.2 .v0 (.snd .v2)
      (.cons (embedVal (.prod authRespTy mkSendStTy) (Prod.map authRespToVal (mkSendStToVal secb idx) pS))
        (.cons (t := authRecvQAtomicTy) (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
          (.cons sA (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil))))
      hRel0 rfl rfl hLists' hRoS hRtS (by omega) (by omega)
    refine (congrArg (· >>= kA) hSync).trans ((pure_bind _ _).trans ?_)
    refine hK _ pS (rdec_embed_authResp S (.recvNoOPK k j l msg) pS.1)
      ⟨rfl, hC', by rw [hBump0, hSlEq]; exact Nat.le_succ_of_le hInv.slots_le, ?_⟩
    rw [hBump0, hBump1, hBump2]
    exact ⟨rfl, hM5'.lists.mono (le_refl _) (by omega) (by omega), hM5'.ro_shadow⟩
  · intro sec ht; subst ht
    have hRo : authSimPred S 1 (.roQuery sec) := trivial
    have hBnd := hInv.counter.ro_step_bounds hRo hroom
    have hC' := hInv.counter.bump (.roQuery sec) hroom
    have hBump0 : bumpPred (authSimPred S) c (.roQuery sec) 0 = c 0 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
    have hBump1 : bumpPred (authSimPred S) c (.roQuery sec) 1 = c 1 + 1 := by
      simp [bumpPred_apply, hRo]
    have hBump2 : bumpPred (authSimPred S) c (.roQuery sec) 2 = c 2 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
    dsimp only [mkSendArm_roQuery]
    erw [eval_bind_ret_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (bind_congr_mk fun pA => pure_bind _ _).trans ?_
    have hSim := roM5ShadowArmC_sim_bind (I := pqChalIface msgKeyPrfOracle) (A := aiPrfMk) rfl
      (S := S) true F.K_cap (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
      mkSt.mst (sA.1.2.2.2.2, sA.2) sec rfl rfl hInv.m5_inv (by omega)
      (fun pA => kA (pA.1, (mkAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
        (.cons pA (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil))))))
      (fun pS => kS (pS.1, { mkSt with mst := pS.2 }))
      (fun pA pS hR hInvM => by
        refine hK _ (pS.1, { mkSt with mst := pS.2 }) hR ?_
        have hVal' : (mkAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
            (.cons pA (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))) =
            (embedVal mkSendStTy (mkSendStToVal secb idx { mkSt with mst := pS.2 }), pA.2.2) := by
          simp only [Expr.v0, Expr.v2, Expr.eval, Env.get,
            hInv.val_eq, hInvM.val_eq, embedVal_mkSendSt]
        refine ⟨by rw [hVal'], hC', by rw [hBump0]; exact hInv.slots_le, ?_⟩
        rw [hVal', hBump0, hBump1, hBump2]
        exact ⟨rfl, hInvM.lists.mono (le_refl _) (by omega) (le_refl _),
          by simpa only [embedVal_mkSendSt, hInvM.val_eq] using hInvM.ro_shadow⟩)
    dsimp only [F] at hSim
    refine hSim.trans ?_
    simp only [prfMkSendStepChal, stepAuthM5OtherPrim, pqChalIface_liftP_eq, fgEmbedPrim_eq,
      bind_assoc, pure_bind]
    cases mkSt.mst.hyb.base.hasWonAuth with
    | true =>
      simp only [Bool.and_self, ↓reduceIte, embedPrim]
      exact pure_bind _ _
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine (bind_assoc _ _ _).trans ((bind_congr_mk fun _ => pure_bind _ _).trans ?_)
      symm
      exact (congrArg (· >>= _) (embedPrim_bind _ _)).trans
        ((bind_assoc _ _ _).trans (bind_congr_mk fun _ => pure_bind _ _))
  · intro rk dh ht; subst ht
    have hRt : authSimPred S 2 (.roRootQuery rk dh) := trivial
    have hBnd := hInv.counter.roRoot_step_bounds hRt hroom
    have hC' := hInv.counter.bump (.roRootQuery rk dh) hroom
    have hBump0 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 = c 0 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
    have hBump1 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 1 = c 1 := by
      simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
    have hBump2 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 2 = c 2 + 1 := by
      simp [bumpPred_apply, hRt]
    dsimp only [mkSendArm_roRootQuery]
    erw [eval_bind_ret_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine (bind_congr_mk fun pA => pure_bind _ _).trans ?_
    have hSim := roRootM5ShadowArmC_sim_bind (I := pqChalIface msgKeyPrfOracle) (A := aiPrfMk) rfl
      (S := S) true F.K_cap (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
      mkSt.mst (sA.1.2.2.2.2, sA.2) rk dh rfl rfl hInv.m5_inv (by omega)
      (fun pA => kA (pA.1, (mkAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
        (.cons pA (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))))))
      (fun pS => kS (pS.1, { mkSt with mst := pS.2 }))
      (fun pA pS hR hInvM => by
        refine hK _ (pS.1, { mkSt with mst := pS.2 }) hR ?_
        have hVal' : (mkAtomRebuildShadowE (.fst .v2) (.snd .v0)).eval
            (.cons pA (.cons (t := .prod (PB 32) (PB 32)) (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) =
            (embedVal mkSendStTy (mkSendStToVal secb idx { mkSt with mst := pS.2 }), pA.2.2) := by
          simp only [Expr.v0, Expr.v2, Expr.eval, Env.get,
            hInv.val_eq, hInvM.val_eq, embedVal_mkSendSt]
        refine ⟨by rw [hVal'], hC', by rw [hBump0]; exact hInv.slots_le, ?_⟩
        rw [hVal', hBump0, hBump1, hBump2]
        exact ⟨rfl, hInvM.lists.mono (le_refl _) (le_refl _) (by omega),
          by simpa only [embedVal_mkSendSt, hInvM.val_eq] using hInvM.ro_shadow⟩)
    dsimp only [F] at hSim
    refine hSim.trans ?_
    simp only [prfMkSendStepChal, stepAuthM5OtherPrim, pqChalIface_liftP_eq, fgEmbedPrim_eq,
      bind_assoc, pure_bind]
    cases mkSt.mst.hyb.base.hasWonAuth with
    | true =>
      simp only [Bool.and_self, ↓reduceIte, embedPrim]
      exact pure_bind _ _
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine (bind_assoc _ _ _).trans ((bind_congr_mk fun _ => pure_bind _ _).trans ?_)
      symm
      exact (congrArg (· >>= _) (embedPrim_bind _ _)).trans
        ((bind_assoc _ _ _).trans (bind_congr_mk fun _ => pure_bind _ _))
  · intro ht; subst ht
    have hC' := hInv.counter.bump .revealDhSecrets hroom
    have hGe0 : c 0 ≤ bumpPred (authSimPred S) c .revealDhSecrets 0 := by
      simp [bumpPred_apply]
    have hGe1 : c 1 ≤ bumpPred (authSimPred S) c .revealDhSecrets 1 := by
      simp [bumpPred_apply]
    have hGe2 : c 2 ≤ bumpPred (authSimPred S) c .revealDhSecrets 2 := by
      simp [bumpPred_apply]
    have hStep : prfMkSendStepChal S idx .revealDhSecrets mkSt = pure (.noneResp, mkSt) := by
      simp [prfMkSendStepChal, stepAuthM5OtherPrim, embedPrim]
    dsimp only [Comp.eval, Expr.eval, Env.get, authCodec]
    refine (pure_bind _ _).trans ?_
    rw [hStep, pure_bind]
    exact hK _ (.noneResp, mkSt) rfl
      ⟨hInv.val_eq, hC', Nat.le_trans hInv.slots_le hGe0,
        hInv.m5_inv.mono hGe0 (by omega) (by omega)⟩
  · intro sk ht; subst ht
    have hOn : authSimPred S 0 (.registerKey sk) := trivial
    exact mkSendBaseArmC_sim (fun mst sk => m5RegisterB true mst sk)
      c sA mkSt (.registerKey sk) sk
      ((authCodec S).qenc (.registerKey sk))
      hInv hOn (fun _ h => by cases h) (fun _ _ h => by cases h) hroom
      (m5RegisterB_eval true S _ _ _ mkSt.mst sk rfl rfl) kA kS hK

/-- Exact evaluation equivalence of `prfMkSend1KeyKindProg` with `prfMkSendClampedAdv`. -/
theorem prfMkSend1KeyKind_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) () =
    (prfMkSendClampedAdv S b A).run := by
  let F := AuthKindFuels.ofBudget S b
  unfold CostedReduction.eval prfMkSend1KeyKindProg prfMkSendClampedAdv
  have hMapInit := mapComp_eval tlPrfMk (mkSendInitDslK S b.q_total)
    (by
      have h0 : ∀ g, tlPrfMk.unsupportedW g = 0 := tlPrfMk_unsupportedW_zero
      simp [mkSendInitDslK, bindV, sampleChal, Comp.queries])
    (.cons (t := .unit) () .nil)
  have hEnvEq : _root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedEnv
      (.cons (t := .unit) () .nil) = (.cons (t := .unit) () .nil) := rfl
  rw [hEnvEq] at hMapInit
  have hInitStep : (mkSendKindInitC S b).eval (.cons (t := .unit) () .nil) =
      (embedVal (.prod .unit mkSendStTy) <$> (mkSendInitDslK S b.q_total).eval (.cons (t := .unit) () .nil)) >>=
        fun x => pure (x.1, (x.2, emptyRoBothAvlE.eval (.nil : Env []))) := by
    unfold mkSendKindInitC
    change ((mapComp tlPrfMk (mkSendInitDslK S b.q_total)).eval (.cons (t := .unit) () .nil) >>=
      fun x => pure ((Expr.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)).eval
        (.cons x (.cons (t := .unit) () .nil)))) = _
    rw [hMapInit]
    refine bind_congr_mk fun x => ?_
    rfl
  rw [hInitStep]
  simp only [mkSendInitDslK, bindV, Comp.eval, sampleChal_eval, samplePrim_index_eval,
    samplePrim_bool_eval, fgEmbedPrim_eq, map_bind, bind_map_left, bind_assoc, pure_bind]
  refine (bind_assoc _ _ _).trans (bind_congr_mk fun idx =>
    (bind_assoc _ _ _).trans (bind_congr_mk fun secb => (pure_bind _ _).trans ?_))
  have hEmpty : (emptyAuthM5StateE (.var .zero)).eval
      (.cons secb (.cons idx (.cons (t := .unit) () .nil))) =
      authM5StateToVal (AuthM5State.empty S secb) := by
    simp [emptyAuthM5StateE, emptyAuthHybridStE, emptyAuthStE, ahsMk, stMk,
      AuthM5State.empty, _root_.SignalPqxdh.Security.AuthHybridState.empty,
      _root_.SignalPqxdh.AuthState.empty, authM5StateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateToVal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateToVal, Expr.eval]
  have hInitSt : (embedVal (.prod .unit mkSendStTy)
      ((Expr.pair .unit (mkStMk
        (v (.zero : Var [.bool, .nat, .unit] .bool))
        (v (.zero : Var [.nat, .unit] .nat))
        (.nat 0) .nil
        (emptyAuthM5StateE (v (.zero : Var [.bool, .nat, .unit] .bool))))).eval
          (.cons secb (.cons idx (.cons (t := .unit) () .nil))))).2 =
      embedVal mkSendStTy (mkSendStToVal secb idx (AuthM5MkState.empty S secb)) := by
    simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
      hEmpty, AuthM5MkState.empty, mkSendStToVal, slotOfSidToVal, List.map_nil, embedVal]
  have hInitInv : MkSendShadowInv S b secb idx 0
      (embedVal mkSendStTy (mkSendStToVal secb idx (AuthM5MkState.empty S secb)),
        emptyRoBothAvlE.eval (.nil : Env []))
      (AuthM5MkState.empty S secb) :=
    ⟨rfl, AuthCounterInv.zero b, Nat.zero_le _, AuthM5ShadowInv.empty S secb F.K_cap⟩
  have hFwdU : ∀ uq, pqPrfMkIface.fwdU uq =
      embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))) := fun uq => by
    simp only [embedPrim, embedUnif, liftComp, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rfl
  have hSim := simulateQ_handlerImpl_eq_runWithChalStepM5 (S := S) (b := b)
    (I := pqPrfMkIface) hFwdU
    (mkSendKindHandleC S F) (prfMkSendStepChal S idx)
    (MkSendShadowInv S b secb idx)
    (fun c sA mkSt t hc hroom hInv kA kS hK =>
      mkSendKindHandleC_sim S b secb idx c sA mkSt t hc hroom hInv kA kS hK)
    A.1.run 0 _ (AuthM5MkState.empty S secb)
    (fun _ => Nat.zero_le _)
    (fun j => by simpa using boundedAdv_isQueryBoundP_auth S b A j)
    hInitInv
    (fun pA => (mkSendKindFinishC S F).eval (.cons pA.2 (.cons pA.1 .nil)))
    (fun pS => embedPrim (finalizeAuthM5Prim S true secb pS.1 pS.2.mst))
    (fun c' b' sA' mkSt' _hc' hInv' => by
      unfold mkSendKindFinishC
      refine (liftM5PrimChal1_eval_tlPrfMk _ _ _).trans ?_
      have hArg : projVal (.prod authM5StateTy (.prod .bool .bool))
          ((Expr.pair (mkAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))).eval
            (.cons sA' (.cons (t := .bool) b' .nil))) =
          (authM5StateToVal mkSt'.mst, (b', secb)) := by
        rw [projVal_prod]
        refine Prod.ext ?_ ?_
        · simp only [Expr.v0, Expr.eval, Env.get, hInv'.val_eq, embedVal_mkSendSt]
          exact projVal_embedVal _ _
        · simp only [Expr.v0, Expr.v1, Expr.eval, Env.get, hInv'.val_eq, embedVal_mkSendSt]; rfl
      rw [hArg, finalizeAuthM5ClosedKC_eval true S F.K_on secb b' mkSt'.mst
        (hInv'.m5_inv.lists.mono (by
          have := hInv'.counter.on_le; dsimp only [F, AuthKindFuels.ofBudget]; omega)
          (le_refl _) (le_refl _))]
      simp [embedVal]; rfl)
  dsimp only [CostedReduction.impl]
  rw [hInitSt]
  exact hSim

/-- Semantic query-budget compliance for the kind-split `mkSend` reduction. -/
theorem prfMkSend1KeyKind_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ({ run := (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()
       q_prf := S.N_recv_tot + 1
       q_prim := primQueryBudget S b } : PrfMsgKeysAdv).Bounded := by
  have hOrig := prfMkSendReductionAuth1Key_bounded S b A
  constructor
  · change ((prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()).IsQueryBoundP
      (fun q => q.isRight = true) (S.N_recv_tot + 1)
    rw [prfMkSend1KeyKind_eval_eq]
    have hPerIdx := isQueryBoundP_of_bind_embedPrim_embedUnif
      (p := fun q => q.isRight = true) (fun _ => by simp)
      (sampleIndexRange S.N_send_tot) _ (S.N_recv_tot + 1) hOrig.1
    exact isQueryBoundP_bind_embedPrim_embedUnif_of_support
      (p := fun q => q.isRight = true) (fun _ => by simp)
      (sampleIndexRange (min b.q_total S.N_send_tot)) _ (S.N_recv_tot + 1)
      (fun idx hIdx => hPerIdx idx (mem_support_sampleIndexRange_of_min b.q_total S.N_send_tot idx hIdx))
  · change ((prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b)
    rw [prfMkSend1KeyKind_eval_eq]
    have hPerIdx := isQueryBoundP_of_bind_embedPrim_embedUnif
      (p := fun q => isPrimQuery q = true) (fun _ => by simp [isPrimQuery])
      (sampleIndexRange S.N_send_tot) _ (primQueryBudget S b) hOrig.2
    exact isQueryBoundP_bind_embedPrim_embedUnif_of_support
      (p := fun q => isPrimQuery q = true) (fun _ => by simp [isPrimQuery])
      (sampleIndexRange (min b.q_total S.N_send_tot)) _ (primQueryBudget S b)
      (fun idx hIdx => hPerIdx idx (mem_support_sampleIndexRange_of_min b.q_total S.N_send_tot idx hIdx))

private theorem prfMkSendStepChal_zero_right_and_inv (S : Setup) (idx : ℕ)
    (t : AuthQuery S) (mkSt : AuthM5MkState S)
    (hLt : mkSt.sendCount < idx)
    (hSlots : ∀ e ∈ mkSt.slotOfSid, e.2 < mkSt.sendCount) :
    (prfMkSendStepChal S idx t mkSt).IsQueryBoundP (fun q => q.isRight = true) 0 ∧
    ∀ r ∈ support (prfMkSendStepChal S idx t mkSt),
      r.2.sendCount ≤ mkSt.sendCount + 1 ∧
      ∀ e ∈ r.2.slotOfSid, e.2 < r.2.sendCount := by
  have hSendAux : ∀ (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes),
      (finishPreparedSendMkChal idx mkSt.sendCount p mkSeed ck1_1 mkSt).IsQueryBoundP
        (fun q => q.isRight = true) 0 ∧
      ∀ r ∈ support (finishPreparedSendMkChal idx mkSt.sendCount p mkSeed ck1_1 mkSt),
        r.2.sendCount = mkSt.sendCount + 1 ∧ ∀ e ∈ r.2.slotOfSid, e.2 < r.2.sendCount := by
    intro p mkSeed ck1_1
    constructor
    · unfold finishPreparedSendMkChal
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun sp? _ => ?_
      cases sp? with
      | none => exact OracleComp.isQueryBoundP_pure _ _ 0
      | some sp =>
        refine isQueryBoundP_bind_zero ?_ fun mk _ => ?_
        · unfold sampleMkSendChal
          cases p.isIdealSend with
          | false => exact isQueryBoundP_embedPrim_zero_right _
          | true =>
            simp only [↓reduceIte, hLt]
            exact isQueryBoundP_embedPrim_zero_right _
        · exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
            fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0
    · intro r hr
      unfold finishPreparedSendMkChal at hr; dsimp only at hr
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨rfl, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
      | some sp =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        refine ⟨rfl, fun e he => ?_⟩
        cases hId : p.isIdealSend with
        | false =>
          simp only [hId, Bool.false_eq_true, ↓reduceIte] at he
          exact Nat.lt_succ_of_lt (hSlots e he)
        | true =>
          simp only [hId, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hSlots e he)
  have hSched0 : ∀ (p : PreparedAuthM5Recv S),
      (evalAuthM5RecvScheduleMkChal idx mkSt p).IsQueryBoundP (fun q => q.isRight = true) 0 := by
    intro p
    unfold evalAuthM5RecvScheduleMkChal
    cases p.matchedSess? with
    | none => exact isQueryBoundP_embedPrim_zero_right _
    | some s =>
      cases p.sameEph with
      | false => exact isQueryBoundP_embedPrim_zero_right _
      | true =>
        simp only [↓reduceIte]
        unfold evalTypeARecvMkChal
        refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun sp? _ => ?_
        cases sp? with
        | none => exact OracleComp.isQueryBoundP_pure _ _ 0
        | some sp =>
          refine isQueryBoundP_bind_zero ?_ fun _ _ => ?_
          · unfold evalTypeAMkChal lookupMkSlot
            cases hF : mkSt.slotOfSid.find? (fun e => e.1 == s.sid) with
            | none =>
              exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
                fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0
            | some e =>
              have heMem : e ∈ mkSt.slotOfSid := List.mem_of_find?_eq_some hF
              have heLt : e.2 < idx := lt_trans (hSlots e heMem) hLt
              simp only [Option.map, heLt, ↓reduceIte]
              split_ifs
              · exact OracleComp.isQueryBoundP_pure _ _ 0
              · exact isQueryBoundP_embedPrim_zero_right _
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun pt? _ => ?_
            cases pt? <;> exact OracleComp.isQueryBoundP_pure _ _ 0
  cases t with
  | sendOPK u i bu m0 m1 =>
    unfold prfMkSendStepChal; dsimp only
    constructor
    · split_ifs
      · exact OracleComp.isQueryBoundP_pure _ _ 0
      · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun p? _ => ?_
        cases p? with
        | none => exact OracleComp.isQueryBoundP_pure _ _ 0
        | some p =>
          exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
            fun ckP _ => (hSendAux p ckP.1 ckP.2).1
    · intro r hr
      split_ifs at hr
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨le_refl _, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
      · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨le_refl _, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
        | some p =>
          rw [mem_support_bind_iff] at hr; rcases hr with ⟨ckP, _, hr⟩
          obtain ⟨hEq, hSl⟩ := (hSendAux p ckP.1 ckP.2).2 r hr
          exact ⟨le_of_eq hEq, hSl⟩
  | sendNoOPK u i bu m0 m1 =>
    unfold prfMkSendStepChal; dsimp only
    constructor
    · split_ifs
      · exact OracleComp.isQueryBoundP_pure _ _ 0
      · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun p? _ => ?_
        cases p? with
        | none => exact OracleComp.isQueryBoundP_pure _ _ 0
        | some p =>
          exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
            fun ckP _ => (hSendAux p ckP.1 ckP.2).1
    · intro r hr
      split_ifs at hr
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨le_refl _, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
      · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
        cases p? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨le_refl _, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
        | some p =>
          rw [mem_support_bind_iff] at hr; rcases hr with ⟨ckP, _, hr⟩
          obtain ⟨hEq, hSl⟩ := (hSendAux p ckP.1 ckP.2).2 r hr
          exact ⟨le_of_eq hEq, hSl⟩
  | recvOPK k j o msg =>
    unfold prfMkSendStepChal; dsimp only
    constructor
    · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun p? _ => ?_
      cases p? with
      | none => exact OracleComp.isQueryBoundP_pure _ _ 0
      | some p =>
        refine isQueryBoundP_bind_zero (hSched0 p) fun sr _ => ?_
        exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
          fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0
    · intro r hr
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨Nat.le_succ _, hSlots⟩
      | some _ =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        exact ⟨Nat.le_succ _, hSlots⟩
  | recvNoOPK k j l msg =>
    unfold prfMkSendStepChal; dsimp only
    constructor
    · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun p? _ => ?_
      cases p? with
      | none => exact OracleComp.isQueryBoundP_pure _ _ 0
      | some p =>
        refine isQueryBoundP_bind_zero (hSched0 p) fun sr _ => ?_
        exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
          fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0
    · intro r hr
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
      cases p? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨Nat.le_succ _, hSlots⟩
      | some _ =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        exact ⟨Nat.le_succ _, hSlots⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold prfMkSendStepChal; dsimp only
    constructor
    · exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _)
        fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0
    · intro r hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩
      exact ⟨Nat.le_succ _, hSlots⟩

private theorem runWithChalStepM5_mkSend_zero_right (S : Setup) (idx : ℕ) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (rem : ℕ) (mkSt : AuthM5MkState S),
      oa.IsQueryBoundP (fun q => _root_.SignalPqxdh.isGameQuery q = true) rem →
      mkSt.sendCount + rem ≤ idx →
      (∀ e ∈ mkSt.slotOfSid, e.2 < mkSt.sendCount) →
      (runWithChalStepM5 (prfMkSendStepChal S idx) oa mkSt >>= fun res =>
        embedPrim (finalizeAuthM5Prim S true secb res.1 res.2.mst)).IsQueryBoundP
        (fun q => q.isRight = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ mkSt _ _ _
    rw [runWithChalStepM5_pure, pure_bind]
    exact isQueryBoundP_embedPrim_zero_right _
  | query_bind q k ih =>
    intro rem mkSt hRem hLe hSlots
    rw [isQueryBoundP_query_bind_iff] at hRem
    rcases q with uq | t
    · rw [runWithChalStepM5_query_bind_inl, bind_assoc]
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right _) fun u _ => ?_
      have hNext := hRem.2 u
      simp only [_root_.SignalPqxdh.isGameQuery, Bool.false_eq_true, ↓reduceIte] at hNext
      exact ih u rem mkSt hNext hLe hSlots
    · have hPos : 0 < rem := hRem.1.resolve_left (by simp [_root_.SignalPqxdh.isGameQuery])
      obtain ⟨hStep0, hStepInv⟩ := prfMkSendStepChal_zero_right_and_inv S idx t mkSt (by omega) hSlots
      rw [runWithChalStepM5_query_bind_inr, bind_assoc]
      refine isQueryBoundP_bind_zero hStep0 fun r hr => ?_
      obtain ⟨hSc, hSl'⟩ := hStepInv r hr
      have hNext := hRem.2 r.1
      simp only [_root_.SignalPqxdh.isGameQuery, ↓reduceIte] at hNext
      exact ih r.1 (rem - 1) r.2 hNext (by omega) hSl'

/-- Clamping transfer for the send-side `PrfMsgKeys` reduction (`sampleIndexRange S.N_send_tot`
    advantage is bounded by `sampleIndexRange (min b.q_total S.N_send_tot)`). -/
theorem prfMkSend1KeyKind_le (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b) :
    PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤
    PrfMsgKeys P
      { run := (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } := by
  have hAdvEq :
      ({ run := (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()
         q_prf := S.N_recv_tot + 1
         q_prim := primQueryBudget S b } : PrfMsgKeysAdv) = prfMkSendClampedAdv S b A := by
    unfold prfMkSendClampedAdv
    congr 1
    exact prfMkSend1KeyKind_eval_eq S b A
  rw [hAdvEq]
  let body : ℕ → OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool := fun idx => do
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (b', finalSt) ← runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)
    embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst)
  let mkImpl : Bool → Bytes →
      QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
    fun bit mkSeed (.derive salt) => do
      if bit then
        return P.deriveMsgKeys mkSeed (some salt.toList)
      else
        let cache ← get
        match cache.find? (fun (s, _) => s == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out
  let E_bit : Bool → ℕ → ProbComp Bool := fun bit idx => do
    let mkSeed ← _root_.SignalPqxdh.sampleBytes32
    let (b', _) ← (simulateQ ((primBaseImpl P).liftTarget
      (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + mkImpl bit mkSeed) (body idx)).run []
    return b'
  have hDistEq : ∀ (N : ℕ) (adv : PrfMsgKeysAdv),
      adv.run = embedPrim (embedUnif (sampleIndexRange N)) >>= body →
      𝒟[prfMsgKeysExp P adv] =
        𝒟[do let bit ← $ᵗ Bool; let idx ← sampleIndexRange N
             let b' ← (if bit then E_bit true idx else E_bit false idx); return (b' == bit)] := by
    intro N adv hRun
    unfold prfMsgKeysExp
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
    intro bit _
    have hSwap :
        𝒟[do
            let mkSeed ← _root_.SignalPqxdh.sampleBytes32
            let p ← (simulateQ ((primBaseImpl P).liftTarget
              (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + mkImpl bit mkSeed) adv.run).run []
            return (p.1 == bit)] =
        𝒟[do
            let idx ← sampleIndexRange N
            let b' ← (if bit then E_bit true idx else E_bit false idx)
            return (b' == bit)] := by
      have hSim : ∀ mkSeed,
          (simulateQ ((primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + mkImpl bit mkSeed) adv.run).run [] =
            sampleIndexRange N >>= fun idx =>
              (simulateQ ((primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + mkImpl bit mkSeed) (body idx)).run [] := by
        intro mkSeed
        rw [hRun]
        exact simulateQ_bind_embedPrim_embedUnif P (mkImpl bit mkSeed) (sampleIndexRange N) body []
      simp only [hSim, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap _root_.SignalPqxdh.sampleBytes32 (sampleIndexRange N)]
      cases bit <;> simp [E_bit]
    exact hSwap
  have hZero : ∀ idx ≥ b.q_total, 𝒟[E_bit true idx] {true} = 𝒟[E_bit false idx] {true} := by
    intro idx hIdx
    have h0 : (body idx).IsQueryBoundP (fun q => q.isRight = true) 0 :=
      isQueryBoundP_bind_embedPrim_embedUnif_of_support
        (p := fun q => q.isRight = true) (fun _ => by simp) ($ᵗ Bool) _ 0
        (fun secb _ => runWithChalStepM5_mkSend_zero_right S idx secb A.1.run b.q_total
          (AuthM5MkState.empty S secb) A.2.2.2.2.2.1 (by simpa [AuthM5MkState.empty] using hIdx)
          (fun _ h => by simp [AuthM5MkState.empty] at h))
    have hEq : E_bit true idx = E_bit false idx := by
      dsimp only [E_bit]
      refine bind_congr fun mkSeed => ?_
      rw [simulateQ_eq_of_isQueryBoundP_right_zero P (mkImpl true mkSeed) (mkImpl false mkSeed)
        (body idx) h0 []]
    rw [hEq]
  unfold PrfMsgKeys
  rw [hDistEq S.N_send_tot (prfMkSendReductionAuth1Key S b A) rfl,
    hDistEq (min b.q_total S.N_send_tot) (prfMkSendClampedAdv S b A) rfl]
  exact boolBias_sampleIndexRange_le_min b.q_total S.N_send_tot (E_bit true) (E_bit false) hZero

end MkSendSim

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendSim
