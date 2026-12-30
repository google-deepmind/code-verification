/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim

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

open scoped BigOperators ENNReal
open MeasureTheory (Measure)
open OracleComp (bind_congr_of_forall_mem_support evalDist_bind_bind_swap
  evalDist_bind_congr_of_support evalDist_bind_const isQueryBoundP_bind isQueryBoundP_pure
  isQueryBoundP_query_bind_iff liftComp liftComp_bind liftComp_query)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred bumpPred_apply
  mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk
  comp_queries_zero_of_zero embedEnv embedTy embedVal mapComp_eval projVal projVal_embedVal
  tlAuthPrim tlPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy dispatchAuthQ emptyRoBothAvlE
  roBothAvlTy syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  AuthCounterInv CacheStepAtMostOne atomRoCache atomRootRoCache authSimBounds authSimPred
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateToVal authM5StateTy emptyAuthM5StateE
  finalizeAuthM5ClosedKC liftM5Comp1 liftM5PrimChal1 m5Base m5CorruptB m5GenOpkB m5GenSpkB
  m5Hyb m5InitPrin1KeyB m5MkSaltCacheToVal m5RecvSchedResToVal m5RegisterB m5RoCacheE
  m5RootRoCacheE pmrMatched? pmrMsg pmsBundle pmsCk1_0 pmsDrKey pmsEphAPk pmsFlags pmsIsIdeal
  pmsKeys7 pmsMsgPlain pmsRkCk pmsSpqrCoins pmsUEntry prepareAuthM5RecvKC preparedM5RecvToVal
  preparedM5SendToVal roM5ShadowArmC roRootM5ShadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  AuthM5ListsBounded AuthM5ShadowInv authM5ListsBounded_withCaches_step
  authM5Recv_finish_bounded_of_prep boundedAdv_isQueryBoundP_auth embedVal_authM5_roCache
  embedVal_authM5_rootRoCache evalAuthM5RecvScheduleG3_7Prim_bounded evalMkSaltCacheKC_eval
  evalMkSaltCache_length_le evalRecvScheduleG3_7KC_eval finalizeAuthM5ClosedKC_eval
  finishAuthM5RecvKC_eval finishAuthM5SendNoPE_eval finishAuthM5SendNoP_step_bounded
  liftM5Comp1_eval m5CorruptB_eval m5GenOpkB_eval m5GenSpkB_eval m5InitPrin1KeyB_eval
  m5PersistPreparedSendE_eval m5RegisterB_eval
  prepareAuthM5RecvKC_eval_noOpk prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvNoOPKPrim_props
  prepareAuthM5RecvOPKPrim_props prepareAuthM5SendKC_eval prepareAuthM5SendPrim_cacheStep
  rdec_embed_authResp roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind
  simulateQ_handlerImpl_eq_runM5 stepAuthM5OtherPrim_online_bounded_eq
  syncM5ShadowRespC_eval_pure syncWrappedM5ShadowRespC_eval_pure)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckAtomMstE ckSendArm_recv ckSendArm_roQuery ckSendArm_roRootQuery ckSendArm_send ckSendBaseArmC
  ckSendInitDslK ckSendKindFinishC ckSendKindHandleC ckSendKindInitC ckSendLegRecvC ckSendLegSendC
  ckSendStToVal ckStChal ckStCount ckStIdx ckStMk ckStMst ckStSecb evalRecvScheduleMkChalKC
  evalTypeAMkChalKC evalTypeARecvMkChalKC finishPreparedSendCkKC finishPreparedSendMkChalKC
  mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery mkSendArm_send mkSendBaseArmC
  mkSendInitDslK mkSendKindFinishC mkSendKindHandleC mkSendKindInitC mkSendLegRecvC mkSendLegSendC
  mkSendStToVal mkStCount mkStIdx mkStMk mkStMst mkStSecb mkStSlots prfCkSend1KeyKindProg
  prfMkSend1KeyKindProg sampleCkG3_7KC sampleCkSendKC sampleMkSendChalKC slotOfSidToVal slotOfSidTy
  syncCkSendShadowRespC syncMkSendShadowRespC)
open _root_.Proofs.SignalPqxdh.Security (AuthM5CkState AuthM5MkState AuthM5RecvScheduleRes
  AuthM5State PreparedAuthM5Recv PreparedAuthM5Send evalAuthM5RecvScheduleG3_7Prim
  evalAuthM5RecvScheduleMkChal evalDist_bool_coin_eq_abs_sub evalDist_sampleIndexRange_bind_true
  evalTypeAMkChal evalTypeARecvMkChal finalizeAuthM5Prim finishPreparedSendCkPrim
  finishPreparedSendMkChal lookupMkSlot mkChalQ prepareAuthM5RecvNoOPKPrim prepareAuthM5RecvOPKPrim
  prepareAuthM5SendPrim prfCkSendReductionAuth1Key prfCkSendReductionAuth1Key_bounded
  prfCkSendStepPrim prfMkSendReductionAuth1Key prfMkSendReductionAuth1Key_bounded prfMkSendStepChal
  runWithChalStepM5 runWithChalStepM5_pure runWithChalStepM5_query_bind_inl
  runWithChalStepM5_query_bind_inr runWithPrimStepM5 runWithPrimStepM5_pure
  runWithPrimStepM5_query_bind_inl runWithPrimStepM5_query_bind_inr sampleCkG3_7Prim
  sampleCkSendPrim sampleMkSendChal stepAuthM5OtherPrim)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var handlerImpl pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse AuthState BoundedAdv Bytes
  MessageKeys PreKeyBundleInput PreKeyMsg PrfChainKey PrfCkAdv PrfMsgKeys PrfMsgKeysAdv
  PrimBaseSpec Primitives QueryBudget Setup authSpec effectiveHkdfSaltBytes firstMsgAD
  isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery isGameQuery isPrimQuery isPrimQuery₀ prfCkExp
  prfMsgKeysExp prfMsgKeysSpec primBaseImpl sampleBytes32 sampleMessageKeys80)
open _root_.SignalPqxdh.Costed (authCodec authQenc pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B authRenc bundleV drKeyV msgKeyPrfOracle pqChalIface
  pqPrimIface pqSig pqxdhOps preKeyMsgV saltKeyEnc)
open _root_.SignalPqxdh.Security (AuthHybridState IdealAuthSession embedPrim embedUnif
  primQueryBudget sameSaltKey)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Env.get_succ Env.get_zero Ext Ext.refl_wk
  Ext.step_wk PT aNone ahsBase ahsMk asRoCache asRootRoCache authHybridStateToVal authRespToVal
  authRespTy authStateToVal bindV caseOptV drKeyToVal eFind embedPrim_map emptyAuthHybridStE
  emptyAuthStE evalPrimOp evalPrimQ eval_letC eval_liftPrimComp firstMsgADE_eval iasCk1_1 iasDrKey
  iasMkSeed iasMsgKeys iasRk1 iasSid iasSpqrSalt? idealAuthSessionToVal idealAuthSessionTy isSomeE
  isSomeE_eval letV liftPrimComp msgKeysToVal natEq_eval natLt_expr_eval peIkAPk pkbIkB pkbOpkB?
  pkmAeadCt pkmPqRatchetMsg pqChalIface_liftP_eq preKeyBundleToVal preKeyBundleTy preKeyMsgToVal
  preKeyMsgTy principalEntryToVal queryDeriveMk queryPrim_eval recvQTy saltBytesE_eval
  sameSaltKeyE_eval sampleChal_eval samplePrim_bool_eval samplePrim_bytes32_eval
  samplePrim_index_eval samplePrim_msgKeys80_eval sendQTy sessionIdToVal sidEq
  sidEq_eval stMk v valToMsgKeys_msgKeysToVal)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)

/-! ## Section 0: Shared Clamping, Query-Bound, and Wrapped-M5 Coupling Helpers -/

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
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le K) hNK
    let f : ℕ → Bool → ProbComp Bool := fun M b =>
      sampleIndexRange M >>= fun idx => if b then E_real idx else E_rand idx
    rw [Nat.min_eq_left (le_of_lt hNK),
      ← ENNReal.toReal_le_toReal (Measure.boolBias_ne_top _) (Measure.boolBias_ne_top _)]
    have hEq (M : ℕ) :
        (($ᵗ Bool) >>= fun b => sampleIndexRange M >>= fun idx =>
          (if b then E_real idx else E_rand idx) >>= fun b' => pure (b' == b)) =
        (($ᵗ Bool) >>= fun b => f M b >>= fun b' => pure (b' == b)) := by
      simp only [f, bind_assoc]
    rw [hEq N, hEq K, evalDist_bool_coin_eq_abs_sub (f N), evalDist_bool_coin_eq_abs_sub (f K)]
    simp only [f, ↓reduceIte, Bool.false_eq_true]
    rw [evalDist_sampleIndexRange_bind_true N hNPos E_real,
      evalDist_sampleIndexRange_bind_true N hNPos E_rand]
    by_cases hK0 : K = 0
    · subst hK0
      rw [Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hZero i (Nat.zero_le i)),
        sub_self, abs_zero]
      exact abs_nonneg _
    · have hKPos : 0 < K := Nat.pos_of_ne_zero hK0
      rw [evalDist_sampleIndexRange_bind_true K hKPos E_real,
        evalDist_sampleIndexRange_bind_true K hKPos E_rand,
        ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_subset (Finset.range_mono (le_of_lt hNK)) (fun i _ hi => by
          rw [hZero i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)), sub_self]),
        abs_div, abs_div, abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr hNPos),
        abs_of_pos (a := (K : ℝ)) (Nat.cast_pos.mpr hKPos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (Nat.cast_pos.mpr hKPos) (Nat.cast_le.mpr (le_of_lt hNK))

section QueryBoundHelpers

variable {Chal : Type} {CSpec : OracleSpec.{0, 0} Chal} {ι : Type} {T : OracleSpec ι}

private theorem embedUnif_query_bind {α : Type}
    (uq : unifSpec.Domain) (k : unifSpec.Range uq → ProbComp α) :
    embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq) >>= k) =
      liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl uq)) >>= fun u => embedUnif (k u) := by
  simp only [embedUnif, liftComp_bind, liftComp_query]
  rfl

private theorem mem_support_embedPrim {α : Type} {m : OracleComp PrimBaseSpec α} {x : α}
    (h : x ∈ support (embedPrim (spec := CSpec) m)) : x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => simpa [embedPrim] using h
  | query_bind q k ih =>
    change x ∈ support (liftM (OracleSpec.query (spec := PrimBaseSpec + CSpec) (.inl q)) >>=
      fun u => embedPrim (spec := CSpec) (k u)) at h
    rw [mem_support_bind_iff] at h ⊢
    rcases h with ⟨u, _, hu⟩
    exact ⟨u, by simp, ih u hu⟩

private theorem fgEmbedPrim_eq {α : Type} (m : OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := CSpec) m =
      embedPrim (spec := CSpec) m := rfl

private theorem simulateQ_bind_embedPrim_embedUnif {CSt α β : Type}
    (P : Primitives) (impl : QueryImpl CSpec (StateT CSt ProbComp))
    (m : ProbComp α) (f : α → OracleComp (PrimBaseSpec + CSpec) β) (st : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl)
      (embedPrim (embedUnif m) >>= f)).run st =
    (m >>= fun a =>
      (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl) (f a)).run st) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [embedPrim, embedUnif]
  | query_bind uq k ih =>
    rw [embedUnif_query_bind]
    change (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + impl)
      ((liftM (OracleSpec.query (spec := PrimBaseSpec + CSpec) (.inl (.inl uq))) >>=
        fun u => embedPrim (embedUnif (k u))) >>= f)).run st = _
    rw [bind_assoc, simulateQ_query_bind]
    simp only [QueryImpl.add_apply, OracleQuery.input_query, OracleQuery.cont_query,
      QueryImpl.liftTarget_apply, StateT.run_bind, primBaseImpl]
    change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u => pure (u, st)) >>= _ = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr ih

private theorem isQueryBoundP_bind_unifLift {α β : Type}
    (lift : ∀ {γ}, ProbComp γ → OracleComp T γ) (hPure : ∀ {γ} (a : γ), lift (pure a) = pure a)
    {p : T.Domain → Prop} [DecidablePred p] {n : ℕ}
    (hQuery : ∀ uq (k : unifSpec.Range uq → ProbComp α) (f : α → OracleComp T β),
      (lift (liftM (OracleSpec.query (spec := unifSpec) uq) >>= k) >>= f).IsQueryBoundP p n ↔
        ∀ u, (lift (k u) >>= f).IsQueryBoundP p n)
    (m : ProbComp α) (f : α → OracleComp T β) :
    (lift m >>= f).IsQueryBoundP p n ↔ ∀ x ∈ support m, (f x).IsQueryBoundP p n := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [hPure]
  | query_bind uq k ih =>
    rw [hQuery]
    exact ⟨fun h x hx => by
        rcases (mem_support_bind_iff _ _ _).mp hx with ⟨u, _, hu⟩
        exact (ih u).mp (h u) x hu,
      fun hf u => (ih u).mpr fun x hx => hf x ((mem_support_bind_iff _ _ _).mpr ⟨u, by simp, hx⟩)⟩

private theorem isQueryBoundP_unifLift_clamp {β : Type}
    {lift : ∀ {γ}, ProbComp γ → OracleComp T γ} {p : T.Domain → Prop} [DecidablePred p] {n : ℕ}
    (hIff : ∀ (m : ProbComp ℕ) (f : ℕ → OracleComp T β),
      (lift m >>= f).IsQueryBoundP p n ↔ ∀ x ∈ support m, (f x).IsQueryBoundP p n)
    (K N : ℕ) (f : ℕ → OracleComp T β) (h : (lift (sampleIndexRange N) >>= f).IsQueryBoundP p n) :
    (lift (sampleIndexRange (min K N)) >>= f).IsQueryBoundP p n := by
  refine (hIff _ f).mpr fun idx hIdx => (hIff _ f).mp h idx ?_
  cases N with
  | zero => simpa using hIdx
  | succ n' =>
    simp only [sampleIndexRange, Nat.succ_pos, ↓reduceDIte, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hIdx ⊢
    cases K with
    | zero =>
      simp only [Nat.zero_min, lt_self_iff_false, ↓reduceDIte, support_pure,
        Set.mem_singleton_iff] at hIdx
      exact ⟨⟨0, Nat.succ_pos _⟩, by simp, hIdx⟩
    | succ k' =>
      simp only [lt_min (Nat.succ_pos _) (Nat.succ_pos _), ↓reduceDIte,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hIdx
      rcases hIdx with ⟨i, _, rfl⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩, by simp, rfl⟩

private theorem isQueryBoundP_bind_embedPrim_embedUnif_iff {α β : Type}
    {p : (PrimBaseSpec + CSpec).Domain → Prop} [DecidablePred p]
    (hp : ∀ uq, ¬ p (.inl (.inl uq)))
    (m : ProbComp α) (f : α → OracleComp (PrimBaseSpec + CSpec) β) (n : ℕ) :
    (embedPrim (embedUnif m) >>= f).IsQueryBoundP p n ↔ ∀ x ∈ support m, (f x).IsQueryBoundP p n :=
  isQueryBoundP_bind_unifLift (fun x => embedPrim (embedUnif x)) (fun _ => rfl)
    (fun uq k g => by
      rw [embedUnif_query_bind]
      change ((liftM (OracleSpec.query (spec := PrimBaseSpec + CSpec) (.inl (.inl uq))) >>=
        fun u => embedPrim (embedUnif (k u))) >>= g).IsQueryBoundP p n ↔ _
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      simp [hp uq]) m f

private theorem isQueryBoundP_bind_zero {α β : Type} {p : T.Domain → Prop} [DecidablePred p]
    {oa : OracleComp T α} {k : α → OracleComp T β}
    (h1 : oa.IsQueryBoundP p 0) (h2 : ∀ x ∈ support oa, (k x).IsQueryBoundP p 0) :
    (oa >>= k).IsQueryBoundP p 0 := by
  simpa using isQueryBoundP_bind h1 h2

private theorem isQueryBoundP_embedPrim_zero_right {α : Type} (m : OracleComp PrimBaseSpec α) :
    (embedPrim (spec := CSpec) m).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [embedPrim]
  | query_bind q k ih =>
    change (liftM (OracleSpec.query (spec := PrimBaseSpec + CSpec) (.inl q)) >>=
      fun u => embedPrim (spec := CSpec) (k u)).IsQueryBoundP _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

private theorem isQueryBoundP_embedPrim_bind_zero {α β : Type} (m : OracleComp PrimBaseSpec α)
    (k : α → OracleComp (PrimBaseSpec + CSpec) β)
    (hk : ∀ x ∈ support (embedPrim (spec := CSpec) m), (k x).IsQueryBoundP (fun q => q.isRight = true) 0) :
    (embedPrim (spec := CSpec) m >>= k).IsQueryBoundP (fun q => q.isRight = true) 0 :=
  isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_zero_right m) hk

private theorem simulateQ_eq_of_isQueryBoundP_right_zero {CSt α : Type}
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
      exact bind_congr fun u => ih u (by simpa using h0.2 u) st
    · exact h0.1.elim (fun h => absurd rfl h) (fun h => absurd h (Nat.lt_irrefl 0))

end QueryBoundHelpers

private def IsAuthOnlineNonRo {S : Setup} (t : AuthQuery S) : Prop :=
  authSimPred S 0 t ∧ (∀ sec, t ≠ .roQuery sec) ∧ (∀ rk dh, t ≠ .roRootQuery rk dh)

private theorem bumpPred_auth_online (S : Setup) (c : Fin 4 → ℕ) (t : AuthQuery S)
    (hOn : IsAuthOnlineNonRo t) :
    bumpPred (authSimPred S) c t 0 = c 0 + 1 ∧
    bumpPred (authSimPred S) c t 1 = c 1 ∧
    bumpPred (authSimPred S) c t 2 = c 2 := by
  cases t with
  | roQuery sec => exact absurd rfl (hOn.2.1 sec)
  | roRootQuery rk dh => exact absurd rfl (hOn.2.2 rk dh)
  | _ => simp [bumpPred_apply, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery]

private theorem sendOpkCond_eval {Γ : List PT} (opk : Bool) (bu : PreKeyBundleInput) (env : Env Γ) :
    (if opk = true then (isSomeE (pkbOpkB? (.var .zero))).not
     else isSomeE (pkbOpkB? (.var .zero))).eval
      (.cons (t := preKeyBundleTy) (preKeyBundleToVal bu) env) =
    (if opk then bu.opkB?.isNone else bu.opkB?.isSome) := by
  rcases bu with ⟨_, _, _, _, opkB?, _, _, _⟩
  cases opk with
  | false | true =>
    cases opkB? with
    | none | some _ => simp [isSomeE_eval, pkbOpkB?, Expr.eval, preKeyBundleToVal, bundleV]

private theorem projVal_preKeyMsgV (msg : PreKeyMsg) :
    projVal preKeyMsgTy (_root_.SignalPqxdh.Costed.preKeyMsgV msg) = preKeyMsgToVal msg := by
  rcases msg with ⟨⟨_, _, _, opkId?, _, _⟩, _, _, _⟩
  cases opkId? with
  | none | some _ => rfl

private theorem emptyAuthM5StateE_eval (S : Setup) {Γ : List PT} (secb : Bool) (env : Env Γ) :
    (emptyAuthM5StateE (.var .zero)).eval (.cons secb env) =
      authM5StateToVal (AuthM5State.empty S secb) := by
  simp [emptyAuthM5StateE, emptyAuthHybridStE, emptyAuthStE, ahsMk, stMk, AuthM5State.empty,
    AuthHybridState.empty, AuthState.empty, authM5StateToVal, authHybridStateToVal, authStateToVal,
    Expr.eval]

/-! ### Unified Wrapped-M5 Atomic State Coupling (`ckSend` and `mkSend`) -/

private abbrev wrappedStTy (extraTy : PT) : PT :=
  .prod .bool (.prod .nat (.prod .nat (.prod extraTy authM5StateTy)))

private abbrev wrappedShadowStTy (extraTy : PT) : Ty pqAtomicSig :=
  .prod (embedTy (wrappedStTy extraTy)) roBothAvlTy

private abbrev wrappedAtomMstE {extraTy : PT} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy (wrappedStTy extraTy))) : Expr pqAtomicOps Γ authM5AtomicTy :=
  .snd (.snd (.snd (.snd sE)))

private abbrev wrappedAtomSetMstE {extraTy : PT} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy (wrappedStTy extraTy)))
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    Expr pqAtomicOps Γ (embedTy (wrappedStTy extraTy)) :=
  .pair (.fst sE) (.pair (.fst (.snd sE))
    (.pair (.fst (.snd (.snd sE))) (.pair (.fst (.snd (.snd (.snd sE)))) mstE)))

private abbrev wrappedAtomRebuildShadowE {extraTy : PT} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy (wrappedStTy extraTy)))
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) : Expr pqAtomicOps Γ (wrappedShadowStTy extraTy) :=
  .pair (wrappedAtomSetMstE sE (.fst msE)) (.snd msE)

private structure WrappedM5Spec (S : Setup) {ι : Type} (T : OracleSpec ι)
    (I : Iface pqSig T) (A : AtomicIface T) (extraTy : PT) (St : Type) where
  tl : TagLift I A
  hZero : ∀ g, tl.unsupportedW g = 0 := by exact fun _ => rfl
  hfwd : A.fwdU = I.fwdU := by exact rfl
  liftP : ∀ {γ}, OracleComp PrimBaseSpec γ → OracleComp T γ
  liftBase : ∀ {a r}, Comp pqxdhOps pqPrimIface [a] r → Comp pqxdhOps I [a] r
  hLiftBase : ∀ {a r} (c : Comp pqxdhOps pqPrimIface [a] r) ρ, (liftBase c).eval ρ = liftP (c.eval ρ)
  hLiftUnif : ∀ {γ} (m : ProbComp γ), I.liftP m = liftP (embedUnif m)
  hLiftPure : ∀ {γ} (a : γ), liftP (pure a) = pure a := by exact fun _ => rfl
  hLiftMap : ∀ {γ δ} (f : γ → δ) (m : OracleComp PrimBaseSpec γ), liftP (f <$> m) = f <$> liftP m
  hLiftSup : ∀ {γ} {m : OracleComp PrimBaseSpec γ} {x : γ}, x ∈ support (liftP m) → x ∈ support m
  secb : Bool
  toVal : St → (wrappedStTy extraTy).denote
  getMst : St → AuthM5State S
  withMst : St → AuthM5State S → St
  extraInv : ℕ → St → Prop
  hToValGet : ∀ st, (embedVal (wrappedStTy extraTy) (toVal st)).2.2.2.2 =
    embedVal authM5StateTy (authM5StateToVal (getMst st)) := by exact fun _ => rfl
  hToValSecb : ∀ st, (embedVal (wrappedStTy extraTy) (toVal st)).1 = secb := by exact fun _ => rfl
  hToValMst : ∀ st m', embedVal (wrappedStTy extraTy) (toVal (withMst st m')) =
    let v := embedVal (wrappedStTy extraTy) (toVal st)
    (v.1, (v.2.1, (v.2.2.1, (v.2.2.2.1, embedVal authM5StateTy (authM5StateToVal m'))))) := by
    exact fun _ _ => rfl
  hGetWith : ∀ st m', getMst (withMst st m') = m' := by exact fun _ _ => rfl
  hExtraMst : ∀ n st m', extraInv n st → extraInv n (withMst st m') := by exact fun _ _ _ h => h
  hExtraMono : ∀ {n n'} st, n ≤ n' → extraInv n st → extraInv n' st

section WrappedM5

variable {S : Setup} {b : QueryBudget} {ι : Type} {T : OracleSpec ι}
  {I : Iface pqSig T} {A : AtomicIface T} {extraTy : PT} {St : Type}

private structure WrappedM5Inv (W : WrappedM5Spec S T I A extraTy St) (b : QueryBudget)
    (c : Fin 4 → ℕ) (sA : (wrappedShadowStTy extraTy).denote) (st : St) : Prop where
  val_eq : sA.1 = embedVal (wrappedStTy extraTy) (W.toVal st)
  counter : AuthCounterInv b c
  extra : W.extraInv (c 0) st
  m5_inv : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
    (c 0) (c 0 + c 1) (c 0 + c 2) (W.getMst st) (sA.1.2.2.2.2, sA.2)

private structure WrappedStepCtx (W : WrappedM5Spec S T I A extraTy St) (b : QueryBudget)
    (β : Type) where
  c : Fin 4 → ℕ
  sA : (wrappedShadowStTy extraTy).denote
  st : St
  t : AuthQuery S
  hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j
  hInv : WrappedM5Inv W b c sA st
  kA : (authCodec S).R.denote × (wrappedShadowStTy extraTy).denote → OracleComp T β
  kS : AuthResponse × St → OracleComp T β
  hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
    WrappedM5Inv W b (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS

private theorem wrappedMst_projVal {W : WrappedM5Spec S T I A extraTy St} {c sA st}
    (hInv : WrappedM5Inv W b c sA st) :
    projVal authM5StateTy sA.1.2.2.2.2 = authM5StateToVal (W.getMst st) := by
  rw [hInv.val_eq, W.hToValGet, projVal_embedVal]

private theorem wrappedWithMst_kA_eq {W : WrappedM5Spec S T I A extraTy St} {β : Type}
    (ctx : WrappedStepCtx W b β)
    (rA : (authCodec S).R.denote) (mA : authM5ShadowStTy.denote)
    (rS : AuthResponse) (m' : AuthM5State S) (hR : (authCodec S).rdec ctx.t rA = rS)
    (hM5 : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
      (bumpPred (authSimPred S) ctx.c ctx.t 0)
      (bumpPred (authSimPred S) ctx.c ctx.t 0 + bumpPred (authSimPred S) ctx.c ctx.t 1)
      (bumpPred (authSimPred S) ctx.c ctx.t 0 + bumpPred (authSimPred S) ctx.c ctx.t 2) m' mA) :
    ctx.kA (rA, ((ctx.sA.1.1, (ctx.sA.1.2.1, (ctx.sA.1.2.2.1, (ctx.sA.1.2.2.2.1, mA.1)))), mA.2)) =
      ctx.kS (rS, W.withMst ctx.st m') := by
  have hVal' : (ctx.sA.1.1, (ctx.sA.1.2.1, (ctx.sA.1.2.2.1, (ctx.sA.1.2.2.2.1, mA.1)))) =
      embedVal (wrappedStTy extraTy) (W.toVal (W.withMst ctx.st m')) := by
    rw [ctx.hInv.val_eq, hM5.val_eq, W.hToValMst]
  refine (congrArg (fun u => ctx.kA (rA, (u, mA.2))) hVal').trans
    (ctx.hK _ (rS, W.withMst ctx.st m') hR ⟨rfl, ctx.hInv.counter.bump ctx.t ctx.hroom,
      W.hExtraMst _ ctx.st m' (W.hExtraMono ctx.st (by simp [bumpPred_apply]) ctx.hInv.extra), ?_⟩)
  rw [W.hGetWith, W.hToValGet, W.hGetWith, ← hM5.val_eq]
  exact hM5

private def wrappedSyncArmC {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {extraTy arg : PT}
    (tl : TagLift I A) (cap : ℕ)
    (legC : Comp pqxdhOps I [.prod (wrappedStTy extraTy) arg] (.prod authRespTy (wrappedStTy extraTy))) :
    Comp pqAtomicOps A.toIface [embedTy arg, wrappedShadowStTy extraTy, authQueryAtomicTy]
      (.prod (authCodec S).R (wrappedShadowStTy extraTy)) :=
  .bind (liftM5Comp1 tl legC (.pair (.fst .v1) .v0))
    (.bind (.ret (.pair .v0 (.snd .v2)))
      (.bind (syncRoBothC (I := A.toIface) cap
          (m5RoCacheE (wrappedAtomMstE (.snd (.fst .v0))))
          (m5RootRoCacheE (wrappedAtomMstE (.snd (.fst .v0)))) (.snd .v0))
        (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0)))))

private theorem wrappedSyncArm_sim {W : WrappedM5Spec S T I A extraTy St} {arg : PT} {β : Type}
    (ctx : WrappedStepCtx W b β)
    (legC : Comp pqxdhOps I [.prod (wrappedStTy extraTy) arg] (.prod authRespTy (wrappedStTy extraTy)))
    (xAtom : (embedTy arg).denote) (qAtom : authQueryAtomicTy.denote)
    (xVal : arg.denote) (mS : OracleComp T (AuthResponse × St))
    (hOn : IsAuthOnlineNonRo ctx.t) (hProjX : projVal arg xAtom = xVal)
    (hEval : legC.eval (.cons (W.toVal ctx.st, xVal) .nil) = Prod.map authRespToVal W.toVal <$> mS)
    (hSup : ∀ pS ∈ support mS,
      AuthM5ListsBounded (ctx.c 0 + 1) (ctx.c 0 + ctx.c 1 + 1) (ctx.c 0 + ctx.c 2 + 1) (W.getMst pS.2) ∧
      W.extraInv (ctx.c 0 + 1) pS.2 ∧
      CacheStepAtMostOne (W.getMst ctx.st).hyb.base.roCache (W.getMst pS.2).hyb.base.roCache ∧
      CacheStepAtMostOne (W.getMst ctx.st).hyb.base.rootRoCache (W.getMst pS.2).hyb.base.rootRoCache) :
    ((wrappedSyncArmC (S := S) W.tl (AuthKindFuels.ofBudget S b).K_cap legC).eval
      (.cons xAtom (.cons ctx.sA (.cons qAtom .nil))) >>= ctx.kA) =
    (mS >>= ctx.kS) := by
  obtain ⟨_, hRoB, hRtB, hCapB⟩ := ctx.hInv.counter.online_step_bounds hOn.1 ctx.hroom
  obtain ⟨hB0, hB1, hB2⟩ := bumpPred_auth_online S ctx.c ctx.t hOn
  unfold wrappedSyncArmC
  change ((liftM5Comp1 W.tl legC (.pair (.fst .v1) .v0)).eval _ >>= _) >>= ctx.kA = _
  rw [liftM5Comp1_eval W.tl W.hZero,
    show projVal (.prod (wrappedStTy extraTy) arg)
        ((Expr.pair (.fst .v1) .v0).eval (.cons xAtom (.cons ctx.sA (.cons qAtom .nil)))) =
        (W.toVal ctx.st, xVal) by
      simp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
      exact Prod.ext (by
        change projVal (wrappedStTy extraTy) ctx.sA.1 = _
        rw [ctx.hInv.val_eq, projVal_embedVal]) hProjX,
    hEval, Functor.map_map, bind_assoc, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  obtain ⟨hLists', hEx', hRoS, hRtS⟩ := hSup pS hpS
  obtain ⟨avls', hSync, hM5'⟩ := syncWrappedM5ShadowRespC_eval_pure (I := A.toIface)
    (AuthKindFuels.ofBudget S b).K_cap wrappedAtomMstE
    (fun s => embedVal (wrappedStTy extraTy) (W.toVal s)) W.getMst
    (fun rsm _ st' _ h => by
      simp only [Expr.eval, Env.get, Expr.v0]
      rw [h, W.hToValGet])
    (W.getMst ctx.st) ctx.sA.2 pS.1 pS.2 .v0 (.snd .v2)
    (.cons (embedVal (.prod authRespTy (wrappedStTy extraTy)) (Prod.map authRespToVal W.toVal pS))
      (.cons xAtom (.cons ctx.sA (.cons qAtom .nil))))
    (ctx.hInv.m5_inv.val_eq ▸ ctx.hInv.m5_inv.ro_shadow) rfl rfl hLists' hRoS hRtS (by omega) (by omega)
  refine (congrArg (· >>= ctx.kA) hSync).trans ((pure_bind _ _).trans
    (ctx.hK _ pS (rdec_embed_authResp S ctx.t pS.1)
      ⟨rfl, ctx.hInv.counter.bump ctx.t ctx.hroom, hB0 ▸ hEx', ?_⟩))
  rw [hB0, hB1, hB2, W.hToValGet]
  exact hM5'.mono (le_refl _) (by omega) (by omega)

private def isSendRecvQ {S : Setup} : AuthQuery S → Bool
  | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => true
  | _ => false

private def prepareAuthM5RecvIdxPrim {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) :
    OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)) :=
  match ridx with
  | .inl o => prepareAuthM5RecvOPKPrim checkAuth S k j o msg mst
  | .inr l => prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg mst

private theorem prepareAuthM5RecvIdxPrim_props {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : some p ∈ support (prepareAuthM5RecvIdxPrim checkAuth k j ridx msg mst)) :
    p.hstDec.base = mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
    p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
    p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
    p.hstDec.idealSessions = mst.hyb.idealSessions ∧
    (match p.tag with
     | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
     | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1) := by
  cases ridx with
  | inl o => exact prepareAuthM5RecvOPKPrim_props checkAuth k j o msg mst hp
  | inr l => exact prepareAuthM5RecvNoOPKPrim_props checkAuth k j l msg mst hp

private theorem prepareAuthM5RecvKC_eval_idx (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ) (m : AuthM5State S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (k.val, (j.val, (ridx.elim Fin.val Fin.val, preKeyMsgToVal msg))))
    {nRo nRoot : ℕ} (hLists : AuthM5ListsBounded K_on nRo nRoot m) :
    (prepareAuthM5RecvKC checkAuth S K_on ridx.isLeft mst x (Δ := Δ)).eval env =
      Option.map preparedM5RecvToVal <$> prepareAuthM5RecvIdxPrim checkAuth k j ridx msg m := by
  cases ridx with
  | inl o => exact prepareAuthM5RecvKC_eval_opk checkAuth S K_on mst x env m k j o msg hm hx hLists
  | inr l => exact prepareAuthM5RecvKC_eval_noOpk checkAuth S K_on mst x env m k j l msg hm hx hLists

private def mkSendQ {S : Setup} (u : Fin S.N_id) (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) : AuthQuery S :=
  sidx.elim (fun i => .sendOPK u i bu m0 m1) (fun i => .sendNoOPK u i bu m0 m1)

private def mkRecvQ {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg) : AuthQuery S :=
  ridx.elim (fun o => .recvOPK k j o msg) (fun l => .recvNoOPK k j l msg)

private theorem wrappedSendStep_support (W : WrappedM5Spec S T I A extraTy St) {nOn nRo nRoot : ℕ}
    (st st' : St) (u : Fin S.N_id) (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (cont : PreparedAuthM5Send S → OracleComp T (AuthResponse × St))
    (hB : AuthM5ListsBounded nOn nRo nRoot (W.getMst st))
    (hSt'Mst : W.getMst st' = W.getMst st) (hSt'Ex : W.extraInv (nOn + 1) st')
    {pS : AuthResponse × St}
    (hpS : pS ∈ support
      (if (if sidx.isLeft then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, st')
       else W.liftP (prepareAuthM5SendPrim true false S
         (sidx.elim (.sendOPK u) (.sendNoOPK u)) u bu m0 m1 (W.getMst st)) >>= fun p? =>
         match p? with
         | none => pure (.noneResp, st')
         | some p => cont p))
    (hContSup : ∀ p,
      CacheStepAtMostOne (W.getMst st).hyb.base.roCache p.roCache' →
      CacheStepAtMostOne (W.getMst st).hyb.base.rootRoCache p.rootRoCache' →
      ∀ pS ∈ support (cont p),
        AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) (W.getMst pS.2) ∧
        W.extraInv (nOn + 1) pS.2 ∧
        CacheStepAtMostOne (W.getMst st).hyb.base.roCache (W.getMst pS.2).hyb.base.roCache ∧
        CacheStepAtMostOne (W.getMst st).hyb.base.rootRoCache (W.getMst pS.2).hyb.base.rootRoCache) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) (W.getMst pS.2) ∧
    W.extraInv (nOn + 1) pS.2 ∧
    CacheStepAtMostOne (W.getMst st).hyb.base.roCache (W.getMst pS.2).hyb.base.roCache ∧
    CacheStepAtMostOne (W.getMst st).hyb.base.rootRoCache (W.getMst pS.2).hyb.base.rootRoCache := by
  have hBase : AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) (W.getMst st') ∧
      W.extraInv (nOn + 1) st' ∧
      CacheStepAtMostOne (W.getMst st).hyb.base.roCache (W.getMst st').hyb.base.roCache ∧
      CacheStepAtMostOne (W.getMst st).hyb.base.rootRoCache (W.getMst st').hyb.base.rootRoCache := by
    rw [hSt'Mst]
    exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), hSt'Ex, Or.inl rfl, Or.inl rfl⟩
  cases hC : (if sidx.isLeft then bu.opkB?.isNone else bu.opkB?.isSome) with
  | true => exact (by simpa [hC, support_pure] using hpS : pS = _) ▸ hBase
  | false =>
    simp only [hC, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hpS
    rcases hpS with ⟨none | p, hp?, hpS⟩
    · exact (by simpa [support_pure] using hpS : pS = _) ▸ hBase
    · obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep true false
        (sidx.elim (.sendOPK u) (.sendNoOPK u)) u bu m0 m1 (W.getMst st) (W.hLiftSup hp?)
      exact hContSup p hRoS hRtS pS hpS

private theorem wrappedRecvStep_support (W : WrappedM5Spec S T I A extraTy St) {nOn nRo nRoot : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S)
    (sched : PreparedAuthM5Recv S → OracleComp T (AuthM5RecvScheduleRes S))
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hSched : ∀ p, p.hstDec.base = mst.hyb.base → ∀ sr ∈ support (sched p),
      CacheStepAtMostOne mst.hyb.base.roCache sr.2.1 ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache sr.2.2.1 ∧
      sr.2.2.2.1.length ≤ nOn + 1 ∧ sr.2.2.2.2.length ≤ nOn + 1)
    {r : AuthResponse × AuthM5State S}
    (hr : r ∈ support (W.liftP (prepareAuthM5RecvIdxPrim true k j ridx msg mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mst)
      | some p => sched p >>= fun sr => W.liftP (p.tag.finishPrim true sr))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
  rw [mem_support_bind_iff] at hr
  rcases hr with ⟨none | p, hp?, hr⟩
  · exact (by simpa [support_pure] using hr : r = _) ▸
      ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
  · have hPrep := prepareAuthM5RecvIdxPrim_props true k j ridx msg mst (W.hLiftSup hp?)
    rw [mem_support_bind_iff] at hr
    rcases hr with ⟨sr, hsr, hr⟩
    exact authM5Recv_finish_bounded_of_prep true mst p sr hB hPrep (hSched p hPrep.1 sr hsr)
      (W.hLiftSup hr)

private theorem recvStep_bind_mst {ι : Type} {T : OracleSpec ι} {S : Setup} {St : Type}
    (prep : OracleComp T (Option (PreparedAuthM5Recv S)))
    (sched : PreparedAuthM5Recv S → OracleComp T (AuthM5RecvScheduleRes S))
    (fin : PreparedAuthM5Recv S → AuthM5RecvScheduleRes S → OracleComp T (AuthResponse × AuthM5State S))
    (mst : AuthM5State S) (st : St) (withMst : AuthM5State S → St) (hSelf : withMst mst = st) :
    (prep >>= fun p? => match p? with
      | none => pure (.noneResp, st)
      | some p => sched p >>= fun sr => fin p sr >>= fun r => pure (r.1, withMst r.2)) =
    ((prep >>= fun p? => match p? with
      | none => pure (.noneResp, mst)
      | some p => sched p >>= fun sr => fin p sr) >>= fun r => pure (r.1, withMst r.2)) := by
  rw [bind_assoc]
  refine bind_congr fun p? => ?_
  cases p? with
  | none => simp [hSelf]
  | some _ => simp

private def wrappedBaseArmC {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {extraTy : PT} {St : Type}
    (W : WrappedM5Spec S T I A extraTy St) {arg : PT}
    (s : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps A.toIface [embedTy arg, wrappedShadowStTy extraTy, authQueryAtomicTy]
      (.prod (authCodec S).R (wrappedShadowStTy extraTy)) :=
  .bind (liftM5Comp1 W.tl (W.liftBase
      (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => s mst x))
      (.pair (wrappedAtomMstE (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (.pair (wrappedAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2))))

private theorem wrappedBaseArm_sim {W : WrappedM5Spec S T I A extraTy St} {arg : PT} {β : Type}
    (ctx : WrappedStepCtx W b β)
    (s : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (step : AuthQuery S → St → OracleComp T (AuthResponse × St))
    (xAtom : (embedTy arg).denote) (qAtom : authQueryAtomicTy.denote) (hOn : IsAuthOnlineNonRo ctx.t)
    (hStep : step ctx.t ctx.st = W.liftP (stepAuthM5OtherPrim true S ctx.t (W.getMst ctx.st)) >>=
      fun r => pure (r.1, W.withMst ctx.st r.2))
    (hStepEval : ctx.c 0 + 1 ≤ (AuthKindFuels.ofBudget S b).K_on →
      (s (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
        (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).eval
        (.cons (projVal arg xAtom) (.cons (authM5StateToVal (W.getMst ctx.st))
          (.cons (authM5StateToVal (W.getMst ctx.st), projVal arg xAtom) .nil))) =
        Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim true S ctx.t (W.getMst ctx.st)) :
    ((wrappedBaseArmC W s).eval (.cons xAtom (.cons ctx.sA (.cons qAtom .nil))) >>= ctx.kA) =
    step ctx.t ctx.st >>= ctx.kS := by
  obtain ⟨hOnB, _, _, _⟩ := ctx.hInv.counter.online_step_bounds hOn.1 ctx.hroom
  obtain ⟨hB0, hB1, hB2⟩ := bumpPred_auth_online S ctx.c ctx.t hOn
  rw [hStep]
  simp only [wrappedBaseArmC, Comp.eval, bind_assoc, pure_bind]
  rw [liftM5Comp1_eval W.tl W.hZero,
    show projVal (.prod authM5StateTy arg)
        ((Expr.pair (wrappedAtomMstE (.fst .v1)) .v0).eval
          (.cons xAtom (.cons ctx.sA (.cons qAtom .nil)))) =
        (authM5StateToVal (W.getMst ctx.st), projVal arg xAtom) by
      simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, projVal]
      exact Prod.ext (wrappedMst_projVal ctx.hInv) rfl,
    W.hLiftBase]
  simp only [letV, eval_letC, Expr.eval, Env.get_succ, Env.get_zero]
  rw [hStepEval hOnB, W.hLiftMap, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v2]
  obtain ⟨hLists', hRoSame, hRtSame⟩ :=
    stepAuthM5OtherPrim_online_bounded_eq true ctx.t (W.getMst ctx.st) hOn.2.1 hOn.2.2
      ctx.hInv.m5_inv.lists (W.hLiftSup hpS)
  have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRoCache ctx.sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_roCache, hRoSame, ctx.hInv.val_eq, W.hToValGet, embedVal_authM5_roCache]
  have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
      atomRootRoCache ctx.sA.1.2.2.2.2.1.1 := by
    rw [embedVal_authM5_rootRoCache, hRtSame, ctx.hInv.val_eq, W.hToValGet, embedVal_authM5_rootRoCache]
  exact wrappedWithMst_kA_eq ctx _ (_, ctx.sA.2) pS.1 pS.2 (rdec_embed_authResp S ctx.t pS.1) (by
    rw [hB0, hB1, hB2]
    exact ⟨rfl, hLists'.mono (le_refl _) (by omega) (by omega),
      ⟨⟨hRoA ▸ ctx.hInv.m5_inv.ro_shadow.both_valid.ro_valid,
        hRtA ▸ ctx.hInv.m5_inv.ro_shadow.both_valid.root_valid⟩,
        hRoA ▸ ctx.hInv.m5_inv.ro_shadow.ro_nodup, hRtA ▸ ctx.hInv.m5_inv.ro_shadow.root_nodup⟩⟩)

private def wrappedKindHandleC (W : WrappedM5Spec S T I A extraTy St) (F : AuthKindFuels)
    (legSendC : Bool → Comp pqxdhOps I [.prod (wrappedStTy extraTy) sendQTy]
      (.prod authRespTy (wrappedStTy extraTy)))
    (aRecv : Bool → Comp pqAtomicOps A.toIface
      [authRecvQAtomicTy, wrappedShadowStTy extraTy, authQueryAtomicTy]
      (.prod (authCodec S).R (wrappedShadowStTy extraTy))) :
    Comp pqAtomicOps A.toIface [wrappedShadowStTy extraTy, (authCodec S).Q]
      (.prod (authCodec S).R (wrappedShadowStTy extraTy)) :=
  dispatchAuthQ (.var (.succ .zero))
    (wrappedBaseArmC W (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
    (wrappedBaseArmC W (fun mst u => m5CorruptB true F.K_on mst u))
    (wrappedBaseArmC W (fun mst x => m5GenSpkB true F.K_on mst x))
    (wrappedBaseArmC W (fun mst x => m5GenOpkB true F.K_on mst x))
    (wrappedSyncArmC W.tl F.K_cap (legSendC true))
    (wrappedSyncArmC W.tl F.K_cap (legSendC false)) (aRecv true) (aRecv false)
    (.bind (roM5ShadowArmC A true F.K_cap (.pair (wrappedAtomMstE (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (wrappedAtomRebuildShadowE (.fst .v2) (.snd .v0)))))
    (.bind (roRootM5ShadowArmC A true F.K_cap (.pair (wrappedAtomMstE (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (wrappedAtomRebuildShadowE (.fst .v2) (.snd .v0)))))
    (.ret (.pair aNoneAtomicE .v1))
    (wrappedBaseArmC W (fun mst sk => m5RegisterB true mst sk))

private structure WrappedKindCfg (W : WrappedM5Spec S T I A extraTy St) (b : QueryBudget) where
  legSendC : Bool → Comp pqxdhOps I [.prod (wrappedStTy extraTy) sendQTy]
    (.prod authRespTy (wrappedStTy extraTy))
  aRecv : Bool → Comp pqAtomicOps A.toIface
    [authRecvQAtomicTy, wrappedShadowStTy extraTy, authQueryAtomicTy]
    (.prod (authCodec S).R (wrappedShadowStTy extraTy))
  step : AuthQuery S → St → OracleComp T (AuthResponse × St)
  hOther : ∀ q st, isSendRecvQ q = false →
    step q st = W.liftP (stepAuthM5OtherPrim true S q (W.getMst st)) >>= fun r =>
      pure (r.1, W.withMst st r.2)
  hSendEval : ∀ st u (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) bu m0 m1,
    AuthM5ListsBounded (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro
      (AuthKindFuels.ofBudget S b).K_ro (W.getMst st) →
    (legSendC sidx.isLeft).eval
      (.cons (W.toVal st,
        (u.val, (sidx.elim Fin.val Fin.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal W.toVal <$> step (mkSendQ u sidx bu m0 m1) st
  hSendSup : ∀ (c : Fin 4 → ℕ) sA st, WrappedM5Inv W b c sA st →
    ∀ u (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) bu m0 m1,
    ∀ pS ∈ support (step (mkSendQ u sidx bu m0 m1) st),
      AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) (W.getMst pS.2) ∧
      W.extraInv (c 0 + 1) pS.2 ∧
      CacheStepAtMostOne (W.getMst st).hyb.base.roCache (W.getMst pS.2).hyb.base.roCache ∧
      CacheStepAtMostOne (W.getMst st).hyb.base.rootRoCache (W.getMst pS.2).hyb.base.rootRoCache
  hRecv : ∀ (ctx : WrappedStepCtx W b Bool) k j (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk) msg,
    ctx.t = mkRecvQ k j ridx msg → IsAuthOnlineNonRo (mkRecvQ k j ridx msg) →
    (aRecv ridx.isLeft).eval
      (.cons (k.val, (j.val, (ridx.elim Fin.val Fin.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
        (.cons ctx.sA (.cons ((authCodec S).qenc (mkRecvQ k j ridx msg)) .nil))) >>= ctx.kA =
    step (mkRecvQ k j ridx msg) ctx.st >>= ctx.kS

private theorem wrappedKindHandle_sim {W : WrappedM5Spec S T I A extraTy St}
    (cfg : WrappedKindCfg W b) (ctx : WrappedStepCtx W b Bool) :
    (wrappedKindHandleC W (AuthKindFuels.ofBudget S b) cfg.legSendC cfg.aRecv).eval
      (.cons ctx.sA (.cons ((authCodec S).qenc ctx.t) .nil)) >>= ctx.kA =
    cfg.step ctx.t ctx.st >>= ctx.kS := by
  rcases ctx with ⟨c, sA, st, t, hroom, hInv, kA, kS, hK⟩
  let ctx : WrappedStepCtx W b Bool := ⟨c, sA, st, t, hroom, hInv, kA, kS, hK⟩
  have hSend : ∀ u (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) bu m0 m1,
      t = mkSendQ u sidx bu m0 m1 →
      (wrappedSyncArmC (S := S) W.tl (AuthKindFuels.ofBudget S b).K_cap (cfg.legSendC sidx.isLeft)).eval
        (.cons (u.val, (sidx.elim Fin.val Fin.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
          (.cons sA (.cons ((authCodec S).qenc (mkSendQ u sidx bu m0 m1)) .nil))) >>= kA =
      cfg.step (mkSendQ u sidx bu m0 m1) st >>= kS := by
    intro u sidx bu m0 m1 ht
    subst ht
    have hOn : IsAuthOnlineNonRo (mkSendQ u sidx bu m0 m1) := by
      cases sidx with
      | inl _ | inr _ => exact ⟨trivial, by simp [mkSendQ], by simp [mkSendQ]⟩
    obtain ⟨hOnB, hRoB, hRtB, _⟩ := hInv.counter.online_step_bounds hOn.1 hroom
    exact wrappedSyncArm_sim ⟨c, sA, st, mkSendQ u sidx bu m0 m1, hroom, hInv, kA, kS, hK⟩
      (cfg.legSendC sidx.isLeft)
      (u.val, (sidx.elim Fin.val Fin.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
      ((authCodec S).qenc (mkSendQ u sidx bu m0 m1))
      (u.val, (sidx.elim Fin.val Fin.val, (preKeyBundleToVal bu, (m0, m1)))) _ hOn
      (Prod.ext rfl (Prod.ext rfl (Prod.ext (by
        rcases bu with ⟨_, _, _, _, none | _, _, _, _⟩
        · rfl
        · rfl) rfl)))
      (cfg.hSendEval st u sidx bu m0 m1 (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)))
      (cfg.hSendSup c sA st hInv u sidx bu m0 m1)
  let kA_ro : (authCodec S).R.denote × authM5ShadowStTy.denote → OracleComp T Bool := fun pA =>
    kA (pA.1, ((sA.1.1, (sA.1.2.1, (sA.1.2.2.1, (sA.1.2.2.2.1, pA.2.1)))), pA.2.2))
  let kS_ro : AuthResponse × AuthM5State S → OracleComp T Bool := fun pS =>
    kS (pS.1, W.withMst st pS.2)
  have hRoEnd {α : Type} {argTy : Ty pqAtomicSig}
      (armC : Comp pqAtomicOps A.toIface [argTy, wrappedShadowStTy extraTy, authQueryAtomicTy]
        (.prod (authCodec S).R authM5ShadowStTy))
      (argV : argTy.denote) (m : ProbComp α) (f : α → AuthResponse × AuthM5State S)
      (hArm : (armC.eval (.cons argV (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA_ro) =
        ((if true && (W.getMst st).hyb.base.hasWonAuth then pure (.noneResp, W.getMst st)
          else I.liftP m >>= fun p => pure (f p)) >>= kS_ro)) :
      ((Comp.bind armC (.ret (.pair (.fst .v0) (wrappedAtomRebuildShadowE (.fst .v2) (.snd .v0))))).eval
          (.cons argV (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
        (W.liftP (if true && (W.getMst st).hyb.base.hasWonAuth then pure (.noneResp, W.getMst st)
          else embedUnif m >>= fun p => pure (f p)) >>= fun r => pure (r.1, W.withMst st r.2)) >>= kS := by
    rw [show W.liftP (if true && (W.getMst st).hyb.base.hasWonAuth then pure (.noneResp, W.getMst st)
          else embedUnif m >>= fun p => pure (f p)) =
        if true && (W.getMst st).hyb.base.hasWonAuth then pure (.noneResp, W.getMst st)
        else I.liftP m >>= fun p => pure (f p) by
      cases (W.getMst st).hyb.base.hasWonAuth with
      | true => simp [W.hLiftPure]
      | false => simp [W.hLiftUnif, W.hLiftMap]]
    dsimp only [Comp.eval]
    exact (bind_assoc _ _ _).trans ((bind_congr fun _ => pure_bind _ _).trans
      (hArm.trans ((bind_congr fun _ => (pure_bind _ _).symm).trans (bind_assoc _ _ _).symm)))
  unfold wrappedKindHandleC
  refine (congrArg (· >>= kA) (dispatchAuthQ_eval_qenc
    (qE := (.var (.succ .zero) :
      Expr pqAtomicOps [wrappedShadowStTy extraTy, authQueryAtomicTy] authQueryAtomicTy))
    (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl _ _ _ _ _ _ _ _ _ _ _ _)).trans ?_
  have hBase := fun {arg : PT} s xAtom hOn hO hEv =>
    wrappedBaseArm_sim (arg := arg) ctx s cfg.step xAtom ((authCodec S).qenc t) hOn (cfg.hOther t st hO) hEv
  have hLeOn (hOnB : c 0 + 1 ≤ (AuthKindFuels.ofBudget S b).K_on) {n} (h : n ≤ c 0) :
      n ≤ (AuthKindFuels.ofBudget S b).K_on := Nat.le_trans h (by omega)
  cases t with
  | initPrin u =>
    exact hBase (fun mst u => m5InitPrin1KeyB true _ mst u) u.val ⟨trivial, by simp, by simp⟩ rfl
      fun h => m5InitPrin1KeyB_eval true S _ _ _ _ (W.getMst st) u rfl rfl (hLeOn h hInv.m5_inv.lists.principals_le)
  | corruptIK u =>
    exact hBase (fun mst u => m5CorruptB true _ mst u) u.val ⟨trivial, by simp, by simp⟩ rfl
      fun h => m5CorruptB_eval true S _ _ _ _ (W.getMst st) u rfl rfl (hLeOn h hInv.m5_inv.lists.principals_le)
  | genSPK u j =>
    exact hBase (fun mst x => m5GenSpkB true _ mst x) (u.val, j.val) ⟨trivial, by simp, by simp⟩ rfl
      fun h => m5GenSpkB_eval true S _ _ _ _ (W.getMst st) u j rfl rfl
        (hLeOn h hInv.m5_inv.lists.principals_le) (hLeOn h hInv.m5_inv.lists.spkBundles_le)
  | genOPK u j o =>
    exact hBase (fun mst x => m5GenOpkB true _ mst x) (u.val, (j.val, o.val))
      ⟨trivial, by simp, by simp⟩ rfl fun h =>
        m5GenOpkB_eval true S _ _ _ _ (W.getMst st) u j o rfl rfl (hLeOn h hInv.m5_inv.lists.opkEntries_le)
  | registerKey sk =>
    exact hBase (fun mst sk => m5RegisterB true mst sk) sk ⟨trivial, by simp, by simp⟩ rfl
      fun _ => m5RegisterB_eval true S _ _ _ (W.getMst st) sk rfl rfl
  | revealDhSecrets =>
    have hGe (i : Fin 4) : c i ≤ bumpPred (authSimPred S) c .revealDhSecrets i := by simp [bumpPred_apply]
    rw [cfg.hOther _ st rfl,
      show stepAuthM5OtherPrim true S .revealDhSecrets (W.getMst st) = pure (.noneResp, W.getMst st)
        by simp [stepAuthM5OtherPrim], W.hLiftPure, pure_bind, pure_bind]
    simp only [dispatchAuthQEval, authCodec, authQenc, Comp.eval]
    exact wrappedWithMst_kA_eq ctx _ (sA.1.2.2.2.2, sA.2) .noneResp (W.getMst st) rfl
      (hInv.m5_inv.mono (hGe 0) (Nat.add_le_add (hGe 0) (hGe 1)) (Nat.add_le_add (hGe 0) (hGe 2)))
  | roQuery sec =>
    dsimp only [dispatchAuthQEval]
    have hBnd := hInv.counter.ro_step_bounds (t := .roQuery sec) trivial hroom
    rw [cfg.hOther _ st rfl]
    dsimp only [stepAuthM5OtherPrim]
    refine hRoEnd (argTy := PB 192) _ sec _ _ ?_
    exact roM5ShadowArmC_sim_bind W.hfwd (S := S) true (AuthKindFuels.ofBudget S b).K_cap
      (.pair (wrappedAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := PB 192) sec (.cons sA (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
      (W.getMst st) (sA.1.2.2.2.2, sA.2) sec rfl rfl hInv.m5_inv (by omega) kA_ro kS_ro
      fun pA pS hR hInvM =>
        wrappedWithMst_kA_eq ctx pA.1 pA.2 pS.1 pS.2 hR (hInvM.mono (by simp [ctx, bumpPred_apply])
          (by simp [ctx, bumpPred_apply, authSimPred, isAuthOnlineQuery, isAuthRoQuery])
          (by simp [ctx, bumpPred_apply, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery]))
  | roRootQuery rk dh =>
    dsimp only [dispatchAuthQEval]
    have hBnd := hInv.counter.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    rw [cfg.hOther _ st rfl]
    dsimp only [stepAuthM5OtherPrim]
    refine hRoEnd (argTy := .prod (PB 32) (PB 32)) _ (rk, dh) _ _ ?_
    exact roRootM5ShadowArmC_sim_bind W.hfwd (S := S) true (AuthKindFuels.ofBudget S b).K_cap
      (.pair (wrappedAtomMstE (.fst .v1)) (.snd .v1)) .v0
      (.cons (t := .prod (PB 32) (PB 32)) (rk, dh)
        (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
      (W.getMst st) (sA.1.2.2.2.2, sA.2) rk dh rfl rfl hInv.m5_inv (by omega) kA_ro kS_ro
      fun pA pS hR hInvM =>
        wrappedWithMst_kA_eq ctx pA.1 pA.2 pS.1 pS.2 hR (hInvM.mono (by simp [ctx, bumpPred_apply])
          (by simp [ctx, bumpPred_apply, authSimPred, isAuthOnlineQuery, isAuthRoQuery])
          (by simp [ctx, bumpPred_apply, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery]))
  | sendOPK u i bu m0 m1 => exact hSend u (.inl i) bu m0 m1 rfl
  | sendNoOPK u i bu m0 m1 => exact hSend u (.inr i) bu m0 m1 rfl
  | recvOPK k j o msg => exact cfg.hRecv ctx k j (.inl o) msg rfl ⟨trivial, by simp [mkRecvQ], by simp [mkRecvQ]⟩
  | recvNoOPK k j l msg => exact cfg.hRecv ctx k j (.inr l) msg rfl ⟨trivial, by simp [mkRecvQ], by simp [mkRecvQ]⟩

private theorem wrappedKindRun_eq (W : WrappedM5Spec S T I A extraTy St)
    (cfg : WrappedKindCfg W b)
    (runM5 : {γ : Type} → OracleComp (unifSpec + authSpec S) γ → St → OracleComp T (γ × St))
    (hPure : ∀ {γ} (a : γ) s, runM5 (pure a) s = pure (a, s))
    (hInl : ∀ {γ} uq (k : (unifSpec + authSpec S).Range (.inl uq) →
        OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (.inl uq)) >>= k) s =
        A.toIface.fwdU uq >>= fun u => runM5 (k u) s)
    (hInr : ∀ {γ} t (k : (unifSpec + authSpec S).Range (.inr t) →
        OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (.inr t)) >>= k) s =
        cfg.step t s >>= fun p => runM5 (k p.1) p.2)
    (A_adv : BoundedAdv (AuthAdversary S) b) (st0 : St) (s0 : (embedTy (wrappedStTy extraTy)).denote)
    (hs0 : s0 = embedVal (wrappedStTy extraTy) (W.toVal st0))
    (hMst0 : W.getMst st0 = AuthM5State.empty S W.secb) (hEx0 : W.extraInv 0 st0) :
    let F := AuthKindFuels.ofBudget S b
    let finishC := liftM5Comp1 W.tl
      (W.liftBase (finalizeAuthM5ClosedKC true S F.K_on))
      (.pair (wrappedAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
    ((simulateQ (handlerImpl (C := authCodec S) (wrappedKindHandleC W F cfg.legSendC cfg.aRecv)) A_adv.1.run).run
        (s0, emptyRoBothAvlE.eval (.nil : Env [])) >>=
      fun pA => finishC.eval (.cons pA.2 (.cons pA.1 .nil))) =
    (runM5 A_adv.1.run st0 >>= fun pS =>
      W.liftP (finalizeAuthM5Prim S true W.secb pS.1 (W.getMst pS.2))) := by
  subst hs0
  intro F finishC
  refine simulateQ_handlerImpl_eq_runM5 (S := S) (b := b)
    (wrappedKindHandleC W F cfg.legSendC cfg.aRecv) cfg.step runM5 hPure hInl hInr (WrappedM5Inv W b)
    (fun c sA st t _ hroom hInv kA kS hK =>
      wrappedKindHandle_sim cfg ⟨c, sA, st, t, hroom, hInv, kA, kS, hK⟩)
    A_adv.1.run 0 _ st0
    (fun _ => Nat.zero_le _) (fun j => by simpa using boundedAdv_isQueryBoundP_auth S b A_adv j)
    ⟨rfl, AuthCounterInv.zero b, hEx0, by
      rw [W.hToValGet, hMst0]
      exact AuthM5ShadowInv.empty S W.secb F.K_cap⟩ _ _
    fun _ b' sA' st' _ hInv' => by
      have hOn := hInv'.counter.on_le
      rw [liftM5Comp1_eval W.tl W.hZero,
        show projVal (.prod authM5StateTy (.prod .bool .bool))
            ((Expr.pair (wrappedAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))).eval
              (.cons sA' (.cons b' .nil))) =
            (authM5StateToVal (W.getMst st'), (b', W.secb)) by
          simp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
          exact Prod.ext (wrappedMst_projVal hInv')
            (Prod.ext rfl (by
              change sA'.1.1 = W.secb
              rw [hInv'.val_eq, W.hToValSecb])),
        W.hLiftBase, finalizeAuthM5ClosedKC_eval true S F.K_on W.secb b' (W.getMst st')
          (hInv'.m5_inv.lists.mono (by
            dsimp only [F, AuthKindFuels.ofBudget]
            omega) (le_refl _) (le_refl _))]
      simp [embedVal]

end WrappedM5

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

private def ckSendSpec (S : Setup) (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes) :
    WrappedM5Spec S PrimBaseSpec pqPrimIface aiAuthPrim (.prod (B 32) (B 32)) (AuthM5CkState S) where
  tl := tlAuthPrim
  liftP := id
  liftBase := id
  hLiftBase := fun _ _ => rfl
  hLiftUnif := fun _ => rfl
  hLiftMap := fun _ _ => rfl
  hLiftSup := fun h => h
  secb := secb
  toVal := ckSendStToVal secb idx chal
  getMst := AuthM5CkState.mst
  withMst := fun ckSt m => { ckSt with mst := m }
  extraInv := fun _ _ => True
  hExtraMono := fun _ _ _ => trivial

private theorem ckSendLegSendC_eval_aux (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (chal : Bytes × Bytes) (ckSt : AuthM5CkState S)
    (u : Fin S.N_id) (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro ckSt.mst) :
    (ckSendLegSendC S K_on K_ro sidx.isLeft).eval
      (.cons (ckSendStToVal secb idx chal ckSt,
        (u.val, (sidx.elim Fin.val Fin.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (ckSendStToVal secb idx chal) <$>
      prfCkSendStepPrim S idx chal.1 chal.2 (mkSendQ u sidx bu m0 m1) ckSt := by
  cases hSidx : sidx with
  | inl i | inr i =>
    unfold ckSendLegSendC prfCkSendStepPrim mkSendQ
    simp only [letV, eval_letC, ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk,
      v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, ckSendStToVal, Sum.elim]
    rw [Comp.eval, sendOpkCond_eval]
    simp only [Sum.isLeft, ↓reduceIte, Bool.false_eq_true]
    split_ifs
    · simp [Comp.eval, Expr.eval, aNone, ckSendStToVal, authRespToVal, authRenc, Prod.map]
    · simp only [bindV, caseOptV, Comp.eval]
      rw [prepareAuthM5SendKC_eval true S K_on K_ro _ (.bool false) _ _ _ ckSt.mst false u
        i.val (sidx.elim (.sendOPK u) (.sendNoOPK u)) bu m0 m1 rfl rfl rfl (by
          rw [hSidx]
          rfl) hLists]
      simp only [hSidx, Sum.elim, bind_map_left, map_bind]
      refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [Expr.eval, aNone, ckSendStToVal, authRespToVal, authRenc, Prod.map]
      | some pv =>
        simp only [Option.map, Expr.eval, Env.get_zero, map_bind]
        refine (congrArg (· >>= _) ?_).trans (bind_congr fun ckP => ?_)
        · unfold sampleCkSendKC sampleCkSendPrim
          simp only [pmsCk1_0, pmsRkCk, bindV, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval,
            Env.get_succ, Env.get_zero, natLt_expr_eval, natEq_eval, samplePrim_bytes32_eval,
            queryPrim_eval, evalPrimQ, evalPrimOp, preparedM5SendToVal]
          cases pv.isIdealSend with
          | false => rfl
          | true =>
            by_cases hLt : ckSt.sendCount < idx
            · simp [hLt]
            · cases (ckSt.sendCount == idx) with
              | true | false => simp [hLt]
        · refine (congrArg (· >>= _) (show _ = Prod.map authRespToVal authM5StateToVal <$>
              finishPreparedSendCkPrim pv ckP.1 ckP.2 ckSt.mst from by
            unfold finishPreparedSendCkKC finishPreparedSendCkPrim
            simp only [letV, bindV, caseOptV, eval_letC, pmsDrKey, pmsSpqrCoins, pmsKeys7,
              v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
              queryPrim_eval, evalPrimQ, evalPrimOp, preparedM5SendToVal, drKeyToVal, drKeyV, map_bind]
            refine bind_congr fun sp? => ?_
            rcases sp? with none | ⟨_, spqrSalt?, pqMsg⟩
            · simp only [map_pure, Expr.eval, aNone]
              rw [m5PersistPreparedSendE_eval _ _ _ ckSt.mst pv rfl rfl]
              rfl
            · simp only [bind_map_left, map_bind, valToMsgKeys_msgKeysToVal]
              refine bind_congr fun mk => ?_
              rw [firstMsgADE_eval]
              simp only [peIkAPk, pmsUEntry, pkbIkB, pmsBundle, pmsEphAPk, pmsKeys7, pmsMsgPlain,
                Expr.eval, Env.get_succ, Env.get_zero, principalEntryToVal, preKeyBundleToVal, bundleV]
              exact bind_congr fun aeadCt => congrArg pure
                (finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckP.1 ckP.2 spqrSalt? pqMsg
                  mk (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain
                  ckSt.mst rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))).trans
            ((bind_map_left _ _ _).trans (bind_congr fun _ => rfl))

private theorem ckSendLegRecvC_eval (S : Setup) (K_on K_ro : ℕ)
    (mst : AuthM5State S) (k : Fin S.N_id) (j : Fin S.N_recv)
    (idx : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mst) :
    (ckSendLegRecvC S K_on K_ro idx.isLeft).eval
      (.cons (authM5StateToVal mst, (k.val, (j.val, (idx.elim Fin.val Fin.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal authM5StateToVal <$>
      (prepareAuthM5RecvIdxPrim true k j idx msg mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mst)
        | some p =>
          evalAuthM5RecvScheduleG3_7Prim { mst with hyb := p.hstDec } p >>= fun sr =>
            p.tag.finishPrim true sr) := by
  unfold ckSendLegRecvC
  simp only [letV, bindV, caseOptV, eval_letC, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero]
  rw [prepareAuthM5RecvKC_eval_idx true S K_on _ _ _ mst k j idx msg rfl rfl hLists,
    bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  rcases p? with none | p
  · simp [Expr.eval, aNone, authRespToVal, authRenc, Prod.map]
  · obtain ⟨hBase, hTag, _⟩ := prepareAuthM5RecvIdxPrim_props true k j idx msg mst hp?
    simp only [Option.map]
    rw [evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _ { mst with hyb := p.hstDec } p
      rfl rfl rfl hLists.irc_le (by simpa [hBase] using hLists.roCache_le)
      (by simpa [hBase] using hLists.rootRoCache_le), bind_map_left, map_bind]
    exact bind_congr fun sr => finishAuthM5RecvKC_eval true S K_on _ _ _ p.tag sr rfl rfl
      (by simpa [hTag, hBase] using hLists.principals_le)
      (by simpa [hTag, hBase] using hLists.opkEntries_le)
      (by simpa [hTag, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTag, hBase] using hLists.sentNoOPKEvents_le)

private theorem ckSendArm_recv_sim (S : Setup) (b : QueryBudget)
    (secb : Bool) (idx : ℕ) (mkSeedChal ck1_1Chal : Bytes)
    (ctx : WrappedStepCtx (ckSendSpec S secb idx (mkSeedChal, ck1_1Chal)) b Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (ht : ctx.t = mkRecvQ k j ridx msg) (hOn : IsAuthOnlineNonRo (mkRecvQ k j ridx msg)) :
    (ckSendArm_recv S (AuthKindFuels.ofBudget S b) ridx.isLeft).eval
      (.cons (k.val, (j.val, (ridx.elim Fin.val Fin.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
        (.cons ctx.sA (.cons ((authCodec S).qenc (mkRecvQ k j ridx msg)) .nil))) >>= ctx.kA =
    prfCkSendStepPrim S idx mkSeedChal ck1_1Chal (mkRecvQ k j ridx msg) ctx.st >>= ctx.kS := by
  rcases ctx with ⟨c, sA, ckSt, t, hroom, hInv, kA, kS, hK⟩
  dsimp only at ht
  subst ht
  obtain ⟨hOnB, hRoB, hRtB, hCapB⟩ := hInv.counter.online_step_bounds hOn.1 hroom
  obtain ⟨hB0, hB1, hB2⟩ := bumpPred_auth_online S c _ hOn
  rw [(show prfCkSendStepPrim S idx mkSeedChal ck1_1Chal (mkRecvQ k j ridx msg) ckSt = _ by
      cases ridx with
      | inl _ | inr _ => rfl).trans
    (recvStep_bind_mst (prepareAuthM5RecvIdxPrim true k j ridx msg ckSt.mst)
      (fun p => evalAuthM5RecvScheduleG3_7Prim { ckSt.mst with hyb := p.hstDec } p)
      (fun p sr => p.tag.finishPrim true sr) ckSt.mst ckSt (fun m => { ckSt with mst := m }) rfl)]
  let qAtom : authQueryAtomicTy.denote := (authCodec S).qenc (mkRecvQ k j ridx msg)
  let xAtom : authRecvQAtomicTy.denote :=
    (k.val, (j.val, (ridx.elim Fin.val Fin.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
  simp only [ckSendArm_recv, Comp.eval]
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl),
    show projVal (.prod authM5StateTy recvQTy)
        ((Expr.pair (ckAtomMstE (.fst .v1)) .v0).eval (.cons xAtom (.cons sA (.cons qAtom .nil)))) =
        (authM5StateToVal ckSt.mst, (k.val, (j.val, (ridx.elim Fin.val Fin.val, preKeyMsgToVal msg)))) by
      simp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
      exact Prod.ext (wrappedMst_projVal hInv)
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (projVal_preKeyMsgV msg)))),
    ckSendLegRecvC_eval S _ _ ckSt.mst k j ridx msg (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)),
    Functor.map_map]
  refine (bind_assoc _ _ _).trans ((by rw [bind_map_left] : _ = _).trans
    ((bind_congr_of_forall_mem_support _ fun r hr => ?_).trans (bind_assoc _ _ _).symm))
  obtain ⟨hL', hRoS, hRtS⟩ := wrappedRecvStep_support (ckSendSpec S secb idx (mkSeedChal, ck1_1Chal))
    k j ridx msg ckSt.mst
    (fun p => evalAuthM5RecvScheduleG3_7Prim { ckSt.mst with hyb := p.hstDec } p)
    hInv.m5_inv.lists (fun p hBase sr hsr =>
      evalAuthM5RecvScheduleG3_7Prim_bounded ckSt.mst p hInv.m5_inv.lists
        (by simpa only [evalAuthM5RecvScheduleG3_7Prim, hBase] using hsr)) hr
  obtain ⟨avls', hSync, hM5'⟩ := syncM5ShadowRespC_eval_pure (I := aiAuthPrim.toIface)
    (AuthKindFuels.ofBudget S b).K_cap ckSt.mst (sA.1.2.2.2.2, sA.2) r.1 r.2 .v0 (.snd .v2)
    (.cons (embedVal RSM5 (Prod.map authRespToVal authM5StateToVal r))
      (.cons xAtom (.cons sA (.cons qAtom .nil))))
    hInv.m5_inv.ro_shadow hInv.m5_inv.val_eq rfl rfl hL' hRoS hRtS (by omega) (by omega)
  refine (bind_assoc _ _ _).trans ((congrArg (· >>= _) hSync).trans
    ((pure_bind _ _).trans ((pure_bind _ _).trans (Eq.trans ?_ (pure_bind _ _).symm))))
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v3]
  refine wrappedWithMst_kA_eq ⟨c, sA, ckSt, mkRecvQ k j ridx msg, hroom, hInv, kA, kS, hK⟩
    (embedVal authRespTy (authRespToVal r.1)) (embedVal authM5StateTy (authM5StateToVal r.2), avls')
    r.1 r.2 (rdec_embed_authResp S (mkRecvQ k j ridx msg) r.1) (by
      rw [hB0, hB1, hB2]
      exact hM5'.mono (le_refl _) (by omega) (by omega))

/-- Exact evaluation equivalence of `prfCkSend1KeyKindProg` with `prfCkSendClampedAdv`. -/
theorem prfCkSend1KeyKind_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1_1Chal : Bytes) :
    (prfCkSend1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal) =
    (prfCkSendClampedAdv S b A).dist mkSeedChal ck1_1Chal := by
  let F := AuthKindFuels.ofBudget S b
  unfold CostedReduction.eval prfCkSend1KeyKindProg prfCkSendClampedAdv
  simp only [ckSendKindInitC, Comp.eval, Expr.eval, Env.get, Expr.v0, bind_assoc, pure_bind]
  rw [show (.cons (mkSeedChal, ck1_1Chal) .nil : Env [embedTy (.prod (B 32) (B 32))]) =
      embedEnv (.cons (mkSeedChal, ck1_1Chal) .nil) from rfl,
    mapComp_eval tlAuthPrim _ (comp_queries_zero_of_zero (fun _ => rfl) _) _, bind_map_left]
  simp only [ckSendInitDslK, bindV, Comp.eval, samplePrim_index_eval, samplePrim_bool_eval,
    bind_assoc, pure_bind]
  refine bind_congr fun idx => bind_congr fun secb => ?_
  let W := ckSendSpec S secb idx (mkSeedChal, ck1_1Chal)
  dsimp only [CostedReduction.impl, Expr.eval, Env.get, Expr.v0]
  rw [show ckSendKindHandleC S F =
        wrappedKindHandleC W F (ckSendLegSendC S F.K_on F.K_ro) (ckSendArm_recv S F) by
      dsimp only [ckSendKindHandleC, ckSendBaseArmC, ckSendArm_send, syncCkSendShadowRespC,
        ckSendArm_roQuery, ckSendArm_roRootQuery, wrappedKindHandleC, wrappedBaseArmC,
        wrappedSyncArmC, W, ckSendSpec]
      rfl,
    show ckSendKindFinishC S F =
        liftM5Comp1 W.tl (W.liftBase (finalizeAuthM5ClosedKC true S F.K_on))
          (.pair (wrappedAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))) by
      dsimp only [ckSendKindFinishC, W, ckSendSpec]
      rfl]
  refine wrappedKindRun_eq W
    ⟨ckSendLegSendC S F.K_on F.K_ro, ckSendArm_recv S F, prfCkSendStepPrim S idx mkSeedChal ck1_1Chal,
      (fun q _ hq => by
        cases q with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hq
        | _ => rfl),
      (fun ckSt u sidx bu m0 m1 hL =>
        ckSendLegSendC_eval_aux S F.K_on F.K_ro secb idx (mkSeedChal, ck1_1Chal) ckSt u sidx bu m0 m1 hL),
      (fun _ _ ckSt hInv u sidx bu m0 m1 pS hpS =>
        wrappedSendStep_support W ckSt { ckSt with sendCount := ckSt.sendCount + 1 } u sidx bu m0 m1
          (fun p => sampleCkSendPrim idx ckSt.sendCount mkSeedChal ck1_1Chal p >>= fun pair =>
            finishPreparedSendCkPrim p pair.1 pair.2 ckSt.mst >>= fun res =>
              pure (res.1, ⟨res.2, ckSt.sendCount + 1⟩))
          hInv.m5_inv.lists rfl trivial
          (by
            cases sidx with
            | inl _ | inr _ => exact hpS)
          (fun p hRoS hRtS _ hpS => by
            simp only [finishPreparedSendCkPrim, mem_support_bind_iff, support_pure,
              Set.mem_singleton_iff] at hpS
            rcases hpS with ⟨pair, _, res, ⟨none | sp, _, hres⟩, rfl⟩
            · rcases (by simpa [support_pure] using hres : res = _) with rfl
              let ⟨hL', hRo', hRt'⟩ :=
                authM5ListsBounded_withCaches_step ckSt.mst hInv.m5_inv.lists hRoS hRtS
              exact ⟨hL', trivial, hRo', hRt'⟩
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
              rcases hres with ⟨mk, _, ct, _, rfl⟩
              obtain ⟨hL', hRo', hRt'⟩ := finishAuthM5SendNoP_step_bounded p p.isIdealSend pair.1
                pair.2 sp.2.1 sp.2.2 mk _ ct p.msgPlain ckSt.mst hInv.m5_inv.lists hRoS hRtS
              exact ⟨hL', trivial, hRo', hRt'⟩)),
      ckSendArm_recv_sim S b secb idx mkSeedChal ck1_1Chal⟩
    (runWithPrimStepM5 (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal))
    (fun _ _ => runWithPrimStepM5_pure _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inr _ _ _ _) A (AuthM5CkState.empty S secb) _
    (by
      simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero]
      rw [emptyAuthM5StateE_eval S]
      rfl) rfl trivial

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
  exact isQueryBoundP_unifLift_clamp
    (isQueryBoundP_bind_unifLift embedUnif (fun _ => rfl) fun uq _ _ => by
      rw [embedUnif_query_bind, bind_assoc, isQueryBoundP_query_bind_iff]
      simp only [isPrimQuery₀, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact Iff.rfl)
    b.q_total S.N_send_tot _ (prfCkSendReductionAuth1Key_bounded S b A mkSeedChal ck1_1Chal)

private theorem runWithPrimStepM5_ckSend_indep (S : Setup) (idx : ℕ) (mk1 ck1 mk2 ck2 : Bytes)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (rem : ℕ) (ckSt : AuthM5CkState S),
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rem →
      ckSt.sendCount + rem ≤ idx →
      runWithPrimStepM5 (prfCkSendStepPrim S idx mk1 ck1) oa ckSt =
      runWithPrimStepM5 (prfCkSendStepPrim S idx mk2 ck2) oa ckSt := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ _ _ _ => rfl
  | query_bind q k ih =>
    intro rem ckSt hRem hLe
    rw [isQueryBoundP_query_bind_iff] at hRem
    rcases q with uq | t
    · have hInl : isGameQuery (.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      rw [runWithPrimStepM5_query_bind_inl, runWithPrimStepM5_query_bind_inl]
      exact bind_congr fun u => ih u rem ckSt (by simpa [hInl] using hRem.2 u) hLe
    · have hInr : isGameQuery (.inr t : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < rem := hRem.1.resolve_left (by simp [hInr])
      have hStepEq : prfCkSendStepPrim S idx mk1 ck1 t ckSt =
          prfCkSendStepPrim S idx mk2 ck2 t ckSt := by
        have hLt : ckSt.sendCount < idx := by omega
        cases t with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => simp [prfCkSendStepPrim, sampleCkSendPrim, hLt]
        | _ => rfl
      rw [runWithPrimStepM5_query_bind_inr, runWithPrimStepM5_query_bind_inr, hStepEq]
      refine bind_congr_of_forall_mem_support _ fun r hr =>
        ih r.1 (rem - 1) r.2 (by simpa [hInr] using hRem.2 r.1) (by
          have hSc : r.2.sendCount ≤ ckSt.sendCount + 1 := by
            unfold prfCkSendStepPrim at hr
            cases t with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
              dsimp only at hr
              split_ifs at hr
              · exact (by simpa [support_pure] using hr : r = _) ▸ le_refl _
              · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨none | _, _, hr⟩
                · exact (by simpa [support_pure] using hr : r = _) ▸ le_refl _
                · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                  rcases hr with ⟨_, _, _, _, rfl⟩
                  exact le_refl _
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
              rcases (mem_support_bind_iff _ _ _).mp hr with ⟨none | _, _, hr⟩
              · exact (by simpa [support_pure] using hr : r = _) ▸ Nat.le_succ _
              · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, _, _, rfl⟩
                exact Nat.le_succ _
            | _ =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨_, _, rfl⟩
              exact Nat.le_succ _
          omega)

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
  rw [congrArg (PrfCkAdv.mk · 1 (primQueryBudget S b)) (funext₂ (prfCkSend1KeyKind_eval_eq S b A))]
  let body : ℕ → Bytes → Bytes → OracleComp PrimBaseSpec Bool := fun idx mk ck => do
    let secb ← embedUnif ($ᵗ Bool)
    let (b', finalSt) ← runWithPrimStepM5
      (prfCkSendStepPrim S idx mk ck) A.1.run (AuthM5CkState.empty S secb)
    finalizeAuthM5Prim S true secb b' finalSt.mst
  let E_real : ℕ → ProbComp Bool := fun idx =>
    sampleBytes32 >>= fun ck =>
      simulateQ (primBaseImpl P) (body idx (P.chainKdfSeed ck) (P.chainKdfNext ck))
  let E_rand : ℕ → ProbComp Bool := fun idx =>
    sampleBytes32 >>= fun r1 => sampleBytes32 >>= fun r2 =>
      simulateQ (primBaseImpl P) (body idx r1 r2)
  have hUnif {α} (m : ProbComp α) : simulateQ (primBaseImpl P) (embedUnif m) = m := by
    induction m using OracleComp.inductionOn with
    | pure _ => simp [embedUnif]
    | query_bind uq k ih =>
      rw [embedUnif_query_bind, simulateQ_query_bind]
      exact bind_congr ih
  have hDistEq (N : ℕ) (adv : PrfCkAdv)
      (hDist : ∀ mk ck, adv.dist mk ck = embedUnif (sampleIndexRange N) >>= fun idx => body idx mk ck) :
      𝒟[prfCkExp P adv] = 𝒟[($ᵗ Bool) >>= fun bit => sampleIndexRange N >>= fun idx =>
        (if bit then E_real idx else E_rand idx) >>= fun b' => pure (b' == bit)] := by
    refine evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
    have hSim (mk ck : Bytes) : simulateQ (primBaseImpl P) (adv.dist mk ck) =
        sampleIndexRange N >>= fun idx => simulateQ (primBaseImpl P) (body idx mk ck) := by
      rw [hDist mk ck, simulateQ_bind, hUnif]
    cases bit with
    | true =>
      simp only [↓reduceIte, pure_bind, hSim, E_real, bind_assoc]
      exact evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange N) _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hSim, E_rand, bind_assoc]
      rw [evalDist_bind_const sampleBytes32]
      exact (evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
        evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange N) _).trans
        (evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange N) _)
  have hZero : ∀ idx ≥ b.q_total, 𝒟[E_real idx] {true} = 𝒟[E_rand idx] {true} := fun idx hIdx => by
    have hBodyEq (mk ck : Bytes) : body idx mk ck = body idx [] [] := bind_congr fun secb => by
      rw [runWithPrimStepM5_ckSend_indep S idx mk ck [] [] A.1.run b.q_total
        (AuthM5CkState.empty S secb) A.2.2.2.2.2.1 (by simpa [AuthM5CkState.empty] using hIdx)]
    simp only [E_real, E_rand, hBodyEq, evalDist_bind_const sampleBytes32]
  unfold PrfChainKey
  rw [hDistEq S.N_send_tot (prfCkSendReductionAuth1Key S b A) (fun _ _ => rfl),
    hDistEq (min b.q_total S.N_send_tot) _ (fun _ _ => rfl)]
  exact boolBias_sampleIndexRange_le_min b.q_total S.N_send_tot E_real E_rand hZero

end CkSendSim

/-! ## Section 2: Send-Side `PrfMsgKeys` (`prfMkSend1KeyKindProg`) Simulation & Clamping -/

section MkSendSim

local notation "MkM" => OracleComp (PrimBaseSpec + prfMsgKeysSpec)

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

private def mkSendSpec (S : Setup) (secb : Bool) (idx : ℕ) :
    WrappedM5Spec S (PrimBaseSpec + prfMsgKeysSpec) (pqChalIface msgKeyPrfOracle) aiPrfMk
      slotOfSidTy (AuthM5MkState S) where
  tl := tlPrfMk
  liftP := embedPrim
  liftBase := liftPrimComp
  hLiftBase := fun c ρ => eval_liftPrimComp c ρ
  hLiftUnif := fun m => pqChalIface_liftP_eq m
  hLiftMap := fun f m => embedPrim_map f m
  hLiftSup := fun h => mem_support_embedPrim h
  secb := secb
  toVal := mkSendStToVal secb idx
  getMst := AuthM5MkState.mst
  withMst := fun mkSt m => { mkSt with mst := m }
  extraInv := fun n mkSt => mkSt.slotOfSid.length ≤ n
  hExtraMono := fun _ hle h => Nat.le_trans h hle

private theorem queryDeriveMk_eval_mkChalQ {Γ : List PT}
    (salt? : Expr pqxdhOps Γ (.opt (B 32))) (env : Env Γ) :
    (queryDeriveMk salt?).eval env =
      msgKeysToVal <$> mkChalQ (effectiveHkdfSaltBytes (salt?.eval env)) := by
  simp only [queryDeriveMk, Comp.eval, _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface,
    pqChalIface, msgKeyPrfOracle, saltKeyEnc, mkChalQ, map_eq_bind_pure_comp]
  rfl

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
      Prod.map msgKeysToVal m5MkSaltCacheToVal <$> evalTypeAMkChal idxV mkSt sessV saltV := by
  unfold evalTypeAMkChalKC evalTypeAMkChal lookupMkSlot
  have hFind : (eFind K_on (v slots) fun e => sidEq (.fst (v e)) (iasSid (v sess))).eval env =
      (mkSt.slotOfSid.find? (fun e => e.1 == sessV.sid)).map
        (fun p => (sessionIdToVal p.1, p.2)) := by
    simp only [eFind, v, Ext.step_wk, Ext.refl_wk, Expr.eval, hSl]
    rw [List.take_of_length_le (by simpa [slotOfSidToVal] using hSlotsLe)]
    simp only [slotOfSidToVal, List.find?_map, Function.comp_def]
    exact congrArg (Option.map _) (congrArg (fun p => mkSt.slotOfSid.find? p) (funext fun ⟨sid, _⟩ =>
      sidEq_eval (S := S) (.fst (.var .zero)) (iasSid (v sess)) _ sid sessV.sid rfl
        (by simp [iasSid, v, Ext.step_wk, Expr.eval, Env.get_succ, hSe, idealAuthSessionToVal])))
  simp only [caseOptV, Comp.eval, hFind]
  cases mkSt.slotOfSid.find? (fun e => e.1 == sessV.sid) with
  | none =>
    simp only [Option.map, bindV, Comp.eval, eval_liftPrimComp, queryPrim_eval, evalPrimQ, evalPrimOp,
      iasMkSeed, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, hM,
      authM5StateToVal, map_bind]
    rw [hSe, hSa, embedPrim_map, fgEmbedPrim_eq, bind_map_left]
    exact bind_congr (m := MkM) fun _ => rfl
  | some p =>
    rcases p with ⟨_, c⟩
    simp only [Option.map, letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      natLt_expr_eval, natEq_eval, v, Ext.step_wk, Ext.refl_wk, hIdx]
    by_cases hLt : c < idxV
    · simp only [hLt, decide_true, ↓reduceIte, sameSaltKeyE_eval, iasSpqrSalt?, Expr.eval,
        Env.get_succ, hSe, hSa, idealAuthSessionToVal]
      cases sameSaltKey saltV sessV.spqrSalt? with
      | true =>
        simp only [↓reduceIte, Expr.eval, iasMsgKeys, Env.get_succ, hSe, hM,
          idealAuthSessionToVal, authM5StateToVal, map_pure, Prod.map]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eval_liftPrimComp]
        rw [evalMkSaltCacheKC_eval K_on _ _ _ _ mkSt.mst.mkSaltCache sessV.sid
          (effectiveHkdfSaltBytes saltV) (by simp [Expr.eval, Env.get_succ, hM, authM5StateToVal])
          (by simp [iasSid, Expr.eval, Env.get_succ, hSe, idealAuthSessionToVal])
          (by simp [saltBytesE_eval, Expr.eval, Env.get_succ, hSa]) hMkcLe, embedPrim_map]
        rfl
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases (c == idxV) with
      | true =>
        simp only [↓reduceIte, bindV, Comp.eval, queryDeriveMk_eval_mkChalQ, map_bind,
          Expr.eval, Env.get_succ, hSa, hM, authM5StateToVal]
        exact bind_congr fun _ => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, eval_liftPrimComp,
          queryPrim_eval, evalPrimQ, evalPrimOp, iasMkSeed, Expr.eval, Env.get_succ, Env.get_zero,
          hM, authM5StateToVal, map_bind]
        rw [hSe, hSa, embedPrim_map, fgEmbedPrim_eq, bind_map_left]
        exact bind_congr (m := MkM) fun _ => rfl

private theorem mkSendLegSendC_eval_aux (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (u : Fin S.N_id) (sidx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegSendC S K_on K_ro sidx.isLeft).eval
      (.cons (mkSendStToVal secb idx mkSt,
        (u.val, (sidx.elim Fin.val Fin.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (mkSendQ u sidx bu m0 m1) mkSt := by
  cases hSidx : sidx with
  | inl i | inr i =>
    unfold mkSendLegSendC prfMkSendStepChal mkSendQ
    simp only [letV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, mkSendStToVal, Sum.elim]
    rw [Comp.eval, sendOpkCond_eval]
    simp only [Sum.isLeft, ↓reduceIte, Bool.false_eq_true]
    split_ifs
    · simp only [Comp.eval, Expr.eval, aNone, mkSendStToVal, authRespToVal, authRenc, map_pure, Prod.map]
      rfl
    · simp only [bindV, caseOptV, Comp.eval, eval_liftPrimComp]
      rw [prepareAuthM5SendKC_eval true S K_on K_ro _ (.bool false) _ _ _ mkSt.mst false u
        i.val (sidx.elim (.sendOPK u) (.sendNoOPK u)) bu m0 m1 rfl rfl rfl (by
          rw [hSidx]
          rfl) hLists, embedPrim_map]
      simp only [hSidx, Sum.elim, bind_map_left, map_bind]
      refine bind_congr fun p? => ?_
      cases p? with
      | none =>
        simp only [Option.map, Expr.eval, aNone, mkSendStToVal, authRespToVal, authRenc,
          map_pure, Prod.map]
        rfl
      | some pv =>
        simp only [Option.map, eval_letC, Comp.eval, eval_liftPrimComp, pmsIsIdeal, pmsFlags,
          pmsCk1_0, pmsRkCk, Expr.eval, Env.get_succ, Env.get_zero, preparedM5SendToVal, map_bind]
        refine (congrArg (· >>= _) ?_).trans (bind_congr fun ckP => ?_)
        · unfold sampleCkG3_7KC sampleCkG3_7Prim
          simp only [bindV, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
            Env.get_zero, samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp, fgEmbedPrim_eq]
          cases pv.isIdealSend with
          | false | true => rfl
        · unfold finishPreparedSendMkChalKC finishPreparedSendMkChal
          simp only [letV, bindV, caseOptV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots,
            mkStMst, mkStMk, pmsDrKey, pmsSpqrCoins, pmsKeys7, v, Ext.step_wk, Ext.refl_wk, Comp.eval,
            Expr.eval, Env.get_succ, Env.get_zero, eval_liftPrimComp, queryPrim_eval, evalPrimQ,
            evalPrimOp, drKeyToVal, drKeyV, map_bind]
          refine bind_congr fun sp? => ?_
          cases sp? with
          | none =>
            simp only [map_pure, Expr.eval, aNone, Prod.map, mkSendStToVal]
            rw [m5PersistPreparedSendE_eval _ _ _ mkSt.mst pv rfl rfl]
            rfl
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqMsg⟩
            refine (congrArg (· >>= _) (show _ = msgKeysToVal <$>
                sampleMkSendChal idx mkSt.sendCount pv.isIdealSend ckP.1 spqrSalt? from by
              unfold sampleMkSendChalKC sampleMkSendChal
              simp only [v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
                Env.get_zero, natLt_expr_eval, natEq_eval, sampleChal_eval, samplePrim_msgKeys80_eval,
                eval_liftPrimComp, queryPrim_eval, evalPrimQ, evalPrimOp, queryDeriveMk_eval_mkChalQ,
                fgEmbedPrim_eq]
              cases pv.isIdealSend with
              | false => rfl
              | true =>
                by_cases hLt : mkSt.sendCount < idx
                · simp only [hLt, decide_true, ↓reduceIte]
                  rfl
                · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  cases (mkSt.sendCount == idx) with
                  | true => rfl
                  | false => exact embedPrim_map _ _)).trans
              ((bind_map_left (m := MkM) _ _ _).trans (Eq.trans ?_ (map_bind _ _ _).symm))
            refine bind_congr (m := MkM) fun mk => ?_
            rw [firstMsgADE_eval]
            simp only [valToMsgKeys_msgKeysToVal, peIkAPk, pmsUEntry, pkbIkB, pmsBundle, pmsEphAPk,
              pmsKeys7, pmsMsgPlain, fgEmbedPrim_eq, Expr.eval, Env.get_succ, Env.get_zero,
              principalEntryToVal, preKeyBundleToVal, bundleV, map_bind]
            refine bind_congr (m := MkM) fun aeadCt => ?_
            simp only [map_pure]
            rw [finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckP.1 ckP.2 spqrSalt? pqMsg
              mk (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain
              mkSt.mst rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
            cases pv.isIdealSend with
            | false | true => rfl

private theorem mkSendLegRecvC_eval (S : Setup) (K_on K_ro : ℕ)
    (secb : Bool) (idx : ℕ) (mkSt : AuthM5MkState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ridx : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (hSlotsLe : mkSt.slotOfSid.length ≤ K_on)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro mkSt.mst) :
    (mkSendLegRecvC S K_on K_ro ridx.isLeft).eval
      (.cons (mkSendStToVal secb idx mkSt,
        (k.val, (j.val, (ridx.elim Fin.val Fin.val, preKeyMsgToVal msg)))) .nil) =
    Prod.map authRespToVal (mkSendStToVal secb idx) <$>
      prfMkSendStepChal S idx (mkRecvQ k j ridx msg) mkSt := by
  unfold mkSendLegRecvC
  simp only [letV, bindV, caseOptV, eval_letC, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst,
    mkStMk, v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    mkSendStToVal, eval_liftPrimComp]
  rw [show prfMkSendStepChal S idx (mkRecvQ k j ridx msg) mkSt =
      embedPrim (prepareAuthM5RecvIdxPrim true k j ridx msg mkSt.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt)
        | some p => evalAuthM5RecvScheduleMkChal idx mkSt p >>= fun sr =>
            embedPrim (p.tag.finishPrim true sr) >>= fun r => pure (r.1, { mkSt with mst := r.2 }) by
      cases ridx with
      | inl _ | inr _ => rfl,
    prepareAuthM5RecvKC_eval_idx true S K_on _ _ _ mkSt.mst k j ridx msg rfl rfl hLists,
    embedPrim_map, bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  cases p? with
  | none =>
    simp only [Option.map, Expr.eval, aNone, mkSendStToVal, authRespToVal, authRenc,
      map_pure, Prod.map]
    rfl
  | some p =>
    obtain ⟨hBase, hTag, _⟩ :=
      prepareAuthM5RecvIdxPrim_props true k j ridx msg mkSt.mst (mem_support_embedPrim hp?)
    simp only [Option.map, map_bind]
    refine (congrArg (· >>= _) (show _ = m5RecvSchedResToVal <$>
        evalAuthM5RecvScheduleMkChal idx mkSt p from by
      unfold evalRecvScheduleMkChalKC evalAuthM5RecvScheduleMkChal
      simp only [letV, caseOptV, eval_letC, Comp.eval, pmrMatched?, v, Ext.step_wk, Ext.refl_wk,
        Expr.eval, Env.get_succ, Env.get_zero, preparedM5RecvToVal]
      cases hM : p.matchedSess? with
      | none =>
        rw [eval_liftPrimComp, evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _
          { mkSt.mst with hyb := p.hstDec } p rfl (by simp [preparedM5RecvToVal, hM]) rfl
          hLists.irc_le (by simpa [hBase] using hLists.roCache_le)
          (by simpa [hBase] using hLists.rootRoCache_le), embedPrim_map]
        rfl
      | some sessV =>
        simp only [Option.map]
        cases hE : p.sameEph with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eval_liftPrimComp, evalRecvScheduleG3_7KC_eval K_on K_ro _ _ _
            { mkSt.mst with hyb := p.hstDec } p rfl (by simp [preparedM5RecvToVal, hM, hE]) rfl
            hLists.irc_le (by simpa [hBase] using hLists.roCache_le)
            (by simpa [hBase] using hLists.rootRoCache_le), embedPrim_map]
          rfl
        | true =>
          simp only [↓reduceIte]
          unfold evalTypeARecvMkChalKC evalTypeARecvMkChal
          simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, eval_liftPrimComp,
            queryPrim_eval, evalPrimQ, evalPrimOp, iasDrKey, pkmPqRatchetMsg, pmrMsg, v,
            Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
            idealAuthSessionToVal, drKeyToVal, drKeyV, preKeyMsgToVal, preKeyMsgV, map_bind]
          refine bind_congr fun sp? => ?_
          cases sp? with
          | none =>
            simp only [Option.map, Expr.eval, asRoCache, asRootRoCache, m5Base, m5Hyb, ahsBase,
              Env.get_succ, authM5StateToVal, authHybridStateToVal, authStateToVal, m5RecvSchedResToVal,
              map_pure]
            rfl
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩
            refine (congrArg (· >>= _) (evalTypeAMkChalKC_eval K_on _ _ _ _ _ _ idx mkSt sessV spqrSalt?
              rfl rfl rfl rfl rfl hSlotsLe hLists.mkc_le)).trans
              ((bind_map_left (m := MkM) _ _ _).trans (Eq.trans ?_ (map_bind _ _ _).symm))
            refine bind_congr (m := MkM) fun mkPair => ?_
            simp only [pkmAeadCt, fgEmbedPrim_eq, Expr.eval, Env.get_succ, Env.get_zero,
              valToMsgKeys_msgKeysToVal, Prod.map, map_bind]
            refine bind_congr (m := MkM) fun pt? => ?_
            cases pt? with
            | none | some _ =>
              simp only [Option.map, Expr.eval, asRoCache, asRootRoCache, m5Base, m5Hyb, ahsBase,
                iasRk1, iasCk1_1, Env.get_succ, authM5StateToVal, authHybridStateToVal,
                authStateToVal, m5RecvSchedResToVal, map_pure]
              rfl)).trans ((bind_map_left (m := MkM) _ _ _).trans ?_)
    refine bind_congr (m := MkM) fun sr => ?_
    refine (congrArg (· >>= _) ((congrArg embedPrim (finishAuthM5RecvKC_eval true S K_on _ _ _
      p.tag sr (by simp [preparedM5RecvToVal]) rfl
      (by simpa [hTag, hBase] using hLists.principals_le)
      (by simpa [hTag, hBase] using hLists.opkEntries_le)
      (by simpa [hTag, hBase] using hLists.sentOPKEvents_le)
      (by simpa [hTag, hBase] using hLists.sentNoOPKEvents_le))).trans
      (embedPrim_map _ _))).trans ((bind_map_left (m := MkM) _ _ _).trans (bind_congr fun _ => rfl))

private theorem evalAuthM5RecvScheduleMkChal_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (idx : ℕ) (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S)
    (hBase : p.hstDec.base = mkSt.mst.hyb.base)
    (hB : AuthM5ListsBounded nOn nRo nRoot mkSt.mst)
    {sr : AuthM5RecvScheduleRes S}
    (hsr : sr ∈ support (evalAuthM5RecvScheduleMkChal idx mkSt p)) :
    CacheStepAtMostOne mkSt.mst.hyb.base.roCache sr.2.1 ∧
    CacheStepAtMostOne mkSt.mst.hyb.base.rootRoCache sr.2.2.1 ∧
    sr.2.2.2.1.length ≤ nOn + 1 ∧ sr.2.2.2.2.length ≤ nOn + 1 := by
  have hG37 (h : sr ∈ support (embedPrim (spec := prfMsgKeysSpec)
      (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p))) :=
    evalAuthM5RecvScheduleG3_7Prim_bounded mkSt.mst p hB
      (by simpa only [evalAuthM5RecvScheduleG3_7Prim, hBase] using mem_support_embedPrim h)
  unfold evalAuthM5RecvScheduleMkChal at hsr
  cases hM : p.matchedSess? with
  | none => exact hG37 (by rwa [hM] at hsr)
  | some s =>
    rw [hM] at hsr
    cases hE : p.sameEph with
    | false => exact hG37 (by simpa [hE] using hsr)
    | true =>
      simp only [hE, ↓reduceIte, evalTypeARecvMkChal, mem_support_bind_iff] at hsr
      rcases hsr with ⟨none | _, _, hsr⟩
      · exact (by simpa [support_pure] using hsr : sr = _) ▸
          ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩
      · simp only [mem_support_bind_iff] at hsr
        rcases hsr with ⟨mkP, hmkP, pt?, _, hsr⟩
        have hMkc' : mkP.2.length ≤ nOn + 1 := by
          have hSame (m : OracleComp (PrimBaseSpec + prfMsgKeysSpec) MessageKeys)
              (h : mkP ∈ support (m >>= fun a => pure (a, mkSt.mst.mkSaltCache))) :
              mkP.2.length ≤ nOn + 1 := by
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
            rcases h with ⟨_, _, rfl⟩
            exact Nat.le_succ_of_le hB.mkc_le
          unfold evalTypeAMkChal at hmkP
          cases hLk : lookupMkSlot mkSt.slotOfSid s.sid with
          | none => exact hSame _ (by rwa [hLk] at hmkP)
          | some c =>
            simp only [hLk] at hmkP
            split_ifs at hmkP
            · exact (by simpa [support_pure] using hmkP : mkP = _) ▸ Nat.le_succ_of_le hB.mkc_le
            · exact evalMkSaltCache_length_le _ _ _ hB.mkc_le
                (mem_support_simulateQ _ _ (mem_support_embedPrim hmkP))
            · exact hSame _ hmkP
            · exact hSame _ hmkP
        cases pt? with
        | none | some _ =>
          exact (by simpa [support_pure] using hsr : sr = _) ▸
            ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, hMkc'⟩

/-- Exact evaluation equivalence of `prfMkSend1KeyKindProg` with `prfMkSendClampedAdv`. -/
theorem prfMkSend1KeyKind_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) () =
    (prfMkSendClampedAdv S b A).run := by
  let F := AuthKindFuels.ofBudget S b
  unfold CostedReduction.eval prfMkSend1KeyKindProg prfMkSendClampedAdv
  simp only [mkSendKindInitC, Comp.eval, Expr.eval, Env.get, Expr.v0, bind_assoc, pure_bind]
  refine (congrArg (· >>= _) (mapComp_eval tlPrfMk (mkSendInitDslK S b.q_total)
    (comp_queries_zero_of_zero (fun _ => rfl) _) (.cons () .nil))).trans
    ((bind_map_left (m := OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec)) _ _ _).trans ?_)
  simp only [mkSendInitDslK, bindV, Comp.eval, sampleChal_eval, samplePrim_index_eval,
    samplePrim_bool_eval, fgEmbedPrim_eq]
  refine (bind_assoc (m := MkM) _ _ _).trans (bind_congr (m := MkM) fun idx =>
    (bind_assoc (m := MkM) _ _ _).trans (bind_congr (m := MkM) fun secb =>
      (pure_bind (m := MkM) _ _).trans ?_))
  let W := mkSendSpec S secb idx
  dsimp only [CostedReduction.impl, Expr.eval, Env.get, Expr.v0]
  rw [show mkSendKindHandleC S F =
        wrappedKindHandleC W F (mkSendLegSendC S F.K_on F.K_ro) (mkSendArm_recv S F) by
      dsimp only [mkSendKindHandleC, mkSendBaseArmC, mkSendArm_send, syncMkSendShadowRespC,
        mkSendArm_roQuery, mkSendArm_roRootQuery, liftM5PrimChal1, wrappedKindHandleC,
        wrappedBaseArmC, wrappedSyncArmC, W, mkSendSpec]
      rfl,
    show mkSendKindFinishC S F =
        liftM5Comp1 W.tl (W.liftBase (finalizeAuthM5ClosedKC true S F.K_on))
          (.pair (wrappedAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0)))) by
      dsimp only [mkSendKindFinishC, liftM5PrimChal1, W, mkSendSpec]
      rfl]
  refine wrappedKindRun_eq W
    ⟨mkSendLegSendC S F.K_on F.K_ro, mkSendArm_recv S F, prfMkSendStepChal S idx,
      (fun q _ hq => by
        cases q with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hq
        | _ => rfl),
      (fun mkSt u sidx bu m0 m1 hL =>
        mkSendLegSendC_eval_aux S F.K_on F.K_ro secb idx mkSt u sidx bu m0 m1 hL),
      (fun _ _ mkSt hInv u sidx bu m0 m1 pS hpS =>
        wrappedSendStep_support W mkSt { mkSt with sendCount := mkSt.sendCount + 1 } u sidx bu m0 m1
          (fun p => embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckP =>
            finishPreparedSendMkChal idx mkSt.sendCount p ckP.1 ckP.2 mkSt)
          hInv.m5_inv.lists rfl (Nat.le_succ_of_le hInv.extra)
          (by
            cases sidx with
            | inl _ | inr _ => exact hpS)
          (fun p hRoS hRtS pS hpS => by
            simp only [finishPreparedSendMkChal, mem_support_bind_iff] at hpS
            rcases hpS with ⟨ckP, _, none | sp, _, hpS⟩
            · rcases (by simpa [support_pure] using hpS : pS = _) with rfl
              let ⟨hL', hRo', hRt'⟩ :=
                authM5ListsBounded_withCaches_step mkSt.mst hInv.m5_inv.lists hRoS hRtS
              exact ⟨hL', Nat.le_succ_of_le hInv.extra, hRo', hRt'⟩
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
              rcases hpS with ⟨mk, _, ct, _, rfl⟩
              obtain ⟨hL', hRo', hRt'⟩ := finishAuthM5SendNoP_step_bounded p p.isIdealSend ckP.1
                ckP.2 sp.2.1 sp.2.2 mk _ ct p.msgPlain mkSt.mst hInv.m5_inv.lists hRoS hRtS
              refine ⟨hL', ?_, hRo', hRt'⟩
              cases p.isIdealSend with
              | false => exact Nat.le_succ_of_le hInv.extra
              | true => exact Nat.succ_le_succ hInv.extra)),
      (fun ctx k j ridx msg ht hOn => by
        rcases ctx with ⟨c, sA, mkSt, t, hroom, hInv, kA, kS, hK⟩
        dsimp only [F] at ht ⊢
        subst ht
        obtain ⟨hOnB, hRoB, hRtB, _⟩ := hInv.counter.online_step_bounds hOn.1 hroom
        exact wrappedSyncArm_sim ⟨c, sA, mkSt, mkRecvQ k j ridx msg, hroom, hInv, kA, kS, hK⟩
          (mkSendLegRecvC S _ _ ridx.isLeft)
          (k.val, (j.val, (ridx.elim Fin.val Fin.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
          ((authCodec S).qenc (mkRecvQ k j ridx msg))
          (k.val, (j.val, (ridx.elim Fin.val Fin.val, preKeyMsgToVal msg))) _ hOn
          (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (projVal_preKeyMsgV msg))))
          (mkSendLegRecvC_eval S _ _ secb idx mkSt k j ridx msg
            (Nat.le_trans hInv.extra (by omega))
            (hInv.m5_inv.lists.mono (by omega) (by omega) (by omega)))
          fun pS hpS => by
            rw [(show prfMkSendStepChal S idx (mkRecvQ k j ridx msg) mkSt = _ by
                cases ridx with
                | inl _ | inr _ => rfl).trans
              (recvStep_bind_mst (embedPrim (prepareAuthM5RecvIdxPrim true k j ridx msg mkSt.mst))
                (evalAuthM5RecvScheduleMkChal idx mkSt)
                (fun p sr => embedPrim (p.tag.finishPrim true sr))
                mkSt.mst mkSt (fun m => { mkSt with mst := m }) rfl),
              mem_support_bind_iff] at hpS
            rcases hpS with ⟨r, hr, hpS⟩
            rcases (by simpa [support_pure] using hpS : pS = _) with rfl
            obtain ⟨hL', hRo', hRt'⟩ := wrappedRecvStep_support W k j ridx msg mkSt.mst
              (evalAuthM5RecvScheduleMkChal idx mkSt) hInv.m5_inv.lists
              (fun p hBase sr hsr =>
                evalAuthM5RecvScheduleMkChal_bounded idx mkSt p hBase hInv.m5_inv.lists hsr) hr
            exact ⟨hL', Nat.le_succ_of_le hInv.extra, hRo', hRt'⟩)⟩
    (runWithChalStepM5 (prfMkSendStepChal S idx))
    (fun _ _ => runWithChalStepM5_pure _ _ _)
    (fun uq _ _ => by
      rw [show pqPrfMkIface.fwdU uq =
          embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))) by
        simp only [embedPrim, embedUnif, liftComp, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        rfl]
      exact runWithChalStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithChalStepM5_query_bind_inr _ _ _ _) A (AuthM5MkState.empty S secb) _
    (by
      simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero]
      rw [emptyAuthM5StateE_eval S]
      rfl) rfl (Nat.zero_le _)

/-- Semantic query-budget compliance for the kind-split `mkSend` reduction. -/
theorem prfMkSend1KeyKind_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ({ run := (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()
       q_prf := S.N_recv_tot + 1
       q_prim := primQueryBudget S b } : PrfMsgKeysAdv).Bounded := by
  have hOrig := prfMkSendReductionAuth1Key_bounded S b A
  have hCl := prfMkSend1KeyKind_eval_eq S b A
  dsimp only [prfMkSendReductionAuth1Key] at hOrig
  exact ⟨hCl.symm ▸ isQueryBoundP_unifLift_clamp
      (lift := fun x => embedPrim (embedUnif x)) (p := fun q => q.isRight = true)
      (fun m f => isQueryBoundP_bind_embedPrim_embedUnif_iff (fun _ => by simp) m f _)
      b.q_total S.N_send_tot _ hOrig.1,
    hCl.symm ▸ isQueryBoundP_unifLift_clamp
      (lift := fun x => embedPrim (embedUnif x)) (p := fun q => isPrimQuery q = true)
      (fun m f => isQueryBoundP_bind_embedPrim_embedUnif_iff (fun _ => by simp [isPrimQuery]) m f _)
      b.q_total S.N_send_tot _ hOrig.2⟩

private theorem prfMkSendStepChal_zero_right_and_inv (S : Setup) (idx : ℕ)
    (t : AuthQuery S) (mkSt : AuthM5MkState S)
    (hLt : mkSt.sendCount < idx)
    (hSlots : ∀ e ∈ mkSt.slotOfSid, e.2 < mkSt.sendCount) :
    (prfMkSendStepChal S idx t mkSt).IsQueryBoundP (fun q => q.isRight = true) 0 ∧
    ∀ r ∈ support (prfMkSendStepChal S idx t mkSt),
      r.2.sendCount ≤ mkSt.sendCount + 1 ∧
      ∀ e ∈ r.2.slotOfSid, e.2 < r.2.sendCount := by
  have hPure0 {α} (a : α) := isQueryBoundP_pure (spec := PrimBaseSpec + prfMsgKeysSpec)
    (fun q => q.isRight = true) a 0
  have hBase : mkSt.sendCount + 1 ≤ mkSt.sendCount + 1 ∧
      ∀ e ∈ mkSt.slotOfSid, e.2 < mkSt.sendCount + 1 :=
    ⟨le_refl _, fun e he => Nat.lt_succ_of_lt (hSlots e he)⟩
  cases t with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    refine ⟨?_, fun r hr => ?_⟩
    · dsimp only [prfMkSendStepChal]
      split_ifs
      · exact hPure0 _
      · refine isQueryBoundP_embedPrim_bind_zero _ _ fun p? _ => ?_
        cases p? with
        | none => exact hPure0 _
        | some p =>
          refine isQueryBoundP_embedPrim_bind_zero _ _ fun _ _ =>
            isQueryBoundP_embedPrim_bind_zero _ _ fun sp? _ => ?_
          cases sp? with
          | none => exact hPure0 _
          | some _ =>
            refine isQueryBoundP_bind_zero ?_ fun _ _ => isQueryBoundP_embedPrim_bind_zero _ _ fun _ _ => hPure0 _
            cases p.isIdealSend with
            | false | true => simp [sampleMkSendChal, hLt, isQueryBoundP_embedPrim_zero_right]
    · dsimp only [prfMkSendStepChal] at hr
      split_ifs at hr
      · exact (by simpa [support_pure] using hr : r = _) ▸ hBase
      · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨none | p, _, hr⟩
        · exact (by simpa [support_pure] using hr : r = _) ▸ hBase
        · simp only [finishPreparedSendMkChal, mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, none | _, _, hr⟩
          · exact (by simpa [support_pure] using hr : r = _) ▸ hBase
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, _, _, rfl⟩
            refine ⟨le_refl _, fun e he => ?_⟩
            dsimp only at he ⊢
            split_ifs at he
            · rcases List.mem_cons.mp he with rfl | h
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hSlots e h)
            · exact Nat.lt_succ_of_lt (hSlots e he)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    refine ⟨isQueryBoundP_embedPrim_bind_zero _ _ fun p? _ => ?_, fun r hr => ?_⟩
    · cases p? with
      | none => exact hPure0 _
      | some p =>
        refine isQueryBoundP_bind_zero ?_ fun _ _ => isQueryBoundP_embedPrim_bind_zero _ _ fun _ _ => hPure0 _
        unfold evalAuthM5RecvScheduleMkChal
        cases p.matchedSess? with
        | none => exact isQueryBoundP_embedPrim_zero_right _
        | some s =>
          cases p.sameEph with
          | false => exact isQueryBoundP_embedPrim_zero_right _
          | true =>
            simp only [↓reduceIte, evalTypeARecvMkChal]
            refine isQueryBoundP_embedPrim_bind_zero _ _ fun sp? _ => ?_
            cases sp? with
            | none => exact hPure0 _
            | some _ =>
              refine isQueryBoundP_bind_zero ?_ fun _ _ =>
                isQueryBoundP_embedPrim_bind_zero _ _ fun pt? _ => by
                  cases pt? with
                  | none | some _ => exact hPure0 _
              unfold evalTypeAMkChal lookupMkSlot
              cases hF : mkSt.slotOfSid.find? (fun e => e.1 == s.sid) with
              | none => exact isQueryBoundP_embedPrim_bind_zero _ _ fun _ _ => hPure0 _
              | some e =>
                simp only [Option.map, lt_trans (hSlots e (List.mem_of_find?_eq_some hF)) hLt, ↓reduceIte]
                split_ifs
                · exact hPure0 _
                · exact isQueryBoundP_embedPrim_zero_right _
    · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨none | _, _, hr⟩
      · exact (by simpa [support_pure] using hr : r = _) ▸ ⟨Nat.le_succ _, hSlots⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        exact ⟨Nat.le_succ _, hSlots⟩
  | _ =>
    exact ⟨isQueryBoundP_embedPrim_bind_zero _ _ fun _ _ => hPure0 _, fun r hr => by
      simp only [prfMkSendStepChal, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩
      exact ⟨Nat.le_succ _, hSlots⟩⟩

private theorem runWithChalStepM5_mkSend_zero_right (S : Setup) (idx : ℕ) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (rem : ℕ) (mkSt : AuthM5MkState S),
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rem →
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
    · have hInl : isGameQuery (.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      rw [runWithChalStepM5_query_bind_inl, bind_assoc]
      exact isQueryBoundP_embedPrim_bind_zero _ _ fun u _ =>
        ih u rem mkSt (by simpa [hInl] using hRem.2 u) hLe hSlots
    · have hInr : isGameQuery (.inr t : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < rem := hRem.1.resolve_left (by simp [hInr])
      obtain ⟨hStep0, hStepInv⟩ := prfMkSendStepChal_zero_right_and_inv S idx t mkSt (by omega) hSlots
      rw [runWithChalStepM5_query_bind_inr, bind_assoc]
      exact isQueryBoundP_bind_zero hStep0 fun r hr =>
        let ⟨hSc, hSl'⟩ := hStepInv r hr
        ih r.1 (rem - 1) r.2 (by simpa [hInr] using hRem.2 r.1) (by omega) hSl'

/-- Clamping transfer for the send-side `PrfMsgKeys` reduction (`sampleIndexRange S.N_send_tot`
    advantage is bounded by `sampleIndexRange (min b.q_total S.N_send_tot)`). -/
theorem prfMkSend1KeyKind_le (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b) :
    PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤
    PrfMsgKeys P
      { run := (prfMkSend1KeyKindProg S b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } := by
  rw [congrArg (PrfMsgKeysAdv.mk · (S.N_recv_tot + 1) (primQueryBudget S b))
    (prfMkSend1KeyKind_eval_eq S b A)]
  let body : ℕ → OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool := fun idx => do
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (b', finalSt) ← runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)
    embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst)
  let mkImpl : Bool → Bytes →
      QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
    fun bit mkSeed => QueryImpl.mk fun (.derive salt) => do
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
    let mkSeed ← sampleBytes32
    let (b', _) ← (simulateQ ((primBaseImpl P).liftTarget
      (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + mkImpl bit mkSeed) (body idx)).run []
    return b'
  have hDistEq (N : ℕ) (adv : PrfMsgKeysAdv)
      (hRun : adv.run = embedPrim (embedUnif (sampleIndexRange N)) >>= body) :
      𝒟[prfMsgKeysExp P adv] = 𝒟[($ᵗ Bool) >>= fun bit => sampleIndexRange N >>= fun idx =>
        (if bit then E_bit true idx else E_bit false idx) >>= fun b' => pure (b' == bit)] := by
    refine evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
    simp only [hRun, simulateQ_bind_embedPrim_embedUnif, bind_assoc]
    rw [evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange N)]
    cases bit with
    | false | true =>
      simp only [E_bit, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      congr 1
  have hZero : ∀ idx ≥ b.q_total, 𝒟[E_bit true idx] {true} = 𝒟[E_bit false idx] {true} := fun idx hIdx =>
    congrArg (fun m => 𝒟[m] {true}) (bind_congr fun mkSeed => by
      dsimp only [E_bit]
      rw [simulateQ_eq_of_isQueryBoundP_right_zero P (mkImpl true mkSeed) (mkImpl false mkSeed)
        (body idx) ((isQueryBoundP_bind_embedPrim_embedUnif_iff (p := fun q => q.isRight = true)
          (fun _ => by simp) ($ᵗ Bool) _ 0).mpr fun secb _ =>
            runWithChalStepM5_mkSend_zero_right S idx secb A.1.run b.q_total
              (AuthM5MkState.empty S secb) A.2.2.2.2.2.1 (by simpa [AuthM5MkState.empty] using hIdx)
              (fun _ h => by simp [AuthM5MkState.empty] at h)) []])
  unfold PrfMsgKeys
  rw [hDistEq S.N_send_tot (prfMkSendReductionAuth1Key S b A) rfl,
    hDistEq (min b.q_total S.N_send_tot) _ rfl]
  exact boolBias_sampleIndexRange_le_min b.q_total S.N_send_tot (E_bit true) (E_bit false) hZero

end MkSendSim

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendSim
