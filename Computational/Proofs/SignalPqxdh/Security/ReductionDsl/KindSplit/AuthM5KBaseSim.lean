/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK

/-!
# Shared Simulation & Invariant Layer for Audit M5 Kind-Split Reductions

Exports the common simulation infrastructure reused by all six Audit M5 kind-split reductions
(`AuthM5KSend*` for `ckSend`/`mkSend`/`cpa`, `AuthM5KSlot*` for `ckRecv`/`mkRecv`, and
`AuthM5KInt*` for the 3-arm `prfHmac` multiplexer):
- generic runner couplings (`simulateQ_handlerImpl_eq_runWithPrimStepM5`,
  `simulateQ_handlerImpl_eq_runWithChalStepM5`, `boundedAdv_isQueryBoundP_auth`),
- atomic lift and shadow-RO simulation (`liftM5Comp1_eval`, `liftM5PrimChal1_eval`,
  `roM5ShadowArmC_sim_bind`, `roRootM5ShadowArmC_sim_bind`, `syncM5ShadowRespC_bind_congr`,
  `m5_online_arm_sim_bind`),
- evaluation-equivalence lemmas for every shared `pqxdhOps` block in `AuthM5KBase`
  (`m5InitPrin1KeyB`..`m5RegisterB`, `prepareAuthM5SendKC`, `finishAuthM5SendNoPE`,
  `finishNonIdealSendKC`, `finishUnifSendKC`, `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`,
  `evalIdealRootCacheKC`, `evalMkSaltCacheKC`, `evalCorruptedTailKC`, `finishRecvG3_7TailKC`,
  `evalRecvScheduleG3_7KC`, `finalizeAuthM5HybKC`, `finalizeAuthM5ClosedKC`),
- list-length and `CacheStepAtMostOne` preservation lemmas (`AuthM5ListsBounded`,
  `AuthM5ShadowInv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim

open OracleComp (bind_congr_of_forall_mem_support isQueryBoundP_pure isQueryBoundP_query_bind_iff
  liftComp)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred bumpPred_apply decPred
  isGamePred isQueryBoundP_coin_byPred isQueryBoundP_game_byPred isQueryBoundP_min
  mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift
  compRename_eval comp_queries_zero_of_zero embedBase embedEnv embedTy embedVal embedVal_projVal
  exprRename_eval mapComp mapComp_eval mapExpr mapExpr_eval mapSamp_eval projVal
  projVal_embedVal)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authRespAtomicTy emptyRoBothAvlE emptyRoBothAvlE_valid
  liftExpr1 liftExpr2 roAvlTy roBothAvlTy roListAtomicTy roRootAvlTy roRootListAtomicTy
  syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  CacheStepAtMostOne RoBothShadowRel atomRoCache atomRootRoCache authSimBounds authSimPred)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo (
  roRootShadowStepC_sim roShadowStepC_sim syncRoBothC_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  RSM5 authM5AtomicTy authM5ShadowStTy authM5StateToVal authM5StateTy bKeyEq bKeyToVal bKeyTy
  evalCorruptedTailKC evalIdealRootCacheKC evalMkSaltCacheKC evalRecvScheduleG3_7KC
  finalizeAuthM5BodyKC finalizeAuthM5ClosedKC finalizeAuthM5HybKC finishAuthM5RecvKC
  finishAuthM5SendNoPE finishNonIdealSendKC finishRecvG3_7TailKC finishUnifSendKC
  idealRootCacheToVal idealRootCacheTy isTargetB2RootKeyE liftM5Comp1 liftM5PrimChal1
  m5Base m5CorruptB m5EraseEventsE m5GenOpkB m5GenSpkB m5HasWonE m5Hyb m5InitPrin1KeyB
  m5MkSaltCacheToVal m5MkSaltCacheTy m5PersistPreparedSendE m5RecvSchedResToVal m5RecvSchedResTy
  m5RecvTagToVal m5RegisterB m5RoCacheE m5RootRoCacheE m5SetRoCacheE m5SetRootRoCacheE
  mkKeyEq mkKeyToVal mkKeyTy pmrHstDec pmrMatched? pmrMsg pmsBundle pmsCk1_0
  pmsDrKey pmsEkAPk pmsEphAPk pmsFlags pmsIsIdeal pmsKemCt pmsKeys7 pmsMsgPlain pmsRk1 pmsRkCk
  pmsSpqrCoins pmsUEntry prepareAuthM5RecvKC prepareAuthM5SendKC preparedM5RecvToVal
  preparedM5RecvTy preparedM5SendToVal preparedM5SendTy roCacheLegTy roM5ShadowArmC
  roRootM5ShadowArmC rootRoCacheLegTy syncM5ShadowRespC)
open _root_.Proofs.SignalPqxdh.Security (AuthM5RecvScheduleRes AuthM5RecvTag AuthM5State BKey
  MkKey PreparedAuthM5Recv PreparedAuthM5Send evalAuthM5RecvScheduleG3_7Prim
  evalCorruptedTailMuPrim evalIdealRootCache evalMkSaltCache evalSendDh4Prim finalizeAuthM5Prim
  finishAuthM5SendNoP finishNonIdealSendPrim finishRecvScheduleG3_7TailPrim finishUnifSendPrim
  prepareAuthM5RecvNoOPKPrim prepareAuthM5RecvOPKPrim prepareAuthM5SendPrim runWithChalStepM5
  runWithChalStepM5_pure runWithChalStepM5_query_bind_inl runWithChalStepM5_query_bind_inr
  runWithPrimStepM5 runWithPrimStepM5_pure runWithPrimStepM5_query_bind_inl
  runWithPrimStepM5_query_bind_inr sampleSendDrKeyPrim sampleSendRkPrim stepAuthM5OtherPrim)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Ty Var bundleOfV consumeFirstML drKeyOfV
  drKeyT handlerImpl hdrOfV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes DRKey
  MessageKeys OpkEntry PreKeyBundleInput PreKeyMsg PrimBaseSpec PrincipalEntry QueryBudget
  RecvdNoOPKEvent RecvdOPKEvent SessionId Setup authMaxMsgLen authMaxWireLen authSpec buildSecrets
  checkAndMarkKyberBaseKeySeen firstMsgAD sampleBytes32 sampleCoins32 sampleScalar32)
open _root_.SignalPqxdh.Costed (authCodec authRdec pqAuthPrimIface preKeyMsgOfV)
open _root_.SignalPqxdh.LegacyCosted (B ChallengerOracle PSamp authRenc bundleV drKeyV hdrV
  pqBytesOps pqChalIface pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security (IdealAuthSession embedUnif etmBody findMPrim hasBadSigAuth
  hasDuplicateBytes hasKemPkCollisionAuth mapMPrim primQ sampleKemKeyGenPrim)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (allHonestEcPksAuthPrim consumeFirstMPrim
  evalHkdfRoPure evalRootKdfRoPure hasBadKemShCrRecordsPure matchIdealAuthHandshakePrim)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Env.get_succ Env.get_zero Ext Ext.refl_wk
  Ext.step_wk PT aBundle aCorr aInitPrin aNone aPk aRecvHonest aRecvUnfresh aSendFresh
  aSendUnfresh ahsBase ahsIdealSessions ahsInitKemRecs ahsMk ahsRecvKemRecs ahsUpd
  allHonestEcPksAuthDslK asAdvKeys asHasWonAuth asOpkEntries asPrincipals asRecvdNoOPKEvents
  asRecvdOPKEvents asRoCache asRootRoCache asSecb asSentNoOPKEvents asSentOPKEvents asSessions
  asSpkBundles asUsedKyberTriples asUsedRecvNoOPK asUsedRecvOPK asUsedSendSessions aseEkASk
  authHybridStateToVal authHybridStateTy authRespToVal authRespTy authSessionEntryToVal
  authStateToVal authStateTy authSubHops1to3_mapMPrim_eq bindV boolBeq_eval boolOr boolOr_eval
  buMk buildSecretsE_eval bytesBeq_eval bytesLen bytesLen_eval caseOptV caseSumV catB
  checkAndMarkKyberUsed_length_le checkBundleProvenanceExactC_eval checkBundleSpkHonIdealC_eval
  consumeFirstML_eq_consumeFirstMPrim consumeFirstMPrim_map_congr consumeFirstMV drKeyToVal drKeyTy
  eAny eCaseOpt eCaseSum eFind eLet eMap encEC_eval encKEM_eval evalPrimOp evalPrimQ eval_letC
  eval_liftPrimComp findHonestC_eval findML_eq_findMPrim findMPrim_map findMV firstMsgADE_eval
  handshakeHdrTy hasBadKemShCrRecordsDsl hasBadKemShCrRecordsDsl_eval hasBadSigAuthDsl
  hasBadSigAuthDsl_eval hasDuplicateBytesDsl hasDuplicateBytesDsl_eval hasKemPkCollisionAuthDsl
  hasKemPkCollisionAuthDsl_eval hdrEkAPk hdrIkAPk hdrKemCt hdrOpkId? hdrPqspkId hdrSpkId
  hkdfRoC_eval iasCk1_1 iasDrKey iasEphAPk iasMkSeed iasRk1 iasSid idealAuthSessionToVal
  idealAuthSessionTy isSomeE isSomeE_eval koskBundleOkC_eval koskSenderOkC_eval kyberCheckE_eval
  letV liftPrimComp list_any_beq_eq_contains mapML_eq_mapMPrim mapMPrim_length_le_take mapMPrim_map
  matchIdealAuthHandshakeC matchIdealAuthHandshakeC_eval matchSentNoOPKC_eval matchSentOPKC_eval
  msgKeysToVal msgKeysTy nat2Eq_eval nat3Eq_eval natEq_eval notAllChallengedCleanDsl_eval
  oeConsumed oeMk oeOpkPk oeOpkSk oeUpd opkEntryToVal optFst optSnd optU32Eq_eval peCorrupted
  peIkAPk peIkSignPk peMk peSecIKA0 peSecIKAsign peUpd pkbIkB pkbOpkB? pkbPqspkB pkbPqspkId
  pkbPqspkSig pkbSpkB pkbSpkId pkbSpkSig pkmAeadCt pkmEphAPk pkmHdr pkmPqRatchetMsg
  preKeyBundleToVal preKeyBundleTy preKeyMsgToVal principalEntryToVal principalEntryTy
  queryPrim_eval recvFinishTagTy recvKemRecordToVal recvQTy recvdNoOPKEventToVal recvdOPKEventToVal
  resolveSigPkC_eval rkrMk rootRoC_eval samplePrim_bool_eval samplePrim_bytes32_eval
  samplePrim_drKey96_eval samplePrim_msgKeys80_eval samplePrim_random64_eval sbPqspkPk sbPqspkSk
  sbSpkPk sbSpkSk sendQTy sentNoOPKEventToVal sentOPKEventToVal sessionIdToVal sessionIdTy sidEq
  sidEq_eval snoMk soMk spkBundleEntryToVal takeKB take_min_map_of_le take_min_of_le u32Beq_eval
  u32OfNat_eval v valToMsgKeys_msgKeysToVal)

/-! ## Section 1: Generic Value Injectivity, Coupling, and Runner Simulation -/

theorem embedVal_inj {t : PT} : Function.Injective (embedVal t) :=
  fun _ _ h => by simpa [projVal_embedVal] using congrArg (projVal t) h

theorem drKeyToVal_inj : Function.Injective drKeyToVal := by
  intro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [drKeyToVal, drKeyV, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem rdec_embed_authResp (S : Setup) (t : AuthQuery S) (r : AuthResponse) :
    (authCodec S).rdec t (embedVal authRespTy (authRespToVal r)) = r := by
  cases r with
  | bundleResp b =>
    rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩
    cases opkB? with
    | none | some _ => simp [authCodec, authRdec, bundleOfV, embedVal, authRespToVal]
  | sendFreshResp m =>
    rcases m with ⟨⟨_, _, _, opkId?, _, _⟩, _, _, _⟩
    cases opkId? with
    | none | some _ => simp [authCodec, authRdec, preKeyMsgOfV, hdrOfV, embedVal, authRespToVal]
  | sendUnfreshResp dk _ _ m =>
    cases dk
    rcases m with ⟨⟨_, _, _, opkId?, _, _⟩, _, _, _⟩
    cases opkId? with
    | none | some _ =>
      simp [authCodec, authRdec, preKeyMsgOfV, hdrOfV, drKeyOfV, embedVal, authRespToVal]
  | dhSecretsResp _ _ _ _ => simp [authCodec, authRdec, embedVal, authRespToVal]
  | noneResp | initPrinResp _ _ | pkResp _ | corrResp _ _
  | recvHonestResp | recvUnfreshResp _ _ _ _ | drKeyResp _ | rootKdfResp _ _ => rfl

theorem bind_congr_of_map_eq_inj {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {ma : OracleComp spec α} {mb : OracleComp spec β}
    {f : α → γ} {g : β → γ}
    (hMap : f <$> ma = g <$> mb)
    (hInj : ∀ b1 ∈ support mb, ∀ b2 ∈ support mb, g b1 = g b2 → b1 = b2)
    {kA : α → OracleComp spec δ} {kB : β → OracleComp spec δ}
    (hK : ∀ a ∈ support ma, ∀ b ∈ support mb, f a = g b → kA a = kB b) :
    ma >>= kA = mb >>= kB := by
  classical
  let kMid : γ → OracleComp spec δ := fun c =>
    if h : ∃ b ∈ support mb, g b = c then kB (Classical.choose h) else ma >>= kA
  have hMem {α' : Type} (h : α' → γ) (m : OracleComp spec α') {y : γ} :
      y ∈ support (h <$> m) ↔ ∃ x ∈ support m, h x = y := by
    simp only [map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp_apply,
      mem_support_pure_iff, eq_comm]
  have hL : ma >>= kA = (f <$> ma) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support ma fun a ha => ?_
    have hex : ∃ b ∈ support mb, g b = f a := (hMem g mb).mp (hMap ▸ (hMem f ma).mpr ⟨a, ha, rfl⟩)
    simp only [hex, ↓reduceDIte]
    exact hK a ha _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.symm
  have hR : mb >>= kB = (g <$> mb) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support mb fun b hb => ?_
    have hex : ∃ b' ∈ support mb, g b' = g b := ⟨b, hb, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg kB (hInj b hb _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.symm)
  rw [hL, hMap, ← hR]

private theorem isQueryBoundP_of_imp {ι₀ : Type} {spec : OracleSpec ι₀} {α : Type}
    {oa : OracleComp spec α} {p p₀ : ι₀ → Prop} [DecidablePred p] [DecidablePred p₀]
    (himp : ∀ q, p q → p₀ q) {m : ℕ} (h₀ : oa.IsQueryBoundP p₀ m) :
    oa.IsQueryBoundP p m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x => exact isQueryBoundP_pure p x m
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₀ ⊢
    by_cases hp : p t
    · exact ⟨Or.inr (h₀.1.resolve_left (not_not.mpr (himp t hp))), fun u => by
        simpa [hp, himp t hp] using ih u (h₀.2 u)⟩
    · refine ⟨Or.inl hp, fun u => (ih u (h₀.2 u)).mono ?_⟩
      simp only [hp, ite_false]
      split
      · exact Nat.sub_le m 1
      · exact Nat.le_refl m

/-- Converts a `BoundedAdv (AuthAdversary S) b` into the four `AuthCoreKSimBase` query bounds. -/
theorem boundedAdv_isQueryBoundP_auth (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ j : Fin 4,
      A.1.run.IsQueryBoundP
        (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j) := by
  intro j
  obtain ⟨hRo, _, _, hRoRoot, hTot, hOn⟩ := A.2
  have hTotSub (p : AuthQuery S → Prop) [DecidablePred p] :
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) p) b.q_total :=
    isQueryBoundP_of_imp (fun q hq => by
      cases q with
      | inl _ => exact False.elim hq
      | inr _ => rfl) hTot
  have hMinGame (j : Fin 4) {p₀ : (unifSpec + authSpec S).Domain → Prop} [DecidablePred p₀] {n : ℕ}
      (hImp : ∀ q : AuthQuery S, authSimPred S j q → p₀ (.inr q)) (hBnd : A.1.run.IsQueryBoundP p₀ n) :
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j)) (min n b.q_total) :=
    isQueryBoundP_min (isQueryBoundP_of_imp (fun q hq => by
      cases q with
      | inl _ => exact False.elim hq
      | inr t => exact hImp t hq) hBnd) (hTotSub (authSimPred S j))
  match j with
  | ⟨0, _⟩ => exact hMinGame ⟨0, by omega⟩ (fun _ h => h) hOn
  | ⟨1, _⟩ => exact hMinGame ⟨1, by omega⟩ (fun _ h => h) hRo
  | ⟨2, _⟩ => exact hMinGame ⟨2, by omega⟩ (fun _ h => h) hRoRoot
  | ⟨3, _⟩ => exact hTotSub (authSimPred S ⟨3, by omega⟩)

/-- Generic lockstep induction equating `simulateQ (handlerImpl h)` to an abstract M5 runner
    (`runWithPrimStepM5` or `runWithChalStepM5`), shared by `AuthM5KBaseSim` and `AuthM5KSendSim`. -/
theorem simulateQ_handlerImpl_eq_runM5 {S : Setup} {b : QueryBudget}
    {ιT : Type} {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp T (AuthResponse × St))
    (runM5 : {γ : Type} → OracleComp (unifSpec + authSpec S) γ → St → OracleComp T (γ × St))
    (hPure : ∀ {γ} (a : γ) s, runM5 (pure a) s = pure (a, s))
    (hInl : ∀ {γ} uq (k : (unifSpec + authSpec S).Range (.inl uq) → OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S)
          (.inl uq)) >>= k) s = I.fwdU uq >>= fun u => runM5 (k u) s)
    (hInr : ∀ {γ} t (k : (unifSpec + authSpec S).Range (.inr t) → OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S)
          (.inr t)) >>= k) s = step t s >>= fun p => runM5 (k p.1) p.2)
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) → (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp T β) (kS : AuthResponse × St → OracleComp T β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j)) (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp T β) (fS : α × St → OracleComp T β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' → fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runM5 oa sS >>= fS) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c sA sS hc _ hInv fA fS hf
    simp only [simulateQ_pure, StateT.run_pure, hPure, pure_bind]
    exact hf c a sA sS hc hInv
  | query_bind q k ih =>
    intro c sA sS hc hRem hInv fA fS hf
    rcases q with uq | t
    · rw [hInl]
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, id_eq]
      exact bind_congr fun u => ih u c sA sS hc (isQueryBoundP_coin_byPred hRem u) hInv fA fS hf
    · obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hRem
      have hroom (j : Fin 4) (hp : authSimPred S j t) : c j + 1 ≤ authSimBounds b j := by
        have := hc j
        have := hpos j hp
        omega
      have hc' (j : Fin 4) : bumpPred (authSimPred S) c t j ≤ authSimBounds b j := by
        simp only [bumpPred_apply]
        split_ifs with hp
        · exact hroom j hp
        · exact hc j
      rw [hInr]
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, id_eq]
      exact hStep c sA sS t hc hroom hInv _ _ fun pA pS hR hInv' =>
        hR ▸ ih pS.1 (bumpPred (authSimPred S) c t) pA.2 pS.2 hc' (fun j => (hcont pS.1 j).mono (by
          simp only [decPred, bumpPred_apply]
          split_ifs
          · omega
          · exact le_refl _)) hInv' fA fS hf

/-- Generic coupling between `simulateQ (handlerImpl h)` (over any `Iface pqAtomicSig T`) and
    `runWithPrimStepM5` (when `T = PrimBaseSpec` and `I = pqAuthPrimIface`) under the 4-slot
    `authSimBounds` query budget. -/
theorem simulateQ_handlerImpl_eq_runWithPrimStepM5 {S : Setup} {b : QueryBudget}
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp PrimBaseSpec (AuthResponse × St))
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp PrimBaseSpec β)
        (kS : AuthResponse × St → OracleComp PrimBaseSpec β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
          Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp PrimBaseSpec β)
        (fS : α × St → OracleComp PrimBaseSpec β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' →
          fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runWithPrimStepM5 step oa sS >>= fS) :=
  simulateQ_handlerImpl_eq_runM5 h step (runWithPrimStepM5 step)
    (fun _ _ => runWithPrimStepM5_pure _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inr _ _ _ _) Inv hStep oa

/-- Generic coupling between `simulateQ (handlerImpl h)` (over any `PrimBaseSpec + CSpec` interface
    with matching `fwdU`, such as `pqPrfMkIface` or `pqPrfHmacIface`) and `runWithChalStepM5`. -/
theorem simulateQ_handlerImpl_eq_runWithChalStepM5 {S : Setup} {b : QueryBudget}
    {ιC : Type} {CSpec : OracleSpec.{0, 0} ιC}
    {I : Iface pqAtomicSig (PrimBaseSpec + CSpec)}
    (hFwdU : ∀ uq, I.fwdU uq = embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))))
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp (PrimBaseSpec + CSpec) (AuthResponse × St))
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp (PrimBaseSpec + CSpec) β)
        (kS : AuthResponse × St → OracleComp (PrimBaseSpec + CSpec) β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
          Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp (PrimBaseSpec + CSpec) β)
        (fS : α × St → OracleComp (PrimBaseSpec + CSpec) β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' →
          fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runWithChalStepM5 step oa sS >>= fS) :=
  simulateQ_handlerImpl_eq_runM5 h step (runWithChalStepM5 step)
    (fun _ _ => runWithChalStepM5_pure _ _ _)
    (fun uq _ _ => by
      rw [hFwdU uq]
      exact runWithChalStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithChalStepM5_query_bind_inr _ _ _ _) Inv hStep oa

/-! ## Section 2: Atomic Lift & M5 Projection / Setter Eval Lemmas -/

theorem liftExpr1_eval {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) AuthCoreK.wk1
    (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => nomatch w)]
  conv_lhs => rw [(embedVal_projVal a (argE.eval ρ)).symm]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

theorem liftExpr2_eval {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval (mapExpr e) AuthCoreK.wk2
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
      (fun v => by
        cases v with
        | zero => rfl
        | succ w =>
          cases w with
          | zero => rfl
          | succ u => nomatch u)]
  conv_lhs => rw [(embedVal_projVal a (arg0.eval ρ)).symm, (embedVal_projVal b (arg1.eval ρ)).symm]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

theorem liftM5Comp1_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5Comp1 tl c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [liftM5Comp1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tl c) (fun v => match v with | .zero => .zero)
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ)
    (fun vr => by
      cases vr with
      | zero => exact (embedVal_projVal a (e.eval ρ)).symm
      | succ v' => nomatch v')).trans ?_
  exact mapComp_eval tl c (comp_queries_zero_of_zero hZero c)
    (.cons (projVal a (e.eval ρ)) .nil)

theorem liftM5PrimChal1_eval {C : ChallengerOracle}
    {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tl c e).eval ρ =
      embedVal r <$> embedPrim (c.eval (.cons (projVal a (e.eval ρ)) .nil)) := by
  unfold liftM5PrimChal1
  rw [liftM5Comp1_eval tl hZero (liftPrimComp (C := C) c) e ρ, eval_liftPrimComp]

theorem embedVal_roCache (l : List (Bytes × DRKey)) :
    embedVal roCacheLegTy (l.map (Prod.map id drKeyToVal)) = l.map (Prod.map id drKeyToVal) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨sec, dk⟩
    cases dk
    simp only [List.map_cons, embedVal, embedBase, Prod.map, id_eq, drKeyToVal, drKeyV,
      List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem embedVal_rootRoCache (l : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    embedVal rootRoCacheLegTy l = l := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨⟨rk, dh⟩, ⟨r1, c1⟩⟩
    simp only [embedVal, embedBase, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem embedVal_authM5_roCache {S : Setup} (mst : AuthM5State S) :
    atomRoCache (embedVal authM5StateTy (authM5StateToVal mst)).1.1 =
      mst.hyb.base.roCache.map (Prod.map id drKeyToVal) := by
  simp only [authM5StateToVal, authHybridStateToVal, authStateToVal, embedVal, atomRoCache]
  exact embedVal_roCache mst.hyb.base.roCache

theorem embedVal_authM5_rootRoCache {S : Setup} (mst : AuthM5State S) :
    atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mst)).1.1 =
      mst.hyb.base.rootRoCache := by
  simp only [authM5StateToVal, authHybridStateToVal, authStateToVal, embedVal, atomRootRoCache]
  exact embedVal_rootRoCache mst.hyb.base.rootRoCache

theorem m5RoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RoCacheE mstE).eval ρ = atomRoCache (mstE.eval ρ).1.1 := by
  simp only [m5RoCacheE, liftExpr1_eval, asRoCache, m5Base, m5Hyb, ahsBase,
    Expr.eval, Env.get, atomRoCache]
  simpa [projVal] using embedVal_projVal roCacheLegTy (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem m5RootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RootRoCacheE mstE).eval ρ = atomRootRoCache (mstE.eval ρ).1.1 := by
  simp only [m5RootRoCacheE, liftExpr1_eval, asRootRoCache, m5Base, m5Hyb, ahsBase,
    Expr.eval, Env.get, atomRootRoCache]
  simpa [projVal] using
    embedVal_projVal rootRoCacheLegTy (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem m5HasWonE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) (mst : AuthM5State S)
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst)) :
    (m5HasWonE mstE).eval ρ = mst.hyb.base.hasWonAuth := by
  rw [m5HasWonE, liftExpr1_eval, hmst, projVal_embedVal]
  simp only [asHasWonAuth, m5Base, m5Hyb, ahsBase, authM5StateToVal, authHybridStateToVal,
    authStateToVal, Expr.eval, Env.get, embedVal]

theorem m5SetRoCacheE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (ρ : Env Γ) (mst : AuthM5State S) (rc' : List (Bytes × DRKey))
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst))
    (hro : roE.eval ρ = rc'.map (Prod.map id drKeyToVal)) :
    (m5SetRoCacheE mstE roE).eval ρ =
      embedVal authM5StateTy (authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc' } } }) := by
  rw [m5SetRoCacheE, liftExpr2_eval, hmst, hro, ← embedVal_roCache, projVal_embedVal, projVal_embedVal]
  rfl

theorem m5SetRootRoCacheE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (ρ : Env Γ) (mst : AuthM5State S) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst))
    (hroot : rootE.eval ρ = rrc') :
    (m5SetRootRoCacheE mstE rootE).eval ρ =
      embedVal authM5StateTy (authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }) := by
  rw [m5SetRootRoCacheE, liftExpr2_eval, hmst, hroot.trans (embedVal_rootRoCache rrc').symm,
    projVal_embedVal, projVal_embedVal]
  rfl

/-! ## Section 3: `AuthM5ListsBounded`, `AuthM5ShadowInv`, RO Arms & Shadow Sync -/

/-- Separate online (`nOn`) and random-oracle (`nRo`, `nRoot`) list length bounds on `AuthM5State S`. -/
structure AuthM5ListsBounded {S : Setup} (nOn nRo nRoot : ℕ) (mst : AuthM5State S) : Prop where
  principals_le       : mst.hyb.base.principals.length ≤ nOn
  spkBundles_le       : mst.hyb.base.spkBundles.length ≤ nOn
  opkEntries_le       : mst.hyb.base.opkEntries.length ≤ nOn
  sessions_le         : mst.hyb.base.sessions.length ≤ nOn
  usedSendSessions_le : mst.hyb.base.usedSendSessions.length ≤ nOn
  usedRecvOPK_le      : mst.hyb.base.usedRecvOPK.length ≤ nOn
  usedRecvNoOPK_le    : mst.hyb.base.usedRecvNoOPK.length ≤ nOn
  usedKyberTriples_le : mst.hyb.base.seenKyberBaseKeys.length ≤ nOn
  advKeys_le          : mst.hyb.base.advKeys.length ≤ nOn
  initKemRecs_le      : mst.hyb.initKemRecs.length ≤ nOn
  recvKemRecs_le      : mst.hyb.recvKemRecs.length ≤ nOn
  sentOPKEvents_le    : mst.hyb.base.sentOPKEvents.length ≤ nOn
  sentNoOPKEvents_le  : mst.hyb.base.sentNoOPKEvents.length ≤ nOn
  idealSessions_le    : mst.hyb.idealSessions.length ≤ nOn
  irc_le              : mst.idealRootCache.length ≤ nOn
  mkc_le              : mst.mkSaltCache.length ≤ nOn
  roCache_le          : mst.hyb.base.roCache.length ≤ nRo
  rootRoCache_le      : mst.hyb.base.rootRoCache.length ≤ nRoot

theorem AuthM5ListsBounded.empty (S : Setup) (secb : Bool) :
    AuthM5ListsBounded 0 0 0 (AuthM5State.empty S secb) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem AuthM5ListsBounded.mono {S : Setup} {nOn nOn' nRo nRo' nRoot nRoot' : ℕ}
    (hOn : nOn ≤ nOn') (hRo : nRo ≤ nRo') (hRt : nRoot ≤ nRoot')
    {mst : AuthM5State S} (h : AuthM5ListsBounded nOn nRo nRoot mst) :
    AuthM5ListsBounded nOn' nRo' nRoot' mst :=
  ⟨Nat.le_trans h.principals_le hOn, Nat.le_trans h.spkBundles_le hOn, Nat.le_trans h.opkEntries_le hOn,
   Nat.le_trans h.sessions_le hOn, Nat.le_trans h.usedSendSessions_le hOn, Nat.le_trans h.usedRecvOPK_le hOn,
   Nat.le_trans h.usedRecvNoOPK_le hOn, Nat.le_trans h.usedKyberTriples_le hOn, Nat.le_trans h.advKeys_le hOn,
   Nat.le_trans h.initKemRecs_le hOn, Nat.le_trans h.recvKemRecs_le hOn, Nat.le_trans h.sentOPKEvents_le hOn,
   Nat.le_trans h.sentNoOPKEvents_le hOn, Nat.le_trans h.idealSessions_le hOn, Nat.le_trans h.irc_le hOn,
   Nat.le_trans h.mkc_le hOn, Nat.le_trans h.roCache_le hRo, Nat.le_trans h.rootRoCache_le hRt⟩

theorem AuthM5ListsBounded.withCaches {S : Setup} {nOn nRo nRo' nRoot nRoot' : ℕ}
    {mst : AuthM5State S} (h : AuthM5ListsBounded nOn nRo nRoot mst)
    {rc' : List (Bytes × DRKey)} {rrc' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hRo' : rc'.length ≤ nRo') (hRt' : rrc'.length ≤ nRoot') :
    AuthM5ListsBounded nOn nRo' nRoot'
      { mst with hyb := { mst.hyb with base := { mst.hyb.base with
          roCache := rc', rootRoCache := rrc' } } } :=
  ⟨h.principals_le, h.spkBundles_le, h.opkEntries_le, h.sessions_le, h.usedSendSessions_le,
   h.usedRecvOPK_le, h.usedRecvNoOPK_le, h.usedKyberTriples_le, h.advKeys_le, h.initKemRecs_le,
   h.recvKemRecs_le, h.sentOPKEvents_le, h.sentNoOPKEvents_le, h.idealSessions_le, h.irc_le,
   h.mkc_le, hRo', hRt'⟩

/-- Combined shadow-state invariant linking an atomic `authM5ShadowStTy` value `ms` to an abstract
    `AuthM5State S`, with list-length bounds `(nOn, nRo, nRoot)` and AVL shadow coherence `cap`. -/
structure AuthM5ShadowInv {S : Setup} (cap nOn nRo nRoot : ℕ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) : Prop where
  val_eq    : ms.1 = embedVal authM5StateTy (authM5StateToVal mst)
  lists     : AuthM5ListsBounded nOn nRo nRoot mst
  ro_shadow : RoBothShadowRel cap ms.1.1.1 ms.2

theorem AuthM5ShadowInv.mono {S : Setup} {cap nOn nOn' nRo nRo' nRoot nRoot' : ℕ}
    (hOn : nOn ≤ nOn') (hRo : nRo ≤ nRo') (hRt : nRoot ≤ nRoot')
    {mst : AuthM5State S} {ms : authM5ShadowStTy.denote}
    (h : AuthM5ShadowInv cap nOn nRo nRoot mst ms) :
    AuthM5ShadowInv cap nOn' nRo' nRoot' mst ms :=
  ⟨h.val_eq, h.lists.mono hOn hRo hRt, h.ro_shadow⟩

theorem AuthM5ShadowInv.empty (S : Setup) (secb : Bool) (cap : ℕ) :
    AuthM5ShadowInv cap 0 0 0 (AuthM5State.empty S secb)
      (embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
        (emptyRoBothAvlE.eval (.nil : Env []))) := by
  refine ⟨rfl, AuthM5ListsBounded.empty S secb, ?_, ?_, ?_⟩
  · rw [embedVal_authM5_roCache, embedVal_authM5_rootRoCache]
    exact emptyRoBothAvlE_valid cap (.nil : Env [])
  · rw [embedVal_authM5_roCache]
    exact List.nodup_nil
  · rw [embedVal_authM5_rootRoCache]
    exact List.nodup_nil

private theorem roShadowArm_sim_bind_core {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {argTy vTy lTy aTy : Ty pqAtomicSig} {vS lS β : Type}
    (checkAuth : Bool) (cap : ℕ) {nOn nRo nRoot nRo' nRt' : ℕ}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (argE : Expr pqAtomicOps Γ argTy) (ρ : Env Γ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) (argV : argTy.denote)
    (q : AuthQuery S) (hmsE : msE.eval ρ = ms) (hargE : argE.eval ρ = argV)
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms) (hMono : nRo ≤ nRo' ∧ nRoot ≤ nRt')
    {stepC : Comp pqAtomicOps A.toIface (.prod authM5ShadowStTy argTy :: Γ) (.prod vTy (.prod lTy aTy))}
    {respE : Expr pqAtomicOps (.prod vTy (.prod lTy aTy) :: .prod authM5ShadowStTy argTy :: Γ) authRespAtomicTy}
    {updMstE : Expr pqAtomicOps (.prod vTy (.prod lTy aTy) :: .prod authM5ShadowStTy argTy :: Γ) authM5AtomicTy}
    {updAvlE : Expr pqAtomicOps (.prod vTy (.prod lTy aTy) :: .prod authM5ShadowStTy argTy :: Γ) roBothAvlTy}
    {rhs : OracleComp T (vS × lS)} {respOf : vS → AuthResponse} {updMst : lS → AuthM5State S}
    {enc : vS × lS → vTy.denote × lTy.denote} {Q : vTy.denote × lTy.denote × aTy.denote → Prop}
    (hStepSup : ∀ qa ∈ support (stepC.eval (.cons (ms, argV) ρ)), Q qa)
    (hMapEq : Prod.map id Prod.fst <$> stepC.eval (.cons (ms, argV) ρ) = enc <$> rhs)
    (hInj : Function.Injective enc)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS, (authCodec S).rdec q pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn nRo' nRt' pS.2 pA.2 → kA pA = kS pS)
    (hStepK : ∀ qa, Q qa → ∀ b : vS × lS, (qa.1, qa.2.1) = enc b →
      let ρ1 := Env.cons qa (.cons (ms, argV) ρ)
      respE.eval ρ1 = embedVal authRespTy (authRespToVal (respOf b.1)) ∧
      AuthM5ShadowInv cap nOn nRo' nRt' (updMst b.2) (updMstE.eval ρ1, updAvlE.eval ρ1)) :
    ((Comp.bind (.ret (.pair msE argE))
      (if checkAuth then
        .ite (m5HasWonE (.fst (.fst .v0))) (.ret (.pair aNoneAtomicE (.fst .v0)))
          (.bind stepC (.ret (.pair respE (.pair updMstE updAvlE))))
       else .bind stepC (.ret (.pair respE (.pair updMstE updAvlE))))).eval ρ >>= kA) =
      ((if checkAuth && mst.hyb.base.hasWonAuth then pure (.noneResp, mst)
        else rhs >>= fun p => pure (respOf p.1, updMst p.2)) >>= kS) := by
  rw [Comp.eval, Comp.eval, Expr.eval, hmsE, hargE, pure_bind]
  have hBody :
      ((Comp.bind stepC (.ret (.pair respE (.pair updMstE updAvlE)))).eval (.cons (ms, argV) ρ) >>= kA) =
        ((rhs >>= fun p => pure (respOf p.1, updMst p.2)) >>= kS) := by
    simp only [Comp.eval, Expr.eval, bind_assoc, pure_bind]
    refine bind_congr_of_map_eq_inj hMapEq (fun _ _ _ _ h => hInj h) fun qa hqa b _ hEq => ?_
    obtain ⟨hResp, hInv'⟩ := hStepK qa (hStepSup qa hqa) b hEq
    exact hK _ _ (hResp ▸ rdec_embed_authResp S q (respOf b.1)) hInv'
  cases checkAuth with
  | false => simpa using hBody
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval]
    change (if (m5HasWonE (.fst (.fst .v0))).eval (.cons (ms, argV) ρ) = true then _ else _) >>= kA = _
    rw [m5HasWonE_eval (.fst (.fst .v0)) (.cons (ms, argV) ρ) mst hInv.val_eq]
    cases mst.hyb.base.hasWonAuth with
    | true =>
      simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, ↓reduceIte, pure_bind]
      exact hK _ (.noneResp, mst) rfl (hInv.mono (le_refl _) hMono.1 hMono.2)
    | false => simpa using hBody

/-- Direct coupled step simulation for `roM5ShadowArmC` against `evalHkdfRoPure` over ANY
    atomic interface `A` with `A.fwdU = I.fwdU` (`aiAuthPrim`, `aiPrfMk`, `aiPrfHmac`). -/
theorem roM5ShadowArmC_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (hfwd : A.fwdU = I.fwdU)
    {S : Setup} (checkAuth : Bool) (cap : ℕ) {nOn nRo nRoot : ℕ}
    {Γ : List (Ty pqAtomicSig)} {β : Type}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) (sec : Bytes)
    (hmsE : msE.eval ρ = ms) (hsecE : secE.eval ρ = sec)
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms) (hCap : nRo + 1 ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roQuery sec) pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn (nRo + 1) nRoot pS.2 pA.2 →
      kA pA = kS pS) :
    ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ >>= kA) =
      ((if checkAuth && mst.hyb.base.hasWonAuth then pure (.noneResp, mst)
        else I.liftP (evalHkdfRoPure mst.hyb.base.roCache sec) >>= fun p =>
          pure (.drKeyResp p.1,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := p.2 } } })) >>= kS) := by
  unfold roM5ShadowArmC
  have hRoList : atomRoCache ms.1.1.1 = mst.hyb.base.roCache.map (Prod.map id drKeyToVal) :=
    hInv.val_eq ▸ embedVal_authM5_roCache mst
  have ⟨hStepMap, hStepSup⟩ :=
    roShadowStepC_sim A cap (atomRoCache ms.1.1.1) ms.2.1 sec
      (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
      (.cons (ms, sec) ρ) (.nil : Env [])
      hInv.ro_shadow.both_valid.ro_valid hInv.ro_shadow.ro_nodup
      (by
        rw [hRoList, List.length_map]
        exact Nat.le_trans (Nat.add_le_add_right hInv.lists.roCache_le 1) hCap)
      (m5RoCacheE_eval _ _) rfl rfl
  refine roShadowArm_sim_bind_core checkAuth cap msE secE ρ mst ms sec (.roQuery sec) hmsE hsecE
    hInv ⟨Nat.le_succ _, le_refl _⟩ (rhs := I.liftP (evalHkdfRoPure mst.hyb.base.roCache sec))
    (respOf := AuthResponse.drKeyResp)
    (updMst := fun rc' => { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc' } } })
    (enc := Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal))) hStepSup ?_ ?_ kA kS hK ?_
  · rw [hStepMap, hRoList, List.find?_map]
    unfold evalHkdfRoPure
    rw [show ((fun p : Bytes × drKeyTy.denote => p.1 == sec) ∘ Prod.map id drKeyToVal) =
        (fun (k, _) => k == sec) from rfl]
    cases mst.hyb.base.roCache.find? (fun (k, _) => k == sec) with
    | some _ => simp only [Option.map, Prod.map, id_eq, Iface.liftP, simulateQ_pure, map_pure]
    | none =>
      rw [mapSamp_eval hfwd .drKey96 .nil]
      simp only [Option.map, PSamp.run, Iface.liftP, map_eq_bind_pure_comp, simulateQ_bind,
        simulateQ_pure, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq,
        embedVal, embedBase, drKeyToVal, drKeyV, List.map_cons]
  · intro ⟨_, _⟩ ⟨_, _⟩ hEq
    exact Prod.ext (drKeyToVal_inj (Prod.mk.inj hEq).1)
      (List.map_injective_iff.mpr (fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Prod.ext (Prod.mk.inj h).1 (drKeyToVal_inj (Prod.mk.inj h).2)) (Prod.mk.inj hEq).2)
  · intro qa ⟨hLen, hValid', hNodup'⟩ ⟨dk, rc'⟩ hEq
    simp only [Prod.map, Prod.mk.injEq] at hEq
    let ρ1 : Env (.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) ::
        .prod authM5ShadowStTy (PB 192) :: Γ) := .cons qa (.cons (ms, sec) ρ)
    have hMst := m5SetRoCacheE_eval (.fst (.fst .v1)) (.fst (.snd .v0)) ρ1 mst rc' hInv.val_eq hEq.2
    have hRoEq : atomRoCache ((m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1).1.1 =
        qa.2.1 := by
      rw [hMst, embedVal_authM5_roCache, hEq.2]
    have hRtEq : atomRootRoCache ((m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1).1.1 =
        atomRootRoCache ms.1.1.1 := by
      rw [hMst, embedVal_authM5_rootRoCache, hInv.val_eq, embedVal_authM5_rootRoCache]
    refine ⟨?_, hMst, hInv.lists.withCaches (by
        rw [hRoList, hEq.2, List.length_map, List.length_map] at hLen
        exact Nat.le_trans hLen (Nat.add_le_add_right hInv.lists.roCache_le 1))
      hInv.lists.rootRoCache_le,
      ⟨⟨hRoEq.symm ▸ hValid', hRtEq.symm ▸ hInv.ro_shadow.both_valid.root_valid⟩,
        hRoEq.symm ▸ hNodup', hRtEq.symm ▸ hInv.ro_shadow.root_nodup⟩⟩
    rw [aDrKeyAtomicE, liftExpr1_eval,
      show (Expr.fst (O := pqAtomicOps) .v0).eval ρ1 = embedVal drKeyTy (drKeyToVal dk) by
        simpa [Expr.eval, Expr.v0, Env.get, drKeyToVal, drKeyV, embedVal, embedBase, ρ1] using hEq.1,
      projVal_embedVal]
    rfl

/-- Direct coupled step simulation for `roRootM5ShadowArmC` against `evalRootKdfRoPure` over ANY
    atomic interface `A` with `A.fwdU = I.fwdU` (`aiAuthPrim`, `aiPrfMk`, `aiPrfHmac`). -/
theorem roRootM5ShadowArmC_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (hfwd : A.fwdU = I.fwdU)
    {S : Setup} (checkAuth : Bool) (cap : ℕ) {nOn nRo nRoot : ℕ}
    {Γ : List (Ty pqAtomicSig)} {β : Type}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) (rk dh : Bytes)
    (hmsE : msE.eval ρ = ms) (hinpE : inpE.eval ρ = (rk, dh))
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms) (hCap : nRoot + 1 ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roRootQuery rk dh) pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn nRo (nRoot + 1) pS.2 pA.2 →
      kA pA = kS pS) :
    ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ >>= kA) =
      ((if checkAuth && mst.hyb.base.hasWonAuth then pure (.noneResp, mst)
        else I.liftP (evalRootKdfRoPure mst.hyb.base.rootRoCache rk dh) >>= fun p =>
          pure (.rootKdfResp p.1.1 p.1.2,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := p.2 } } })) >>= kS) := by
  unfold roRootM5ShadowArmC
  have hRtList : atomRootRoCache ms.1.1.1 = mst.hyb.base.rootRoCache :=
    hInv.val_eq ▸ embedVal_authM5_rootRoCache mst
  have ⟨hStepMap, hStepSup⟩ :=
    roRootShadowStepC_sim A cap (atomRootRoCache ms.1.1.1) ms.2.2 (rk, dh)
      (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
      (.cons (ms, (rk, dh)) ρ) (.nil : Env []) (fun _ => (.nil : Env []))
      hInv.ro_shadow.both_valid.root_valid hInv.ro_shadow.root_nodup
      (by
        rw [hRtList]
        exact Nat.le_trans (Nat.add_le_add_right hInv.lists.rootRoCache_le 1) hCap)
      (m5RootRoCacheE_eval _ _) rfl rfl
  refine roShadowArm_sim_bind_core checkAuth cap msE inpE ρ mst ms (rk, dh) (.roRootQuery rk dh)
    hmsE hinpE hInv ⟨le_refl _, Nat.le_succ _⟩
    (rhs := I.liftP (evalRootKdfRoPure mst.hyb.base.rootRoCache rk dh))
    (respOf := fun p => .rootKdfResp p.1 p.2)
    (updMst := fun rrc' => { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } })
    (enc := id) hStepSup ?_ Function.injective_id kA kS hK ?_
  · rw [hStepMap, hRtList, id_map]
    unfold evalRootKdfRoPure
    rw [show (fun p : (Bytes × Bytes) × (Bytes × Bytes) => p.1.1 == rk && p.1.2 == dh) =
      (fun (k, _) => k == (rk, dh)) from funext fun ⟨⟨_, _⟩, _⟩ => rfl]
    cases mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
    | some _ => simp only [Iface.liftP, simulateQ_pure]
    | none =>
      rw [mapSamp_eval hfwd .bytes32 .nil]
      simp only [PSamp.run, Iface.liftP, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure,
        bind_assoc, pure_bind, Function.comp_def, embedVal, embedBase]
  · intro qa ⟨hLen, hValid', hNodup'⟩ ⟨⟨rk1, ck1⟩, rrc'⟩ hEq
    simp only [id_eq, Prod.mk.injEq] at hEq
    let ρ1 : Env (.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) ::
        .prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ) := .cons qa (.cons (ms, (rk, dh)) ρ)
    have hMst := m5SetRootRoCacheE_eval (.fst (.fst .v1)) (.fst (.snd .v0)) ρ1 mst rrc' hInv.val_eq hEq.2
    have hRoEq : atomRoCache ((m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1).1.1 =
        atomRoCache ms.1.1.1 := by
      rw [hMst, embedVal_authM5_roCache, hInv.val_eq, embedVal_authM5_roCache]
    have hRtEq : atomRootRoCache ((m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1).1.1 =
        qa.2.1 := by
      rw [hMst, embedVal_authM5_rootRoCache, hEq.2]
    refine ⟨?_, hMst, hInv.lists.withCaches hInv.lists.roCache_le (by
        rw [hRtList, hEq.2] at hLen
        exact Nat.le_trans hLen (Nat.add_le_add_right hInv.lists.rootRoCache_le 1)),
      ⟨⟨hRoEq.symm ▸ hInv.ro_shadow.both_valid.ro_valid, hRtEq.symm ▸ hValid'⟩,
        hRoEq.symm ▸ hInv.ro_shadow.ro_nodup, hRtEq.symm ▸ hNodup'⟩⟩
    rw [aRootKdfAtomicE, liftExpr1_eval,
      show (Expr.fst (O := pqAtomicOps) .v0).eval ρ1 = embedVal (.prod (B 32) (B 32)) (rk1, ck1) by
        simpa [Expr.eval, Expr.v0, Env.get, embedVal, embedBase, ρ1] using hEq.1,
      projVal_embedVal]
    rfl

/-- Generic pure `O(log cap)` post-step AVL shadow sync for any atomic state wrapper carrying an
    embedded `authM5AtomicTy` component (`syncM5ShadowRespC`, `syncCkSendShadowRespC`, and
    `syncMkSendShadowRespC`). -/
theorem syncWrappedM5ShadowRespC_eval_pure {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {stTy : Ty pqAtomicSig} {St : Type} (cap : ℕ) {nOn' nRo' nRoot' : ℕ}
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) stTy →
      Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (toAtom : St → stTy.denote) (getMst : St → AuthM5State S)
    (hGetMstE : ∀ (rsm : authRespAtomicTy.denote × stTy.denote) (avls : roBothAvlTy.denote)
      (st' : St) (ρ : Env Γ), rsm.2 = toAtom st' →
      (getMstE (.snd (.fst .v0))).eval
        (@Env.cons _ _ (.prod (.prod authRespAtomicTy stTy) roBothAvlTy) (rsm, avls) ρ) =
        embedVal authM5StateTy (authM5StateToVal (getMst st')))
    (mst : AuthM5State S) (avls : roBothAvlTy.denote) (resp : AuthResponse) (st' : St)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap (embedVal authM5StateTy (authM5StateToVal mst)).1.1 avls)
    (hRsE : rsE.eval ρ = (embedVal authRespTy (authRespToVal resp), toAtom st'))
    (hBothE : roBothE.eval ρ = avls)
    (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' (getMst st'))
    (hRoStep : CacheStepAtMostOne mst.hyb.base.roCache (getMst st').hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne mst.hyb.base.rootRoCache (getMst st').hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (Comp.bind (.ret (.pair rsE roBothE))
        (.bind (syncRoBothC (I := I) cap
            (m5RoCacheE (getMstE (.snd (.fst .v0))))
            (m5RootRoCacheE (getMstE (.snd (.fst .v0)))) (.snd .v0))
          (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp), (toAtom st', avls')) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' (getMst st')
        (embedVal authM5StateTy (authM5StateToVal (getMst st')), avls') := by
  dsimp only [Comp.eval, Expr.eval]
  rw [hRsE, hBothE, pure_bind]
  have hMstE := hGetMstE (embedVal authRespTy (authRespToVal resp), toAtom st') avls st' ρ rfl
  obtain ⟨avls', hSync, hRel'⟩ :=
    syncRoBothC_sim (I := I) cap
      (embedVal authM5StateTy (authM5StateToVal mst)).1.1
      (embedVal authM5StateTy (authM5StateToVal (getMst st'))).1.1 avls
      (m5RoCacheE (getMstE (.snd (.fst .v0))))
      (m5RootRoCacheE (getMstE (.snd (.fst .v0)))) (.snd .v0)
      (.cons ((embedVal authRespTy (authRespToVal resp), toAtom st'), avls) ρ) hRel
      (by
        rw [embedVal_authM5_roCache, embedVal_authM5_roCache]
        rcases hRoStep with hEq | ⟨k, v, hNone, hEq⟩
        · exact Or.inl (congrArg _ hEq)
        · exact Or.inr ⟨k, drKeyToVal v, by
            simpa only [List.find?_map, Function.comp_def, Prod.map, id_eq, Option.isNone_map] using hNone,
            congrArg _ hEq⟩)
      (by simpa only [embedVal_authM5_rootRoCache] using hRtStep)
      (by simpa only [embedVal_authM5_roCache, List.length_map] using Nat.le_trans hLists'.roCache_le hRoCap)
      (by simpa only [embedVal_authM5_rootRoCache] using Nat.le_trans hLists'.rootRoCache_le hRtCap)
      (by rw [m5RoCacheE_eval, hMstE]) (by rw [m5RootRoCacheE_eval, hMstE]) rfl
  rw [hSync, pure_bind]
  exact ⟨avls', rfl, ⟨rfl, hLists', hRel'⟩⟩

/-- Deterministic post-step AVL sync lemma: given any `(resp, mst')` with `CacheStepAtMostOne` on
    both RO caches within capacity `cap`, `syncM5ShadowRespC` evaluates to `pure (respAtom, (mstAtom', avls'))`
    preserving `AuthM5ShadowInv`. -/
theorem syncM5ShadowRespC_eval_pure {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} (cap : ℕ) {nOn' nRo' nRoot' : ℕ}
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote)
    (resp : AuthResponse) (mst' : AuthM5State S)
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap ms.1.1.1 ms.2)
    (hValPre : ms.1 = embedVal authM5StateTy (authM5StateToVal mst))
    (hRsmE : rsmE.eval ρ = (embedVal authRespTy (authRespToVal resp),
                            embedVal authM5StateTy (authM5StateToVal mst')))
    (hBothE : roBothE.eval ρ = ms.2)
    (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' mst')
    (hRoStep : CacheStepAtMostOne mst.hyb.base.roCache mst'.hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne mst.hyb.base.rootRoCache mst'.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (syncM5ShadowRespC (I := I) cap rsmE roBothE).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp),
          (embedVal authM5StateTy (authM5StateToVal mst'), avls')) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' mst'
        (embedVal authM5StateTy (authM5StateToVal mst'), avls') :=
  syncWrappedM5ShadowRespC_eval_pure (I := I) cap id
    (fun m => embedVal authM5StateTy (authM5StateToVal m)) id
    (fun _ _ _ _ h => by
      dsimp only [id, Expr.eval, Env.get, Expr.v0]
      exact h) mst ms.2 resp mst' rsmE roBothE ρ
    (hValPre ▸ hRel) hRsmE hBothE hLists' hRoStep hRtStep hRoCap hRtCap

/-- One-stop online arm coupling: combines `liftM5Comp1` + `syncM5ShadowRespC` against ANY
    abstract `OracleComp T (AuthResponse × AuthM5State S)` without needing state injectivity. -/
theorem m5_online_arm_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {S : Setup} {a : PT} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (cap : ℕ) {nOn nRo nRoot nOn' nRo' nRoot' : ℕ}
    (c : Comp pqxdhOps I [a] RSM5)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy authM5AtomicTy :: Γ) roBothAvlTy)
    (ρ : Env Γ) (mst : AuthM5State S) (ms : authM5ShadowStTy.denote)
    (t : AuthQuery S) (mS : OracleComp T (AuthResponse × AuthM5State S))
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms)
    (hBothE : ∀ rsm, roBothE.eval (.cons rsm ρ) = ms.2)
    (hEval : c.eval (.cons (projVal a (argE.eval ρ)) .nil) =
      Prod.map authRespToVal authM5StateToVal <$> mS)
    (hSup : ∀ pS ∈ support mS,
      AuthM5ListsBounded nOn' nRo' nRoot' pS.2 ∧
      CacheStepAtMostOne mst.hyb.base.roCache pS.2.hyb.base.roCache ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache pS.2.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn' nRo' nRoot' pS.2 pA.2 →
      kA pA = kS pS) :
    (((liftM5Comp1 tl c argE).bind (syncM5ShadowRespC (I := A.toIface) cap .v0 roBothE)).eval ρ >>= kA) =
      (mS >>= kS) := by
  simp only [Comp.eval, bind_assoc]
  rw [liftM5Comp1_eval tl hZero c argE ρ, hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support mS fun pS hpS => ?_
  rcases hSup pS hpS with ⟨hLists', hRoStep, hRtStep⟩
  obtain ⟨avls', hSync, hInv'⟩ :=
    syncM5ShadowRespC_eval_pure (I := A.toIface) cap mst ms pS.1 pS.2 .v0 roBothE
      (.cons (embedVal RSM5 (Prod.map authRespToVal authM5StateToVal pS)) ρ)
      hInv.ro_shadow hInv.val_eq rfl (hBothE _) hLists' hRoStep hRtStep hRoCap hRtCap
  rw [hSync, pure_bind]
  exact hK _ pS (rdec_embed_authResp S t pS.1) hInv'

/-! ## Section 4: `pqxdhOps` Expression & Base Handler Simulation Lemmas -/

private theorem vector_toList_beq_eq {n : ℕ} (a b : List.Vector UInt8 n) :
    (a.toList == b.toList) = (a == b) :=
  Bool.eq_iff_iff.mpr ((beq_iff_eq.trans ⟨List.Vector.eq a b, congrArg List.Vector.toList⟩).trans
    beq_iff_eq.symm)

private theorem take_map_of_le {α β : Type} (f : α → β) {K : ℕ} {l : List α} (h : l.length ≤ K) :
    (l.map f).take K = l.map f :=
  List.take_of_length_le (by simpa using h)

private theorem sender_uncorr_caseOpt_eval {Γ : List PT}
    (sender? : Option (ℕ × PrincipalEntry)) (eTail : Env Γ) :
    (eCaseOpt (.var .zero) (.bool false) fun sP => (peCorrupted (Expr.var sP).snd).not).eval
      (@Env.cons _ _ (.opt (.prod .nat principalEntryTy))
        (Option.map (Prod.map id principalEntryToVal) sender?) eTail) =
      match sender? with
      | some (_, sE) => !sE.corrupted
      | none => false :=
  match sender? with
  | none => rfl
  | some (_, _) => rfl

theorem bKeyEq_eval {S : Setup} {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) (env : Env Γ)
    (ka kb : BKey S) (ha : a.eval env = bKeyToVal ka) (hb : b.eval env = bKeyToVal kb) :
    (bKeyEq a b).eval env = (ka == kb) := by
  simp only [bKeyEq, eLet, eCaseSum, Expr.eval, ha, hb]
  cases ka with
  | inl x =>
    cases kb with
    | inl y =>
      simp only [bKeyToVal, Expr.eval, Env.get, v, Ext.wk, bytesBeq_eval]
      rw [sidEq_eval (S := S) (.fst (.var (.succ .zero))) (.fst (.var .zero)) _ x.1 y.1 rfl rfl]
      rfl
    | inr _ => rfl
  | inr x =>
    cases kb with
    | inl _ => rfl
    | inr y =>
      simp only [bKeyToVal, Expr.eval, Env.get, v, Ext.wk, bytesBeq_eval]
      rfl

theorem mkKeyEq_eval {S : Setup} {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) (env : Env Γ)
    (ka kb : MkKey S) (ha : a.eval env = mkKeyToVal ka) (hb : b.eval env = mkKeyToVal kb) :
    (mkKeyEq a b).eval env = (ka == kb) := by
  rcases ka with ⟨b1, s1⟩
  rcases kb with ⟨b2, s2⟩
  simp only [mkKeyEq, Expr.eval, bytesBeq_eval]
  rw [bKeyEq_eval (.fst a) (.fst b) env b1 b2 (by simp [Expr.eval, ha]) (by simp [Expr.eval, hb])]
  simp only [ha, hb, mkKeyToVal]
  rw [vector_toList_beq_eq]
  rfl

theorem isTargetB2RootKeyE_eval {S : Setup} {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (target? : Option (BKey S)) (rkVal : Bytes)
    (htk : tk?.eval env = target?.map bKeyToVal) (hrk : rk.eval env = rkVal) :
    (isTargetB2RootKeyE tk? rk).eval env =
      match target? with
      | some (.inr (rkT, _)) => rkT == rkVal
      | _ => false := by
  simp only [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, Expr.eval, Env.get, v, Ext.wk, htk, hrk]
  cases target? with
  | none => rfl
  | some bk =>
    cases bk with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨rkT, dhT⟩
      simp [bKeyToVal, bytesBeq_eval, Expr.eval]

theorem m5EraseEventsE_eval {S : Setup} {Γ : List PT}
    (m : Expr pqxdhOps Γ authM5StateTy) (env : Env Γ) (mst : AuthM5State S)
    (hm : m.eval env = authM5StateToVal mst) :
    (m5EraseEventsE m).eval env =
      authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with
            sentOPKEvents := [], sentNoOPKEvents := [],
            recvdOPKEvents := [], recvdNoOPKEvents := [] } } } := by
  simp only [m5EraseEventsE, eLet, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ,
    Env.get_zero, hm]
  rfl

theorem m5PersistPreparedSendE_eval {S : Setup} {Γ : List PT}
    (mstE : Expr pqxdhOps Γ authM5StateTy) (pE : Expr pqxdhOps Γ preparedM5SendTy)
    (env : Env Γ) (mst : AuthM5State S) (p : PreparedAuthM5Send S)
    (hm : mstE.eval env = authM5StateToVal mst) (hp : pE.eval env = preparedM5SendToVal p) :
    (m5PersistPreparedSendE mstE pE).eval env =
      authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with
            roCache := p.roCache', rootRoCache := p.rootRoCache' } } } := by
  simp only [m5PersistPreparedSendE, eLet, v, Ext.refl_wk, Expr.eval, Env.get_zero, hm, hp]
  rfl

theorem finishAuthM5SendNoPE_eval {S : Setup} {Γ : List PT}
    (pE : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeedE ck1_1E : Expr pqxdhOps Γ (B 32))
    (spqrSalt?E : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsgE : Expr pqxdhOps Γ (B authMaxWireLen))
    (mkE : Expr pqxdhOps Γ msgKeysTy)
    (adE : Expr pqxdhOps Γ (B 8318))
    (aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlainE : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mstE : Expr pqxdhOps Γ authM5StateTy)
    (env : Env Γ) (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt msgPlain : Bytes) (mst : AuthM5State S)
    (hp : pE.eval env = preparedM5SendToVal p)
    (hms : mkSeedE.eval env = mkSeed) (hc1 : ck1_1E.eval env = ck1_1)
    (hsalt : spqrSalt?E.eval env = spqrSalt?) (hpq : pqMsgE.eval env = pqMsg)
    (hmk : mkE.eval env = msgKeysToVal mk) (had : adE.eval env = ad)
    (hct : aeadCtE.eval env = aeadCt) (hmp : msgPlainE.eval env = msgPlain)
    (hmst : mstE.eval env = authM5StateToVal mst) :
    (finishAuthM5SendNoPE pE mkSeedE ck1_1E spqrSalt?E pqMsgE mkE adE aeadCtE msgPlainE mstE).eval env =
      Prod.map authRespToVal authM5StateToVal
        (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
          p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
          mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain
          p.roCache' p.rootRoCache' mst) := by
  unfold finishAuthM5SendNoPE finishAuthM5SendNoP
  simp only [eLet, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
    hp, hms, hc1, hsalt, hpq, hmk, had, hct, hmp, hmst]
  simp only [ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, pmsKeys7, pmsEkAPk,
    pmsKemCt, pmsRk1, pmsRkCk, peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    soMk, snoMk, aSendFresh, aSendUnfresh, isSomeE, optFst, optSnd, asSecb, asHasWonAuth,
    asPrincipals, asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK,
    asUsedRecvNoOPK, asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents,
    asRecvdNoOPKEvents, asAdvKeys, eCaseOpt, v, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
    bytesBeq_eval, preparedM5SendToVal, authM5StateToVal, authHybridStateToVal, authStateToVal,
    principalEntryToVal, preKeyBundleToVal, bundleV, msgKeysToVal, drKeyToVal, Prod.map]
  cases p.bundle.opkB? with
  | none | some _ =>
    cases p.peerPrincipal? with
    | none | some _ =>
      cases p.isIdealSend with
      | false | true =>
        simp [Option.isSome, authRespToVal, authRenc, principalEntryToVal, bne, drKeyV]

private theorem m5_checkAuth_gate {S : Setup} {α : Type} {τ : PT}
    (toVal : α → τ.denote) (checkAuth : Bool)
    {Δ : List PT} (env : Env Δ) (m : AuthM5State S)
    (noneE : Expr pqxdhOps (authStateTy :: Δ) τ) (noneV : α)
    (hNone : noneE.eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) = toVal noneV)
    (body : Comp pqxdhOps pqPrimIface (authStateTy :: Δ) τ)
    (rhs : OracleComp PrimBaseSpec α)
    (hBody : body.eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      toVal <$> rhs) :
    ((if checkAuth = true then fun b =>
        .ite (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy))) (.ret noneE) b
      else id) body).eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      toVal <$>
        (if (checkAuth && m.hyb.base.hasWonAuth) = true then pure noneV else rhs) := by
  cases checkAuth with
  | false => simpa using hBody
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval, show (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy))).eval
      (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) = m.hyb.base.hasWonAuth from rfl]
    cases m.hyb.base.hasWonAuth with
    | true => simp only [↓reduceIte, Comp.eval, hNone, map_pure]
    | false => simpa using hBody

private theorem m5_other_gate {S : Setup} (checkAuth : Bool) {Γ₁ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) [h₁ : Ext Γ₁ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (body : Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RSM5)
    (rhs : OracleComp PrimBaseSpec (AuthResponse × AuthM5State S))
    (hBody : body.eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      Prod.map authRespToVal authM5StateToVal <$> rhs) :
    (letV (m5Base (v mst)) fun st =>
      (if checkAuth then fun b => .ite (asHasWonAuth (v st)) (.ret (.pair aNone (v mst))) b
       else id) body).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        (if (checkAuth && m.hyb.base.hasWonAuth) = true then pure (.noneResp, m) else rhs) := by
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  exact m5_checkAuth_gate (Prod.map authRespToVal authM5StateToVal) checkAuth env m
    (.pair aNone (v mst)) (.noneResp, m)
    (by simp [aNone, v, Expr.eval, hm, authRespToVal, authRenc, Prod.map]) body rhs hBody

theorem m5InitPrin1KeyB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hu : Env.get env (h₂.wk u) = uv.val)
    (hPrin : m.hyb.base.principals.length ≤ K) :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.initPrin uv) m := by
  unfold m5InitPrin1KeyB stepAuthM5OtherPrim
  refine m5_other_gate checkAuth mst env m hm _ _ ?_
  simp only [eAny, bindV, v, m5Hyb, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, asPrincipals,
    Comp.eval, Expr.eval, natEq_eval, samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hm, hu, authStateToVal,
    take_map_of_le _ hPrin, List.any_map, Function.comp_def, Prod.map, id_eq, sampleScalar32]
  split
  · simp [aNone, Expr.eval, authRespToVal, authRenc]
  · simp only [map_bind, map_pure]
    exact bind_congr (m := OracleComp PrimBaseSpec) fun _ => bind_congr fun _ =>
      congrArg pure (Prod.ext (by simp [aInitPrin, Expr.eval, authRespToVal, authRenc]) rfl)

theorem m5CorruptB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hu : Env.get env (h₂.wk u) = uv.val)
    (hPrin : m.hyb.base.principals.length ≤ K) :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.corruptIK uv) m := by
  unfold m5CorruptB stepAuthM5OtherPrim
  refine m5_other_gate checkAuth mst env m hm _ _ ?_
  simp only [caseOptV, eFind, v, m5Hyb, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    asPrincipals, Comp.eval, Expr.eval, natEq_eval, Ext.step_wk, Ext.refl_wk, Env.get_succ,
    Env.get_zero, hm, hu, authStateToVal, take_map_of_le _ hPrin, List.find?_map, Function.comp_def,
    Prod.map, id_eq]
  cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
  | none => simp [aNone, Expr.eval, authRespToVal, authRenc]
  | some p =>
    simp only [Option.map, Prod.map, id_eq, map_pure]
    refine congrArg pure (Prod.ext
      (by simp [aCorr, peSecIKA0, peSecIKAsign, Expr.eval, principalEntryToVal, authRespToVal, authRenc])
      (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) rfl) rfl))
    simp only [eMap, peUpd, peMk, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk,
      Expr.eval, natEq_eval, Env.get_succ, Env.get_zero, hu, authM5StateToVal, authHybridStateToVal,
      authStateToVal, take_map_of_le _ hPrin, List.map_map, Function.comp_def, Prod.map, id_eq]
    refine List.map_congr_left fun ⟨i, pe⟩ _ => ?_
    cases (i == uv.val) with
    | false | true => rfl

theorem m5GenSpkB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id) (jv : Fin S.N_recv)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, jv.val))
    (hPrin : m.hyb.base.principals.length ≤ K) (hSpk : m.hyb.base.spkBundles.length ≤ K) :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.genSPK uv jv) m := by
  unfold m5GenSpkB stepAuthM5OtherPrim
  refine m5_other_gate checkAuth mst env m hm _ _ ?_
  simp only [eAny, eFind, caseOptV, bindV, v, m5Hyb, ahsInitKemRecs, ahsRecvKemRecs,
    ahsIdealSessions, asPrincipals, asSpkBundles, Comp.eval, Expr.eval, natEq_eval, nat2Eq_eval,
    encEC_eval, encKEM_eval, samplePrim_bytes32_eval, samplePrim_random64_eval, queryPrim_eval,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hm, hx, authStateToVal,
    take_map_of_le _ hPrin, take_map_of_le _ hSpk, List.any_map, List.find?_map, Function.comp_def,
    Prod.map, id_eq]
  split
  · simp [aNone, Expr.eval, authRespToVal, authRenc]
  · cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
    | none => simp [aNone, Expr.eval, authRespToVal, authRenc]
    | some _ =>
      simp only [Option.map, Prod.map, id_eq, peSecIKAsign, peIkAPk, principalEntryToVal,
        evalPrimQ, evalPrimOp, sampleKemKeyGenPrim, sampleScalar32, bind_assoc, map_bind, map_pure]
      exact bind_congr (m := OracleComp PrimBaseSpec) fun _ => bind_congr fun _ =>
        bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        bind_congr fun _ => bind_congr fun _ =>
          congrArg pure (Prod.ext (by simp [aBundle, buMk, u32OfNat_eval, Expr.eval, hx,
            authRespToVal, authRenc, bundleV]) rfl)

theorem m5GenOpkB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id) (jv : Fin S.N_recv) (ov : Fin S.N_opk)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, (jv.val, ov.val)))
    (hOpk : m.hyb.base.opkEntries.length ≤ K) :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.genOPK uv jv ov) m := by
  unfold m5GenOpkB stepAuthM5OtherPrim
  refine m5_other_gate checkAuth mst env m hm _ _ ?_
  have hOpkE : (asOpkEntries (.var .zero)).eval
      (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      m.hyb.base.opkEntries.map (Prod.map (fun x => (x.1, (x.2.1, x.2.2))) opkEntryToVal) := rfl
  simp only [eAny, bindV, v, m5Hyb, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, Comp.eval,
    Expr.eval, nat3Eq_eval, samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hm, hx, hOpkE, take_map_of_le _ hOpk,
    List.any_map, Function.comp_def, Prod.map, sampleScalar32]
  rw [show (fun x : (ℕ × ℕ × ℕ) × OpkEntry => ((x.1.1, x.1.2.1, x.1.2.2) == (uv.val, jv.val, ov.val))) =
      (fun (k, _) => k == (uv.val, jv.val, ov.val)) from funext fun ⟨⟨_, _, _⟩, _⟩ => rfl]
  split
  · simp [aNone, Expr.eval, authRespToVal, authRenc]
  · simp only [map_bind, map_pure]
    exact bind_congr (m := OracleComp PrimBaseSpec) fun _ => bind_congr fun _ =>
      congrArg pure (Prod.ext (by simp [aPk, Expr.eval, authRespToVal, authRenc]) rfl)

theorem m5RegisterB_eval (checkAuth : Bool) (S : Setup) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (skv : Bytes)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hsk : Env.get env (h₂.wk sk) = skv) :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.registerKey skv) m := by
  unfold m5RegisterB stepAuthM5OtherPrim
  refine m5_other_gate checkAuth mst env m hm _ _ ?_
  simp only [bindV, v, m5Hyb, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, Comp.eval,
    Expr.eval, natEq_eval, bytesLen_eval, queryPrim_eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hm, hsk]
  simp only [evalPrimQ, evalPrimOp]
  cases hLen : (skv.length == 32) with
  | false => simp [bne, hLen, aNone, Expr.eval, authRespToVal, authRenc]
  | true =>
    simp only [bne, hLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure]
    exact bind_congr (m := OracleComp PrimBaseSpec) fun _ => bind_congr fun _ =>
      congrArg pure (Prod.ext (by simp [aPk, Expr.eval, authRespToVal, authRenc]) rfl)

/-! ## Section 5: Send, Recv, Cache, Schedule, and Finalize Eval Lemmas -/

theorem prepareAuthM5SendKC_eval (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (idAeadVal : Bool)
    (uv : Fin S.N_id) (iv : ℕ) (sid : SessionId S)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hId : idealFreshAead.eval env = idAeadVal)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, (iv, (preKeyBundleToVal bu, (m0, m1)))))
    (hSidVal : (if opk then (Sum.inl (uv.val, iv) : sessionIdTy.denote)
                else Sum.inr (Sum.inl (uv.val, iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro m) :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env =
      Option.map preparedM5SendToVal <$>
        prepareAuthM5SendPrim checkAuth idAeadVal S sid uv bu m0 m1 m := by
  unfold prepareAuthM5SendKC prepareAuthM5SendPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, hId, hm, authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate (Option.map preparedM5SendToVal) checkAuth
    (@Env.cons _ _ .bool idAeadVal env) m .none none rfl _ _ ?_
  simp only [eval_letC, Env.get_succ, Expr.eval, hx]
  rw [show (if opk = true then (.inl (.pair (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))) : Expr pqxdhOps _ sessionIdTy)
      else .inr (.inl (.pair (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))))).eval _ = sessionIdToVal sid by
    cases opk with
    | false | true => simpa [Expr.eval, Env.get] using hSidVal]
  simp only [Comp.eval, Expr.eval, natEq_eval, bytesLen_eval, Env.get_succ, Env.get_zero]
  cases hLen : (m0.length == m1.length) with
  | false => simp [bne, hLen]
  | true =>
    simp only [bne, hLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eAny, asUsedSendSessions,
      Expr.eval, Env.get_succ, Env.get_zero, authStateToVal,
      take_map_of_le _ hLists.usedSendSessions_le, List.any_map]
    rw [show (m.hyb.base.usedSendSessions.any _) = m.hyb.base.usedSendSessions.contains sid by
      rw [← list_any_beq_eq_contains]
      refine List.any_congr rfl fun s => ?_
      change (sidEq (.var .zero) (.var (.succ .zero))).eval _ = (sid == s)
      rw [sidEq_eval (S := S) (.var .zero) (.var (.succ .zero)) _ s sid rfl rfl]
      exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (eq_comm.trans beq_iff_eq.symm))]
    cases m.hyb.base.usedSendSessions.contains sid with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, caseOptV, eFind, asPrincipals, Comp.eval,
        Expr.eval, natEq_eval, Env.get_succ, Env.get_zero, take_map_of_le _ hLists.principals_le,
        List.find?_map, Function.comp_def, Prod.map, id_eq]
      cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
      | none => simp
      | some up =>
        rcases up with ⟨_, uE⟩
        let stV : Var (authStateTy :: .bool :: Δ) authStateTy := .zero
        let buV : Var (preKeyBundleTy :: .nat :: .nat :: authStateTy :: .bool :: Δ) preKeyBundleTy :=
          .zero
        simp only [Option.map, eval_letC, bindV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
          pkbIkB, preKeyBundleToVal, bundleV]
        rw [findHonestC_eval S stV _ _ m.hyb.base rfl hLists.principals_le]
        simp only [Expr.eval, Env.get_succ, Env.get_zero, map_bind, bind_map_left]
        refine bind_congr fun peer? => ?_
        rw [sender_uncorr_caseOpt_eval]
        simp only [Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval]
        rw [apply_ite (Option.map preparedM5SendToVal <$> ·)]
        refine ite_congr rfl (fun _ => by simp) fun _ => ?_
        simp only [Expr.eval, Env.get_succ, Env.get_zero, asSecb]
        rw [koskBundleOkC_eval S K_on stV buV _ m.hyb.base bu rfl rfl
          hLists.advKeys_le hLists.principals_le hLists.spkBundles_le hLists.opkEntries_le, map_bind]
        refine bind_congr fun koskOk => ?_
        cases koskOk with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            samplePrim_bytes32_eval, sampleScalar32, sampleCoins32, map_bind]
          refine bind_congr fun ekASk => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
          rw [resolveSigPkC_eval S stV _ _ m.hyb.base rfl hLists.principals_le]
          simp only [queryPrim_eval, evalPrimQ, evalPrimOp, encEC_eval, encKEM_eval,
            pkbSpkB, pkbSpkSig, pkbPqspkB, pkbPqspkSig, Expr.eval, Env.get_succ, Env.get_zero]
          refine bind_congr fun _ => bind_congr fun vSpk => bind_congr fun vPq => ?_
          cases (vSpk && vPq) with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
            refine bind_congr fun enc? => ?_
            rcases enc? with none | ⟨ss, _⟩
            · simp
            · simp only [map_bind]
              refine bind_congr fun _ => ?_
              rw [checkBundleProvenanceExactC_eval S K_on stV buV _ m.hyb.base bu rfl rfl
                hLists.spkBundles_le hLists.principals_le hLists.opkEntries_le]
              refine bind_congr fun ⟨_, _, pqspkHon⟩ => ?_
              rw [checkBundleSpkHonIdealC_eval S stV buV _ m.hyb.base bu rfl rfl
                hLists.principals_le hLists.spkBundles_le]
              refine bind_congr fun spkHonIdeal => ?_
              simp only [boolOr_eval, isSomeE_eval, Option.isSome_map, peSecIKA0, pkbOpkB?,
                Expr.eval, Env.get_succ, Env.get_zero]
              set isFreshPeer :=
                match peer? with
                | some (_, pE) => !pE.corrupted
                | none => false
              set isIdealSend := isFreshPeer || (peer?.isSome && spkHonIdeal && pqspkHon)
              refine bind_congr fun dh1 => bind_congr fun dh2 => bind_congr fun dh3 =>
                (congrArg (· >>= _) (show _ = evalSendDh4Prim ekASk bu.opkB? by
                  unfold evalSendDh4Prim
                  cases bu.opkB? with
                  | none => rfl
                  | some _ => simp [map_eq_bind_pure_comp])).trans (bind_congr fun dh4? => ?_)
              simp only [buildSecretsE_eval, Expr.eval, Env.get_succ, Env.get_zero]
              refine (congrArg (· >>= _) (show _ =
                  Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) <$>
                    sampleSendDrKeyPrim isIdealSend m.hyb.base.roCache (buildSecrets dh1 dh2 dh3 dh4? ss) by
                unfold sampleSendDrKeyPrim
                cases isIdealSend with
                | true =>
                  simp only [Expr.eval, Env.get_succ, Env.get_zero, ↓reduceIte,
                    samplePrim_drKey96_eval, asRoCache, map_bind, map_pure, bind_map_left,
                    Prod.map, id_eq]
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hkdfRoC_eval S K_ro stV (.var .zero) _ m.hyb.base rfl hLists.roCache_le)).trans ?_
              rw [bind_map_left]
              refine bind_congr fun drPair => bind_congr fun _ => bind_congr fun dhR =>
                (congrArg (· >>= _) (show _ =
                    sampleSendRkPrim isIdealSend m.hyb.base.rootRoCache drPair.1.rootKey dhR by
                  unfold sampleSendRkPrim
                  cases isIdealSend with
                  | true => simp only [Expr.eval, Env.get_succ, Env.get_zero, ↓reduceIte, asRootRoCache]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [rootRoC_eval S K_ro stV _ _ _ m.hyb.base rfl hLists.rootRoCache_le]
                    simp only [Expr.eval, Env.get_succ, Env.get_zero, Prod.map, drKeyToVal,
                      drKeyV])).trans (bind_congr fun _ => ?_)
              simp only [map_pure, Option.map, preparedM5SendToVal, Prod.map, id_eq,
                principalEntryToVal, preKeyBundleToVal, bundleV, drKeyToVal, drKeyV]
              rfl

theorem finishNonIdealSendKC_eval {S : Setup} {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (pv : PreparedAuthM5Send S) (mv : AuthM5State S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal mv)
    (hNonIdeal : pv.isIdealSend = false) :
    (finishNonIdealSendKC p mst (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$> finishNonIdealSendPrim pv mv := by
  unfold finishNonIdealSendKC finishNonIdealSendPrim
  simp only [bindV, letV, caseOptV, Comp.eval, queryPrim_eval,
    pmsCk1_0, pmsRkCk, pmsDrKey, pmsSpqrCoins, pmsKeys7, pmsUEntry, pmsBundle, pmsEphAPk,
    pmsMsgPlain, peIkAPk, pkbIkB, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, drKeyToVal, drKeyV, map_bind]
  simp only [evalPrimQ, evalPrimOp]
  refine bind_congr (m := OracleComp PrimBaseSpec) fun mkSeed =>
    bind_congr fun ck1_1 => bind_congr fun sp? => ?_
  cases sp? with
  | none =>
    simp only [Expr.eval, map_pure, aNone, authRespToVal, authRenc, Prod.map]
    rw [m5PersistPreparedSendE_eval _ _ _ mv pv (by simp [Expr.eval, hm]) (by simp [Expr.eval, hp])]
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqMsg⟩
    simp only [eval_letC, firstMsgADE_eval, Comp.eval, queryPrim_eval,
      Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, principalEntryToVal,
      preKeyBundleToVal, bundleV, map_bind, map_pure]
    simp only [evalPrimQ, evalPrimOp, bind_map_left, valToMsgKeys_msgKeysToVal]
    refine bind_congr (m := OracleComp PrimBaseSpec) fun mk => bind_congr fun aeadCt => congrArg pure ?_
    rw [← hNonIdeal]
    exact finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv mkSeed ck1_1 spqrSalt? pqMsg mk
      (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain mv
      (by simp [Expr.eval, hp]) rfl rfl rfl rfl rfl rfl rfl
      (by simp [Expr.eval, hp, preparedM5SendToVal]) (by simp [Expr.eval, hm])

theorem finishUnifSendKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (pv : PreparedAuthM5Send S) (mv : AuthM5State S) (nb : List Bytes)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal mv)
    (hnb : Env.get env (h₃.wk nonB2) = nb) :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env =
      (fun r => ((authRespToVal r.1, authM5StateToVal r.2.1), r.2.2)) <$>
        finishUnifSendPrim pv mv nb := by
  unfold finishUnifSendKC finishUnifSendPrim
  simp only [letV, bindV, caseOptV, eval_letC, firstMsgADE_eval, Comp.eval, Expr.eval,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, v, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hp, hnb, preparedM5SendToVal, drKeyToVal, drKeyV,
    principalEntryToVal, preKeyBundleToVal, bundleV, samplePrim_bytes32_eval,
    samplePrim_msgKeys80_eval, queryPrim_eval, map_bind]
  simp only [evalPrimQ, evalPrimOp, bind_map_left, valToMsgKeys_msgKeysToVal]
  refine bind_congr (m := OracleComp PrimBaseSpec) fun ckP => bind_congr fun sp? => ?_
  cases sp? with
  | none =>
    simp only [Expr.eval, map_pure, aNone, authRespToVal, authRenc]
    rw [m5PersistPreparedSendE_eval _ _ _ mv pv (by simp [Expr.eval, hm]) (by simp [Expr.eval, hp])]
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqMsg⟩
    cases hId : pv.isIdealSend with
    | true =>
      simp only [↓reduceIte, map_bind, map_pure]
      refine bind_congr (m := OracleComp PrimBaseSpec) fun mk =>
        bind_congr fun ct0 => bind_congr fun t => congrArg pure (Prod.ext ?_ rfl)
      rw [← hId]
      exact finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckP.1 ckP.2 spqrSalt? pqMsg mk
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) (etmBody ct0 ++ t.take 8)
        pv.msgPlain mv hp rfl rfl rfl rfl rfl rfl (by
          simp only [catB, takeKB, bytesLen, etmBody, Expr.eval, Ext.wk, pqxdhOps, Ops.sum, pqBytesOps]
          rfl) (by simp [Expr.eval, hp, preparedM5SendToVal]) hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure]
      refine bind_congr (m := OracleComp PrimBaseSpec) fun mk => bind_congr fun aeadCt =>
        congrArg pure (Prod.ext ?_ rfl)
      rw [← hId]
      exact finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckP.1 ckP.2 spqrSalt? pqMsg mk
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain mv
        hp rfl rfl rfl rfl rfl rfl rfl (by simp [Expr.eval, hp, preparedM5SendToVal]) hm

private theorem recv_findIdeal_eval {S : Setup} (K_on : ℕ) {Γ_i Γ_s Γ_o Γ_p Γ_h Δ : List PT}
    (ikB : Var Γ_i (B 32)) (spkB : Var Γ_s (B 32)) (opkB? : Var Γ_o (.opt (B 32)))
    (pqspkB : Var Γ_p (B 1568)) (hdr : Var Γ_h handshakeHdrTy)
    [Ext Γ_i Δ] [Ext Γ_s Δ] [Ext Γ_o Δ] [Ext Γ_p Δ] [Ext Γ_h Δ]
    {idealE : Expr pqxdhOps Δ (.list idealAuthSessionTy)} {env : Env Δ}
    (ideals : List (IdealAuthSession S)) (ikBv spkBv pqspkBv : Bytes) (opkBv? : Option Bytes)
    (msg : PreKeyMsg) (hIdeal : idealE.eval env = ideals.map idealAuthSessionToVal)
    (hI : env.get (Ext.wk ikB) = ikBv) (hS : env.get (Ext.wk spkB) = spkBv)
    (hO : env.get (Ext.wk opkB?) = opkBv?) (hP : env.get (Ext.wk pqspkB) = pqspkBv)
    (hH : env.get (Ext.wk hdr) = hdrV msg.hdr) (hLen : ideals.length ≤ K_on) :
    (findMV (min K_on S.N_dh) idealE fun s =>
      matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s).eval env =
    Option.map idealAuthSessionToVal <$> findMPrim
      (matchIdealAuthHandshakePrim ikBv spkBv opkBv? pqspkBv msg.hdr) (ideals.take S.N_dh) := by
  simp only [findMV, Comp.eval, hIdeal]
  rw [findML_eq_findMPrim, take_min_map_of_le _ _ hLen, ← List.map_take, findMPrim_map]
  exact congrArg (Option.map idealAuthSessionToVal <$> ·)
    (congrArg (fun p => findMPrim p (ideals.take S.N_dh))
      (funext fun s => matchIdealAuthHandshakeC_eval S _ _ _ _ _ .zero _
        ikBv spkBv opkBv? pqspkBv msg.hdr s (by simp [hI]) (by simp [hS])
        (by simp [hO]) (by simp [hP]) (by simp [hH]) rfl))

private theorem recv_sameEph_bind {S : Setup} {α β : Type} (g : α → β) (msg : PreKeyMsg)
    (matched? : Option (IdealAuthSession S))
    {mL : OracleComp PrimBaseSpec Bool} {fL : Bool → β} {fR : Bool → α}
    (hL : mL = match matched? with
      | some s => primQ (.pow8 msg.ephAPk) >>= fun p1 => primQ (.pow8 s.ephAPk) >>= fun p2 =>
          pure (p1 == p2)
      | none => pure false)
    (hF : ∀ b, fL b = g (fR b)) :
    (mL >>= fun sameEph => pure (fL sameEph)) =
    g <$> match (generalizing := false) matched? with
      | some s => primQ (.pow8 msg.ephAPk) >>= fun p1 => primQ (.pow8 s.ephAPk) >>= fun p2 =>
          pure (p1 == p2) >>= fun sameEph => pure (fR sameEph)
      | none => pure false >>= fun sameEph => pure (fR sameEph) := by
  subst hL
  cases matched? with
  | none => simp [hF]
  | some _ => simp [map_bind, hF]

private theorem list_any_triple_beq_eq_contains (l : List (ℕ × ℕ × ℕ)) (a b c : ℕ) :
    l.any (fun x => (x.1, x.2.1, x.2.2) == (a, b, c)) = l.contains (a, b, c) := by
  rw [show (fun x : ℕ × ℕ × ℕ => ((x.1, x.2.1, x.2.2) == (a, b, c))) = (fun x => (a, b, c) == x) from
    funext fun ⟨_, _, _⟩ => Bool.eq_iff_iff.mpr (beq_iff_eq.trans (eq_comm.trans beq_iff_eq.symm)),
    list_any_beq_eq_contains]

theorem prepareAuthM5RecvKC_eval_opk (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (k.val, (j.val, (o.val, preKeyMsgToVal msg))))
    {nRo nRoot : ℕ} (hLists : AuthM5ListsBounded K_on nRo nRoot m) :
    (prepareAuthM5RecvKC checkAuth S K_on true mst x (Δ := Δ)).eval env =
      Option.map preparedM5RecvToVal <$>
        prepareAuthM5RecvOPKPrim checkAuth S k j o msg m := by
  unfold prepareAuthM5RecvKC prepareAuthM5RecvOPKPrim
  simp only [letV, eval_letC, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_zero, hm, authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate (Option.map preparedM5RecvToVal) checkAuth
    (@Env.cons _ _ authHybridStateTy (authHybridStateToVal m.hyb) env) m .none none rfl _ _ ?_
  let stV : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy := .zero
  simp only [eval_letC, pkmHdr, hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk, pkmEphAPk,
    Env.get_succ, Env.get_zero, Comp.eval, Expr.eval, ↓reduceIte, u32Beq_eval, u32OfNat_eval,
    optU32Eq_eval, natEq_eval, bytesLen_eval, hx, preKeyMsgToVal, preKeyMsgV, hdrV]
  cases (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
      msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eAny, asUsedRecvOPK, Expr.eval,
      Env.get_succ, Env.get_zero, authStateToVal, take_map_of_le _ hLists.usedRecvOPK_le,
      List.any_map, Function.comp_def, nat3Eq_eval, list_any_triple_beq_eq_contains]
    cases m.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [koskSenderOkC_eval S K_on stV _ _ m.hyb.base rfl hLists.advKeys_le hLists.principals_le]
      simp only [Expr.eval, Env.get_succ, Env.get_zero, map_bind]
      refine bind_congr fun koskOk => ?_
      cases koskOk with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, caseOptV, eFind, asPrincipals,
          asSpkBundles, asOpkEntries, Comp.eval, Expr.eval, natEq_eval, nat2Eq_eval, Env.get_succ,
          Env.get_zero, take_map_of_le _ hLists.principals_le, take_map_of_le _ hLists.spkBundles_le,
          List.find?_map, Function.comp_def, Prod.map, id_eq, hx]
        cases m.hyb.base.principals.find? (fun (i, _) => i == k.val) with
        | none => simp
        | some kP =>
          rcases kP with ⟨_, kE⟩
          cases m.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
          | none => simp
          | some bP =>
            rcases bP with ⟨_, bE⟩
            dsimp only [Option.map]
            rw [eval_letC, eval_letC, eval_letC, kyberCheckE_eval K_on _ _ _
              (by simpa [asUsedKyberTriples, Expr.eval, Env.get, authStateToVal] using
                hLists.usedKyberTriples_le)]
            simp only [asUsedKyberTriples, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
              Prod.map, id_eq, List.map_id', hx, hdrV, preKeyMsgToVal, preKeyMsgV, nat3Eq_eval,
              take_map_of_le _ hLists.opkEntries_le, List.find?_map, Function.comp_def]
            cases m.hyb.base.opkEntries.find? (fun (i, _) => i == (k.val, j.val, o.val)) with
            | none => simp
            | some oP =>
              rcases oP with ⟨_, oE⟩
              simp only [Option.map, eval_letC, oeConsumed, Comp.eval, Expr.eval, Env.get_succ,
                Env.get_zero, Prod.map, opkEntryToVal]
              by_cases hCons : oE.consumed = true
              · simp [hCons]
              · simp only [hCons, Bool.false_eq_true, ↓reduceIte, queryPrim_eval, evalPrimQ,
                  evalPrimOp, boolOr_eval, sbPqspkSk, hdrKemCt, Expr.eval, Env.get_succ,
                  Env.get_zero, spkBundleEntryToVal, map_bind]
                refine bind_congr fun canon => bind_congr fun canonEph => ?_
                set kc := checkAndMarkKyberBaseKeySeen m.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
                by_cases hCheck : (!kc.1 || !canon || !canonEph) = true
                · simp [hCheck]
                · simp only [hCheck, Bool.false_eq_true, ↓reduceIte, map_bind]
                  refine bind_congr fun ss? => ?_
                  cases ss? with
                  | none => simp
                  | some ss =>
                    simp only [ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, sbPqspkPk, sbSpkSk,
                      peSecIKA0, oeOpkSk, Expr.eval, Env.get_succ, Env.get_zero, hx,
                      authHybridStateToVal, principalEntryToVal, map_bind]
                    refine bind_congr fun dh1 => bind_congr fun dh2 => bind_congr fun dh3 =>
                      bind_congr fun dh4 => ?_
                    simp only [buildSecretsE_eval, Expr.eval, Env.get_succ, Env.get_zero]
                    refine bind_congr fun dhR => ?_
                    rw [findHonestC_eval S stV _ _ m.hyb.base (by simp [stV, authStateToVal])
                      hLists.principals_le]
                    simp only [Expr.eval, Env.get_succ, Env.get_zero, bind_map_left]
                    refine bind_congr fun sender? => ?_
                    rw [sender_uncorr_caseOpt_eval]
                    simp only [peIkAPk, sbSpkPk, oeOpkPk, iasEphAPk, bytesBeq_eval, Expr.eval,
                      Env.get_succ, Env.get_zero]
                    rw [recv_findIdeal_eval K_on _ _ _ _ _ m.hyb.idealSessions kE.ikAPk bE.spkPk
                      bE.pqspkPk (some oE.opkPk) msg rfl rfl rfl rfl rfl rfl
                      hLists.idealSessions_le, bind_map_left]
                    refine bind_congr fun matched? =>
                      recv_sameEph_bind (Option.map preparedM5RecvToVal) msg matched?
                        (by
                          cases matched? with
                          | none => rfl
                          | some _ => simp [Option.map, idealAuthSessionToVal])
                        fun _ => ?_
                    simp only [Option.map, firstMsgADE_eval, Expr.eval, Env.get_succ, Env.get_zero,
                      pkmPqRatchetMsg, preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                      principalEntryToVal, spkBundleEntryToVal, opkEntryToVal, preKeyMsgToVal,
                      preKeyMsgV, hdrV, List.map_cons, recvKemRecordToVal, List.map_id',
                      Bool.eq_false_iff.mpr hCons]
                    rfl

theorem prepareAuthM5RecvKC_eval_noOpk (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (k.val, (j.val, (l.val, preKeyMsgToVal msg))))
    {nRo nRoot : ℕ} (hLists : AuthM5ListsBounded K_on nRo nRoot m) :
    (prepareAuthM5RecvKC checkAuth S K_on false mst x (Δ := Δ)).eval env =
      Option.map preparedM5RecvToVal <$>
        prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg m := by
  unfold prepareAuthM5RecvKC prepareAuthM5RecvNoOPKPrim
  simp only [letV, eval_letC, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_zero, hm, authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate (Option.map preparedM5RecvToVal) checkAuth
    (@Env.cons _ _ authHybridStateTy (authHybridStateToVal m.hyb) env) m .none none rfl _ _ ?_
  let stV : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy := .zero
  simp only [eval_letC, pkmHdr, hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk, pkmEphAPk,
    Env.get_succ, Env.get_zero, Comp.eval, Expr.eval, Bool.false_eq_true, ↓reduceIte, u32Beq_eval,
    u32OfNat_eval, optU32Eq_eval, natEq_eval, bytesLen_eval, hx, preKeyMsgToVal, preKeyMsgV, hdrV]
  cases (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none &&
      msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eAny, asUsedRecvNoOPK, Expr.eval,
      Env.get_succ, Env.get_zero, authStateToVal, take_map_of_le _ hLists.usedRecvNoOPK_le,
      List.any_map, Function.comp_def, nat3Eq_eval, list_any_triple_beq_eq_contains]
    cases m.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [koskSenderOkC_eval S K_on stV _ _ m.hyb.base rfl hLists.advKeys_le hLists.principals_le]
      simp only [Expr.eval, Env.get_succ, Env.get_zero, map_bind]
      refine bind_congr fun koskOk => ?_
      cases koskOk with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, caseOptV, eFind, asPrincipals,
          asSpkBundles, Comp.eval, Expr.eval, natEq_eval, nat2Eq_eval, Env.get_succ, Env.get_zero,
          take_map_of_le _ hLists.principals_le, take_map_of_le _ hLists.spkBundles_le,
          List.find?_map, Function.comp_def, Prod.map, id_eq, hx]
        cases m.hyb.base.principals.find? (fun (i, _) => i == k.val) with
        | none => simp
        | some kP =>
          rcases kP with ⟨_, kE⟩
          cases m.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
          | none => simp
          | some bP =>
            rcases bP with ⟨_, bE⟩
            dsimp only [Option.map]
            rw [eval_letC, eval_letC, eval_letC, kyberCheckE_eval K_on _ _ _
              (by simpa [asUsedKyberTriples, Expr.eval, Env.get, authStateToVal] using
                hLists.usedKyberTriples_le)]
            simp only [asUsedKyberTriples, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
              Expr.eval, Env.get_succ, Env.get_zero, Prod.map, id_eq, List.map_id', boolOr_eval,
              hx, hdrV, preKeyMsgToVal, preKeyMsgV, map_bind]
            refine bind_congr fun canon => bind_congr fun canonEph => ?_
            set kc := checkAndMarkKyberBaseKeySeen m.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
            cases (!kc.1 || !canon || !canonEph) with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, sbPqspkSk, hdrKemCt, Expr.eval,
                Env.get_succ, Env.get_zero, spkBundleEntryToVal, map_bind]
              refine bind_congr fun ss? => ?_
              cases ss? with
              | none => simp
              | some ss =>
                simp only [eval_letC, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs,
                  ahsIdealSessions, rkrMk, sbPqspkPk, sbSpkSk, peSecIKA0, Comp.eval, queryPrim_eval,
                  evalPrimQ, evalPrimOp, Expr.eval, Env.get_succ, Env.get_zero,
                  authHybridStateToVal, principalEntryToVal, hdrV, preKeyMsgToVal, preKeyMsgV, hx,
                  map_bind]
                refine bind_congr fun dh1 => bind_congr fun dh2 => bind_congr fun dh3 => ?_
                simp only [buildSecretsE_eval, Expr.eval, Env.get_succ, Env.get_zero]
                refine bind_congr fun dhR => ?_
                rw [findHonestC_eval S stV _ _ m.hyb.base (by simp [stV, authStateToVal])
                  hLists.principals_le]
                simp only [Expr.eval, Env.get_succ, Env.get_zero, bind_map_left]
                refine bind_congr fun sender? => ?_
                rw [sender_uncorr_caseOpt_eval]
                simp only [peIkAPk, sbSpkPk, iasEphAPk, bytesBeq_eval, Expr.eval, Env.get_succ,
                  Env.get_zero]
                rw [recv_findIdeal_eval K_on _ _ _ _ _ m.hyb.idealSessions kE.ikAPk bE.spkPk
                  bE.pqspkPk none msg rfl rfl rfl rfl rfl rfl hLists.idealSessions_le, bind_map_left]
                refine bind_congr fun matched? =>
                  recv_sameEph_bind (Option.map preparedM5RecvToVal) msg matched?
                    (by
                      cases matched? with
                      | none => rfl
                      | some _ => simp [Option.map, idealAuthSessionToVal])
                    fun _ => ?_
                simp only [Option.map, firstMsgADE_eval, Expr.eval, Env.get_succ, Env.get_zero,
                  pkmPqRatchetMsg, preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                  principalEntryToVal, spkBundleEntryToVal, preKeyMsgToVal, preKeyMsgV, hdrV,
                  List.map_cons, recvKemRecordToVal, List.map_id']
                rfl

private theorem consumeFirstML_sim_bind {S : Setup} {Ev α β : Type} {evTy : PT} {K_on : ℕ}
    (evToVal : Ev → evTy.denote) (g : α → β)
    {pC : evTy.denote → OracleComp PrimBaseSpec Bool} {uC : evTy.denote → evTy.denote}
    {pP : Ev → OracleComp PrimBaseSpec Bool} {uP : Ev → Ev} {evList : List Ev}
    {evListV : List evTy.denote} {kL : Bool × List evTy.denote → β} {kR : Bool × List Ev → α}
    (hLen : evList.length ≤ K_on) (hEv : evListV = evList.map evToVal)
    (hp : ∀ x, pC (evToVal x) = pP x) (hu : ∀ x, uC (evToVal x) = evToVal (uP x))
    (hk : ∀ ok ys, kL (ok, ys.map evToVal) = g (kR (ok, ys))) :
    (consumeFirstML pC uC (List.take (min K_on S.N_dh) evListV) >>= fun mOut => pure (kL mOut)) =
    g <$> (consumeFirstMPrim pP uP (evList.take S.N_dh) >>= fun mOut => pure (kR mOut)) := by
  rw [hEv, consumeFirstML_eq_consumeFirstMPrim, take_min_map_of_le _ _ hLen, ← List.map_take, map_bind]
  refine (congrArg (· >>= _) (consumeFirstMPrim_map_congr evToVal pC pP uC uP _ hp hu)).trans ?_
  rw [bind_map_left]
  exact bind_congr (m := OracleComp PrimBaseSpec) fun ⟨ok, ys⟩ => by
    simp only [Prod.map, id_eq, map_pure, hk ok ys]

theorem finishAuthM5RecvKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [h₁ : Ext Γ₁ Δ]
    (env : Env Δ) (tv : AuthM5RecvTag S) (sv : AuthM5RecvScheduleRes S)
    (htag : Env.get env (h₁.wk tag) = m5RecvTagToVal tv)
    (hsched : schedRes.eval env = m5RecvSchedResToVal sv)
    (hPrin : tv.hstDec.base.principals.length ≤ K_on)
    (hOpk : tv.hstDec.base.opkEntries.length ≤ K_on)
    (hSentO : tv.hstDec.base.sentOPKEvents.length ≤ K_on)
    (hSentN : tv.hstDec.base.sentNoOPKEvents.length ≤ K_on) :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        tv.finishPrim checkAuth sv := by
  rcases sv with ⟨res?, rc', rrc', irc', mkc'⟩
  unfold finishAuthM5RecvKC AuthM5RecvTag.finishPrim
  have hNone {Γ'} {e : Env Γ'} : aNone.eval e = authRespToVal .noneResp := by
    simp [aNone, Expr.eval, authRespToVal, authRenc]
  have hHon {Γ'} {e : Env Γ'} : aRecvHonest.eval e = authRespToVal .recvHonestResp := by
    simp [aRecvHonest, Expr.eval, authRespToVal, authRenc]
  cases tv with
  | noOpk k j l kE bE ut msg hstDec =>
    simp only [letV, caseSumV, caseOptV, eval_letC, Comp.eval, Expr.eval, v, Ext.step_wk,
      Ext.refl_wk, Env.get_succ, Env.get_zero, htag, hsched, m5RecvSchedResToVal, m5RecvTagToVal,
      ahsBase, authHybridStateToVal]
    dsimp only [AuthM5RecvTag.hstDec] at hPrin hSentN
    rcases res? with none | ⟨drKey, rk1, ck1_1, pt⟩
    · exact congrArg pure (Prod.ext hNone rfl)
    · simp only [Option.map, bindV, eval_letC, Comp.eval]
      rw [findHonestC_eval S (.zero : Var _ authStateTy) _ _ hstDec.base rfl hPrin]
      simp only [hdrIkAPk, pkmHdr, Expr.eval, Env.get_succ, Env.get_zero, preKeyMsgToVal,
        preKeyMsgV, hdrV, map_bind, bind_map_left]
      refine bind_congr (m := OracleComp PrimBaseSpec) fun sender? => ?_
      rcases sender? with none | ⟨_, sE⟩
      · exact congrArg pure (Prod.ext (by simp [aRecvUnfresh, Expr.eval, authRespToVal, authRenc,
          drKeyToVal]) rfl)
      · simp only [Option.map, Prod.map, id_eq, peCorrupted, Expr.eval, Env.get_zero]
        cases hC : sE.corrupted with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, principalEntryToVal, hC, map_pure]
          exact congrArg pure (Prod.ext hHon rfl)
        | false =>
          simp only [Bool.not_false, ↓reduceIte, principalEntryToVal, hC, consumeFirstMV,
            asSentNoOPKEvents, peIkAPk, sbSpkPk, sbPqspkPk, hdrEkAPk, hdrKemCt, Comp.eval,
            Expr.eval, Env.get_succ, Env.get_zero, spkBundleEntryToVal]
          set recvEv : RecvdNoOPKEvent :=
            ⟨kE.corrupted, msg.hdr.ikAPk, kE.ikAPk, bE.spkPk, msg.hdr.ekAPk, bE.pqspkPk,
              msg.hdr.kemCt, pt⟩
          refine consumeFirstML_sim_bind sentNoOPKEventToVal (Prod.map authRespToVal authM5StateToVal)
            hSentN rfl (fun sv => matchSentNoOPKC_eval _ _ _ recvEv sv rfl rfl) (fun _ => rfl)
            fun ok ys => ?_
          cases checkAuth with
          | false | true =>
            simp only [aRecvHonest, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, asSecb,
              asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
              asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asSentOPKEvents,
              asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, boolOr_eval, Bool.false_eq_true,
              Bool.false_and, Bool.true_and, Bool.or_false, ↓reduceIte, Expr.eval, Env.get_succ,
              Env.get_zero, authM5StateToVal, authHybridStateToVal, authStateToVal, authRespToVal,
              authRenc, recvEv, recvdNoOPKEventToVal, List.map_cons, Prod.map]
  | opk k j o kE bE oE ut msg hstDec =>
    simp only [letV, caseSumV, caseOptV, eval_letC, Comp.eval, Expr.eval, v, Ext.step_wk,
      Ext.refl_wk, Env.get_succ, Env.get_zero, htag, hsched, m5RecvSchedResToVal, m5RecvTagToVal,
      ahsBase, authHybridStateToVal]
    dsimp only [AuthM5RecvTag.hstDec] at hPrin hOpk hSentO
    rcases res? with none | ⟨drKey, rk1, ck1_1, pt⟩
    · exact congrArg pure (Prod.ext hNone rfl)
    · have hOpkMap :
          (hstDec.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)).map
            (fun e => if (e.1 == (k.val, j.val, o.val)) = true then
                (e.1, (e.2.1, (e.2.2.1, true))) else e) =
          (hstDec.base.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
            (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal) := by
        simp only [List.map_map, Function.comp_def, Prod.map]
        refine List.map_congr_left fun ⟨⟨a, b, c⟩, _⟩ _ => ?_
        cases ((a, b, c) == (k.val, j.val, o.val)) with
        | false | true => rfl
      have hOpkE : (authStateToVal hstDec.base).2.2.2.2.1 =
          hstDec.base.opkEntries.map (Prod.map (fun x => (x.1, (x.2.1, x.2.2))) opkEntryToVal) := rfl
      simp only [Option.map, eMap, oeUpd, oeMk, oeOpkSk, oeOpkPk, asOpkEntries, Expr.eval,
        nat3Eq_eval, Env.get_succ, Env.get_zero, hOpkE, take_map_of_le _ hOpk, hOpkMap,
        bindV, eval_letC, Comp.eval]
      rw [findHonestC_eval S (.zero : Var _ authStateTy) _ _ hstDec.base rfl hPrin]
      simp only [hdrIkAPk, pkmHdr, Expr.eval, Env.get_succ, Env.get_zero, preKeyMsgToVal,
        preKeyMsgV, hdrV, map_bind, bind_map_left]
      refine bind_congr (m := OracleComp PrimBaseSpec) fun sender? => ?_
      rcases sender? with none | ⟨_, sE⟩
      · exact congrArg pure (Prod.ext (by simp [aRecvUnfresh, Expr.eval, authRespToVal, authRenc,
          drKeyToVal]) rfl)
      · simp only [Option.map, Prod.map, id_eq, peCorrupted, Expr.eval, Env.get_zero]
        cases hC : sE.corrupted with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, principalEntryToVal, hC, map_pure]
          exact congrArg pure (Prod.ext hHon rfl)
        | false =>
          simp only [Bool.not_false, ↓reduceIte, principalEntryToVal, hC, consumeFirstMV,
            asSentOPKEvents, peIkAPk, sbSpkPk, sbPqspkPk, hdrEkAPk, hdrKemCt, Comp.eval, Expr.eval,
            Env.get_succ, Env.get_zero, spkBundleEntryToVal]
          set recvEv : RecvdOPKEvent :=
            ⟨kE.corrupted, msg.hdr.ikAPk, kE.ikAPk, bE.spkPk, oE.opkPk, msg.hdr.ekAPk, bE.pqspkPk,
              msg.hdr.kemCt, pt⟩
          refine consumeFirstML_sim_bind sentOPKEventToVal (Prod.map authRespToVal authM5StateToVal)
            hSentO rfl (fun sv => matchSentOPKC_eval _ _ _ recvEv sv
              (by simp [opkEntryToVal, recvEv, recvdOPKEventToVal]) rfl)
            (fun _ => rfl) fun ok ys => ?_
          cases checkAuth with
          | false | true =>
            simp only [aRecvHonest, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, asSecb,
              asHasWonAuth, asPrincipals, asSpkBundles, asSessions, asUsedSendSessions,
              asUsedRecvOPK, asUsedRecvNoOPK, asSentNoOPKEvents, asRecvdOPKEvents,
              asRecvdNoOPKEvents, asAdvKeys, boolOr_eval, Bool.false_eq_true, Bool.false_and,
              Bool.true_and, Bool.or_false, ↓reduceIte, Expr.eval, Env.get_succ, Env.get_zero,
              authM5StateToVal, authHybridStateToVal, authStateToVal, authRespToVal, authRenc,
              recvEv, recvdOPKEventToVal, List.map_cons, Prod.map]
            rfl

private theorem sidPair_findPred_eval {S : Setup} {α β : Type} [BEq α] {τ : PT} {Γ' : List PT}
    (encA : α → Bytes) (encB : β → τ.denote) (hEqA : ∀ a1 a2, (encA a1 == encA a2) = (a1 == a2))
    (sid : SessionId S) (a0 : α) (eTail : Env Γ') :
    (fun x : (SessionId S × α) × β =>
      (sidEq (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero)))).eval
          (@Env.cons _ _ (.prod (.prod sessionIdTy (B 32)) τ)
            ((sessionIdToVal x.1.1, encA x.1.2), encB x.2)
            (@Env.cons _ _ (B 32) (encA a0)
              (@Env.cons _ _ sessionIdTy (sessionIdToVal sid) eTail))) &&
        (encA x.1.2 == encA a0)) =
    (fun (k, _) => k == (sid, a0)) := funext fun ⟨⟨s, a⟩, _⟩ => by
  rw [sidEq_eval (S := S) (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero))) _ s sid rfl rfl,
    hEqA]
  rfl

theorem evalIdealRootCacheKC_eval {S : Setup} (K_on : ℕ) {Γ : List PT}
    (ircE : Expr pqxdhOps Γ idealRootCacheTy) (sidE : Expr pqxdhOps Γ sessionIdTy)
    (dhE : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes))) (sid : SessionId S) (dh : Bytes)
    (hIrc : ircE.eval env = idealRootCacheToVal irc)
    (hSid : sidE.eval env = sessionIdToVal sid)
    (hDh : dhE.eval env = dh) (hLen : irc.length ≤ K_on) :
    (evalIdealRootCacheKC K_on ircE sidE dhE).eval env =
      Prod.map id idealRootCacheToVal <$> embedUnif (evalIdealRootCache irc sid dh) := by
  unfold evalIdealRootCacheKC evalIdealRootCache
  simp only [letV, caseOptV, bindV, eFind, eval_letC, v, Ext.step_wk, Ext.refl_wk, Comp.eval,
    Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hIrc, hSid, hDh, idealRootCacheToVal,
    take_map_of_le _ hLen, List.find?_map, Function.comp_def]
  rw [sidPair_findPred_eval (S := S) (fun b => b) (τ := .prod (B 32) (B 32)) (fun p => p)
    (fun _ _ => rfl)]
  cases irc.find? (fun (k, _) => k == (sid, dh)) with
  | some p => simp [embedUnif, liftComp, idealRootCacheToVal, Prod.map]
  | none =>
    simp [samplePrim_bytes32_eval, embedUnif, liftComp, idealRootCacheToVal, map_bind, Prod.map]

theorem evalMkSaltCacheKC_eval {S : Setup} (K_on : ℕ) {Γ : List PT}
    (mkcE : Expr pqxdhOps Γ m5MkSaltCacheTy) (sidE : Expr pqxdhOps Γ sessionIdTy)
    (saltE : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32)
    (hMkc : mkcE.eval env = m5MkSaltCacheToVal mkc)
    (hSid : sidE.eval env = sessionIdToVal sid)
    (hSalt : saltE.eval env = salt.toList) (hLen : mkc.length ≤ K_on) :
    (evalMkSaltCacheKC K_on mkcE sidE saltE).eval env =
      Prod.map msgKeysToVal m5MkSaltCacheToVal <$> embedUnif (evalMkSaltCache mkc sid salt) := by
  unfold evalMkSaltCacheKC evalMkSaltCache
  simp only [letV, caseOptV, bindV, eFind, eval_letC, v, Ext.step_wk, Ext.refl_wk, Comp.eval,
    Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hMkc, hSid, hSalt, m5MkSaltCacheToVal,
    take_map_of_le _ hLen, List.find?_map, Function.comp_def]
  rw [sidPair_findPred_eval List.Vector.toList (τ := msgKeysTy) msgKeysToVal vector_toList_beq_eq]
  cases mkc.find? (fun (k, _) => k == (sid, salt)) with
  | some p => simp [embedUnif, liftComp, m5MkSaltCacheToVal, Prod.map]
  | none =>
    simp [samplePrim_msgKeys80_eval, embedUnif, liftComp, m5MkSaltCacheToVal, Prod.map]

theorem evalCorruptedTailKC_eval {S : Setup} {Γ : List PT}
    (drKeyE : Expr pqxdhOps Γ drKeyTy) (rk1E ck1_0E : Expr pqxdhOps Γ (B 32))
    (adE : Expr pqxdhOps Γ (B 8318)) (pqMsgE aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (env : Env Γ) (drKey : DRKey) (rk1 ck1_0 : Bytes) (p : PreparedAuthM5Recv S)
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hrk : rk1E.eval env = rk1) (hck : ck1_0E.eval env = ck1_0)
    (had : adE.eval env = p.ad) (hpq : pqMsgE.eval env = p.msg.pqRatchetMsg)
    (hct : aeadCtE.eval env = p.msg.aeadCt) :
    (evalCorruptedTailKC drKeyE rk1E ck1_0E adE pqMsgE aeadCtE).eval env =
      Option.map (fun (dk, rk, ck, pt) => (drKeyToVal dk, (rk, (ck, pt)))) <$>
        evalCorruptedTailMuPrim drKey rk1 ck1_0 p := by
  unfold evalCorruptedTailKC evalCorruptedTailMuPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hdk, hrk, hck, had, hpq, hct, drKeyToVal, drKeyV, map_bind]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => simp
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    simp only [map_bind, bind_map_left, valToMsgKeys_msgKeysToVal]
    refine bind_congr fun mkSeed => bind_congr fun ck1_1 => bind_congr fun mk =>
      bind_congr fun pt? => ?_
    cases pt? with
    | none | some _ => simp

theorem finishRecvG3_7TailKC_eval {S : Setup} {Γ : List PT}
    (drKeyE : Expr pqxdhOps Γ drKeyTy) (rk1E mkSeedE ck1_1E : Expr pqxdhOps Γ (B 32))
    (adE : Expr pqxdhOps Γ (B 8318)) (pqMsgE aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (roCE : Expr pqxdhOps Γ roCacheLegTy) (rootCE : Expr pqxdhOps Γ rootRoCacheLegTy)
    (ircE : Expr pqxdhOps Γ idealRootCacheTy) (mkcE : Expr pqxdhOps Γ m5MkSaltCacheTy)
    (env : Env Γ) (drKey : DRKey) (rk1 mkSeed ck1_1 ad pqMsg aeadCt : Bytes)
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hrk : rk1E.eval env = rk1) (hms : mkSeedE.eval env = mkSeed) (hc1 : ck1_1E.eval env = ck1_1)
    (had : adE.eval env = ad) (hpq : pqMsgE.eval env = pqMsg) (hct : aeadCtE.eval env = aeadCt)
    (hrc : roCE.eval env = rc'.map (Prod.map id drKeyToVal)) (hrrc : rootCE.eval env = rrc')
    (hirc : ircE.eval env = idealRootCacheToVal irc')
    (hmkc : mkcE.eval env = m5MkSaltCacheToVal mkc') :
    (finishRecvG3_7TailKC drKeyE rk1E mkSeedE ck1_1E adE pqMsgE aeadCtE roCE rootCE ircE mkcE).eval env =
      m5RecvSchedResToVal <$>
        finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc' := by
  unfold finishRecvG3_7TailKC finishRecvScheduleG3_7TailPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hdk, hrk, hms, hc1, had, hpq, hct, hrc, hrrc, hirc, hmkc, drKeyToVal, drKeyV, map_bind]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => simp [m5RecvSchedResToVal]
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    simp only [map_bind, bind_map_left, valToMsgKeys_msgKeysToVal]
    refine bind_congr fun mk => bind_congr fun pt? => ?_
    cases pt? with
    | none | some _ => simp [m5RecvSchedResToVal, drKeyToVal, drKeyV]

theorem evalRecvScheduleG3_7KC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hBase : pv.hstDec.base = m.hyb.base)
    (hIrc : m.idealRootCache.length ≤ K_on)
    (hRo : m.hyb.base.roCache.length ≤ K_ro)
    (hRt : m.hyb.base.rootRoCache.length ≤ K_ro) :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).eval env =
      m5RecvSchedResToVal <$> evalAuthM5RecvScheduleG3_7Prim m pv := by
  unfold evalRecvScheduleG3_7KC evalAuthM5RecvScheduleG3_7Prim
  simp only [letV, caseOptV, eval_letC, ahsBase, pmrHstDec, pmrMatched?,
    v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
    hp, preparedM5RecvToVal, authHybridStateToVal, hBase]
  have hAd : (Env.get env (h₂.wk p)).2.2.2.2.2.1 = pv.ad := by simp [hp, preparedM5RecvToVal]
  have hPq : (pkmPqRatchetMsg (pmrMsg (v p))).eval env = pv.msg.pqRatchetMsg := by
    simp [pkmPqRatchetMsg, pmrMsg, v, Expr.eval, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
  have hCt : (pkmAeadCt (pmrMsg (v p))).eval env = pv.msg.aeadCt := by
    simp [pkmAeadCt, pmrMsg, v, Expr.eval, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
  have hMkc : (Env.get env (h₁.wk mst)).2.2 = m5MkSaltCacheToVal m.mkSaltCache := by
    simp [hm, authM5StateToVal]
  cases pv.matchedSess? with
  | none =>
    simp only [Option.map, bindV, Comp.eval]
    rw [hkdfRoC_eval S K_ro (.zero : Var _ authStateTy) _ _ m.hyb.base rfl hRo]
    simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, map_bind, bind_map_left]
    refine bind_congr fun rDr => ?_
    rw [rootRoC_eval S K_ro (.zero : Var _ authStateTy) _ _ _ m.hyb.base rfl hRt]
    simp only [queryPrim_eval, evalPrimQ, evalPrimOp, Expr.eval, Env.get_succ, Env.get_zero,
      hp, preparedM5RecvToVal, Prod.map, drKeyToVal, drKeyV]
    refine bind_congr fun rRk => bind_congr fun mkSeed => bind_congr fun ck1_1 =>
      finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _ rDr.1 rRk.1.1 mkSeed ck1_1
        pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt rDr.2 rRk.2 m.idealRootCache m.mkSaltCache
        rfl rfl rfl rfl hAd hPq hCt rfl rfl (by simp [Expr.eval, hm]) hMkc
  | some s =>
    simp only [Option.map]
    cases pv.sameEph with
    | true =>
      simp only [↓reduceIte]
      exact finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _ s.drKey s.rk1 s.mkSeed s.ck1_1
        pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt m.hyb.base.roCache m.hyb.base.rootRoCache
        m.idealRootCache m.mkSaltCache
        (by simp [iasDrKey, Expr.eval, idealAuthSessionToVal])
        (by simp [iasRk1, Expr.eval, idealAuthSessionToVal])
        (by simp [iasMkSeed, Expr.eval, idealAuthSessionToVal])
        (by simp [iasCk1_1, Expr.eval, idealAuthSessionToVal]) hAd hPq hCt
        (by simp [asRoCache, Expr.eval, authStateToVal])
        (by simp [asRootRoCache, Expr.eval, authStateToVal]) (by simp [Expr.eval, hm]) hMkc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ m.idealRootCache s.sid pv.dhRatchet
        (by simp [Expr.eval, hm]) (by simp [iasSid, Expr.eval, idealAuthSessionToVal])
        (by simp [Expr.eval, hp]) hIrc]
      simp only [map_bind, bind_map_left, queryPrim_eval, evalPrimQ, evalPrimOp, Expr.eval,
        Env.get_succ, Env.get_zero, Prod.map, id_eq]
      refine bind_congr fun rIrc => bind_congr fun mkSeed => bind_congr fun ck1_1 =>
        finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _ s.drKey rIrc.1.1 mkSeed ck1_1
          pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt m.hyb.base.roCache m.hyb.base.rootRoCache
          rIrc.2 m.mkSaltCache (by simp [iasDrKey, Expr.eval, idealAuthSessionToVal]) rfl rfl rfl
          hAd hPq hCt (by simp [asRoCache, Expr.eval, authStateToVal])
          (by simp [asRootRoCache, Expr.eval, authStateToVal]) rfl hMkc

theorem finalizeAuthM5HybKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT}
    (secb b' : Bool) (mst : AuthM5State S) (env : Env Γ) {nRo nRoot : ℕ}
    (hLists : AuthM5ListsBounded K_on nRo nRoot mst) :
    (finalizeAuthM5HybKC checkAuth S K_on (Γ := Γ)).eval
      (.cons (authHybridStateToVal mst.hyb) (.cons b' (.cons secb env))) =
    finalizeAuthM5Prim S checkAuth secb b' mst := by
  have hT {α β : Type} (f : α → OracleComp PrimBaseSpec β) (l : List α) (hl : l.length ≤ K_on) :
      HoldsOnLeaves (fun ys => ys.length ≤ min K_on S.N_dh) (mapMPrim f (l.take S.N_dh)) := by
    have h := mapMPrim_length_le_take f (min K_on S.N_dh) l
    rw [take_min_of_le l hl, authSubHops1to3_mapMPrim_eq] at h
    exact h
  have hEcEval : (allHonestEcPksAuthDslK S K_on).eval
      (.cons (authStateToVal mst.hyb.base)
        (.cons (authHybridStateToVal mst.hyb) (.cons (t := .bool) b' (.cons (t := .bool) secb env)))) =
      allHonestEcPksAuthPrim S mst.hyb.base := by
    simp only [allHonestEcPksAuthPrim, mapML_eq_mapMPrim, authSubHops1to3_mapMPrim_eq,
      Comp.eval, Expr.eval, Env.get, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      peIkAPk, sbSpkPk, oeOpkPk, aseEkASk, authStateToVal, queryPrim_eval, evalPrimQ, evalPrimOp,
      ← List.map_take, mapMPrim_map, Prod.map, id_eq, principalEntryToVal, spkBundleEntryToVal,
      opkEntryToVal, authSessionEntryToVal,
      take_min_of_le (N := S.N_dh) mst.hyb.base.principals hLists.principals_le,
      take_min_of_le (N := S.N_dh) mst.hyb.base.spkBundles hLists.spkBundles_le,
      take_min_of_le (N := S.N_dh) mst.hyb.base.opkEntries hLists.opkEntries_le,
      take_min_of_le (N := S.N_dh) mst.hyb.base.sessions hLists.sessions_le]
    refine (hT _ _ hLists.principals_le).bind_congr _ _ fun _ hp1 =>
      (hT _ _ hLists.spkBundles_le).bind_congr _ _ fun _ hp2 =>
      (hT _ _ hLists.opkEntries_le).bind_congr _ _ fun _ hp3 =>
      (hT _ _ hLists.sessions_le).bind_congr _ _ fun _ hp4 => ?_
    rw [List.take_of_length_le, List.take_of_length_le, List.take_of_length_le]
    · simp only [List.length_append]
      omega
    · simp only [List.length_append, List.length_take]
      omega
    · simp only [List.length_append, List.length_take]
      omega
  have hEcBnd : HoldsOnLeaves (fun ecPks => ecPks.length ≤ 4 * min K_on S.N_dh)
      (allHonestEcPksAuthPrim S mst.hyb.base) := by
    unfold allHonestEcPksAuthPrim
    simp only [authSubHops1to3_mapMPrim_eq]
    exact HoldsOnLeaves.bind (hT _ _ hLists.principals_le) fun _ hp1 =>
      HoldsOnLeaves.bind (hT _ _ hLists.spkBundles_le) fun _ hp2 =>
      HoldsOnLeaves.bind (hT _ _ hLists.opkEntries_le) fun _ hp3 =>
      HoldsOnLeaves.bind (hT _ _ hLists.sessions_le) fun _ hp4 =>
      HoldsOnLeaves.pure (by
        simp only [List.length_append]
        omega)
  unfold finalizeAuthM5HybKC finalizeAuthM5Prim
  dsimp only [authHybridStateToVal] at hEcEval
  rw [Comp.eval, Comp.eval]
  simp only [Expr.eval, Env.get_zero, ahsBase, authHybridStateToVal]
  rw [pure_bind, Comp.eval, hEcEval]
  refine hEcBnd.bind_congr _ _ fun ecPks hEcLen => ?_
  let env1 : Env (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) :=
    .cons ecPks (.cons (authStateToVal mst.hyb.base)
      (.cons (authHybridStateToVal mst.hyb) (.cons b' (.cons secb env))))
  have hCond :
      (boolOr (boolOr (boolOr (hasDuplicateBytesDsl 32 (4 * min K_on S.N_dh) (.var .zero))
          (hasBadSigAuthDsl K_on (.var (.succ (.succ .zero)))))
        (hasKemPkCollisionAuthDsl K_on (.var (.succ (.succ .zero)))))
        (hasBadKemShCrRecordsDsl K_on (.var (.succ (.succ .zero))))).eval env1 =
      (hasDuplicateBytes ecPks || hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb ||
        hasBadKemShCrRecordsPure mst.hyb.initKemRecs mst.hyb.recvKemRecs) := by
    simp only [boolOr_eval]
    rw [hasDuplicateBytesDsl_eval 32 (4 * min K_on S.N_dh) (.var .zero) env1 hEcLen,
      hasBadSigAuthDsl_eval K_on _ _ mst.hyb rfl hLists.sessions_le,
      hasKemPkCollisionAuthDsl_eval K_on _ _ mst.hyb rfl hLists.spkBundles_le,
      hasBadKemShCrRecordsDsl_eval K_on _ _ mst.hyb rfl hLists.initKemRecs_le hLists.recvKemRecs_le]
    rfl
  have hClean := notAllChallengedCleanDsl_eval K_on (.var (.succ .zero)) env1
    mst.hyb.base rfl hLists.sessions_le
  dsimp only [env1, authHybridStateToVal] at hCond hClean
  cases checkAuth with
  | false | true =>
    simp only [finalizeAuthM5BodyKC, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte,
      Comp.eval, samplePrim_bool_eval, boolBeq_eval, hCond, hClean]
    rfl

theorem finalizeAuthM5ClosedKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (secb b' : Bool) (mst : AuthM5State S) {nRo nRoot : ℕ}
    (hLists : AuthM5ListsBounded K_on nRo nRoot mst) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).eval
      (@Env.cons _ _ (.prod authM5StateTy (.prod .bool .bool)) (authM5StateToVal mst, (b', secb)) .nil) =
    finalizeAuthM5Prim S checkAuth secb b' mst := by
  unfold finalizeAuthM5ClosedKC
  simp only [Comp.eval, Expr.eval, Env.get, authM5StateToVal, pure_bind]
  exact finalizeAuthM5HybKC_eval checkAuth S K_on secb b' mst
    (@Env.cons _ _ (.prod authM5StateTy (.prod .bool .bool)) (authM5StateToVal mst, (b', secb)) .nil) hLists

/-! ## Section 6: `AuthM5ListsBounded` & `CacheStepAtMostOne` Preservation Lemmas -/

private theorem mem_support_ite_pure_none {ι : Type} {spec : OracleSpec ι} {α : Type}
    {c : Prop} [Decidable c] {m : OracleComp spec (Option α)} {a : α}
    (h : some a ∈ support (if c then pure none else m)) : ¬ c ∧ some a ∈ support m := by
  split_ifs at h with hc
  · simp at h
  · exact ⟨hc, h⟩

private theorem mem_support_bind_opt_some {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {m : OracleComp spec (Option α)} {f : Option α → OracleComp spec (Option β)} {b : β}
    (h : some b ∈ support (m >>= f)) (hNone : f none = pure none) :
    ∃ x, some x ∈ support m ∧ some b ∈ support (f (some x)) := by
  rcases (mem_support_bind_iff _ _ _).mp h with ⟨none | x, ho, h⟩
  · simp [hNone] at h
  · exact ⟨x, ho, h⟩

private theorem cacheFind_step {K V : Type} [BEq K] (cache : List (K × V)) (k : K)
    {pred : K × V → Bool} {sample : ProbComp V} {p : V × List (K × V)}
    (hPred : ∀ kv, pred kv = (kv.1 == k))
    (hp : p ∈ support (Option.casesOn (motive := fun _ => ProbComp (V × List (K × V))) (cache.find? pred)
      (sample >>= fun v => pure (v, (k, v) :: cache)) (fun kv => pure (kv.2, cache)))) :
    CacheStepAtMostOne cache p.2 := by
  cases hF : cache.find? pred with
  | some _ =>
    rw [hF, support_pure, Set.mem_singleton_iff] at hp
    exact Or.inl (congrArg Prod.snd hp)
  | none =>
    simp only [hF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨v, _, rfl⟩
    refine Or.inr ⟨k, v, Option.isNone_iff_eq_none.mpr ?_, rfl⟩
    rwa [show (fun kv : K × V => kv.1 == k) = pred from funext fun kv => (hPred kv).symm]

theorem evalHkdfRoPure_cacheStep (roCache : List (Bytes × DRKey)) (sec : Bytes)
    {p : DRKey × List (Bytes × DRKey)} (hp : p ∈ support (evalHkdfRoPure roCache sec)) :
    CacheStepAtMostOne roCache p.2 :=
  cacheFind_step roCache sec (fun ⟨_, _⟩ => rfl) (by
    unfold evalHkdfRoPure at hp
    cases hF : roCache.find? (fun (s, _) => s == sec) with
    | none | some _ => rwa [hF] at hp)

theorem evalRootKdfRoPure_cacheStep (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (rk dh : Bytes) {p : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hp : p ∈ support (evalRootKdfRoPure rootRoCache rk dh)) :
    CacheStepAtMostOne rootRoCache p.2 :=
  cacheFind_step rootRoCache (rk, dh) (fun ⟨⟨_, _⟩, _⟩ => rfl)
    (sample := sampleBytes32 >>= fun a => sampleBytes32 >>= fun b => pure (a, b)) (by
      unfold evalRootKdfRoPure at hp
      cases hF : rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
      | some _ => simpa only [hF] using hp
      | none => simpa only [hF, bind_assoc, pure_bind] using hp)

/-- Combined online-step list-bound and exact RO-cache preservation lemma for `stepAuthM5OtherPrim`
    on any non-RO query (reused by `stepAuthM5OtherPrim_online_bounded` and `AuthM5KSendSim`). -/
theorem stepAuthM5OtherPrim_online_bounded_eq {S : Setup} (checkAuth : Bool)
    {nOn nRo nRoot : ℕ} (q : AuthQuery S) (mst : AuthM5State S)
    (hNotRo : ∀ sec, q ≠ .roQuery sec) (hNotRt : ∀ rk dh, q ≠ .roRootQuery rk dh)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim checkAuth S q mst)) :
    AuthM5ListsBounded (nOn + 1) nRo nRoot p.2 ∧
    p.2.hyb.base.roCache = mst.hyb.base.roCache ∧
    p.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  let P : AuthResponse × AuthM5State S → Prop := fun p =>
    AuthM5ListsBounded (nOn + 1) nRo nRoot p.2 ∧
    p.2.hyb.base.roCache = mst.hyb.base.roCache ∧
    p.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache
  have hSame : P (.noneResp, mst) :=
    ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), rfl, rfl⟩
  have hIte {c : Prop} [Decidable c] {m : OracleComp PrimBaseSpec (AuthResponse × AuthM5State S)}
      (h : p ∈ support (if c then pure (.noneResp, mst) else m)) (hm : p ∈ support m → P p) : P p := by
    split_ifs at h
    · exact (by simpa [support_pure] using h : p = _) ▸ hSame
    · exact hm h
  have hBind2 {α β : Type} {m1 : OracleComp PrimBaseSpec α} {m2 : α → OracleComp PrimBaseSpec β}
      {f : α → β → AuthResponse × AuthM5State S}
      (h : p ∈ support (m1 >>= fun a => m2 a >>= fun b => pure (f a b)))
      (hf : ∀ a b, P (f a b)) : P p := by
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨a, _, b, _, rfl⟩
    exact hf a b
  unfold stepAuthM5OtherPrim at hp
  dsimp only at hp
  refine hIte hp fun hp => ?_
  cases q with
  | roQuery sec => exact absurd rfl (hNotRo sec)
  | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
  | revealDhSecrets | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    exact (by simpa [support_pure] using hp : p = _) ▸ hSame
  | initPrin u =>
    exact hIte hp fun hp => hBind2 hp fun _ _ =>
      ⟨{ hSame.1 with principals_le := Nat.succ_le_succ hB.principals_le }, rfl, rfl⟩
  | corruptIK u =>
    dsimp only at hp
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact (by simpa [hF, support_pure] using hp : p = _) ▸ hSame
    | some _ =>
      rcases (by simpa [hF, support_pure] using hp : p = _) with rfl
      exact ⟨{ hSame.1 with
        principals_le := by simpa [List.length_map] using Nat.le_succ_of_le hB.principals_le }, rfl, rfl⟩
  | genSPK u j =>
    refine hIte hp fun hp => ?_
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact (by simpa [hF, support_pure] using hp : p = _) ▸ hSame
    | some _ =>
      simp only [hF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      exact ⟨{ hSame.1 with spkBundles_le := Nat.succ_le_succ hB.spkBundles_le }, rfl, rfl⟩
  | genOPK u j o =>
    exact hIte hp fun hp => hBind2 hp fun _ _ =>
      ⟨{ hSame.1 with opkEntries_le := Nat.succ_le_succ hB.opkEntries_le }, rfl, rfl⟩
  | registerKey sk =>
    exact hIte hp fun hp => hBind2 hp fun _ _ =>
      ⟨{ hSame.1 with advKeys_le := Nat.succ_le_succ hB.advKeys_le }, rfl, rfl⟩

theorem stepAuthM5OtherPrim_online_bounded {S : Setup} (checkAuth : Bool)
    {nOn nRo nRoot : ℕ} (q : AuthQuery S) (mst : AuthM5State S)
    (hNotRo : ∀ sec, q ≠ .roQuery sec) (hNotRt : ∀ rk dh, q ≠ .roRootQuery rk dh)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim checkAuth S q mst)) :
    AuthM5ListsBounded (nOn + 1) nRo nRoot p.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache p.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache p.2.hyb.base.rootRoCache := by
  obtain ⟨hL, hRo, hRt⟩ := stepAuthM5OtherPrim_online_bounded_eq checkAuth q mst hNotRo hNotRt hB hp
  exact ⟨hL, Or.inl hRo, Or.inl hRt⟩

theorem prepareAuthM5SendPrim_cacheStep {S : Setup} (checkAuth idealFreshAead : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bu m0 m1 mst)) :
    CacheStepAtMostOne mst.hyb.base.roCache p.roCache' ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache' := by
  unfold prepareAuthM5SendPrim at hp
  dsimp only at hp
  obtain ⟨_, hp⟩ := mem_support_ite_pure_none (mem_support_ite_pure_none (mem_support_ite_pure_none hp).2).2
  cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [hU] at hp
  | some _ =>
    simp only [hU, mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, hp⟩
    obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    rcases (mem_support_bind_iff _ _ _).mp hp with ⟨_, _, hp⟩
    obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
    obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    obtain ⟨_, _, hp⟩ := mem_support_bind_opt_some hp rfl
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      drPair, hdrPair, _, _, _, _, rkPair, hrkPair, rfl⟩
    constructor
    · unfold sampleSendDrKeyPrim at hdrPair
      split_ifs at hdrPair
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdrPair
        rcases hdrPair with ⟨_, _, rfl⟩
        exact Or.inl rfl
      · exact evalHkdfRoPure_cacheStep mst.hyb.base.roCache _ (mem_support_simulateQ _ _ hdrPair)
    · unfold sampleSendRkPrim at hrkPair
      split_ifs at hrkPair
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrkPair
        rcases hrkPair with ⟨_, _, _, _, rfl⟩
        exact Or.inl rfl
      · exact evalRootKdfRoPure_cacheStep mst.hyb.base.rootRoCache _ _
          (mem_support_simulateQ _ _ hrkPair)

theorem finishAuthM5SendNoP_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (ℕ × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey)) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRo' : roCache'.length ≤ nRo + 1) (hRt' : rootRoCache'.length ≤ nRoot + 1) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1)
      (finishAuthM5SendNoP sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
        ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roCache' rootRoCache' mst).2 := by
  unfold finishAuthM5SendNoP
  dsimp only
  rw [apply_ite Prod.snd, ite_self]
  refine { hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) with
    sessions_le := Nat.succ_le_succ hB.sessions_le
    usedSendSessions_le := Nat.succ_le_succ hB.usedSendSessions_le
    initKemRecs_le := Nat.succ_le_succ hB.initKemRecs_le
    sentOPKEvents_le := by
      rcases peerPrincipal? with none | _
      · exact Nat.le_succ_of_le hB.sentOPKEvents_le
      · cases bundle.opkB? with
        | none => exact Nat.le_succ_of_le hB.sentOPKEvents_le
        | some _ => exact Nat.succ_le_succ hB.sentOPKEvents_le
    sentNoOPKEvents_le := by
      rcases peerPrincipal? with none | _
      · exact Nat.le_succ_of_le hB.sentNoOPKEvents_le
      · cases bundle.opkB? with
        | none => exact Nat.succ_le_succ hB.sentNoOPKEvents_le
        | some _ => exact Nat.le_succ_of_le hB.sentNoOPKEvents_le
    idealSessions_le := by
      cases isIdealSend with
      | false => exact Nat.le_succ_of_le hB.idealSessions_le
      | true => exact Nat.succ_le_succ hB.idealSessions_le
    roCache_le := hRo'
    rootRoCache_le := hRt' }

/-- Updates `AuthM5ListsBounded` and `CacheStepAtMostOne` bounds when persisting updated RO caches
    `(rc', rrc')` after a step (reused by `AuthM5KBaseSim` and `AuthM5KSendSim`). -/
theorem authM5ListsBounded_withCaches_step {S : Setup} {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) {rc' : List (Bytes × DRKey)}
    {rrc' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache rc')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache rrc') :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1)
      { mst with hyb := { mst.hyb with base := { mst.hyb.base with
          roCache := rc'
          rootRoCache := rrc' } } } ∧
    CacheStepAtMostOne mst.hyb.base.roCache rc' ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache rrc' :=
  ⟨(hB.withCaches (Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1))
    (Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1))).mono
    (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩

/-- Combined list-bound and `CacheStepAtMostOne` preservation for `finishAuthM5SendNoP` given a
    prepared send `p` whose RO caches satisfy `CacheStepAtMostOne` (reused by `AuthM5KBaseSim` and
    `AuthM5KSendSim`). -/
theorem finishAuthM5SendNoP_step_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (isIdeal : Bool) (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes)
    (pqMsg : Bytes) (mk : MessageKeys) (ad aeadCt msgPlain : Bytes) (mst : AuthM5State S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache') :
    let out := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isIdeal
      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqMsg mk
      ad aeadCt msgPlain p.roCache' p.rootRoCache' mst
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
  refine ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hB (Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1))
    (Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)),
    by simpa only [finishAuthM5SendNoP, apply_ite Prod.snd, ite_self] using hRoS,
    by simpa only [finishAuthM5SendNoP, apply_ite Prod.snd, ite_self] using hRtS⟩

theorem finishNonIdealSendPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (mst : AuthM5State S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5State S}
    (hr : r ∈ support (finishNonIdealSendPrim p mst)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
  unfold finishNonIdealSendPrim at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨mkSeed, _, ck1_1, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rcases (by simpa [support_pure] using hr : r = _) with rfl
    exact authM5ListsBounded_withCaches_step mst hB hRoS hRtS
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨mk, _, aeadCt, _, rfl⟩
    exact finishAuthM5SendNoP_step_bounded p false mkSeed ck1_1 sp.2.1 sp.2.2 mk _ aeadCt p.msgPlain
      mst hB hRoS hRtS

theorem finishUnifSendPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (mst : AuthM5State S) (nb : List Bytes)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5State S × List Bytes}
    (hr : r ∈ support (finishUnifSendPrim p mst nb)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.1 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.1.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.1.hyb.base.rootRoCache := by
  unfold finishUnifSendPrim at hr
  dsimp only at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨ckP, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rcases (by simpa [support_pure] using hr : r = _) with rfl
    exact authM5ListsBounded_withCaches_step mst hB hRoS hRtS
  | some sp =>
    split_ifs at hr
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨mk, _, ct0, _, t, _, rfl⟩
      exact finishAuthM5SendNoP_step_bounded p p.isIdealSend ckP.1 ckP.2 sp.2.1 sp.2.2 mk _
        (etmBody ct0 ++ t.take 8) p.msgPlain mst hB hRoS hRtS
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨mk, _, aeadCt, _, rfl⟩
      exact finishAuthM5SendNoP_step_bounded p p.isIdealSend ckP.1 ckP.2 sp.2.1 sp.2.2 mk _ aeadCt
        p.msgPlain mst hB hRoS hRtS

private theorem mem_support_sameEph_some {S : Setup} {α : Type} {msg : PreKeyMsg}
    {matched? : Option (IdealAuthSession S)} {f : Bool → α} {a : α}
    (hp : some a ∈ support (match matched? with
      | some s => primQ (.pow8 msg.ephAPk) >>= fun p1 => primQ (.pow8 s.ephAPk) >>= fun p2 =>
          pure (p1 == p2) >>= fun sameEph => pure (some (f sameEph))
      | none => pure false >>= fun sameEph => pure (some (f sameEph)))) : ∃ b, a = f b := by
  cases matched? with
  | none =>
    simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
    exact ⟨false, hp⟩
  | some _ =>
    simp only [mem_support_bind_iff, pure_bind, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hp
    rcases hp with ⟨_, _, _, _, rfl⟩
    exact ⟨_, rfl⟩

theorem prepareAuthM5RecvOPKPrim_props {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : some p ∈ support (prepareAuthM5RecvOPKPrim checkAuth S k j o msg mst)) :
    p.hstDec.base = mst.hyb.base ∧
    p.tag.hstDec = p.hstDec ∧
    p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
    p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
    p.hstDec.idealSessions = mst.hyb.idealSessions ∧
    (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
                      | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1) := by
  unfold prepareAuthM5RecvOPKPrim at hp
  dsimp only at hp
  obtain ⟨_, hp⟩ := mem_support_ite_pure_none (mem_support_ite_pure_none (mem_support_ite_pure_none hp).2).2
  rcases (mem_support_bind_iff _ _ _).mp hp with ⟨_, _, hp⟩
  obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
  split at hp
  · obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, _, _, hp⟩
    obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    obtain ⟨_, _, hp⟩ := mem_support_bind_opt_some hp rfl
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
    obtain ⟨_, rfl⟩ := mem_support_sameEph_some hp
    exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩
  · simp at hp

theorem prepareAuthM5RecvNoOPKPrim_props {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : some p ∈ support (prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg mst)) :
    p.hstDec.base = mst.hyb.base ∧
    p.tag.hstDec = p.hstDec ∧
    p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
    p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
    p.hstDec.idealSessions = mst.hyb.idealSessions ∧
    (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
                      | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1) := by
  unfold prepareAuthM5RecvNoOPKPrim at hp
  dsimp only at hp
  obtain ⟨_, hp⟩ := mem_support_ite_pure_none (mem_support_ite_pure_none (mem_support_ite_pure_none hp).2).2
  rcases (mem_support_bind_iff _ _ _).mp hp with ⟨_, _, hp⟩
  obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
  split at hp
  · simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, _, _, hp⟩
    obtain ⟨_, hp⟩ := mem_support_ite_pure_none hp
    obtain ⟨_, _, hp⟩ := mem_support_bind_opt_some hp rfl
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
    obtain ⟨_, rfl⟩ := mem_support_sameEph_some hp
    exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩
  · simp at hp

theorem evalIdealRootCache_length_le {S : Setup} {n : ℕ}
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes))) (sid : SessionId S) (dh : Bytes)
    (hLen : irc.length ≤ n) {p : (Bytes × Bytes) × List ((SessionId S × Bytes) × (Bytes × Bytes))}
    (hp : p ∈ support (evalIdealRootCache irc sid dh)) :
    p.2.length ≤ n + 1 :=
  Nat.le_trans (cacheFind_step irc (sid, dh) (fun ⟨⟨_, _⟩, _⟩ => rfl)
    (sample := sampleBytes32 >>= fun a => sampleBytes32 >>= fun b => pure (a, b)) (by
      unfold evalIdealRootCache at hp
      cases hF : irc.find? (fun (k, _) => k == (sid, dh)) with
      | some _ => simpa only [hF] using hp
      | none => simpa only [hF, bind_assoc, pure_bind] using hp)).length_le
    (Nat.add_le_add_right hLen 1)

theorem evalMkSaltCache_length_le {S : Setup} {n : ℕ}
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32) (hLen : mkc.length ≤ n)
    {p : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)}
    (hp : p ∈ support (evalMkSaltCache mkc sid salt)) :
    p.2.length ≤ n + 1 :=
  Nat.le_trans (cacheFind_step mkc (sid, salt) (fun ⟨⟨_, _⟩, _⟩ => rfl) (by
    unfold evalMkSaltCache at hp
    cases hF : mkc.find? (fun (k, _) => k == (sid, salt)) with
    | none | some _ => rwa [hF] at hp)).length_le (Nat.add_le_add_right hLen 1)

theorem evalAuthM5RecvScheduleG3_7Prim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    {r : AuthM5RecvScheduleRes S}
    (hr : r ∈ support (evalAuthM5RecvScheduleG3_7Prim mst p)) :
    CacheStepAtMostOne mst.hyb.base.roCache r.2.1 ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.2.1 ∧
    r.2.2.2.1.length ≤ nOn + 1 ∧ r.2.2.2.2.length ≤ nOn + 1 := by
  have hTail {drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc'}
      {res : AuthM5RecvScheduleRes S}
      (hres : res ∈ support (finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt
        rc' rrc' irc' mkc')) : res.2 = (rc', rrc', irc', mkc') := by
    unfold finishRecvScheduleG3_7TailPrim at hres
    rcases (mem_support_bind_iff _ _ _).mp hres with ⟨sp?, _, hres⟩
    cases sp? with
    | none => exact congrArg Prod.snd (by simpa [support_pure] using hres : _ = _)
    | some _ =>
      simp only [mem_support_bind_iff] at hres
      rcases hres with ⟨_, _, pt?, _, hres⟩
      cases pt? with
      | none | some _ => exact congrArg Prod.snd (by simpa [support_pure] using hres : _ = _)
  unfold evalAuthM5RecvScheduleG3_7Prim at hr
  cases hM : p.matchedSess? with
  | some s =>
    simp only [hM] at hr
    split_ifs at hr
    · rw [hTail hr]
      exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩
    · simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨rIrc, hrIrc, _, _, _, _, hres⟩
      rw [hTail hres]
      exact ⟨Or.inl rfl, Or.inl rfl,
        evalIdealRootCache_length_le _ _ _ hB.irc_le (mem_support_simulateQ _ _ hrIrc),
        Nat.le_succ_of_le hB.mkc_le⟩
  | none =>
    simp only [hM, mem_support_bind_iff] at hr
    rcases hr with ⟨rDr, hrDr, rRk, hrRk, _, _, _, _, hres⟩
    rw [hTail hres]
    exact ⟨evalHkdfRoPure_cacheStep _ _ (mem_support_simulateQ _ _ hrDr),
      evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
      Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩

private theorem mem_support_finishRecv_branch {α β : Type}
    {f : OracleComp PrimBaseSpec (Option (ℕ × PrincipalEntry))}
    {evList : List α} {n N : ℕ} {matchP : α → OracleComp PrimBaseSpec Bool} {upd : α → α}
    {mVal : Bool × List α → β} {uVal cVal out : β} {P : β → Prop}
    (hS : out ∈ support (f >>= fun sender? => match sender? with
      | some (_, sE) =>
          if !sE.corrupted then consumeFirstMPrim matchP upd (evList.take N) >>= fun mp => pure (mVal mp)
          else pure cVal
      | none => pure uVal))
    (hLen : evList.length ≤ n) (hU : P uVal) (hC : P cVal)
    (hM : ∀ mp : Bool × List α, mp.2.length ≤ n → P (mVal mp)) :
    P out := by
  have hLenPrim : ∀ (xs : List α) {r : Bool × List α},
      r ∈ support (consumeFirstMPrim matchP upd xs) → r.2.length = xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro r hr
      exact congrArg (List.length ∘ Prod.snd) (by simpa [consumeFirstMPrim] using hr : r = (false, []))
    | cons x xs ih =>
      intro r hr
      simp only [consumeFirstMPrim, mem_support_bind_iff] at hr
      rcases hr with ⟨false | true, _, hr⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, hq, rfl⟩
        simp [ih hq]
      · exact congrArg (List.length ∘ Prod.snd) (by simpa using hr : r = (true, upd x :: xs))
  rw [mem_support_bind_iff] at hS
  rcases hS with ⟨none | ⟨_, sE⟩, _, hS⟩
  · exact (by simpa [support_pure] using hS : out = _) ▸ hU
  · dsimp only at hS
    split_ifs at hS
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hS
      rcases hS with ⟨mp, hmp, rfl⟩
      exact hM mp (Nat.le_trans (by
        rw [hLenPrim _ hmp, List.length_take]
        exact Nat.min_le_right _ _) hLen)
    · exact (by simpa [support_pure] using hS : out = _) ▸ hC

theorem authM5RecvTag_finishPrim_bounded {S : Setup} (checkAuth : Bool) {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (tag : AuthM5RecvTag S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hBase : tag.hstDec.base = mst.hyb.base)
    (hRecvR : tag.hstDec.recvKemRecs.length ≤ nOn + 1)
    (hInitR : tag.hstDec.initKemRecs.length ≤ nOn + 1)
    (hIdeal : tag.hstDec.idealSessions.length ≤ nOn + 1)
    (hUt : match tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ nOn + 1
                          | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ nOn + 1)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache rc')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache rrc')
    (hIrc' : irc'.length ≤ nOn + 1) (hMkc' : mkc'.length ≤ nOn + 1)
    {out : AuthResponse × AuthM5State S}
    (hout : out ∈ support (tag.finishPrim checkAuth (res?, rc', rrc', irc', mkc'))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
  have hBaseM := hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
  let Goal : AuthResponse × AuthM5State S → Prop := fun out =>
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache
  have hMk {initR recvR ideals resp hasWon opkE usedO usedN ut' sentO sentN recvdO recvdN}
      (hRR : recvR.length ≤ nOn + 1) (hIR : initR.length ≤ nOn + 1) (hId : ideals.length ≤ nOn + 1)
      (hO : opkE.length ≤ nOn + 1) (hUO : usedO.length ≤ nOn + 1) (hUN : usedN.length ≤ nOn + 1)
      (hUK : ut'.length ≤ nOn + 1) (hSO : sentO.length ≤ nOn + 1) (hSN : sentN.length ≤ nOn + 1) :
      Goal (resp, ⟨⟨{ mst.hyb.base with
        hasWonAuth := hasWon
        opkEntries := opkE
        usedRecvOPK := usedO
        usedRecvNoOPK := usedN
        seenKyberBaseKeys := ut'
        sentOPKEvents := sentO
        sentNoOPKEvents := sentN
        recvdOPKEvents := recvdO
        recvdNoOPKEvents := recvdN
        roCache := rc'
        rootRoCache := rrc' }, initR, recvR, ideals⟩, irc', mkc'⟩) :=
    ⟨⟨hBaseM.principals_le, hBaseM.spkBundles_le, hO, hBaseM.sessions_le, hBaseM.usedSendSessions_le,
      hUO, hUN, hUK, hBaseM.advKeys_le, hIR, hRR, hSO, hSN, hId, hIrc', hMkc',
      Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1),
      Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)⟩, hRoS, hRtS⟩
  cases res? with
  | none =>
    cases tag with
    | opk _ _ _ _ _ _ _ _ hstDec | noOpk _ _ _ _ _ _ _ hstDec =>
      rcases hstDec with ⟨base, initR, recvR, ideals⟩
      dsimp only [AuthM5RecvTag.hstDec] at hBase hRecvR hInitR hIdeal
      subst hBase
      unfold AuthM5RecvTag.finishPrim at hout
      exact (by simpa [support_pure] using hout : out = _) ▸
        hMk hRecvR hInitR hIdeal hBaseM.opkEntries_le hBaseM.usedRecvOPK_le
          hBaseM.usedRecvNoOPK_le hBaseM.usedKyberTriples_le hBaseM.sentOPKEvents_le
          hBaseM.sentNoOPKEvents_le
  | some _ =>
    cases tag with
    | opk k j o _ _ _ ut _ hstDec =>
      rcases hstDec with ⟨base, initR, recvR, ideals⟩
      dsimp only [AuthM5RecvTag.hstDec] at hBase hRecvR hInitR hIdeal hUt
      subst hBase
      unfold AuthM5RecvTag.finishPrim at hout
      have hO : (mst.hyb.base.opkEntries.map (fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true })
          else (idx, e))).length ≤ nOn + 1 := by
        simpa [List.length_map] using hBaseM.opkEntries_le
      let hM {resp hasWon sentO recvdO} (hSO : sentO.length ≤ nOn + 1) :=
        hMk (resp := resp) (hasWon := hasWon) (usedO := (k.val, j.val, o.val) :: mst.hyb.base.usedRecvOPK)
          (sentO := sentO) (recvdO := recvdO) (recvdN := mst.hyb.base.recvdNoOPKEvents)
          hRecvR hInitR hIdeal hO (Nat.succ_le_succ hB.usedRecvOPK_le)
          hBaseM.usedRecvNoOPK_le hUt hSO hBaseM.sentNoOPKEvents_le
      exact mem_support_finishRecv_branch (P := Goal) hout hBaseM.sentOPKEvents_le
        (hM hBaseM.sentOPKEvents_le) (hM hBaseM.sentOPKEvents_le) fun _ hSO => hM hSO
    | noOpk k j l _ _ ut _ hstDec =>
      rcases hstDec with ⟨base, initR, recvR, ideals⟩
      dsimp only [AuthM5RecvTag.hstDec] at hBase hRecvR hInitR hIdeal hUt
      subst hBase
      unfold AuthM5RecvTag.finishPrim at hout
      let hM {resp hasWon sentN recvdN} (hSN : sentN.length ≤ nOn + 1) :=
        hMk (resp := resp) (hasWon := hasWon) (usedN := (k.val, j.val, l.val) :: mst.hyb.base.usedRecvNoOPK)
          (sentN := sentN) (recvdO := mst.hyb.base.recvdOPKEvents) (recvdN := recvdN)
          hRecvR hInitR hIdeal hBaseM.opkEntries_le hBaseM.usedRecvOPK_le
          (Nat.succ_le_succ hB.usedRecvNoOPK_le) hUt hBaseM.sentOPKEvents_le hSN
      exact mem_support_finishRecv_branch (P := Goal) hout hBaseM.sentNoOPKEvents_le
        (hM hBaseM.sentNoOPKEvents_le) (hM hBaseM.sentNoOPKEvents_le) fun _ hSN => hM hSN

/-- Combines prepared-receive properties (`prepareAuthM5RecvOPKPrim_props` /
    `prepareAuthM5RecvNoOPKPrim_props`), schedule cache bounds, and `AuthM5RecvTag.finishPrim`
    boundedness into a single receive-step preservation lemma (reused by `AuthM5KSendSim`). -/
theorem authM5Recv_finish_bounded_of_prep {S : Setup} (checkAuth : Bool) {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) (sr : AuthM5RecvScheduleRes S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hPrep : p.hstDec.base = mst.hyb.base ∧
      p.tag.hstDec = p.hstDec ∧
      p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
      p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
      p.hstDec.idealSessions = mst.hyb.idealSessions ∧
      (match p.tag with
       | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
       | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1))
    (hSched : CacheStepAtMostOne mst.hyb.base.roCache sr.2.1 ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache sr.2.2.1 ∧
      sr.2.2.2.1.length ≤ nOn + 1 ∧ sr.2.2.2.2.length ≤ nOn + 1)
    {out : AuthResponse × AuthM5State S}
    (hout : out ∈ support (p.tag.finishPrim checkAuth sr)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
  obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ := hPrep
  obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ := hSched
  rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩
  cases hTag : p.tag with
  | opk _ _ _ _ _ _ _ _ _ | noOpk _ _ _ _ _ _ _ _ =>
    rw [hTag] at hTagHst hUt hout
    exact authM5RecvTag_finishPrim_bounded checkAuth mst _ res? rc' rrc' irc' mkc' hB
      (hTagHst ▸ hBase) (hTagHst.symm ▸ hRecvR.symm ▸ Nat.succ_le_succ hB.recvKemRecs_le)
      (hTagHst.symm ▸ hInitR.symm ▸ Nat.le_succ_of_le hB.initKemRecs_le)
      (hTagHst.symm ▸ hIdeal.symm ▸ Nat.le_succ_of_le hB.idealSessions_le)
      (Nat.le_trans hUt (Nat.succ_le_succ hB.usedKyberTriples_le)) hRoS hRtS hIrc' hMkc' hout

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
