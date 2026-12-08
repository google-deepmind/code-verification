/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# End-to-End Simulation Coupling for `prfCkRecv1KeyKindProg` and `prfMkRecv1KeyKindProg`

Proves that the clamped kind-split atomic `CostedReduction`s in `AuthM5KSlot` evaluate to the exact
clamped slot-PRF runners built from `prfCkRecvStepPrim` and `prfMkRecvStepChal`:
- `prfCkRecv1KeyKindProg_eval_eq`
- `prfMkRecv1KeyKindProg_eval_eq`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSim

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg DRKey PrimBaseSpec prfMsgKeysSpec authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface msgKeyPrfOracle B)
open _root_.SignalPqxdh.Security (embedUnif)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5SlotState BKey isTargetB2RootKey
  runWithPrimStepM5 runWithChalStepM5
  stepAuthM5OtherPrim prepareAuthM5SendPrim finishUnifSendPrim
  prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim
  prfCkRecvStepPrim prfMkRecvStepChal)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred bumpPred_apply mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface aiAuthPrim aiPrfMk tlAuthPrim tlPrfMk
  embedTy embedVal projVal embedBase projVal_embedVal mapComp mapComp_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy authRespAtomicTy authSendQAtomicTy authRecvQAtomicTy
  emptyRoBothAvlE aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv CacheStepAtMostOne
  atomRoCache atomRootRoCache dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero
  samplePrim_bool_eval samplePrim_index_eval sampleChal_bool_eval sampleChal_index_eval
  authRespTy sendQTy recvQTy authRespToVal preKeyBundleToVal preKeyMsgToVal
  toDslMk toDslMk_pure toDslMk_bind toDslMk_map pqPrfMkIface_fwdU_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 bKeyTy authM5StateToVal bKeyToVal authM5ShadowStTy
  emptyAuthM5StateE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC
  liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  AuthM5ListsBounded AuthM5ShadowInv rdec_embed_authResp boundedAdv_isQueryBoundP_auth
  simulateQ_handlerImpl_eq_runWithPrimStepM5 simulateQ_handlerImpl_eq_runWithChalStepM5
  liftExpr2_eval liftM5Comp1_eval liftM5PrimChal1_eval
  embedVal_authM5_roCache embedVal_authM5_rootRoCache
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind syncM5ShadowRespC_eval_pure
  isTargetB2RootKeyE_eval
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  stepAuthM5OtherPrim_online_bounded prepareAuthM5SendPrim_cacheStep
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotMetaAtomTy m5SlotShadowStTy m5SlotMetaToVal
  emptyM5SlotMetaE
  slotHaltedAtomE slotForgedAtomE slotTargetKeyAtomE slotSetHaltedAtomE
  slotConsNonB2AtomE isTargetB2RootKeyAtomE
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  m5SlotSendClosedKC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedKC
  prfCkRecvInitLegC prfCkRecvKindInitC prfCkRecvKindHandleC prfCkRecvKindFinishC
  prfCkRecv1KeyKindProg
  prfMkRecvInitLegC prfMkRecvKindInitC prfMkRecvKindHandleC prfMkRecvKindFinishC
  prfMkRecv1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSimBase (
  slotResToVal AuthM5SlotInv emptyM5SlotMetaE_eval
  m5SlotSendKC_eval evalSlotRecvSchedPrePrim evalSlotRecvSchedPrePrim_bind_prim
  evalSlotRecvSchedPrePrim_bind_chal m5SlotRecvPrimKC_eval_opk m5SlotRecvPrimKC_eval_noOpk
  m5SlotRecvChalKC_eval_opk m5SlotRecvChalKC_eval_noOpk mem_support_secEmbedPrim
  evalRootKdfRoPure_mem_or prepareAuthM5SendPrim_rootRo_tracked finishUnifSendPrim_slot_props
  stepAuthM5OtherPrim_online_caches_eq evalSlotRecvSchedPrePrim_slot_props)

/-! ## Section 1: Interface & Atomic Metadata Expression Lemmas -/

private theorem tlAuthPrim_zero : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl
private theorem tlPrfMk_zero : ∀ g, tlPrfMk.unsupportedW g = 0 := fun _ => rfl

private theorem pqPrfMkIface_fwdU_embed (uq : ℕ) :
    pqPrfMkIface.fwdU uq = _root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec)
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))) := (pqPrfMkIface_fwdU_eq uq).symm

private theorem secEmbedPrim_pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) (pure a) = pure a := rfl

private theorem secEmbedPrim_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (m : OracleComp PrimBaseSpec α) (k : α → OracleComp PrimBaseSpec β) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) (m >>= k) =
      _root_.SignalPqxdh.Security.embedPrim (spec := spec) m >>=
        fun a => _root_.SignalPqxdh.Security.embedPrim (spec := spec) (k a) := by
  induction m using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q r ih =>
    change (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.embedPrim (spec := spec) (r u >>= k)) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.embedPrim (spec := spec) (r u)) >>=
          fun a => _root_.SignalPqxdh.Security.embedPrim (spec := spec) (k a)
    rw [bind_assoc]; exact congrArg (_ >>= ·) (funext ih)

private theorem secEmbedPrim_eq_fgEmbedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) m =
      _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) m := rfl

private def pqPrfMkSigIface : Iface pqSig (PrimBaseSpec + prfMsgKeysSpec) where
  fwdU := aiPrfMk.fwdU; uCost := 0; Tag := Empty; dom := Empty.elim; cod := Empty.elim
  enc := fun g _ => g.elim; dec := fun g _ _ => g.elim; qCost := Empty.elim; smp := pqPrimIface.smp

private theorem pqPrfMkSigIface_liftP_eq {α : Type} (p : ProbComp α) :
    pqPrfMkSigIface.liftP p = _root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec) (embedUnif p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t mx ih =>
    change (query (spec := PrimBaseSpec + prfMsgKeysSpec) (.inl (.inl t)) >>= fun u => pqPrfMkSigIface.liftP (mx u)) =
      _root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec)
        (query (spec := PrimBaseSpec) (.inl t) >>= fun u => embedUnif (mx u))
    rw [secEmbedPrim_bind]; exact congrArg (_ >>= ·) (funext ih)

private theorem projVal_prod (a b : PT) (p : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) p = (projVal a p.1, projVal b p.2) := rfl
private theorem embedVal_RSM5 (p : RSM5.denote) :
    embedVal RSM5 p = (embedVal authRespTy p.1, embedVal authM5StateTy p.2) := rfl
private theorem embedVal_m5SlotPair (p : (Ty.prod authM5StateTy m5SlotMetaTy).denote) :
    embedVal (.prod authM5StateTy m5SlotMetaTy) p = (embedVal authM5StateTy p.1, embedVal m5SlotMetaTy p.2) := rfl

private theorem slotHaltedAtomE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ m5SlotShadowStTy) (ρ : Env Γ) (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S)
    (hMeta : (sE.eval ρ).2 = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt)) :
    (slotHaltedAtomE sE).eval ρ = sSt.halted := by simp only [Expr.eval, hMeta, m5SlotMetaToVal, embedVal]

private theorem slotForgedAtomE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ m5SlotShadowStTy) (ρ : Env Γ) (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S)
    (hMeta : (sE.eval ρ).2 = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt)) :
    (slotForgedAtomE sE).eval ρ = sSt.forgedSlot := by simp only [Expr.eval, hMeta, m5SlotMetaToVal, embedVal]

private theorem slotSetHaltedAtomE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ m5SlotShadowStTy) (ρ : Env Γ) (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S)
    (hMeta : (sE.eval ρ).2 = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt)) :
    (slotSetHaltedAtomE sE).eval ρ =
      ((sE.eval ρ).1, embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed { sSt with halted := true })) := by
  simp only [Expr.eval, hMeta, m5SlotMetaToVal, embedVal]

private theorem slotConsNonB2AtomE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mE : Expr pqAtomicOps Γ m5SlotMetaAtomTy) (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S) (rk : Bytes)
    (hMeta : mE.eval ρ = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt)) (hRk : rkE.eval ρ = rk) :
    (slotConsNonB2AtomE mE rkE).eval ρ =
      embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed { sSt with nonB2RootKeys := rk :: sSt.nonB2RootKeys }) := by
  simp only [slotConsNonB2AtomE, Expr.eval, hMeta, hRk, m5SlotMetaToVal, embedVal, embedBase, List.map_cons]

private theorem isTargetB2RootKeyAtomE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ m5SlotShadowStTy) (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S) (rk : Bytes)
    (hMeta : (sE.eval ρ).2 = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt)) (hRk : rkE.eval ρ = rk) :
    (isTargetB2RootKeyAtomE (slotTargetKeyAtomE sE) rkE).eval ρ = isTargetB2RootKey sSt.targetKey? rk := by
  have hTk : (slotTargetKeyAtomE sE).eval ρ = embedVal (.opt bKeyTy) (sSt.targetKey?.map bKeyToVal) := by
    simp only [Expr.eval, hMeta, m5SlotMetaToVal, embedVal]
  have hRk' : rkE.eval ρ = embedVal (B 32) rk := by simpa [embedVal, embedBase] using hRk
  rw [isTargetB2RootKeyAtomE, liftExpr2_eval, hTk, hRk', projVal_embedVal, projVal_embedVal]
  simp only [embedVal]
  cases h : sSt.targetKey? with
  | none =>
    rw [isTargetB2RootKeyE_eval (S := S) (.var .zero) (.var (.succ .zero))
      (.cons (Option.map bKeyToVal none) (.cons rk .nil)) none rk rfl rfl]; rfl
  | some bk =>
    rw [isTargetB2RootKeyE_eval (S := S) (.var .zero) (.var (.succ .zero))
      (.cons (Option.map bKeyToVal (some bk)) (.cons rk .nil)) (some bk) rk rfl rfl]; cases bk <;> rfl

private theorem online_bump_eqs {S : Setup} (c : Fin 4 → ℕ) {t : AuthQuery S} (hOn : authSimPred S 0 t) :
    bumpPred (authSimPred S) c t 0 = c 0 + 1 ∧ bumpPred (authSimPred S) c t 1 = c 1 ∧
    bumpPred (authSimPred S) c t 2 = c 2 := by
  have h1 : ¬ authSimPred S 1 t := by
    cases t <;> simp [authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery, _root_.SignalPqxdh.isAuthRoQuery] at hOn ⊢
  have h2 : ¬ authSimPred S 2 t := by
    cases t <;> simp [authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery, _root_.SignalPqxdh.isAuthRoRootQuery] at hOn ⊢
  exact ⟨by simp [bumpPred_apply, hOn], by simp [bumpPred_apply, h1], by simp [bumpPred_apply, h2]⟩

private theorem authQenc_sendOPK (S : Setup) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    (authCodec S).qenc (.sendOPK u i bu m0 m1) =
      .inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))))))) := by
  cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl

private theorem authQenc_sendNoOPK (S : Setup) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    (authCodec S).qenc (.sendNoOPK u i bu m0 m1) =
      .inr (.inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1)))))))))) := by
  cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl

private theorem authQenc_recvOPK (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) :
    (authCodec S).qenc (.recvOPK k j o msg) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgToVal msg)))))))))) := by
  cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl

private theorem authQenc_recvNoOPK (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) :
    (authCodec S).qenc (.recvNoOPK k j l msg) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgToVal msg))))))))))) := by
  cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl

/-! ## Section 2: Atomic Wrapper Coupling Lemmas -/

private theorem slotSyncMetaC_eval_pure {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} (cap : ℕ) {nOn nRo nRoot nOn' nRo' nRoot' : ℕ}
    (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S) (sA : m5SlotShadowStTy.denote)
    (resp : AuthResponse) (sSt' : AuthM5SlotState S)
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hShadow : AuthM5ShadowInv cap nOn nRo nRoot sSt.mst sA.1)
    (hResE : resE.eval ρ = embedVal m5SlotResLegTy (slotResToVal cSlot mkSeed (resp, sSt')))
    (hBothE : roBothE.eval ρ = sA.1.2) (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' sSt'.mst)
    (hRoStep : CacheStepAtMostOne sSt.mst.hyb.base.roCache sSt'.mst.hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache sSt'.mst.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (slotSyncMetaC (I := I) cap resE roBothE).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp),
          ((embedVal authM5StateTy (authM5StateToVal sSt'.mst), avls'),
           embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeed sSt'))) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' sSt'.mst
        (embedVal authM5StateTy (authM5StateToVal sSt'.mst), avls') := by
  dsimp only [slotSyncMetaC, Comp.eval, Expr.eval]; rw [hResE, hBothE, pure_bind]
  obtain ⟨avls', hSync, hShadow'⟩ := syncM5ShadowRespC_eval_pure (I := I) cap sSt.mst sA.1 resp sSt'.mst
    (.fst (.fst .v0)) (.snd .v0)
    (.cons (embedVal m5SlotResLegTy (slotResToVal cSlot mkSeed (resp, sSt')), sA.1.2) ρ)
    hShadow.ro_shadow hShadow.val_eq rfl rfl hLists' hRoStep hRtStep hRoCap hRtCap
  rw [hSync, pure_bind]; exact ⟨avls', rfl, hShadow'⟩

private theorem sim_bind_extract_inv {ι : Type} {T : OracleSpec ι} {α β γ τ : Type}
    (mA : OracleComp T α) (mS : OracleComp T β) (R : α → β → Prop) (f : α → τ) (g : β → τ) (Q : τ → Prop)
    (hSim : ∀ {δ : Type} (kA : α → OracleComp T δ) (kS : β → OracleComp T δ),
      (∀ a b, R a b → kA a = kS b) → (mA >>= kA) = (mS >>= kS))
    (hEq : ∀ a b, R a b → f a = g b) (hSupS : ∀ b ∈ support mS, Q (g b))
    (kA : α → OracleComp T γ) (kS : β → OracleComp T γ)
    (hK : ∀ a b, R a b → Q (g b) → kA a = kS b) :
    (mA >>= kA) = (mS >>= kS) := by
  classical
  have hBool : (mA >>= fun a => pure (decide (Q (f a)))) = (mS >>= fun b => pure (decide (Q (g b)))) :=
    hSim _ _ fun a b hr => by rw [hEq a b hr]
  have hSupA : ∀ a ∈ support mA, Q (f a) := fun a ha => by
    have hMem : decide (Q (f a)) ∈ support (mS >>= fun b => pure (decide (Q (g b)))) := by
      rw [← hBool, mem_support_bind_iff]; exact ⟨a, ha, by rw [support_pure]; exact Set.mem_singleton _⟩
    rw [mem_support_bind_iff] at hMem; rcases hMem with ⟨b, hb, hEqB⟩
    rw [support_pure, Set.mem_singleton_iff] at hEqB
    exact of_decide_eq_true (hEqB.trans (decide_eq_true (hSupS b hb)))
  calc (mA >>= kA)
      = (mA >>= fun a => if Q (f a) then kA a else mS >>= kS) :=
        bind_congr_of_forall_mem_support mA fun a ha => by simp only [hSupA a ha, ↓reduceIte]
    _ = (mS >>= fun b => if Q (g b) then kS b else mS >>= kS) :=
        hSim _ _ fun a b hr => by rw [hEq a b hr]; split_ifs with hq; exact hK a b hr hq; rfl
    _ = (mS >>= kS) :=
        bind_congr_of_forall_mem_support mS fun b hb => by simp only [hSupS b hb, ↓reduceIte]

private theorem slotRoArmC_sim_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (hfwd : A.fwdU = I.fwdU) {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (sec : Bytes) (ρ : Env Γ)
    (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roQuery sec) → c j + 1 ≤ authSimBounds b j)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp T β)
    (hK : ∀ pA pS, (authCodec S).rdec (.roQuery sec) pA.1 = pS.1 →
      AuthM5SlotInv isCk b cSlot mkSeed (bumpPred (authSimPred S) c (.roQuery sec)) pA.2 pS.2 → kA pA = kS pS) :
    ((slotRoArmC A (AuthKindFuels.ofBudget S b).K_cap).eval (.cons sec (.cons sA ρ)) >>= kA) =
      ((I.liftP (evalHkdfRoPure sSt.mst.hyb.base.roCache sec) >>= fun p =>
          pure (.drKeyResp p.1, { sSt with mst := { sSt.mst with hyb := { sSt.mst.hyb with base :=
            { sSt.mst.hyb.base with roCache := p.2 } } } })) >>= kS) := by
  have hBnd := hInv.counter_inv.ro_step_bounds (t := .roQuery sec) trivial hroom
  have hB0 : bumpPred (authSimPred S) c (.roQuery sec) 0 = c 0 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roQuery sec) 1 = c 1 + 1 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roQuery sec) 2 = c 2 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
  dsimp only [slotRoArmC, Comp.eval]; simp only [bind_assoc, pure_bind]
  have hArm := sim_bind_extract_inv
    ((roM5ShadowArmC A false (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0).eval (.cons sec (.cons sA ρ)))
    (I.liftP (evalHkdfRoPure sSt.mst.hyb.base.roCache sec) >>= fun p =>
      pure (.drKeyResp p.1,
          { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with roCache := p.2 } } }))
    (fun pA pS => (authCodec S).rdec (.roQuery sec) pA.1 = pS.1 ∧
      AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0) (c 0 + c 1 + 1) (c 0 + c 2) pS.2 pA.2)
    (fun pA => atomRootRoCache pA.2.1.1.1) (fun pS => pS.2.hyb.base.rootRoCache) (· = sSt.mst.hyb.base.rootRoCache)
    (fun fA fS hf => by
      have h := roM5ShadowArmC_sim_bind hfwd (S := S) false (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0
        (.cons sec (.cons sA ρ)) sSt.mst sA.1 sec rfl rfl hInv.shadow (by omega) fA fS fun pA pS hR hSh => hf pA pS ⟨hR, hSh⟩
      simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using h)
    (fun _ pS ⟨_, hSh'⟩ => by rw [hSh'.val_eq]; exact embedVal_authM5_rootRoCache pS.2)
    (fun _ hpS => by rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨_, _, hpS⟩; rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; rfl)
    (fun pA => kA (pA.1, (pA.2, sA.2))) (fun pS => kS (pS.1, { sSt with mst := pS.2 }))
    fun pA pS ⟨hR, hSh'⟩ hRtEq => hK _ _ hR
      { counter_inv := hInv.counter_inv.bump (.roQuery sec) hroom
        shadow := hSh'.mono (by omega) (by omega) (by omega)
        nonB2_le := Nat.le_trans hInv.nonB2_le (by omega)
        born_le := Nat.le_trans hInv.born_le (by omega)
        rootRo_tracked := fun e he => hInv.rootRo_tracked e (hRtEq ▸ he)
        mkCache_nil := hInv.mkCache_nil, targetSeed_ok := hInv.targetSeed_ok, meta_eq := hInv.meta_eq }
  simpa only [Expr.eval, Expr.v0, Expr.v2, Env.get, bind_assoc, pure_bind] using hArm

private theorem slotRoRootArmC_sim_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (hfwd : A.fwdU = I.fwdU) {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (rk dh : Bytes) (ρ : Env Γ)
    (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roRootQuery rk dh) → c j + 1 ≤ authSimBounds b j)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp T β)
    (hK : ∀ pA pS, (authCodec S).rdec (.roRootQuery rk dh) pA.1 = pS.1 →
      AuthM5SlotInv isCk b cSlot mkSeed (bumpPred (authSimPred S) c (.roRootQuery rk dh)) pA.2 pS.2 → kA pA = kS pS) :
    ((slotRoRootArmC A (AuthKindFuels.ofBudget S b).K_cap).eval (.cons (rk, dh) (.cons sA ρ)) >>= kA) =
      ((if isTargetB2RootKey sSt.targetKey? rk then pure (.noneResp, { sSt with halted := true })
        else I.liftP (evalRootKdfRoPure sSt.mst.hyb.base.rootRoCache rk dh) >>= fun p =>
          pure (.rootKdfResp p.1.1 p.1.2, { sSt with
            mst := { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with rootRoCache := p.2 } } },
            nonB2RootKeys := rk :: sSt.nonB2RootKeys })) >>= kS) := by
  have hBnd := hInv.counter_inv.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
  have hB0 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 = c 0 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 1 = c 1 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 2 = c 2 + 1 := by simp [bumpPred_apply, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
  unfold slotRoRootArmC; rw [Comp.eval]
  rw [isTargetB2RootKeyAtomE_eval .v1 (.fst .v0) (@Env.cons _ _ (.prod (PB 32) (PB 32)) (rk, dh) (.cons sA ρ))
    cSlot mkSeed sSt rk (by simpa only [Expr.v1, Expr.eval, Env.get] using hInv.meta_eq) rfl]
  by_cases hT : isTargetB2RootKey sSt.targetKey? rk = true
  · simp only [hT, ↓reduceIte, Comp.eval, Expr.eval, Expr.v1, Env.get, pure_bind]
    have hSet := slotSetHaltedAtomE_eval .v1 (@Env.cons _ _ (.prod (PB 32) (PB 32)) (rk, dh)
        (.cons sA ρ)) cSlot mkSeed sSt
      (by simpa only [Expr.v1, Expr.eval, Env.get] using hInv.meta_eq)
    simp only [Expr.eval, Expr.v1, Env.get] at hSet; rw [hSet]
    exact hK _ (.noneResp, { sSt with halted := true }) rfl
      { counter_inv := hInv.counter_inv.bump (.roRootQuery rk dh) hroom
        shadow := hInv.shadow.mono (by omega) (by omega) (by omega)
        nonB2_le := Nat.le_trans hInv.nonB2_le (by omega), born_le := Nat.le_trans hInv.born_le (by omega),
        rootRo_tracked := hInv.rootRo_tracked, mkCache_nil := hInv.mkCache_nil,
        targetSeed_ok := hInv.targetSeed_ok, meta_eq := rfl }
  · simp only [hT, Bool.false_eq_true, ↓reduceIte, Comp.eval, bind_assoc, pure_bind]
    have hArm := sim_bind_extract_inv
      ((roRootM5ShadowArmC A false (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0).eval (.cons (rk, dh)
          (.cons sA ρ)))
      (I.liftP (evalRootKdfRoPure sSt.mst.hyb.base.rootRoCache rk dh) >>= fun p =>
        pure (.rootKdfResp p.1.1 p.1.2,
            { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with rootRoCache := p.2 } } }))
      (fun pA pS => (authCodec S).rdec (.roRootQuery rk dh) pA.1 = pS.1 ∧
        AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0) (c 0 + c 1) (c 0 + c 2 + 1) pS.2 pA.2)
      (fun pA => atomRootRoCache pA.2.1.1.1) (fun pS => pS.2.hyb.base.rootRoCache)
      (fun rrc' => ∀ e ∈ rrc', e ∈ sSt.mst.hyb.base.rootRoCache ∨ e.1 = (rk, dh))
      (fun fA fS hf => by
        have h := roRootM5ShadowArmC_sim_bind hfwd (S := S) false (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0
          (.cons (rk, dh) (.cons sA ρ)) sSt.mst sA.1 rk dh rfl rfl hInv.shadow (by omega) fA fS fun pA pS hR hSh => hf pA pS ⟨hR, hSh⟩
        simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using h)
      (fun _ pS ⟨_, hSh'⟩ => by rw [hSh'.val_eq]; exact embedVal_authM5_rootRoCache pS.2)
      (fun _ hpS => by
        rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p, hp, hpS⟩
        rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
        exact evalRootKdfRoPure_mem_or _ _ _ (mem_support_simulateQ _ _ hp))
      (fun pA => kA (pA.1, (pA.2, (slotConsNonB2AtomE (.snd .v2) (.fst .v1)).eval
        (@Env.cons _ _ (.prod authRespAtomicTy authM5ShadowStTy) pA (@Env.cons _ _ (.prod (PB 32) (PB 32)) (rk, dh)
            (.cons sA ρ))))))
      (fun pS => kS (pS.1, { sSt with mst := pS.2, nonB2RootKeys := rk :: sSt.nonB2RootKeys }))
      fun pA pS ⟨hR, hSh'⟩ hMemOr => by
        rw [slotConsNonB2AtomE_eval (.snd .v2) (.fst .v1)
          (@Env.cons _ _ (.prod authRespAtomicTy authM5ShadowStTy) pA (@Env.cons _ _ (.prod (PB 32) (PB 32)) (rk, dh)
              (.cons sA ρ)))
          cSlot mkSeed sSt rk (by simpa only [Expr.v2, Expr.eval, Env.get] using hInv.meta_eq) (by simp only [Expr.v1, Expr.eval, Env.get])]
        exact hK _ _ hR
          { counter_inv := hInv.counter_inv.bump (.roRootQuery rk dh) hroom
            shadow := hSh'.mono (by omega) (by omega) (by omega)
            nonB2_le := by simp only [List.length_cons]; have := hInv.nonB2_le; omega
            born_le := Nat.le_trans hInv.born_le (by omega)
            rootRo_tracked := fun e he => (hMemOr e he).elim
              (fun hOld => (hInv.rootRo_tracked e hOld).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr)
              (fun hNew => Or.inl (by rw [congrArg Prod.fst hNew]; exact List.mem_cons_self ..))
            mkCache_nil := hInv.mkCache_nil, targetSeed_ok := hInv.targetSeed_ok, meta_eq := rfl }
    simpa only [Expr.eval, Expr.v0, Expr.v2, Env.get, bind_assoc, pure_bind] using hArm

private theorem slotBaseArm_postInv {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S} {t : AuthQuery S}
    (hOn : authSimPred S 0 t) (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    {pS : AuthResponse × AuthM5State S} (hpS : pS ∈ support (stepAuthM5OtherPrim false S t sSt.mst)) :
    AuthM5SlotInv isCk b cSlot mkSeed (bumpPred (authSimPred S) c t)
      ((embedVal authM5StateTy (authM5StateToVal pS.2), sA.1.2), sA.2) { sSt with mst := pS.2 } := by
  obtain ⟨hB0, hB1, hB2⟩ := online_bump_eqs c hOn
  have hNotRo : ∀ sec, t ≠ .roQuery sec := fun sec h => by subst h; exact hOn
  have hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh := fun rk dh h => by subst h; exact hOn
  obtain ⟨hLists', _, _⟩ := stepAuthM5OtherPrim_online_bounded false t sSt.mst hNotRo hNotRt hInv.shadow.lists hpS
  obtain ⟨hRoEq, hRtEq⟩ := stepAuthM5OtherPrim_online_caches_eq false t hOn sSt.mst hpS
  have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 = atomRoCache sA.1.1.1.1 := by
    rw [hInv.shadow.val_eq, embedVal_authM5_roCache, embedVal_authM5_roCache, hRoEq]
  have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 = atomRootRoCache sA.1.1.1.1 := by
    rw [hInv.shadow.val_eq, embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache, hRtEq]
  have hSh' : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2) pS.2
      (embedVal authM5StateTy (authM5StateToVal pS.2), sA.1.2) :=
    ⟨rfl, hLists'.mono (le_refl _) (by omega) (by omega),
      ⟨⟨hRoA ▸ hInv.shadow.ro_shadow.both_valid.ro_valid, hRtA ▸ hInv.shadow.ro_shadow.both_valid.root_valid⟩,
        hRoA ▸ hInv.shadow.ro_shadow.ro_nodup, hRtA ▸ hInv.shadow.ro_shadow.root_nodup⟩⟩
  exact {
    counter_inv := hInv.counter_inv.bump t hroom, shadow := by simpa only [hB0, hB1, hB2] using hSh',
    nonB2_le := Nat.le_trans hInv.nonB2_le (by omega), born_le := Nat.le_trans hInv.born_le (by omega),
    rootRo_tracked := fun e he => hInv.rootRo_tracked e (hRtEq ▸ he),
    mkCache_nil := hInv.mkCache_nil, targetSeed_ok := hInv.targetSeed_ok, meta_eq := hInv.meta_eq }

private theorem slotBaseArmPrimC_sim_bind {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes} {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S) (argVal :
        (embedTy arg).denote) (ρ : Env Γ)
    (hOn : authSimPred S 0 t) (hInv : AuthM5SlotInv true b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hStepEval : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg]) (Γ₂ := [arg, authM5StateTy,
        .prod authM5StateTy arg]) .zero .zero).eval
      (.cons (projVal arg argVal) (.cons (authM5StateToVal sSt.mst)
        (@Env.cons _ _ (.prod authM5StateTy arg) (authM5StateToVal sSt.mst, projVal arg argVal) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S t sSt.mst)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv true b cSlot mkSeed (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    ((slotBaseArmPrimC step).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      ((stepAuthM5OtherPrim false S t sSt.mst >>= fun (resp, mst') => pure (resp, { sSt with mst := mst' })) >>= kS) := by
  dsimp only [slotBaseArmPrimC, Comp.eval]
  rw [bind_assoc, liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, projVal_prod, projVal_embedVal, letV, eval_letC]
  rw [hStepEval, Functor.map_map, bind_map_left, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  simp only [pure_bind, Expr.eval, Expr.v2, Env.get, Prod.map, embedVal_RSM5]
  exact hK _ (pS.1, { sSt with mst := pS.2 }) (rdec_embed_authResp S t pS.1) (slotBaseArm_postInv hOn hInv hroom hpS)

private theorem slotBaseArmChalC_sim_bind {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes} {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S) (argVal :
        (embedTy arg).denote) (ρ : Env Γ)
    (hOn : authSimPred S 0 t) (hInv : AuthM5SlotInv false b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hStepEval : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg]) (Γ₂ := [arg, authM5StateTy,
        .prod authM5StateTy arg]) .zero .zero).eval
      (.cons (projVal arg argVal) (.cons (authM5StateToVal sSt.mst)
        (@Env.cons _ _ (.prod authM5StateTy arg) (authM5StateToVal sSt.mst, projVal arg argVal) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S t sSt.mst)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv false b cSlot mkSeed (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    ((slotBaseArmChalC step).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      ((_root_.SignalPqxdh.Security.embedPrim (stepAuthM5OtherPrim false S t sSt.mst) >>=
        fun (resp, mst') => pure (resp, { sSt with mst := mst' })) >>= kS) := by
  dsimp only [slotBaseArmChalC, Comp.eval]
  erw [bind_assoc, liftM5PrimChal1_eval tlPrfMk tlPrfMk_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, projVal_prod, projVal_embedVal, letV, eval_letC]
  rw [hStepEval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.embedPrim_map, ← secEmbedPrim_eq_fgEmbedPrim,
      Functor.map_map]
  erw [bind_map_left, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  simp only [pure_bind, Expr.eval, Expr.v2, Env.get, Prod.map, embedVal_RSM5]
  exact hK _ (pS.1, { sSt with mst := pS.2 }) (rdec_embed_authResp S t pS.1)
    (slotBaseArm_postInv hOn hInv hroom (mem_support_secEmbedPrim _ hpS))

private abbrev SlotOnlinePost {S : Setup} (isCk : Bool) (mkSeed : Bytes) (c : Fin 4 → ℕ)
    (sSt sSt' : AuthM5SlotState S) : Prop :=
  AuthM5ListsBounded (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2) sSt'.mst ∧
  CacheStepAtMostOne sSt.mst.hyb.base.roCache sSt'.mst.hyb.base.roCache ∧
  CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache sSt'.mst.hyb.base.rootRoCache ∧
  sSt'.nonB2RootKeys.length ≤ c 0 + 1 + c 2 ∧
  sSt'.bornKeys.length ≤ c 0 + 1 ∧
  (∀ e ∈ sSt'.mst.hyb.base.rootRoCache, e.1.1 ∈ sSt'.nonB2RootKeys ∨ (Sum.inr e.1 : BKey S) ∈ sSt'.bornKeys) ∧
  sSt'.targetMkCache = [] ∧
  (if isCk then (sSt'.targetKey?.isSome = true → sSt'.targetMkSeed? = some mkSeed) else sSt'.targetMkSeed? = none)

private theorem slotOnlinePost_refl {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt) : SlotOnlinePost isCk mkSeed c sSt sSt :=
  ⟨hInv.shadow.lists.mono (Nat.le_succ _) (by omega) (by omega), Or.inl rfl, Or.inl rfl,
   Nat.le_trans hInv.nonB2_le (by omega), Nat.le_succ_of_le hInv.born_le,
   hInv.rootRo_tracked, hInv.mkCache_nil, hInv.targetSeed_ok⟩

private theorem slot_online_arm_sim_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes} {c : Fin 4 → ℕ}
    {arg : PT} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (cLeg : Comp pqxdhOps I [.prod (.prod authM5StateTy m5SlotMetaTy) arg] m5SlotResLegTy)
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S) (argVal :
        (embedTy arg).denote) (ρ : Env Γ)
    (mS : OracleComp T (AuthResponse × AuthM5SlotState S))
    (hOn : authSimPred S 0 t) (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hEval : cLeg.eval (.cons ((authM5StateToVal sSt.mst, m5SlotMetaToVal cSlot mkSeed sSt), projVal arg argVal) .nil) =
      slotResToVal cSlot mkSeed <$> mS)
    (hSup : ∀ pS ∈ support mS, SlotOnlinePost isCk mkSeed c sSt pS.2)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp T β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv isCk b cSlot mkSeed (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    (((liftM5Comp1 tl cLeg (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)).bind
        (slotSyncMetaC (I := A.toIface) (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd (.fst .v2)))).eval
        (.cons argVal (.cons sA ρ)) >>= kA) = (mS >>= kS) := by
  have hBnd := hInv.counter_inv.online_step_bounds hOn hroom
  obtain ⟨hB0, hB1, hB2⟩ := online_bump_eqs c hOn
  simp only [Comp.eval, bind_assoc]; rw [liftM5Comp1_eval tl hZero cLeg]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, hInv.meta_eq, projVal_prod, projVal_embedVal]
  rw [hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support mS fun pS hpS => ?_
  rcases hSup pS hpS with ⟨hLists', hRoS, hRtS, hNB', hBorn', hTr', hMkC', hSeed'⟩
  obtain ⟨avls', hSync, hSh'⟩ := slotSyncMetaC_eval_pure (I := A.toIface) (AuthKindFuels.ofBudget S b).K_cap
    cSlot mkSeed sSt sA pS.1 pS.2 (.var .zero) (.snd (.fst .v2))
    (.cons (embedVal m5SlotResLegTy (slotResToVal cSlot mkSeed pS)) (.cons argVal (.cons sA ρ)))
    hInv.shadow rfl rfl hLists' hRoS hRtS (by omega) (by omega)
  rw [hSync, pure_bind]
  exact hK _ pS (rdec_embed_authResp S t pS.1)
    { counter_inv := hInv.counter_inv.bump t hroom, shadow := by simpa only [hB0, hB1, hB2] using hSh',
      nonB2_le := by simpa only [hB0, hB2] using hNB', born_le := by simpa only [hB0] using hBorn',
      rootRo_tracked := hTr', mkCache_nil := hMkC', targetSeed_ok := hSeed', meta_eq := rfl }

private theorem slot_online_arm_primChal_sim_bind
    {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes} {c : Fin 4 → ℕ}
    {arg : PT} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (cLeg : Comp pqxdhOps pqPrimIface [.prod (.prod authM5StateTy m5SlotMetaTy) arg] m5SlotResLegTy)
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S) (argVal :
        (embedTy arg).denote) (ρ : Env Γ)
    (mS : OracleComp PrimBaseSpec (AuthResponse × AuthM5SlotState S))
    (hOn : authSimPred S 0 t) (hInv : AuthM5SlotInv false b cSlot mkSeed c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hEval : cLeg.eval (.cons ((authM5StateToVal sSt.mst, m5SlotMetaToVal cSlot mkSeed sSt), projVal arg argVal) .nil) =
      slotResToVal cSlot mkSeed <$> mS)
    (hSup : ∀ pS ∈ support mS, SlotOnlinePost false mkSeed c sSt pS.2)
    (kA : authRespAtomicTy.denote × m5SlotShadowStTy.denote → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv false b cSlot mkSeed (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    (((liftM5PrimChal1 tlPrfMk cLeg (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)).bind
        (slotSyncMetaC (I := pqPrfMkIface) (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd (.fst .v2)))).eval
        (.cons argVal (.cons sA ρ)) >>= kA) = (_root_.SignalPqxdh.Security.embedPrim mS >>= kS) := by
  have hBnd := hInv.counter_inv.online_step_bounds hOn hroom
  obtain ⟨hB0, hB1, hB2⟩ := online_bump_eqs c hOn
  dsimp only [Comp.eval]; erw [bind_assoc, liftM5PrimChal1_eval tlPrfMk tlPrfMk_zero cLeg]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, hInv.meta_eq, projVal_prod, projVal_embedVal]
  rw [hEval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.embedPrim_map, ← secEmbedPrim_eq_fgEmbedPrim,
      Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  rcases hSup pS (mem_support_secEmbedPrim _ hpS) with ⟨hLists', hRoS, hRtS, hNB', hBorn', hTr', hMkC', hSeed'⟩
  obtain ⟨avls', hSync, hSh'⟩ := slotSyncMetaC_eval_pure (I := pqPrfMkIface) (AuthKindFuels.ofBudget S b).K_cap
    cSlot mkSeed sSt sA pS.1 pS.2 (.var .zero) (.snd (.fst .v2))
    (.cons (embedVal m5SlotResLegTy (slotResToVal cSlot mkSeed pS)) (.cons argVal (.cons sA ρ)))
    hInv.shadow rfl rfl hLists' hRoS hRtS (by omega) (by omega)
  erw [hSync, pure_bind]
  exact hK _ pS (rdec_embed_authResp S t pS.1)
    { counter_inv := hInv.counter_inv.bump t hroom, shadow := by simpa only [hB0, hB1, hB2] using hSh',
      nonB2_le := by simpa only [hB0, hB2] using hNB', born_le := by simpa only [hB0] using hBorn',
      rootRo_tracked := hTr', mkCache_nil := hMkC', targetSeed_ok := hSeed', meta_eq := rfl }

/-! ## Section 3: Support Preservation for Send & Recv Arms -/

private theorem m5SlotSend_support_props {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (opk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt) {pS : AuthResponse × AuthM5SlotState S}
    (hpS : pS ∈ support
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, sSt)
       else prepareAuthM5SendPrim false false S sid u bu m0 m1 sSt.mst >>= fun p? =>
         match p? with
         | none => pure (.noneResp, sSt)
         | some p =>
           if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then pure (.noneResp,
               { sSt with halted := true })
           else finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
             pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' }))) :
    SlotOnlinePost isCk mkSeed c sSt pS.2 := by
  have hNoop := slotOnlinePost_refl hInv
  by_cases hSkip : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
  · simp only [hSkip, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact hNoop
  · simp only [hSkip, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hpS
    rcases hpS with ⟨p?, hp?, hpS⟩
    cases p? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact hNoop
    | some p =>
      dsimp only at hpS
      by_cases hHalt : (!p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey) = true
      · simp only [hHalt, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact hNoop
      · simp only [hHalt, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hpS
        rcases hpS with ⟨⟨resp, mst', nonB2'⟩, hr, rfl⟩
        obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep false false sid u bu m0 m1 sSt.mst hp?
        obtain ⟨hB', hRo', hRt', hNB', hTr'⟩ := finishUnifSendPrim_slot_props p sSt hInv.shadow.lists hRoS hRtS
          hInv.rootRo_tracked (prepareAuthM5SendPrim_rootRo_tracked false false sid u bu m0 m1 sSt.mst hp?) hr
        exact ⟨hB'.mono (le_refl _) (by omega) (by omega), hRo', hRt', by dsimp only at hNB' ⊢; have := hInv.nonB2_le; omega,
          Nat.le_succ_of_le hInv.born_le, hTr', hInv.mkCache_nil, hInv.targetSeed_ok⟩

private theorem m5SlotRecv_finish_core {isCk : Bool} {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Recv S)
    (hInv : AuthM5SlotInv isCk b cSlot mkSeed c sA sSt)
    (hBase : p.hstDec.base = sSt.mst.hyb.base) (hTagHst : p.tag.hstDec = p.hstDec)
    (hRecvR : p.hstDec.recvKemRecs.length = sSt.mst.hyb.recvKemRecs.length + 1)
    (hInitR : p.hstDec.initKemRecs = sSt.mst.hyb.initKemRecs)
    (hIdeal : p.hstDec.idealSessions = sSt.mst.hyb.idealSessions)
    (hUt : match p.tag with
           | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1
           | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1)
    {res? rc' rrc' irc' mkc' nonB2' born' tk' targetDk? resp mst'}
    (hpre? : some ((res?, rc', rrc', irc', mkc'), nonB2', born', tk', targetDk?) ∈
      support (evalSlotRecvSchedPrePrim cSlot sSt p))
    (hFin : (resp, mst') ∈ support (p.tag.finishPrim false (res?, rc', rrc', irc', mkc'))) :
    AuthM5ListsBounded (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2) mst' ∧
    CacheStepAtMostOne sSt.mst.hyb.base.roCache mst'.hyb.base.roCache ∧
    CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache mst'.hyb.base.rootRoCache ∧
    nonB2'.length ≤ c 0 + 1 + c 2 ∧ born'.length ≤ c 0 + 1 ∧
    (∀ e ∈ mst'.hyb.base.rootRoCache, e.1.1 ∈ nonB2' ∨ (Sum.inr e.1 : BKey S) ∈ born') ∧
    (tk'.isSome = true → targetDk?.isSome = true ∨ sSt.targetKey?.isSome = true) := by
  obtain ⟨hRoS, hRtS, hIrc', hMkc', hNB', hBorn', hTr', hTkImp⟩ :=
    evalSlotRecvSchedPrePrim_slot_props cSlot sSt p hBase hInv.shadow.lists hInv.rootRo_tracked hpre?
  have hBase' : p.tag.hstDec.base = sSt.mst.hyb.base := by rw [hTagHst, hBase]
  have hRecv' : p.tag.hstDec.recvKemRecs.length ≤ c 0 + 1 := by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hInv.shadow.lists.recvKemRecs_le
  have hInit' : p.tag.hstDec.initKemRecs.length ≤ c 0 + 1 := by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hInv.shadow.lists.initKemRecs_le
  have hIdeal' : p.tag.hstDec.idealSessions.length ≤ c 0 + 1 := by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hInv.shadow.lists.idealSessions_le
  obtain ⟨hLists', hRo', hRt'⟩ :
      AuthM5ListsBounded (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) mst' ∧
      CacheStepAtMostOne sSt.mst.hyb.base.roCache mst'.hyb.base.roCache ∧
      CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache mst'.hyb.base.rootRoCache := by
    revert hBase' hRecv' hInit' hIdeal' hUt hFin
    cases p.tag with
    | opk _ _ _ _ _ _ ut _ _ | noOpk _ _ _ _ _ ut _ _ =>
      intro hUt hFin hBase' hRecv' hInit' hIdeal'; dsimp only at hUt
      exact authM5RecvTag_finishPrim_bounded false sSt.mst _ res? rc' rrc' irc' mkc'
        hInv.shadow.lists hBase' hRecv' hInit' hIdeal' (by have := hInv.shadow.lists.usedKyberTriples_le; omega)
        hRoS hRtS hIrc' hMkc' hFin
  have hRtEq : mst'.hyb.base.rootRoCache = rrc' := by
    cases hTag : p.tag <;> rw [hTag] at hFin <;> unfold _root_.Proofs.SignalPqxdh.Security.AuthM5RecvTag.finishPrim at hFin <;> dsimp only at hFin
    all_goals cases res? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hFin; cases hFin; rfl
      | some _ =>
        rw [mem_support_bind_iff] at hFin; rcases hFin with ⟨s?, _, hFin⟩
        cases s? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hFin; cases hFin; rfl
        | some _ =>
          dsimp only at hFin; split_ifs at hFin
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hFin; rcases hFin with ⟨_, _, hFin⟩; cases hFin; rfl
          · rw [support_pure, Set.mem_singleton_iff] at hFin; cases hFin; rfl
  exact ⟨hLists'.mono (le_refl _) (by omega) (by omega), hRo', hRt',
    by have := hInv.nonB2_le; omega, by have := hInv.born_le; omega, by rw [hRtEq]; exact hTr', hTkImp⟩

private theorem m5SlotRecvPrim_tail_support {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Recv S)
    (hInv : AuthM5SlotInv true b cSlot mkSeed c sA sSt)
    (hBase : p.hstDec.base = sSt.mst.hyb.base) (hTagHst : p.tag.hstDec = p.hstDec)
    (hRecvR : p.hstDec.recvKemRecs.length = sSt.mst.hyb.recvKemRecs.length + 1)
    (hInitR : p.hstDec.initKemRecs = sSt.mst.hyb.initKemRecs)
    (hIdeal : p.hstDec.idealSessions = sSt.mst.hyb.idealSessions)
    (hUt : match p.tag with
           | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1
           | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1)
    {pS : AuthResponse × AuthM5SlotState S}
    (hpS : pS ∈ support
      (_root_.Proofs.SignalPqxdh.Security.evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeed sSt p >>= fun res? =>
        match res? with
        | none => pure (.noneResp, { sSt with halted := true })
        | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
          p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
          pure (resp, {
            mst := mst', nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tk',
            targetMkSeed? := ms', targetMkCache := mkc', halted := false, forgedSlot := sSt.forgedSlot || fS }))) :
    SlotOnlinePost true mkSeed c sSt pS.2 := by
  have hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed := hInv.targetSeed_ok
  rw [← evalSlotRecvSchedPrePrim_bind_prim cSlot mkSeed sSt p hSeed, bind_assoc, mem_support_bind_iff] at hpS
  rcases hpS with ⟨pre?, hpre?, hpS⟩
  cases pre? with
  | none => simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hpS; subst hpS; have hNoop := slotOnlinePost_refl hInv; exact hNoop
  | some pre =>
    rcases pre with ⟨⟨res?, rc', rrc', irc', mkc'⟩, nonB2', born', tk', targetDk?⟩
    simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hpS
    rcases hpS with ⟨_, _, ⟨resp, mst'⟩, hFin, hpS⟩
    rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
    obtain ⟨h1, h2, h3, h4, h5, h6, hTkImp⟩ :=
      m5SlotRecv_finish_core p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpre? hFin
    refine ⟨h1, h2, h3, h4, h5, h6, hInv.mkCache_nil, fun hTkSome => ?_⟩
    rcases hTkImp hTkSome with hDk | hOld
    · simp [hDk]
    · split_ifs; rfl; exact hSeed hOld

private theorem m5SlotRecvChal_tail_support {S : Setup} {b : QueryBudget} {cSlot : ℕ} {mkSeed : Bytes}
    {c : Fin 4 → ℕ} {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Recv S)
    (hInv : AuthM5SlotInv false b cSlot mkSeed c sA sSt)
    (hBase : p.hstDec.base = sSt.mst.hyb.base) (hTagHst : p.tag.hstDec = p.hstDec)
    (hRecvR : p.hstDec.recvKemRecs.length = sSt.mst.hyb.recvKemRecs.length + 1)
    (hInitR : p.hstDec.initKemRecs = sSt.mst.hyb.initKemRecs)
    (hIdeal : p.hstDec.idealSessions = sSt.mst.hyb.idealSessions)
    (hUt : match p.tag with
           | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1
           | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ sSt.mst.hyb.base.seenKyberBaseKeys.length + 1)
    {pS : AuthResponse × AuthM5SlotState S}
    (hpS : pS ∈ support
      (_root_.Proofs.SignalPqxdh.Security.evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
        match res? with
        | none => pure (.noneResp, { sSt with halted := true })
        | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
          _root_.SignalPqxdh.Security.embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, {
            mst := mst', nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tk',
            targetMkSeed? := ms', targetMkCache := mkc', halted := false, forgedSlot := sSt.forgedSlot || fS }))) :
    SlotOnlinePost false mkSeed c sSt pS.2 := by
  have hSeed : sSt.targetMkSeed? = none := hInv.targetSeed_ok
  rw [← evalSlotRecvSchedPrePrim_bind_chal cSlot sSt p hSeed, bind_assoc, mem_support_bind_iff] at hpS
  rcases hpS with ⟨pre?, hpre?, hpS⟩; have hpre?' := mem_support_secEmbedPrim _ hpre?
  cases pre? with
  | none => simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hpS; subst hpS; have hNoop := slotOnlinePost_refl hInv; exact hNoop
  | some pre =>
    rcases pre with ⟨⟨res?, rc', rrc', irc', mkc'⟩, nonB2', born', tk', targetDk?⟩
    simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hpS
    rcases hpS with ⟨_, _, ⟨resp, mst'⟩, hFinE, hpS⟩
    rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ :=
      m5SlotRecv_finish_core p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpre?' (mem_support_secEmbedPrim _ hFinE)
    exact ⟨h1, h2, h3, h4, h5, h6, hInv.mkCache_nil, rfl⟩

/-! ## Section 4: Per-Step Simulation for `prfCkRecvKindHandleC` & `prfMkRecvKindHandleC` -/

private theorem m5SlotSendClosedKC_eval (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (cSlot : ℕ) (mkSeed : Bytes) (sSt : AuthM5SlotState S)
    (uv : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSidVal : (if opk then (Sum.inl (uv.val, iv) : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy.denote)
                else Sum.inr (Sum.inl (uv.val, iv))) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst) :
    (m5SlotSendClosedKC S K_on K_ro opk).eval
      (.cons ((authM5StateToVal sSt.mst, m5SlotMetaToVal cSlot mkSeed sSt), (uv.val, (iv, (preKeyBundleToVal bu, (m0,
          m1))))) .nil) =
      slotResToVal cSlot mkSeed <$>
        (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, sSt)
         else prepareAuthM5SendPrim false false S sid uv bu m0 m1 sSt.mst >>= fun p? =>
           match p? with
           | none => pure (.noneResp, sSt)
           | some p =>
             if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then pure (.noneResp,
                 { sSt with halted := true })
             else finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
               pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  unfold m5SlotSendClosedKC; simp only [letV, eval_letC, Expr.eval, Env.get_succ, Env.get_zero]
  exact m5SlotSendKC_eval S K_on K_ro opk _ _ _ _ cSlot mkSeed sSt uv iv sid bu m0 m1 rfl rfl rfl hSidVal hLists

private theorem prfMkRecvStepChal_send_eq {S : Setup} (_cSlot : ℕ) (opk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes) (sSt : AuthM5SlotState S) :
    (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, sSt)
     else _root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec)
         (prepareAuthM5SendPrim false false S sid u bu m0 m1 sSt.mst) >>= fun p? =>
       match p? with
       | none => pure (.noneResp, sSt)
       | some p =>
         if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then pure (.noneResp,
             { sSt with halted := true })
         else _root_.SignalPqxdh.Security.embedPrim (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp,
             mst', nonB2') =>
           pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })) =
    _root_.SignalPqxdh.Security.embedPrim
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, sSt)
       else prepareAuthM5SendPrim false false S sid u bu m0 m1 sSt.mst >>= fun p? =>
         match p? with
         | none => pure (.noneResp, sSt)
         | some p =>
           if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then pure (.noneResp,
               { sSt with halted := true })
           else finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
             pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  cases (if opk then bu.opkB?.isNone else bu.opkB?.isSome)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [secEmbedPrim_bind]; refine bind_congr fun p? => ?_
    cases p? with
    | none => rfl
    | some p => dsimp only; split_ifs; rfl; rw [secEmbedPrim_bind]; rfl
  · simp only [↓reduceIte]; rfl

private theorem prfCkRecvKindHandleC_sim_step (S : Setup) (b : QueryBudget) (cSlot : ℕ) (mkSeed : Bytes) {β : Type}
    (c : Fin 4 → ℕ) (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthM5SlotInv true b cSlot mkSeed c sA sSt)
    (kA : (authCodec S).R.denote × m5SlotShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv true b cSlot mkSeed (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    ((prfCkRecvKindHandleC S (AuthKindFuels.ofBudget S b)).eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (prfCkRecvStepPrim S cSlot mkSeed t sSt >>= kS) := by
  set F := AuthKindFuels.ofBudget S b
  unfold prfCkRecvKindHandleC
  rw [Comp.eval, slotHaltedAtomE_eval .v0 (.cons sA (.cons
      ((authCodec S).qenc t) .nil)) cSlot mkSeed sSt hInv.meta_eq]
  by_cases hH : sSt.halted = true
  · unfold prfCkRecvStepPrim; simp only [hH, ↓reduceIte, Comp.eval, Expr.eval, pure_bind]
    exact hK _ (.noneResp, sSt) rfl (hInv.noop_bump t hroom)
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases sSt with | mk mst nonB2 born tk tms tmc halted forged =>
    have hHf : halted = false := Bool.eq_false_iff.mpr hH; subst hHf
    let sSt : AuthM5SlotState S := {
      mst := mst, nonB2RootKeys := nonB2, bornKeys := born, targetKey? := tk,
      targetMkSeed? := tms, targetMkCache := tmc, halted := false, forgedSlot := forged }
    erw [dispatchAuthQ_eval_qenc (.var (.succ .zero)) (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl]
    cases t with
    | initPrin u =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .initPrin u) trivial hroom
      exact slotBaseArmPrimC_sim_bind (fun mst uV => m5InitPrin1KeyB false F.K_on mst uV) sA sSt (.initPrin u) u.val _
        trivial hInv hroom (m5InitPrin1KeyB_eval false S F.K_on _ _ _ sSt.mst u rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega)) kA kS hK
    | corruptIK u =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .corruptIK u) trivial hroom
      exact slotBaseArmPrimC_sim_bind (fun mst uV => m5CorruptB false F.K_on mst uV) sA sSt (.corruptIK u) u.val _
        trivial hInv hroom (m5CorruptB_eval false S F.K_on _ _ _ sSt.mst u rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega)) kA kS hK
    | genSPK u j =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .genSPK u j) trivial hroom
      exact slotBaseArmPrimC_sim_bind (fun mst xV => m5GenSpkB false F.K_on mst xV) sA sSt (.genSPK u j) (u.val,
          j.val) _
        trivial hInv hroom (m5GenSpkB_eval false S F.K_on _ _ _ sSt.mst u j rfl rfl
          (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega) (by dsimp only [F, sSt]; have h := hInv.shadow.lists.spkBundles_le; dsimp only at h; omega)) kA kS hK
    | genOPK u j o =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .genOPK u j o) trivial hroom
      exact slotBaseArmPrimC_sim_bind (fun mst xV => m5GenOpkB false F.K_on mst xV) sA sSt (.genOPK u j o) (u.val, (j.val, o.val)) _
        trivial hInv hroom (m5GenOpkB_eval false S F.K_on _ _ _ sSt.mst u j o rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.opkEntries_le; dsimp only at h; omega)) kA kS hK
    | registerKey sk =>
      exact slotBaseArmPrimC_sim_bind (fun mst skV => m5RegisterB false mst skV) sA sSt (.registerKey sk) sk _
        trivial hInv hroom (m5RegisterB_eval false S _ _ _ sSt.mst sk rfl rfl) kA kS hK
    | revealDhSecrets =>
      rw [show prfCkRecvStepPrim S cSlot mkSeed .revealDhSecrets sSt = pure (.noneResp, sSt) by
        simp only [prfCkRecvStepPrim, sSt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim,
            pure_bind]]
      simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, Comp.eval, Expr.eval, pure_bind]
      exact hK _ (.noneResp, sSt) rfl (hInv.noop_bump .revealDhSecrets hroom)
    | roQuery sec =>
      rw [show prfCkRecvStepPrim S cSlot mkSeed (.roQuery sec) sSt =
          (pqPrimIface.liftP (evalHkdfRoPure sSt.mst.hyb.base.roCache sec) >>= fun p =>
            pure (.drKeyResp p.1,
                { sSt with mst := { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with roCache := p.2 } } } })) by
        simp only [prfCkRecvStepPrim, sSt, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim, Bool.false_and,
            bind_assoc, pure_bind]
        rfl]
      exact slotRoArmC_sim_bind (I := pqPrimIface) rfl sA sSt sec _ hInv hroom kA kS hK
    | roRootQuery rk dh =>
      rw [show prfCkRecvStepPrim S cSlot mkSeed (.roRootQuery rk dh) sSt =
          (if isTargetB2RootKey sSt.targetKey? rk then pure (.noneResp, { sSt with halted := true })
           else pqPrimIface.liftP (evalRootKdfRoPure sSt.mst.hyb.base.rootRoCache rk dh) >>= fun p =>
             pure (.rootKdfResp p.1.1 p.1.2, { sSt with
               mst := { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with rootRoCache := p.2 } } },
               nonB2RootKeys := rk :: sSt.nonB2RootKeys })) by
        simp only [prfCkRecvStepPrim, sSt, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim, Bool.false_and,
            bind_assoc, pure_bind]
        rfl]
      exact slotRoRootArmC_sim_bind (I := pqPrimIface) rfl sA sSt rk dh _ hInv hroom kA kS hK
    | sendOPK u i bu m0 m1 =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .sendOPK u i bu m0 m1) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_sendOPK]
      exact slot_online_arm_sim_bind tlAuthPrim tlAuthPrim_zero (m5SlotSendClosedKC S F.K_on F.K_ro true) sA sSt
        (.sendOPK u i bu m0 m1) _ _ (prfCkRecvStepPrim S cSlot mkSeed (.sendOPK u i bu m0 m1) sSt) trivial hInv hroom
        (by
          rw [projVal_embedVal]
          exact m5SlotSendClosedKC_eval S F.K_on F.K_ro true cSlot mkSeed sSt u i.val (.sendOPK u i) bu m0 m1 rfl
            (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
        (fun pS hpS => m5SlotSend_support_props true (.sendOPK u i) u bu m0 m1 hInv hpS) kA kS hK
    | sendNoOPK u i bu m0 m1 =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .sendNoOPK u i bu m0 m1) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_sendNoOPK]
      exact slot_online_arm_sim_bind tlAuthPrim tlAuthPrim_zero (m5SlotSendClosedKC S F.K_on F.K_ro false) sA sSt
        (.sendNoOPK u i bu m0 m1) _ _ (prfCkRecvStepPrim S cSlot mkSeed
            (.sendNoOPK u i bu m0 m1) sSt) trivial hInv hroom
        (by
          rw [projVal_embedVal]
          exact m5SlotSendClosedKC_eval S F.K_on F.K_ro false cSlot mkSeed sSt u i.val (.sendNoOPK u i) bu m0 m1 rfl
            (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
        (fun pS hpS => m5SlotSend_support_props false (.sendNoOPK u i) u bu m0 m1 hInv hpS) kA kS hK
    | recvOPK k j o msg =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_recvOPK]
      refine slot_online_arm_sim_bind tlAuthPrim tlAuthPrim_zero (m5SlotRecvPrimClosedKC S F.K_on F.K_ro true) sA sSt
        (.recvOPK k j o msg) _ _ (prfCkRecvStepPrim S cSlot mkSeed
            (.recvOPK k j o msg) sSt) trivial hInv hroom ?_ ?_ kA kS hK
      · rw [projVal_embedVal]; unfold m5SlotRecvPrimClosedKC; simp only [letV, eval_letC, Expr.eval, Env.get_succ,
            Env.get_zero]
        exact m5SlotRecvPrimKC_eval_opk S F.K_on F.K_ro _ _ _ _ cSlot mkSeed sSt k j o msg rfl rfl rfl rfl
          (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
          (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.born_le (by dsimp only [F]; omega)) hInv.targetSeed_ok
      · intro pS hpS; unfold prfCkRecvStepPrim at hpS; simp only [sSt, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hpS
        rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact slotOnlinePost_refl hInv
        | some p =>
          obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
            prepareAuthM5RecvOPKPrim_props false k j o msg sSt.mst hp?
          exact m5SlotRecvPrim_tail_support p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpS
    | recvNoOPK k j l msg =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_recvNoOPK]
      refine slot_online_arm_sim_bind tlAuthPrim tlAuthPrim_zero (m5SlotRecvPrimClosedKC S F.K_on F.K_ro false) sA sSt
        (.recvNoOPK k j l msg) _ _ (prfCkRecvStepPrim S cSlot mkSeed
            (.recvNoOPK k j l msg) sSt) trivial hInv hroom ?_ ?_ kA kS hK
      · rw [projVal_embedVal]; unfold m5SlotRecvPrimClosedKC; simp only [letV, eval_letC, Expr.eval, Env.get_succ,
            Env.get_zero]
        exact m5SlotRecvPrimKC_eval_noOpk S F.K_on F.K_ro _ _ _ _ cSlot mkSeed sSt k j l msg rfl rfl rfl rfl
          (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
          (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.born_le (by dsimp only [F]; omega)) hInv.targetSeed_ok
      · intro pS hpS; unfold prfCkRecvStepPrim at hpS; simp only [sSt, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hpS
        rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact slotOnlinePost_refl hInv
        | some p =>
          obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
            prepareAuthM5RecvNoOPKPrim_props false k j l msg sSt.mst hp?
          exact m5SlotRecvPrim_tail_support p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpS

private theorem prfMkRecvKindHandleC_sim_step (S : Setup) (b : QueryBudget) (cSlot : ℕ) {β : Type}
    (c : Fin 4 → ℕ) (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthM5SlotInv false b cSlot [] c sA sSt)
    (kA : (authCodec S).R.denote × m5SlotShadowStTy.denote → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (kS : AuthResponse × AuthM5SlotState S → OracleComp (PrimBaseSpec + prfMsgKeysSpec) β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → AuthM5SlotInv false b cSlot [] (bumpPred
        (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) :
    ((prfMkRecvKindHandleC S (AuthKindFuels.ofBudget S b)).eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (prfMkRecvStepChal S cSlot t sSt >>= kS) := by
  set F := AuthKindFuels.ofBudget S b
  unfold prfMkRecvKindHandleC
  rw [Comp.eval, slotHaltedAtomE_eval .v0 (.cons sA (.cons ((authCodec S).qenc t) .nil)) cSlot [] sSt hInv.meta_eq]
  by_cases hH : sSt.halted = true
  · unfold prfMkRecvStepChal; simp only [hH, ↓reduceIte, Comp.eval, Expr.eval, pure_bind]
    exact hK _ (.noneResp, sSt) rfl (hInv.noop_bump t hroom)
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases sSt with | mk mst nonB2 born tk tms tmc halted forged =>
    have hHf : halted = false := Bool.eq_false_iff.mpr hH; subst hHf
    let sSt : AuthM5SlotState S := {
      mst := mst, nonB2RootKeys := nonB2, bornKeys := born, targetKey? := tk,
      targetMkSeed? := tms, targetMkCache := tmc, halted := false, forgedSlot := forged }
    erw [dispatchAuthQ_eval_qenc (.var (.succ .zero)) (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl]
    cases t with
    | initPrin u =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .initPrin u) trivial hroom
      exact slotBaseArmChalC_sim_bind (fun mst uV => m5InitPrin1KeyB false F.K_on mst uV) sA sSt (.initPrin u) u.val _
        trivial hInv hroom (m5InitPrin1KeyB_eval false S F.K_on _ _ _ sSt.mst u rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega)) kA kS hK
    | corruptIK u =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .corruptIK u) trivial hroom
      exact slotBaseArmChalC_sim_bind (fun mst uV => m5CorruptB false F.K_on mst uV) sA sSt (.corruptIK u) u.val _
        trivial hInv hroom (m5CorruptB_eval false S F.K_on _ _ _ sSt.mst u rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega)) kA kS hK
    | genSPK u j =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .genSPK u j) trivial hroom
      exact slotBaseArmChalC_sim_bind (fun mst xV => m5GenSpkB false F.K_on mst xV) sA sSt (.genSPK u j) (u.val,
          j.val) _
        trivial hInv hroom (m5GenSpkB_eval false S F.K_on _ _ _ sSt.mst u j rfl rfl
          (by dsimp only [F, sSt]; have h := hInv.shadow.lists.principals_le; dsimp only at h; omega) (by dsimp only [F, sSt]; have h := hInv.shadow.lists.spkBundles_le; dsimp only at h; omega)) kA kS hK
    | genOPK u j o =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .genOPK u j o) trivial hroom
      exact slotBaseArmChalC_sim_bind (fun mst xV => m5GenOpkB false F.K_on mst xV) sA sSt (.genOPK u j o) (u.val, (j.val, o.val)) _
        trivial hInv hroom (m5GenOpkB_eval false S F.K_on _ _ _ sSt.mst u j o rfl rfl (by dsimp only [F, sSt]; have h := hInv.shadow.lists.opkEntries_le; dsimp only at h; omega)) kA kS hK
    | registerKey sk =>
      exact slotBaseArmChalC_sim_bind (fun mst skV => m5RegisterB false mst skV) sA sSt (.registerKey sk) sk _
        trivial hInv hroom (m5RegisterB_eval false S _ _ _ sSt.mst sk rfl rfl) kA kS hK
    | revealDhSecrets =>
      rw [show prfMkRecvStepChal S cSlot .revealDhSecrets sSt = pure (.noneResp, sSt) by
        simp only [prfMkRecvStepChal, sSt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim,
            secEmbedPrim_pure, pure_bind]]
      simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, Comp.eval, Expr.eval, pure_bind]
      exact hK _ (.noneResp, sSt) rfl (hInv.noop_bump .revealDhSecrets hroom)
    | roQuery sec =>
      rw [show prfMkRecvStepChal S cSlot (.roQuery sec) sSt =
          (pqPrfMkSigIface.liftP (evalHkdfRoPure sSt.mst.hyb.base.roCache sec) >>= fun p =>
            pure (.drKeyResp p.1,
                { sSt with mst := { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with roCache := p.2 } } } })) by
        simp only [prfMkRecvStepChal, sSt, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim, Bool.false_and,
          secEmbedPrim_bind, secEmbedPrim_pure, bind_assoc, pure_bind, pqPrfMkSigIface_liftP_eq]]
      exact slotRoArmC_sim_bind (I := pqPrfMkSigIface) rfl sA sSt sec _ hInv hroom kA kS hK
    | roRootQuery rk dh =>
      rw [show prfMkRecvStepChal S cSlot (.roRootQuery rk dh) sSt =
          (if isTargetB2RootKey sSt.targetKey? rk then pure (.noneResp, { sSt with halted := true })
           else pqPrfMkSigIface.liftP (evalRootKdfRoPure sSt.mst.hyb.base.rootRoCache rk dh) >>= fun p =>
             pure (.rootKdfResp p.1.1 p.1.2, { sSt with
               mst := { sSt.mst with hyb := { sSt.mst.hyb with base := { sSt.mst.hyb.base with rootRoCache := p.2 } } },
               nonB2RootKeys := rk :: sSt.nonB2RootKeys })) by
        simp only [prfMkRecvStepChal, sSt, Bool.false_eq_true, ↓reduceIte, stepAuthM5OtherPrim, Bool.false_and]
        split_ifs
        rfl
        simp only [secEmbedPrim_bind, secEmbedPrim_pure, bind_assoc, pure_bind, pqPrfMkSigIface_liftP_eq]]
      exact slotRoRootArmC_sim_bind (I := pqPrfMkSigIface) rfl sA sSt rk dh _ hInv hroom kA kS hK
    | sendOPK u i bu m0 m1 =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .sendOPK u i bu m0 m1) trivial hroom
      rw [show prfMkRecvStepChal S cSlot (.sendOPK u i bu m0 m1) sSt = _ from by
        unfold prfMkRecvStepChal; simp only [sSt, Bool.false_eq_true, ↓reduceIte]
        exact prfMkRecvStepChal_send_eq cSlot true (.sendOPK u i) u bu m0 m1 sSt]
      dsimp only [dispatchAuthQEval]; rw [authQenc_sendOPK]
      exact slot_online_arm_primChal_sim_bind (m5SlotSendClosedKC S F.K_on F.K_ro true) sA sSt
        (.sendOPK u i bu m0 m1) _ _ _ trivial hInv hroom
        (by
          rw [projVal_embedVal]
          exact m5SlotSendClosedKC_eval S F.K_on F.K_ro true cSlot [] sSt u i.val (.sendOPK u i) bu m0 m1 rfl
            (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
        (fun pS hpS => m5SlotSend_support_props true (.sendOPK u i) u bu m0 m1 hInv hpS) kA kS hK
    | sendNoOPK u i bu m0 m1 =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .sendNoOPK u i bu m0 m1) trivial hroom
      rw [show prfMkRecvStepChal S cSlot (.sendNoOPK u i bu m0 m1) sSt = _ from by
        unfold prfMkRecvStepChal; simp only [sSt, Bool.false_eq_true, ↓reduceIte]
        exact prfMkRecvStepChal_send_eq cSlot false (.sendNoOPK u i) u bu m0 m1 sSt]
      dsimp only [dispatchAuthQEval]; rw [authQenc_sendNoOPK]
      exact slot_online_arm_primChal_sim_bind (m5SlotSendClosedKC S F.K_on F.K_ro false) sA sSt
        (.sendNoOPK u i bu m0 m1) _ _ _ trivial hInv hroom
        (by
          rw [projVal_embedVal]
          exact m5SlotSendClosedKC_eval S F.K_on F.K_ro false cSlot [] sSt u i.val (.sendNoOPK u i) bu m0 m1 rfl
            (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
        (fun pS hpS => m5SlotSend_support_props false (.sendNoOPK u i) u bu m0 m1 hInv hpS) kA kS hK
    | recvOPK k j o msg =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_recvOPK]
      refine slot_online_arm_sim_bind tlPrfMk tlPrfMk_zero (m5SlotRecvChalClosedKC S F.K_on F.K_ro true) sA sSt
        (.recvOPK k j o msg) _ _ (prfMkRecvStepChal S cSlot (.recvOPK k j o msg) sSt) trivial hInv hroom ?_ ?_ kA kS hK
      · rw [projVal_embedVal]; unfold m5SlotRecvChalClosedKC; simp only [letV, eval_letC, Expr.eval, Env.get_succ,
            Env.get_zero]
        exact m5SlotRecvChalKC_eval_opk S F.K_on F.K_ro _ _ _ _ cSlot [] sSt k j o msg rfl rfl rfl rfl
          (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
          (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.born_le (by dsimp only [F]; omega)) hInv.targetSeed_ok
      · intro pS hpS; unfold prfMkRecvStepChal at hpS; simp only [sSt, Bool.false_eq_true, ↓reduceIte] at hpS
        erw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none => dsimp only at hpS; erw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact slotOnlinePost_refl hInv
        | some p =>
          obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
            prepareAuthM5RecvOPKPrim_props false k j o msg sSt.mst (mem_support_secEmbedPrim _ hp?)
          exact m5SlotRecvChal_tail_support p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpS
    | recvNoOPK k j l msg =>
      have hBnd := hInv.counter_inv.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
      dsimp only [dispatchAuthQEval]; rw [authQenc_recvNoOPK]
      refine slot_online_arm_sim_bind tlPrfMk tlPrfMk_zero (m5SlotRecvChalClosedKC S F.K_on F.K_ro false) sA sSt
        (.recvNoOPK k j l msg) _ _ (prfMkRecvStepChal S cSlot
            (.recvNoOPK k j l msg) sSt) trivial hInv hroom ?_ ?_ kA kS hK
      · rw [projVal_embedVal]; unfold m5SlotRecvChalClosedKC; simp only [letV, eval_letC, Expr.eval, Env.get_succ,
            Env.get_zero]
        exact m5SlotRecvChalKC_eval_noOpk S F.K_on F.K_ro _ _ _ _ cSlot [] sSt k j l msg rfl rfl rfl rfl
          (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
          (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.born_le (by dsimp only [F]; omega)) hInv.targetSeed_ok
      · intro pS hpS; unfold prfMkRecvStepChal at hpS; simp only [sSt, Bool.false_eq_true, ↓reduceIte] at hpS
        erw [mem_support_bind_iff] at hpS; rcases hpS with ⟨p?, hp?, hpS⟩
        cases p? with
        | none => dsimp only at hpS; erw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; exact slotOnlinePost_refl hInv
        | some p =>
          obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ :=
            prepareAuthM5RecvNoOPKPrim_props false k j l msg sSt.mst (mem_support_secEmbedPrim _ hp?)
          exact m5SlotRecvChal_tail_support p hInv hBase hTagHst hRecvR hInitR hIdeal hUt hpS

/-! ## Section 5: Top-Level Evaluation Equalities -/

/-- Exact evaluation equivalence for `prfCkRecv1KeyKindProg S b` against the clamped
    `min b.q_total S.N_recv_tot` slot-PRF runner. -/
theorem prfCkRecv1KeyKindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1Chal : Bytes) :
    (prfCkRecv1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1Chal) =
      (do
        let cSlot ← embedUnif (sampleIndexRange (min b.q_total S.N_recv_tot))
        let secb ← embedUnif ($ᵗ Bool)
        let (_, finalSt) ← runWithPrimStepM5
          (prfCkRecvStepPrim S cSlot mkSeedChal) A.1.run (AuthM5SlotState.empty S secb)
        pure finalSt.forgedSlot) := by
  unfold CostedReduction.eval CostedReduction.impl prfCkRecv1KeyKindProg prfCkRecvKindInitC
  dsimp only; simp only [Comp.eval, bind_assoc]
  have hInit : (mapComp tlAuthPrim (prfCkRecvInitLegC S b)).eval
      (.cons (mkSeedChal, ck1Chal) .nil) =
      embedVal (.prod authM5StateTy m5SlotMetaTy) <$>
        (prfCkRecvInitLegC S b).eval (.cons (mkSeedChal, ck1Chal) .nil) :=
    mapComp_eval tlAuthPrim (prfCkRecvInitLegC S b) (by rfl) (.cons (mkSeedChal, ck1Chal) .nil)
  rw [hInit, bind_map_left]
  unfold prfCkRecvInitLegC
  simp only [bindV, Comp.eval, samplePrim_index_eval, samplePrim_bool_eval, bind_assoc, pure_bind]
  refine bind_congr fun cSlot => bind_congr fun secb => ?_
  have hEmptyMeta : (emptyM5SlotMetaE
      (v (Γ := [(_root_.SignalPqxdh.LegacyCosted.PSamp.index (min b.q_total S.N_recv_tot)).ty,
          .prod (B 32) (B 32)]) .zero)
      (.fst (.var (.succ (.succ .zero))))).eval
      (.cons secb (.cons cSlot (@Env.cons _ _ (.prod (B 32) (B 32)) (mkSeedChal, ck1Chal) .nil))) =
      m5SlotMetaToVal cSlot mkSeedChal (AuthM5SlotState.empty S secb) :=
        emptyM5SlotMetaE_eval _ _ _ cSlot mkSeedChal secb rfl rfl
  simp only [Expr.eval, Expr.v0, Env.get, hEmptyMeta, embedVal_m5SlotPair]
  exact simulateQ_handlerImpl_eq_runWithPrimStepM5 (S := S) (b := b)
    (prfCkRecvKindHandleC S (AuthKindFuels.ofBudget S b)) (prfCkRecvStepPrim S cSlot mkSeedChal)
    (AuthM5SlotInv true b cSlot mkSeedChal) (prfCkRecvKindHandleC_sim_step S b cSlot mkSeedChal)
    A.1.run 0 _ (AuthM5SlotState.empty S secb) (fun _ => Nat.zero_le _)
    (fun j => by simpa only [Pi.zero_apply, Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    (AuthM5SlotInv.empty true S b cSlot mkSeedChal secb) _ _
    fun _ a sA' sS' _ hInv' => by
      dsimp only [prfCkRecvKindFinishC, Comp.eval]
      rw [slotForgedAtomE_eval .v0 (.cons sA' (@Env.cons _ _ .bool a .nil)) cSlot mkSeedChal sS'
        (by simpa only [Expr.v0, Expr.eval, Env.get] using hInv'.meta_eq)]

private theorem prfMkRecvInitLegC_eval (S : Setup) (b : QueryBudget) :
    (mapComp tlPrfMk (prfMkRecvInitLegC S b)).eval (.cons () .nil) =
      (_root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec)
          (embedUnif (sampleIndexRange (min b.q_total S.N_recv_tot))) >>= fun cSlot =>
       _root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec) (embedUnif ($ᵗ Bool)) >>= fun secb =>
       pure (embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
             embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot [] (AuthM5SlotState.empty S secb)))) := by
  erw [mapComp_eval tlPrfMk (prfMkRecvInitLegC S b) (by rfl) (.cons () .nil)]
  unfold prfMkRecvInitLegC
  simp only [bindV, Comp.eval, sampleChal_index_eval, sampleChal_bool_eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.toDslMk_embedUnifMk,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun cSlot => bind_congr fun secb => ?_
  have hEmptyMeta : (emptyM5SlotMetaE
      (v (Γ := [(_root_.SignalPqxdh.LegacyCosted.PSamp.index (min b.q_total S.N_recv_tot)).ty, .unit]) .zero)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB 32 [])).eval
      (.cons secb (.cons cSlot (@Env.cons _ _ .unit () .nil))) =
      m5SlotMetaToVal cSlot [] (AuthM5SlotState.empty S secb) := emptyM5SlotMetaE_eval _ _ _ cSlot [] secb rfl rfl
  simp only [Expr.eval, hEmptyMeta, embedVal_m5SlotPair]; rfl

/-- Exact evaluation equivalence for `prfMkRecv1KeyKindProg S b` against the clamped
    `min b.q_total S.N_recv_tot` slot-PRF runner. -/
theorem prfMkRecv1KeyKindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkRecv1KeyKindProg S b).eval (fun _ => A.1.run) () =
      (do
        let cSlot ← _root_.SignalPqxdh.Security.embedPrim
          (embedUnif (sampleIndexRange (min b.q_total S.N_recv_tot)))
        let secb ← _root_.SignalPqxdh.Security.embedPrim (embedUnif ($ᵗ Bool))
        let (_, finalSt) ← runWithChalStepM5
          (prfMkRecvStepChal S cSlot) A.1.run (AuthM5SlotState.empty S secb)
        pure finalSt.forgedSlot) := by
  unfold CostedReduction.eval CostedReduction.impl prfMkRecv1KeyKindProg prfMkRecvKindInitC
  dsimp only; simp only [Comp.eval, bind_assoc]
  refine (congrArg (· >>= _) (prfMkRecvInitLegC_eval S b)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun cSlot => (bind_assoc _ _ _).trans (bind_congr fun secb => ?_))
  refine (pure_bind _ _).trans ((pure_bind _ _).trans ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get]
  exact simulateQ_handlerImpl_eq_runWithChalStepM5 (S := S) (b := b) pqPrfMkIface_fwdU_embed
    (prfMkRecvKindHandleC S (AuthKindFuels.ofBudget S b)) (prfMkRecvStepChal S cSlot)
    (AuthM5SlotInv false b cSlot []) (prfMkRecvKindHandleC_sim_step S b cSlot)
    A.1.run 0 _ (AuthM5SlotState.empty S secb) (fun _ => Nat.zero_le _)
    (fun j => by simpa only [Pi.zero_apply, Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    (AuthM5SlotInv.empty false S b cSlot [] secb) _ _
    fun _ a sA' sS' _ hInv' => by
      dsimp only [prfMkRecvKindFinishC, Comp.eval]
      rw [slotForgedAtomE_eval .v0 (.cons sA' (@Env.cons _ _ .bool a .nil)) cSlot [] sS'
        (by simpa only [Expr.v0, Expr.eval, Env.get] using hInv'.meta_eq)]

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSim
