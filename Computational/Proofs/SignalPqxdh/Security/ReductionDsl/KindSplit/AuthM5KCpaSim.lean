/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSimBase -- proof-setup: allow-public-import

/-!
# End-to-End Two-Stage Simulation Equivalence for `AuthM5KCpa`

Proves exact experiment equivalence between the kind-split two-stage `ReductionDsl` reduction
`aeadCpaM5_1KeyKindProg S b` (packaged as `aeadCpaM5_1KeyKindAdv S b A`) and the clamped
M5 CPA adversary `aeadCpaReductionAuthM5_1Key_clamped S b A` (matching
`aeadCpaReductionAuthM5_1Key` with target slot sampled from `min b.q_total S.N_send_tot`):
- `aeadCpaM5_1KeyKindProg_aeadIndCpaExp_eq`:
  `aeadIndCpaExp Prim (aeadCpaM5_1KeyKindAdv S b A) = aeadIndCpaExp Prim (aeadCpaReductionAuthM5_1Key_clamped S b A)`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSim

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes Primitives AuthQuery AuthResponse AuthAdversary
  BoundedAdv PrimBaseSpec authSpec isGameQuery isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery
  AeadIndCpaAdv aeadIndCpaExp sampleMessageKeys80 primBaseImpl
  authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security (primQueryBudget embedUnif simulateQ_embedUnif)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5CpaState AuthM5CpaPauseData AuthM5CpaAdvState
  finalizeAuthM5Prim stepAuthM5OtherPrim finishAuthM5SendNoP
  runWithPrimStepM5 runWithPrimStepM5_pure runWithPrimStepM5_query_bind_inl
  runWithPrimStepM5_query_bind_inr
  authM5EraseEvents cpaNormalStepPrim cpaChooseStepPrim runCpaChooseM5 cpaDistM5Prim)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface Mid runFuel TwoStageCostedReduction
  pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (
  isGamePred bumpPred decPred bumpPred_apply
  isQueryBoundP_coin_byPred isQueryBoundP_game_byPred)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy embedVal projVal embedVal_projVal projVal_embedVal
  tlAuthPrim aiAuthPrim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authRespAtomicTy emptyRoBothAvlE emptyRoBothAvlE_valid aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv atomRoCache atomRootRoCache
  dispatchAuthQ_eval_qenc dispatchAuthQEval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext letV eval_letC preKeyBundleToVal preKeyMsgToVal authRespTy authRespToVal
  sendQTy recvQTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 authM5ShadowStTy syncM5ShadowRespC
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB finalizeAuthM5ClosedKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  rdec_embed_authResp boundedAdv_isQueryBoundP_auth liftM5Comp1_eval
  embedVal_authM5_roCache embedVal_authM5_rootRoCache
  AuthM5ListsBounded AuthM5ShadowInv
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind
  syncM5ShadowRespC_eval_pure m5_online_arm_sim_bind
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  finalizeAuthM5ClosedKC_eval stepAuthM5OtherPrim_online_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaPayloadTy m5CpaChOutLegTy m5CpaResLegTy m5CpaPreLegTy
  m5CpaMetaToVal m5CpaPauseDataToVal
  m5CpaMetaAtomTy m5CpaPayloadAtomTy m5CpaShadowStTy m5CpaChOutAtomTy m5CpaPreAtomTy
  m5CpaRecvClosedKC m5CpaSendPreClosedKC m5CpaSendPostClosedKC
  m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC
  cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC
  cpaM5RecvArmC cpaM5SendPreArmC cpaM5SendPostArmC
  cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC
  cpaM5KindResumeC cpaM5KindHandlePostC cpaM5KindFinishC
  aeadCpaM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSimBase (
  m5CpaResToVal m5CpaPreResToVal
  m5CpaRecvClosedKC_eval_opk m5CpaRecvClosedKC_eval_noOpk
  m5CpaSendPostClosedKC_eval_opk m5CpaSendPostClosedKC_eval_noOpk
  m5CpaSendPreClosedKC_eval_opk m5CpaSendPreClosedKC_eval_noOpk
  m5CpaInitLegC_eval m5CpaChDoneLegC_eval m5CpaResumeLegC_eval
  cpaNormalStepPrim_send_recv_bounded cpaChooseStepPrim_send_bounded cpaResume_bounded)

/-! ## Section 1: Packaged Reduction Adversaries & Basic Helpers -/

/-- Packaged `AeadIndCpaAdv` backed by `aeadCpaM5_1KeyKindProg S b`. -/
@[expose] def aeadCpaM5_1KeyKindAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadIndCpaAdv where
  State := Mid (authSpec S) Bool (aeadCpaM5_1KeyKindProg S b).π.denote
    (aeadCpaM5_1KeyKindProg S b).σ.denote
    (Ty.prod (PB authMaxAdLen) (Ty.prod (PB authMaxMsgLen) (PB authMaxMsgLen))).denote
  choose := do
    let r ← (aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false
    pure (r.1.1, r.1.2.1, r.1.2.2, r.2)
  dist st ct? :=
    (aeadCpaM5_1KeyKindProg S b).eval2 st ct? b.q_total false
  q_prim := primQueryBudget S b

/-- Reference M5 CPA adversary with target send slot clamped to `min b.q_total S.N_send_tot`. -/
@[expose] def aeadCpaReductionAuthM5_1Key_clamped (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadIndCpaAdv where
  State := AuthM5CpaAdvState S b.q_total
  choose := do
    let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
    let secb ← embedUnif ($ᵗ Bool)
    runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
      (AuthM5CpaState.empty S secb)
  dist := cpaDistM5Prim S b.q_total
  q_prim := primQueryBudget S b

private theorem tlAuthPrim_zero : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl

private theorem projVal_prod {a b : PT} (p : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) p = (projVal a p.1, projVal b p.2) := rfl

private theorem embedVal_prod {a b : PT} (x : a.denote) (y : b.denote) :
    embedVal (.prod a b) (x, y) = (embedVal a x, embedVal b y) := rfl

private theorem embedVal_RSM5 (r : authRespTy.denote) (m : authM5StateTy.denote) :
    embedVal RSM5 (r, m) = (embedVal authRespTy r, embedVal authM5StateTy m) := rfl

private theorem projVal_opt_bytes {w : ℕ+} (x : Option Bytes) :
    projVal (.opt (B w)) x = x := by
  cases x <;> rfl

private theorem embedVal_chOut (ad m0 m1 : Bytes) :
    embedVal m5CpaChOutLegTy (ad, (m0, m1)) = (ad, (m0, m1)) := rfl

private theorem stepAuthM5OtherPrim_online_caches_eq {S : Setup} (t : AuthQuery S)
    (hOn : authSimPred S 0 t) (mst : AuthM5State S) {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim false S t mst)) :
    p.2.hyb.base.roCache = mst.hyb.base.roCache ∧
    p.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  unfold stepAuthM5OtherPrim at hp
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
  cases t with
  | roQuery _ | roRootQuery _ _ => cases hOn
  | revealDhSecrets | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
  | initPrin u =>
    dsimp only at hp
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
  | corruptIK u =>
    dsimp only at hp
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hF] at hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    | some _ => rw [hF] at hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
  | genSPK u j =>
    dsimp only at hp
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    · cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hF] at hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      | some _ =>
        rw [hF] at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
  | genOPK u j o =>
    dsimp only at hp
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
  | registerKey sk =>
    dsimp only at hp
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## Section 2: CPA State & Pause Invariants -/

/-- Between-query invariant coupling `m5CpaShadowStTy.denote` to `AuthM5CpaState S`. -/
structure AuthM5CpaInv {S : Setup} (b : QueryBudget) (idx : ℕ) (secb : Bool)
    (c : Fin 4 → ℕ) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S) : Prop where
  counter_inv : AuthCounterInv b c
  shadow      : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
                  (c 0) (c 0 + c 1) (c 0 + c 2) sS.mst sA.1
  meta_eq     : sA.2 = embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)

/-- Stage-1 pause invariant coupling `(pA, sA)` to `(pd, sS)` at the paused fresh send. -/
structure AuthM5CpaPauseInv {S : Setup} (b : QueryBudget) (idx : ℕ) (secb : Bool)
    (c' : Fin 4 → ℕ) (pA : m5CpaPayloadAtomTy.denote) (sA : m5CpaShadowStTy.denote)
    (pd : AuthM5CpaPauseData S) (sS : AuthM5CpaState S) : Prop where
  counter_inv : AuthCounterInv b c'
  online_pos  : 1 ≤ c' 0
  shadow      : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
                  (c' 0 - 1) ((c' 0 - 1) + c' 1) ((c' 0 - 1) + c' 2) sS.mst sA.1
  meta_eq     : sA.2 = embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)
  pd_eq       : pA = embedVal m5CpaPayloadTy (m5CpaPauseDataToVal pd)
  ro_eq       : pd.p.roCache' = sS.mst.hyb.base.roCache
  rootRo_eq   : pd.p.rootRoCache' = sS.mst.hyb.base.rootRoCache

private theorem AuthM5CpaInv.noop_bump {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {sA : m5CpaShadowStTy.denote} {sS : AuthM5CpaState S}
    (hInv : AuthM5CpaInv b idx secb c sA sS) (t : AuthQuery S)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) :
    AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) sA sS := by
  have h0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by
    simp only [bumpPred_apply]; split_ifs <;> omega
  have h1 : c 1 ≤ bumpPred (authSimPred S) c t 1 := by
    simp only [bumpPred_apply]; split_ifs <;> omega
  have h2 : c 2 ≤ bumpPred (authSimPred S) c t 2 := by
    simp only [bumpPred_apply]; split_ifs <;> omega
  exact {
    counter_inv := hInv.counter_inv.bump t hroom
    shadow      := hInv.shadow.mono h0 (by omega) (by omega)
    meta_eq     := hInv.meta_eq
  }

/-! ## Section 3: Per-Arm & Stage-Component Couplings -/

private theorem cpaM5BaseArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {arg : PT} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (t : AuthQuery S) (argVal : (embedTy arg).denote) (ρ : Env Γ)
    (hOn : authSimPred S 0 t)
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hStepEval : (step (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
        (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
        (.cons (projVal arg argVal) (.cons (authM5StateToVal sS.mst)
          (@Env.cons _ _ (.prod authM5StateTy arg) (authM5StateToVal sS.mst, projVal arg argVal) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S t sS.mst)
    (hOther : cpaNormalStepPrim S idx t sS =
      (stepAuthM5OtherPrim false S t sS.mst >>= fun (resp, mst') =>
        pure (resp, { sS with mst := mst' })))
    (kA : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5BaseArmC step).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      (cpaNormalStepPrim S idx t sS >>= kS) := by
  rw [hOther]
  have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    have : ¬ authSimPred S 1 t := by
      cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoQuery] at hOn ⊢
    simp [bumpPred_apply, this]
  have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    have : ¬ authSimPred S 2 t := by
      cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoRootQuery] at hOn ⊢
    simp [bumpPred_apply, this]
  have hNotRo : ∀ sec, t ≠ .roQuery sec := fun sec h => by subst h; exact hOn
  have hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh := fun rk dh h => by subst h; exact hOn
  dsimp only [cpaM5BaseArmC, Comp.eval]
  erw [bind_assoc, liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, letV, eval_letC]
  have hArg : projVal (.prod authM5StateTy arg)
      (embedVal authM5StateTy (authM5StateToVal sS.mst), argVal) =
      (authM5StateToVal sS.mst, projVal arg argVal) := by
    rw [projVal_prod, projVal_embedVal]
  rw [hArg, hStepEval, Functor.map_map]
  erw [bind_map_left, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  obtain ⟨hLists', _, _⟩ := stepAuthM5OtherPrim_online_bounded false t sS.mst hNotRo hNotRt hInv.shadow.lists hpS
  obtain ⟨hRoEq, hRtEq⟩ := stepAuthM5OtherPrim_online_caches_eq t hOn sS.mst hpS
  simp only [pure_bind, Expr.eval, Expr.v2, Env.get, Prod.map]
  refine hK _ (pS.1, { sS with mst := pS.2 }) (rdec_embed_authResp S t pS.1) ?_
  have hSh' : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
      (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2) pS.2
      (embedVal authM5StateTy (authM5StateToVal pS.2), sA.1.2) := by
    refine ⟨rfl, hLists'.mono (le_refl _) (by omega) (by omega), ?_⟩
    have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
        atomRoCache sA.1.1.1.1 := by
      rw [hInv.shadow.val_eq, embedVal_authM5_roCache, embedVal_authM5_roCache, hRoEq]
    have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 =
        atomRootRoCache sA.1.1.1.1 := by
      rw [hInv.shadow.val_eq, embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache, hRtEq]
    exact ⟨⟨hRoA ▸ hInv.shadow.ro_shadow.both_valid.ro_valid,
            hRtA ▸ hInv.shadow.ro_shadow.both_valid.root_valid⟩,
      hRoA ▸ hInv.shadow.ro_shadow.ro_nodup,
      hRtA ▸ hInv.shadow.ro_shadow.root_nodup⟩
  have hSnd : (embedVal RSM5 (authRespToVal pS.1, authM5StateToVal pS.2)).2 =
      embedVal authM5StateTy (authM5StateToVal pS.2) := rfl
  exact {
    counter_inv := hInv.counter_inv.bump t hroom
    shadow      := by rw [hSnd]; simpa only [hB0, hB1, hB2] using hSh'
    meta_eq     := hInv.meta_eq
  }

private theorem cpaM5RoArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S) (sec : Bytes) (ρ : Env Γ)
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roQuery sec) → c j + 1 ≤ authSimBounds b j)
    (kA : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roQuery sec) pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c (.roQuery sec)) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5RoArmC (AuthKindFuels.ofBudget S b).K_cap).eval (.cons sec (.cons sA ρ)) >>= kA) =
      (cpaNormalStepPrim S idx (.roQuery sec) sS >>= kS) := by
  have hBnd := hInv.counter_inv.ro_step_bounds (t := .roQuery sec) trivial hroom
  have hB0 : bumpPred (authSimPred S) c (.roQuery sec) 0 = c 0 := by
    simp [bumpPred_apply, authSimPred, isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roQuery sec) 1 = c 1 + 1 := by
    simp [bumpPred_apply, authSimPred, isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roQuery sec) 2 = c 2 := by
    simp [bumpPred_apply, authSimPred, isAuthRoRootQuery]
  have hEq : cpaNormalStepPrim S idx (.roQuery sec) sS =
      ((if false && sS.mst.hyb.base.hasWonAuth then pure (.noneResp, sS.mst)
        else pqPrimIface.liftP (evalHkdfRoPure sS.mst.hyb.base.roCache sec) >>= fun p =>
          pure (.drKeyResp p.1,
            { sS.mst with hyb := { sS.mst.hyb with base :=
              { sS.mst.hyb.base with roCache := p.2 } } })) >>= fun p =>
        pure (p.1, { sS with mst := p.2 })) := by
    simp only [cpaNormalStepPrim, stepAuthM5OtherPrim, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, bind_assoc, pure_bind]
    rfl
  rw [hEq, bind_assoc]
  dsimp only [cpaM5RoArmC, Comp.eval]
  rw [bind_assoc]
  refine roM5ShadowArmC_sim_bind (I := pqPrimIface) (A := aiAuthPrim) rfl false
    (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0 (.cons sec (.cons sA ρ))
    sS.mst sA.1 sec rfl rfl hInv.shadow (by omega) _ _ (fun pA pS hR hSh' => ?_)
  simp only [pure_bind, Expr.eval, Expr.v0, Expr.v2, Env.get]
  refine hK (pA.1, (pA.2, sA.2)) (pS.1, { sS with mst := pS.2 }) hR ?_
  exact {
    counter_inv := hInv.counter_inv.bump (.roQuery sec) hroom
    shadow      := by simpa only [hB0, hB1, hB2, Nat.add_assoc] using hSh'
    meta_eq     := hInv.meta_eq
  }

private theorem cpaM5RoRootArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S) (rk dh : Bytes) (ρ : Env Γ)
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roRootQuery rk dh) → c j + 1 ≤ authSimBounds b j)
    (kA : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roRootQuery rk dh) pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c (.roRootQuery rk dh)) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5RoRootArmC (AuthKindFuels.ofBudget S b).K_cap).eval (.cons (rk, dh) (.cons sA ρ)) >>= kA) =
      (cpaNormalStepPrim S idx (.roRootQuery rk dh) sS >>= kS) := by
  have hBnd := hInv.counter_inv.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
  have hB0 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 = c 0 := by
    simp [bumpPred_apply, authSimPred, isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 1 = c 1 := by
    simp [bumpPred_apply, authSimPred, isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 2 = c 2 + 1 := by
    simp [bumpPred_apply, authSimPred, isAuthRoRootQuery]
  have hEq : cpaNormalStepPrim S idx (.roRootQuery rk dh) sS =
      ((if false && sS.mst.hyb.base.hasWonAuth then pure (.noneResp, sS.mst)
        else pqPrimIface.liftP (evalRootKdfRoPure sS.mst.hyb.base.rootRoCache rk dh) >>= fun p =>
          pure (.rootKdfResp p.1.1 p.1.2,
            { sS.mst with hyb := { sS.mst.hyb with base :=
              { sS.mst.hyb.base with rootRoCache := p.2 } } })) >>= fun p =>
        pure (p.1, { sS with mst := p.2 })) := by
    simp only [cpaNormalStepPrim, stepAuthM5OtherPrim, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, bind_assoc, pure_bind]
    rfl
  rw [hEq, bind_assoc]
  dsimp only [cpaM5RoRootArmC, Comp.eval]
  rw [bind_assoc]
  refine roRootM5ShadowArmC_sim_bind (I := pqPrimIface) (A := aiAuthPrim) rfl false
    (AuthKindFuels.ofBudget S b).K_cap (.fst .v1) .v0 (.cons (rk, dh) (.cons sA ρ))
    sS.mst sA.1 rk dh rfl rfl hInv.shadow (by omega) _ _ (fun pA pS hR hSh' => ?_)
  simp only [pure_bind, Expr.eval, Expr.v0, Expr.v2, Env.get]
  refine hK (pA.1, (pA.2, sA.2)) (pS.1, { sS with mst := pS.2 }) hR ?_
  exact {
    counter_inv := hInv.counter_inv.bump (.roRootQuery rk dh) hroom
    shadow      := by simpa only [hB0, hB1, hB2, Nat.add_assoc] using hSh'
    meta_eq     := hInv.meta_eq
  }

private theorem cpaM5RecvArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (opk : Bool) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (t : AuthQuery S) (argVal : (embedTy recvQTy).denote) (ρ : Env Γ)
    (hRecv : (∃ k j o msg, t = .recvOPK k j o msg) ∨ (∃ k j l msg, t = .recvNoOPK k j l msg))
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hEval : (m5CpaRecvClosedKC S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro opk).eval
        (.cons (authM5StateToVal sS.mst, projVal recvQTy argVal) .nil) =
      Prod.map authRespToVal (fun s' => authM5StateToVal s'.mst) <$> cpaNormalStepPrim S idx t sS)
    (kA : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5RecvArmC S (AuthKindFuels.ofBudget S b) opk).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      (cpaNormalStepPrim S idx t sS >>= kS) := by
  have hOn : authSimPred S 0 t := by rcases hRecv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> trivial
  have hBnd := hInv.counter_inv.online_step_bounds hOn hroom
  have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    rcases hRecv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    rcases hRecv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoRootQuery]
  have hSendCount : ∀ pS ∈ support (cpaNormalStepPrim S idx t sS), pS.2.sendCount = sS.sendCount := by
    intro pS hpS
    rcases hRecv with ⟨k, j, o, msg, rfl⟩ | ⟨k, j, l, msg, rfl⟩
    · unfold cpaNormalStepPrim at hpS; dsimp only at hpS
      rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨prep?, _, hpS⟩
      cases prep? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; rfl
      | some prep =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
        rcases hpS with ⟨_, _, _, _, rfl⟩; rfl
    · unfold cpaNormalStepPrim at hpS; dsimp only at hpS
      rw [mem_support_bind_iff] at hpS; rcases hpS with ⟨prep?, _, hpS⟩
      cases prep? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hpS; subst hpS; rfl
      | some prep =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS
        rcases hpS with ⟨_, _, _, _, rfl⟩; rfl
  have hSR : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨
      (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1) ∨
      (∃ k j o msg, t = .recvOPK k j o msg) ∨
      (∃ k j l msg, t = .recvNoOPK k j l msg) := Or.inr (Or.inr hRecv)
  dsimp only [cpaM5RecvArmC, Comp.eval]
  rw [bind_assoc, liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq]
  have hArg : projVal (.prod authM5StateTy recvQTy)
      (embedVal authM5StateTy (authM5StateToVal sS.mst), argVal) =
      (authM5StateToVal sS.mst, projVal recvQTy argVal) := by
    rw [projVal_prod, projVal_embedVal]
  rw [hArg, hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  obtain ⟨hLists', hRoS, hRtS⟩ := cpaNormalStepPrim_send_recv_bounded idx t sS hInv.shadow.lists hSR hpS
  have hSC := hSendCount pS hpS
  have hSync : ∃ avls',
      (syncM5ShadowRespC (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap (.var .zero) (.snd (.fst .v2))).eval
        (.cons (embedVal RSM5 (authRespToVal pS.1, authM5StateToVal pS.2.mst)) (.cons argVal (.cons sA ρ))) =
        pure (embedVal authRespTy (authRespToVal pS.1),
          (embedVal authM5StateTy (authM5StateToVal pS.2.mst), avls')) ∧
      AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2)
        pS.2.mst (embedVal authM5StateTy (authM5StateToVal pS.2.mst), avls') :=
    syncM5ShadowRespC_eval_pure (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap
      sS.mst sA.1 pS.1 pS.2.mst (.var .zero) (.snd (.fst .v2))
      (.cons (embedVal RSM5 (authRespToVal pS.1, authM5StateToVal pS.2.mst)) (.cons argVal (.cons sA ρ)))
      hInv.shadow.ro_shadow hInv.shadow.val_eq rfl rfl
      (hLists'.mono (nRo' := c 0 + 1 + c 1) (nRoot' := c 0 + 1 + c 2) (le_refl _) (by omega) (by omega))
      hRoS hRtS (by omega) (by omega)
  rcases hSync with ⟨avls', hSyncEq, hSh'⟩
  simp only [Prod.map]
  rw [bind_assoc, hSyncEq, pure_bind]
  simp only [Expr.eval, Expr.v3, Env.get, pure_bind]
  refine hK _ pS (rdec_embed_authResp S t pS.1) ?_
  exact {
    counter_inv := hInv.counter_inv.bump t hroom
    shadow      := by simpa only [hB0, hB1, hB2] using hSh'
    meta_eq     := by rw [hInv.meta_eq]; simp only [m5CpaMetaToVal, hSC]
  }

private theorem cpaM5SendPostArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (opk : Bool) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (t : AuthQuery S) (argVal : (embedTy sendQTy).denote) (ρ : Env Γ)
    (hSend : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1))
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hEval : (m5CpaSendPostClosedKC S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro opk).eval
        (.cons ((authM5StateToVal sS.mst, m5CpaMetaToVal idx secb sS), projVal sendQTy argVal) .nil) =
      m5CpaResToVal idx secb <$> cpaNormalStepPrim S idx t sS)
    (kA : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5SendPostArmC S (AuthKindFuels.ofBudget S b) opk).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      (cpaNormalStepPrim S idx t sS >>= kS) := by
  have hOn : authSimPred S 0 t := by rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> trivial
  have hBnd := hInv.counter_inv.online_step_bounds hOn hroom
  have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoRootQuery]
  have hSR : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨
      (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1) ∨
      (∃ k j o msg, t = .recvOPK k j o msg) ∨
      (∃ k j l msg, t = .recvNoOPK k j l msg) := by
    rcases hSend with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  dsimp only [cpaM5SendPostArmC, Comp.eval]
  rw [bind_assoc, liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, hInv.meta_eq]
  have hArg : projVal (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy)
      ((embedVal authM5StateTy (authM5StateToVal sS.mst),
        embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)), argVal) =
      ((authM5StateToVal sS.mst, m5CpaMetaToVal idx secb sS), projVal sendQTy argVal) := by
    rw [projVal_prod, projVal_prod, projVal_embedVal, projVal_embedVal]
  rw [hArg, hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun pS hpS => ?_
  obtain ⟨hLists', hRoS, hRtS⟩ := cpaNormalStepPrim_send_recv_bounded idx t sS hInv.shadow.lists hSR hpS
  obtain ⟨avls', hSyncEq, hSh'⟩ :=
    syncM5ShadowRespC_eval_pure (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap
      sS.mst sA.1 pS.1 pS.2.mst (.fst (.var .zero)) (.snd (.fst .v2))
      (.cons (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS)) (.cons argVal (.cons sA ρ)))
      hInv.shadow.ro_shadow hInv.shadow.val_eq rfl rfl
      (hLists'.mono (nRo' := c 0 + 1 + c 1) (nRoot' := c 0 + 1 + c 2) (le_refl _) (by omega) (by omega))
      hRoS hRtS (by omega) (by omega)
  rw [bind_assoc, hSyncEq, pure_bind]
  simp only [pure_bind, m5CpaResToVal]
  refine hK _ pS (rdec_embed_authResp S t pS.1) ?_
  exact {
    counter_inv := hInv.counter_inv.bump t hroom
    shadow      := by simpa only [hB0, hB1, hB2] using hSh'
    meta_eq     := rfl
  }

private theorem cpaM5SendPreArmC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (opk : Bool) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (t : AuthQuery S) (argVal : (embedTy sendQTy).denote) (ρ : Env Γ)
    (hSend : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1))
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hEval : (m5CpaSendPreClosedKC S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro opk).eval
        (.cons ((authM5StateToVal sS.mst, m5CpaMetaToVal idx secb sS), projVal sendQTy argVal) .nil) =
      m5CpaPreResToVal idx secb <$> cpaChooseStepPrim S idx t sS)
    (kA : m5CpaPreAtomTy.denote → OracleComp PrimBaseSpec β)
    (kS : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S) →
      OracleComp PrimBaseSpec β)
    (hKInl : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA (.inl pA) = kS (.inl pS))
    (hKInr : ∀ ad m0 m1 pA sA' pd,
      AuthM5CpaPauseInv b idx secb (bumpPred (authSimPred S) c t) pA sA' pd sS →
      kA (.inr ((ad, (m0, m1)), (pA, sA'))) = kS (.inr (ad, m0, m1, pd))) :
    ((cpaM5SendPreArmC S (AuthKindFuels.ofBudget S b) opk).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      (cpaChooseStepPrim S idx t sS >>= kS) := by
  have hOn : authSimPred S 0 t := by rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> trivial
  have hBnd := hInv.counter_inv.online_step_bounds hOn hroom
  have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred_apply, hOn]
  have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by
    rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by
    rcases hSend with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [bumpPred_apply, authSimPred, isAuthRoRootQuery]
  dsimp only [cpaM5SendPreArmC, Comp.eval]
  rw [bind_assoc, liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, hInv.meta_eq]
  have hArg : projVal (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy)
      ((embedVal authM5StateTy (authM5StateToVal sS.mst),
        embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)), argVal) =
      ((authM5StateToVal sS.mst, m5CpaMetaToVal idx secb sS), projVal sendQTy argVal) := by
    rw [projVal_prod, projVal_prod, projVal_embedVal, projVal_embedVal]
  rw [hArg, hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun out hout => ?_
  obtain ⟨hInlBnd, hInrBnd⟩ := cpaChooseStepPrim_send_bounded idx t sS hInv.shadow.lists hSend hout
  cases out with
  | inl pS =>
    obtain ⟨hLists', hRoS, hRtS⟩ := hInlBnd pS.1 pS.2 rfl
    change ((((syncM5ShadowRespC (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap
          (.fst (.var .zero)) (.snd (.fst .v3))).eval
          (.cons (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS))
            (@Env.cons _ _ (embedTy m5CpaPreLegTy)
              (Sum.inl (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS)))
              (.cons argVal (.cons sA ρ))))) >>= fun x_1 =>
        pure (Sum.inl (x_1.1, x_1.2, (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS)).2))) >>= kA) =
      kS (Sum.inl pS)
    obtain ⟨avls', hSyncEq, hSh'⟩ :=
      syncM5ShadowRespC_eval_pure (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap
        sS.mst sA.1 pS.1 pS.2.mst (.fst (.var .zero)) (.snd (.fst .v3))
        (.cons (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS))
          (@Env.cons _ _ (embedTy m5CpaPreLegTy)
            (Sum.inl (embedVal m5CpaResLegTy (m5CpaResToVal idx secb pS)))
            (.cons argVal (.cons sA ρ))))
        hInv.shadow.ro_shadow hInv.shadow.val_eq rfl rfl
        (hLists'.mono (nRo' := c 0 + 1 + c 1) (nRoot' := c 0 + 1 + c 2) (le_refl _) (by omega) (by omega))
        hRoS hRtS (by omega) (by omega)
    rw [bind_assoc, hSyncEq, pure_bind]
    simp only [pure_bind, m5CpaResToVal]
    refine hKInl _ pS (rdec_embed_authResp S t pS.1) ?_
    exact {
      counter_inv := hInv.counter_inv.bump t hroom
      shadow      := by simpa only [hB0, hB1, hB2] using hSh'
      meta_eq     := rfl
    }
  | inr pauseOut =>
    rcases pauseOut with ⟨ad, m0, m1, pd⟩
    obtain ⟨hRoEq, hRtEq⟩ := hInrBnd ad m0 m1 pd rfl
    simp only [m5CpaPreResToVal, embedVal, Expr.eval, Expr.v3, Env.get, pure_bind]
    refine hKInr ad m0 m1 (embedVal m5CpaPayloadTy (m5CpaPauseDataToVal pd)) sA pd ?_
    have hPos : 1 ≤ bumpPred (authSimPred S) c t 0 := by omega
    have hSub : bumpPred (authSimPred S) c t 0 - 1 = c 0 := by omega
    exact {
      counter_inv := hInv.counter_inv.bump t hroom
      online_pos  := hPos
      shadow      := by simpa only [hSub, hB1, hB2] using hInv.shadow
      meta_eq     := hInv.meta_eq
      pd_eq       := rfl
      ro_eq       := hRoEq
      rootRo_eq   := hRtEq
    }

private theorem cpaM5WrapInl_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy))
    (argVal : a.denote) (sA : m5CpaShadowStTy.denote) (ρ : Env Γ)
    (t : AuthQuery S) (sS : AuthM5CpaState S)
    (hArm : ∀ (kA' : authRespAtomicTy.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
      (kS' : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β),
      (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
        AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA' pA = kS' pS) →
      (arm.eval (.cons argVal (.cons sA ρ)) >>= kA') = (cpaNormalStepPrim S idx t sS >>= kS'))
    (kA : m5CpaPreAtomTy.denote → OracleComp PrimBaseSpec β)
    (kS : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S) →
      OracleComp PrimBaseSpec β)
    (hKInl : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA (.inl pA) = kS (.inl pS)) :
    ((cpaM5WrapInl arm).eval (.cons argVal (.cons sA ρ)) >>= kA) =
      ((Sum.inl <$> cpaNormalStepPrim S idx t sS) >>= kS) := by
  dsimp only [cpaM5WrapInl, Comp.eval]
  rw [bind_assoc, bind_map_left]
  refine hArm _ _ (fun pA pS hR hInv' => ?_)
  simp only [Expr.eval, Expr.v0, Env.get, pure_bind]
  exact hKInl pA pS hR hInv'

/-! ## Section 4: Full `handlePost`, `handlePre`, `resume`, `chDone`, `finish`, `init` Couplings -/

theorem cpaM5KindHandlePostC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {β : Type}
    (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S) (t : AuthQuery S)
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (kA : (authCodec S).R.denote × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
    (kS : AuthResponse × AuthM5CpaState S → OracleComp PrimBaseSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((cpaM5KindHandlePostC S (AuthKindFuels.ofBudget S b)).eval
      (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (cpaNormalStepPrim S idx t sS >>= kS) := by
  set F := AuthKindFuels.ofBudget S b
  unfold cpaM5KindHandlePostC
  erw [dispatchAuthQ_eval_qenc (.var (.succ .zero))
    (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl]
  cases t with
  | initPrin u =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .initPrin u) trivial hroom
    exact cpaM5BaseArmC_sim_bind (fun mst uV => m5InitPrin1KeyB false F.K_on mst uV)
      sA sS (.initPrin u) u.val _ trivial hInv hroom
      (m5InitPrin1KeyB_eval false S F.K_on _ _ _ sS.mst u rfl rfl
        (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA kS hK
  | corruptIK u =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .corruptIK u) trivial hroom
    exact cpaM5BaseArmC_sim_bind (fun mst uV => m5CorruptB false F.K_on mst uV)
      sA sS (.corruptIK u) u.val _ trivial hInv hroom
      (m5CorruptB_eval false S F.K_on _ _ _ sS.mst u rfl rfl
        (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA kS hK
  | genSPK u j =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .genSPK u j) trivial hroom
    exact cpaM5BaseArmC_sim_bind (fun mst xV => m5GenSpkB false F.K_on mst xV)
      sA sS (.genSPK u j) (u.val, j.val) _ trivial hInv hroom
      (m5GenSpkB_eval false S F.K_on _ _ _ sS.mst u j rfl rfl
        (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))
        (Nat.le_trans hInv.shadow.lists.spkBundles_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA kS hK
  | genOPK u j o =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .genOPK u j o) trivial hroom
    exact cpaM5BaseArmC_sim_bind (fun mst xV => m5GenOpkB false F.K_on mst xV)
      sA sS (.genOPK u j o) (u.val, (j.val, o.val)) _ trivial hInv hroom
      (m5GenOpkB_eval false S F.K_on _ _ _ sS.mst u j o rfl rfl
        (Nat.le_trans hInv.shadow.lists.opkEntries_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA kS hK
  | registerKey sk =>
    exact cpaM5BaseArmC_sim_bind (fun mst skV => m5RegisterB false mst skV)
      sA sS (.registerKey sk) sk _ trivial hInv hroom
      (m5RegisterB_eval false S _ _ _ sS.mst sk rfl rfl) rfl kA kS hK
  | revealDhSecrets =>
    have hEq : cpaNormalStepPrim S idx .revealDhSecrets sS = pure (.noneResp, sS) := by
      simp only [cpaNormalStepPrim, stepAuthM5OtherPrim, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, pure_bind]
    rw [hEq]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      Comp.eval, Expr.eval, pure_bind]
    exact hK _ (.noneResp, sS) rfl (hInv.noop_bump .revealDhSecrets hroom)
  | roQuery sec =>
    exact cpaM5RoArmC_sim_bind sA sS sec _ hInv hroom kA kS hK
  | roRootQuery rk dh =>
    exact cpaM5RoRootArmC_sim_bind sA sS rk dh _ hInv hroom kA kS hK
  | sendOPK u i bu m0 m1 =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .sendOPK u i bu m0 m1) trivial hroom
    have hQ : (authCodec S).qenc (.sendOPK u i bu m0 m1) =
        .inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))))))) := by
      cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5SendPostArmC_sim_bind true sA sS (.sendOPK u i bu m0 m1) _ _
      (Or.inl ⟨u, i, bu, m0, m1, rfl⟩) hInv hroom ?_ kA kS hK
    rw [projVal_embedVal]
    exact m5CpaSendPostClosedKC_eval_opk S F.K_on F.K_ro idx secb u i bu m0 m1 sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | sendNoOPK u i bu m0 m1 =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .sendNoOPK u i bu m0 m1) trivial hroom
    have hQ : (authCodec S).qenc (.sendNoOPK u i bu m0 m1) =
        .inr (.inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1)))))))))) := by
      cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5SendPostArmC_sim_bind false sA sS (.sendNoOPK u i bu m0 m1) _ _
      (Or.inr ⟨u, i, bu, m0, m1, rfl⟩) hInv hroom ?_ kA kS hK
    rw [projVal_embedVal]
    exact m5CpaSendPostClosedKC_eval_noOpk S F.K_on F.K_ro idx secb u i bu m0 m1 sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | recvOPK k j o msg =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
    have hQ : (authCodec S).qenc (.recvOPK k j o msg) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgToVal msg)))))))))) := by
      cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5RecvArmC_sim_bind true sA sS (.recvOPK k j o msg) _ _
      (Or.inl ⟨k, j, o, msg, rfl⟩) hInv hroom ?_ kA kS hK
    rw [projVal_embedVal]
    exact m5CpaRecvClosedKC_eval_opk S F.K_on F.K_ro idx k j o msg sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | recvNoOPK k j l msg =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
    have hQ : (authCodec S).qenc (.recvNoOPK k j l msg) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgToVal msg))))))))))) := by
      cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5RecvArmC_sim_bind false sA sS (.recvNoOPK k j l msg) _ _
      (Or.inr ⟨k, j, l, msg, rfl⟩) hInv hroom ?_ kA kS hK
    rw [projVal_embedVal]
    exact m5CpaRecvClosedKC_eval_noOpk S F.K_on F.K_ro idx k j l msg sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))

theorem cpaM5KindHandlePreC_sim_bind {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} {β : Type}
    (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S) (t : AuthQuery S)
    (hInv : AuthM5CpaInv b idx secb c sA sS)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (kA : m5CpaPreAtomTy.denote → OracleComp PrimBaseSpec β)
    (kS : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S) →
      OracleComp PrimBaseSpec β)
    (hKInl : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5CpaInv b idx secb (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA (.inl pA) = kS (.inl pS))
    (hKInr : ∀ ad m0 m1 pA sA' pd,
      AuthM5CpaPauseInv b idx secb (bumpPred (authSimPred S) c t) pA sA' pd sS →
      kA (.inr ((ad, (m0, m1)), (pA, sA'))) = kS (.inr (ad, m0, m1, pd))) :
    ((cpaM5KindHandlePreC S (AuthKindFuels.ofBudget S b)).eval
      (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (cpaChooseStepPrim S idx t sS >>= kS) := by
  set F := AuthKindFuels.ofBudget S b
  unfold cpaM5KindHandlePreC
  erw [dispatchAuthQ_eval_qenc (.var (.succ .zero))
    (.cons sA (.cons ((authCodec S).qenc t) .nil)) t rfl]
  cases t with
  | initPrin u =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .initPrin u) trivial hroom
    exact cpaM5WrapInl_sim_bind (cpaM5BaseArmC (fun mst uV => m5InitPrin1KeyB false F.K_on mst uV))
      u.val sA _ (.initPrin u) sS
      (fun kA' kS' hK' => cpaM5BaseArmC_sim_bind (fun mst uV => m5InitPrin1KeyB false F.K_on mst uV)
        sA sS (.initPrin u) u.val _ trivial hInv hroom
        (m5InitPrin1KeyB_eval false S F.K_on _ _ _ sS.mst u rfl rfl
          (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA' kS' hK')
      kA kS hKInl
  | corruptIK u =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .corruptIK u) trivial hroom
    exact cpaM5WrapInl_sim_bind (cpaM5BaseArmC (fun mst uV => m5CorruptB false F.K_on mst uV))
      u.val sA _ (.corruptIK u) sS
      (fun kA' kS' hK' => cpaM5BaseArmC_sim_bind (fun mst uV => m5CorruptB false F.K_on mst uV)
        sA sS (.corruptIK u) u.val _ trivial hInv hroom
        (m5CorruptB_eval false S F.K_on _ _ _ sS.mst u rfl rfl
          (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA' kS' hK')
      kA kS hKInl
  | genSPK u j =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .genSPK u j) trivial hroom
    exact cpaM5WrapInl_sim_bind (cpaM5BaseArmC (fun mst xV => m5GenSpkB false F.K_on mst xV))
      (u.val, j.val) sA _ (.genSPK u j) sS
      (fun kA' kS' hK' => cpaM5BaseArmC_sim_bind (fun mst xV => m5GenSpkB false F.K_on mst xV)
        sA sS (.genSPK u j) (u.val, j.val) _ trivial hInv hroom
        (m5GenSpkB_eval false S F.K_on _ _ _ sS.mst u j rfl rfl
          (Nat.le_trans hInv.shadow.lists.principals_le (Nat.le_trans (Nat.le_succ _) hBnd.1))
          (Nat.le_trans hInv.shadow.lists.spkBundles_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA' kS' hK')
      kA kS hKInl
  | genOPK u j o =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .genOPK u j o) trivial hroom
    exact cpaM5WrapInl_sim_bind (cpaM5BaseArmC (fun mst xV => m5GenOpkB false F.K_on mst xV))
      (u.val, (j.val, o.val)) sA _ (.genOPK u j o) sS
      (fun kA' kS' hK' => cpaM5BaseArmC_sim_bind (fun mst xV => m5GenOpkB false F.K_on mst xV)
        sA sS (.genOPK u j o) (u.val, (j.val, o.val)) _ trivial hInv hroom
        (m5GenOpkB_eval false S F.K_on _ _ _ sS.mst u j o rfl rfl
          (Nat.le_trans hInv.shadow.lists.opkEntries_le (Nat.le_trans (Nat.le_succ _) hBnd.1))) rfl kA' kS' hK')
      kA kS hKInl
  | registerKey sk =>
    exact cpaM5WrapInl_sim_bind (cpaM5BaseArmC (fun mst skV => m5RegisterB false mst skV))
      sk sA _ (.registerKey sk) sS
      (fun kA' kS' hK' => cpaM5BaseArmC_sim_bind (fun mst skV => m5RegisterB false mst skV)
        sA sS (.registerKey sk) sk _ trivial hInv hroom
        (m5RegisterB_eval false S _ _ _ sS.mst sk rfl rfl) rfl kA' kS' hK')
      kA kS hKInl
  | revealDhSecrets =>
    have hEq : cpaChooseStepPrim S idx .revealDhSecrets sS = pure (.inl (.noneResp, sS)) := by
      simp only [cpaChooseStepPrim, cpaNormalStepPrim, stepAuthM5OtherPrim,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure]
    rw [hEq]
    simp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      Comp.eval, Expr.eval, pure_bind]
    exact hKInl _ (.noneResp, sS) rfl (hInv.noop_bump .revealDhSecrets hroom)
  | roQuery sec =>
    exact cpaM5WrapInl_sim_bind (cpaM5RoArmC F.K_cap) sec sA _ (.roQuery sec) sS
      (fun kA' kS' hK' => cpaM5RoArmC_sim_bind sA sS sec _ hInv hroom kA' kS' hK')
      kA kS hKInl
  | roRootQuery rk dh =>
    exact cpaM5WrapInl_sim_bind (cpaM5RoRootArmC F.K_cap) (rk, dh) sA _ (.roRootQuery rk dh) sS
      (fun kA' kS' hK' => cpaM5RoRootArmC_sim_bind sA sS rk dh _ hInv hroom kA' kS' hK')
      kA kS hKInl
  | recvOPK k j o msg =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
    have hQ : (authCodec S).qenc (.recvOPK k j o msg) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgToVal msg)))))))))) := by
      cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5WrapInl_sim_bind (cpaM5RecvArmC S F true) _ sA _ (.recvOPK k j o msg) sS
      (fun kA' kS' hK' => ?_) kA kS hKInl
    refine cpaM5RecvArmC_sim_bind true sA sS (.recvOPK k j o msg) _ _
      (Or.inl ⟨k, j, o, msg, rfl⟩) hInv hroom ?_ kA' kS' hK'
    rw [projVal_embedVal]
    exact m5CpaRecvClosedKC_eval_opk S F.K_on F.K_ro idx k j o msg sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | recvNoOPK k j l msg =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
    have hQ : (authCodec S).qenc (.recvNoOPK k j l msg) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgToVal msg))))))))))) := by
      cases msg with | mk hdr _ _ _ => cases hdr with | mk _ _ _ opkId? _ _ => cases opkId? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5WrapInl_sim_bind (cpaM5RecvArmC S F false) _ sA _ (.recvNoOPK k j l msg) sS
      (fun kA' kS' hK' => ?_) kA kS hKInl
    refine cpaM5RecvArmC_sim_bind false sA sS (.recvNoOPK k j l msg) _ _
      (Or.inr ⟨k, j, l, msg, rfl⟩) hInv hroom ?_ kA' kS' hK'
    rw [projVal_embedVal]
    exact m5CpaRecvClosedKC_eval_noOpk S F.K_on F.K_ro idx k j l msg sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | sendOPK u i bu m0 m1 =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .sendOPK u i bu m0 m1) trivial hroom
    have hQ : (authCodec S).qenc (.sendOPK u i bu m0 m1) =
        .inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))))))) := by
      cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5SendPreArmC_sim_bind true sA sS (.sendOPK u i bu m0 m1) _ _
      (Or.inl ⟨u, i, bu, m0, m1, rfl⟩) hInv hroom ?_ kA kS hKInl hKInr
    rw [projVal_embedVal]
    exact m5CpaSendPreClosedKC_eval_opk S F.K_on F.K_ro idx secb u i bu m0 m1 sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
  | sendNoOPK u i bu m0 m1 =>
    have hBnd := hInv.counter_inv.online_step_bounds (t := .sendNoOPK u i bu m0 m1) trivial hroom
    have hQ : (authCodec S).qenc (.sendNoOPK u i bu m0 m1) =
        .inr (.inr (.inr (.inr (.inr (.inl (embedVal sendQTy (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1)))))))))) := by
      cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> rfl
    dsimp only [dispatchAuthQEval]; rw [hQ]
    refine cpaM5SendPreArmC_sim_bind false sA sS (.sendNoOPK u i bu m0 m1) _ _
      (Or.inr ⟨u, i, bu, m0, m1, rfl⟩) hInv hroom ?_ kA kS hKInl hKInr
    rw [projVal_embedVal]
    exact m5CpaSendPreClosedKC_eval_noOpk S F.K_on F.K_ro idx secb u i bu m0 m1 sS
      (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))

theorem cpaM5KindChDoneC_eval (sA : m5CpaShadowStTy.denote) (b' : Bool) :
    cpaM5KindChDoneC.eval (.cons sA (.cons b' .nil)) = pure ([], ([], [])) := by
  unfold cpaM5KindChDoneC
  erw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [projVal, m5CpaChDoneLegC_eval, map_pure]
  rfl

theorem cpaM5KindFinishC_eval {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (b' : Bool) (ct? : Option Bytes)
    (hInv : AuthM5CpaInv b idx secb c sA sS) :
    (cpaM5KindFinishC S (AuthKindFuels.ofBudget S b)).eval
      (.cons sA (.cons b' (.cons ct? .nil))) =
      finalizeAuthM5Prim S false secb b' sS.mst := by
  set F := AuthKindFuels.ofBudget S b
  unfold cpaM5KindFinishC
  rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hInv.shadow.val_eq, hInv.meta_eq]
  have hSecb : (embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)).2.2 = secb := rfl
  rw [hSecb]
  have hArg : projVal (.prod authM5StateTy (.prod .bool .bool))
      (embedVal authM5StateTy (authM5StateToVal sS.mst), (b', secb)) =
      (authM5StateToVal sS.mst, (b', secb)) := by
    rw [projVal_prod, projVal_embedVal]; rfl
  rw [hArg]
  have hId : embedVal .bool = id := rfl
  have hOn : c 0 ≤ F.K_on := by
    have := hInv.counter_inv.on_le; dsimp only [F, AuthKindFuels.ofBudget]; omega
  rw [finalizeAuthM5ClosedKC_eval false S F.K_on secb b' sS.mst
    (hInv.shadow.lists.mono hOn (le_refl _) (le_refl _)), hId, id_map]

theorem cpaM5KindResumeC_sim {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c' : Fin 4 → ℕ} (pA : m5CpaPayloadAtomTy.denote) (sA : m5CpaShadowStTy.denote)
    (pd : AuthM5CpaPauseData S) (sS : AuthM5CpaState S) (ct? : Option Bytes)
    (hPInv : AuthM5CpaPauseInv b idx secb c' pA sA pd sS) :
    let aeadCt := ct?.getD []
    let p := pd.p
    let r :=
      finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] p.roCache' p.rootRoCache' sS.mst
    let sS' : AuthM5CpaState S := { mst := authM5EraseEvents r.2, sendCount := sS.sendCount + 1 }
    ∃ sA' : m5CpaShadowStTy.denote,
      (cpaM5KindResumeC S).eval (.cons sA (.cons pA (.cons ct? .nil))) =
        pure (embedVal authRespTy (authRespToVal r.1), sA') ∧
      AuthM5CpaInv b idx secb c' sA' sS' := by
  intro aeadCt p r sS'
  let sA' : m5CpaShadowStTy.denote :=
    ((embedVal authM5StateTy (authM5StateToVal sS'.mst), sA.1.2),
      embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS'))
  refine ⟨sA', ?_, ?_⟩
  · unfold cpaM5KindResumeC
    dsimp only [Comp.eval]
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
      hPInv.shadow.val_eq, hPInv.meta_eq, hPInv.pd_eq]
    have hArg :
        projVal (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
          ((embedVal authM5StateTy (authM5StateToVal sS.mst),
            embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb sS)),
           (embedVal m5CpaPayloadTy (m5CpaPauseDataToVal pd), ct?)) =
        ((authM5StateToVal sS.mst, m5CpaMetaToVal idx secb sS),
         (m5CpaPauseDataToVal pd, ct?)) := by
      rw [projVal_prod, projVal_prod, projVal_embedVal, projVal_embedVal,
        projVal_prod, projVal_embedVal, projVal_opt_bytes]
    rw [hArg, m5CpaResumeLegC_eval idx secb sS pd ct?, map_pure, pure_bind]
    rfl
  · obtain ⟨hLists', hRoEq', hRtEq'⟩ :=
      cpaResume_bounded sS pd (ct?.getD []) hPInv.shadow.lists hPInv.ro_eq hPInv.rootRo_eq
    have hOnEq : c' 0 - 1 + 1 = c' 0 := Nat.sub_add_cancel hPInv.online_pos
    have hSh' : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
        (c' 0) (c' 0 + c' 1) (c' 0 + c' 2) sS'.mst
        (embedVal authM5StateTy (authM5StateToVal sS'.mst), sA.1.2) := by
      refine ⟨rfl, hLists'.mono (by omega) (by omega) (by omega), ?_⟩
      have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal sS'.mst)).1.1 =
          atomRoCache sA.1.1.1.1 := by
        rw [hPInv.shadow.val_eq, embedVal_authM5_roCache, embedVal_authM5_roCache, hRoEq']
      have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal sS'.mst)).1.1 =
          atomRootRoCache sA.1.1.1.1 := by
        rw [hPInv.shadow.val_eq, embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache, hRtEq']
      exact ⟨⟨hRoA ▸ hPInv.shadow.ro_shadow.both_valid.ro_valid,
              hRtA ▸ hPInv.shadow.ro_shadow.both_valid.root_valid⟩,
        hRoA ▸ hPInv.shadow.ro_shadow.ro_nodup,
        hRtA ▸ hPInv.shadow.ro_shadow.root_nodup⟩
    exact {
      counter_inv := hPInv.counter_inv
      shadow      := hSh'
      meta_eq     := rfl
    }

private theorem emptyRoBothAvlE_eval_eq {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    (emptyRoBothAvlE (Γ := Γ)).eval ρ = (emptyRoBothAvlE (Γ := [])).eval .nil := rfl

private theorem cpaM5KindInitC_eval (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).eval (.cons () .nil) =
      (embedUnif (sampleIndexRange (min b.q_total S.N_send_tot)) >>= fun idx =>
       embedUnif ($ᵗ Bool) >>= fun secb =>
         pure ((),
           ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
             (emptyRoBothAvlE (Γ := [])).eval .nil),
            embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb (AuthM5CpaState.empty S secb))))) := by
  unfold cpaM5KindInitC
  dsimp only [Comp.eval]
  rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_zero]
  simp only [Expr.eval, Expr.v0, Env.get, projVal, m5CpaInitLegC_eval,
    map_bind, bind_assoc, map_pure, emptyRoBothAvlE_eval_eq]
  rfl

private theorem authM5CpaInv_empty (S : Setup) (b : QueryBudget) (idx : ℕ) (secb : Bool) :
    AuthM5CpaInv b idx secb (fun _ => 0)
      ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
        (emptyRoBothAvlE (Γ := [])).eval .nil),
       embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb (AuthM5CpaState.empty S secb)))
      (AuthM5CpaState.empty S secb) :=
  { counter_inv := AuthCounterInv.zero b
    shadow      := AuthM5ShadowInv.empty S secb (AuthKindFuels.ofBudget S b).K_cap
    meta_eq     := rfl }

/-! ## Section 5: Stage-2 (`runFuel` & `eval2`) and Stage-1 (`run1`) Couplings -/

private theorem runFuel_cpaM5_bind_eq {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {β : Type} (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (c : Fin 4 → ℕ) (fuel : ℕ) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      authSimBounds b 3 - c 3 ≤ fuel →
      AuthM5CpaInv b idx secb c sA sS →
      ∀ (fA : Bool × m5CpaShadowStTy.denote → OracleComp PrimBaseSpec β)
        (fS : Bool × AuthM5CpaState S → OracleComp PrimBaseSpec β),
        (∀ c' b' sA' sS', (∀ j, c' j ≤ authSimBounds b j) →
          AuthM5CpaInv b idx secb c' sA' sS' → fA (b', sA') = fS (b', sS')) →
        (runFuel (C := authCodec S) (cpaM5KindHandlePostC S (AuthKindFuels.ofBudget S b))
            false oa fuel sA >>= fA) =
          (runWithPrimStepM5 (cpaNormalStepPrim S idx) oa sS >>= fS) := by
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro c fuel sA sS hc _ _ hInv fA fS hf
    simp only [runFuel, construct_pure, runWithPrimStepM5_pure, pure_bind]
    exact hf c b' sA sS hc hInv
  | query_bind q k ih =>
    intro c fuel sA sS hc hRem hFuel hInv fA fS hf
    rcases q with uq | t
    · rw [runWithPrimStepM5_query_bind_inl]
      simp only [runFuel, construct_query_bind, bind_assoc]
      change (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= _) = _
      refine bind_congr fun u => ?_
      exact ih u c fuel sA sS hc (isQueryBoundP_coin_byPred hRem u) hFuel hInv fA fS hf
    · obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hRem
      have hpos3 : 0 < authSimBounds b 3 - c 3 := hpos 3 trivial
      cases fuel with
      | zero => omega
      | succ f =>
        have hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j := fun j hp => by
          have := hc j; have := hpos j hp; omega
        have hc' : ∀ j, bumpPred (authSimPred S) c t j ≤ authSimBounds b j := by
          intro j; simp only [bumpPred_apply]
          split_ifs with hp
          · exact hroom j hp
          · simpa using hc j
        have hRem' : ∀ u j, (k u).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
            (authSimBounds b j - bumpPred (authSimPred S) c t j) := by
          intro u j
          refine (hcont u j).mono ?_
          simp only [decPred, bumpPred_apply]
          split_ifs with hp <;> omega
        have hFuel' : authSimBounds b 3 - bumpPred (authSimPred S) c t 3 ≤ f := by
          have hP3 : authSimPred S 3 t := trivial
          simp only [bumpPred_apply, hP3, ↓reduceIte]; omega
        rw [runWithPrimStepM5_query_bind_inr]
        simp only [runFuel, construct_query_bind, bind_assoc]
        exact cpaM5KindHandlePostC_sim_bind sA sS t hInv hroom _ _ (fun pA pS hR hInv' => by
          rw [hR]
          exact ih pS.1 (bumpPred (authSimPred S) c t) f pA.2 pS.2 hc' (hRem' pS.1) hFuel' hInv' fA fS hf)

private theorem eval2_cpaM5_done {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c : Fin 4 → ℕ} (b' : Bool) (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S)
    (ct? : Option Bytes) (hInv : AuthM5CpaInv b idx secb c sA sS) :
    (aeadCpaM5_1KeyKindProg S b).eval2 (.done b' sA) ct? b.q_total false =
      cpaDistM5Prim S b.q_total (.done secb b' sS.mst) ct? := by
  simp only [TwoStageCostedReduction.eval2, aeadCpaM5_1KeyKindProg, cpaDistM5Prim, pure_bind]
  exact cpaM5KindFinishC_eval sA sS b' ct? hInv

private theorem eval2_cpaM5_paused {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    {c' : Fin 4 → ℕ} (t : AuthQuery S) (chA : m5CpaChOutAtomTy.denote)
    (pA : m5CpaPayloadAtomTy.denote) (sA : m5CpaShadowStTy.denote)
    (pd : AuthM5CpaPauseData S) (sS : AuthM5CpaState S)
    (cont : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
    (hContGame : ∀ u, (cont u).IsQueryBoundP (fun q => isGameQuery q = true) b.q_total)
    (hContRem : ∀ u j, (cont u).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
      (authSimBounds b j - c' j))
    (hc' : ∀ j, c' j ≤ authSimBounds b j)
    (hPInv : AuthM5CpaPauseInv b idx secb c' pA sA pd sS)
    (ct? : Option Bytes) :
    (aeadCpaM5_1KeyKindProg S b).eval2 (.paused t chA pA sA cont) ct? b.q_total false =
      cpaDistM5Prim S b.q_total (.paused secb idx pd sS cont hContGame) ct? := by
  simp only [TwoStageCostedReduction.eval2, aeadCpaM5_1KeyKindProg, cpaDistM5Prim]
  obtain ⟨sA', hResEq, hInv'⟩ := cpaM5KindResumeC_sim pA sA pd sS ct? hPInv
  have hResEq' :
      (cpaM5KindResumeC S).eval (.cons sA (.cons pA (.cons ct? .nil))) =
        pure ((embedVal authRespTy (authRespToVal
          (finishAuthM5SendNoP pd.p.sid pd.p.uEntry pd.p.peerPrincipal? pd.p.isFreshPeer pd.p.isIdealSend
            pd.p.bundle pd.p.m0 pd.p.m1 pd.p.ekASk pd.p.ekAPk pd.p.ss pd.p.kemCt pd.p.ephASk pd.p.ephAPk
            pd.p.spkHon pd.p.opkHon pd.p.pqspkHon pd.p.drKey pd.p.rk1 pd.p.ck1_0 pd.mkSeed pd.ck1_1
            pd.spqrSalt? pd.pqRatchetMsg default pd.ad (ct?.getD []) [] pd.p.roCache' pd.p.rootRoCache'
            sS.mst).1), sA') : ((authCodec S).R.prod m5CpaShadowStTy).denote) := hResEq
  rw [hResEq', pure_bind, rdec_embed_authResp]
  refine runFuel_cpaM5_bind_eq (cont _) c' b.q_total sA' _ hc' (hContRem _)
    (by change b.q_total - c' 3 ≤ b.q_total; omega) hInv' _ _ (fun _ bOut sAOut sSOut _ hInvOut => ?_)
  exact cpaM5KindFinishC_eval sAOut sSOut bOut ct? hInvOut

private theorem run1_query_bind_inl {S : Setup} {b : QueryBudget}
    (uq : unifSpec.Domain) (k : unifSpec.Range uq → OracleComp (unifSpec + authSpec S) Bool)
    (fuel : ℕ) (sA : m5CpaShadowStTy.denote) :
    (aeadCpaM5_1KeyKindProg S b).run1 false
        (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inl uq)) >>= k) fuel sA =
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        (aeadCpaM5_1KeyKindProg S b).run1 false (k u) fuel sA) := by
  unfold TwoStageCostedReduction.run1
  rw [construct_query_bind]
  rfl

private theorem run1_query_bind_inr_succ {S : Setup} {b : QueryBudget}
    (t : AuthQuery S) (k : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
    (f : ℕ) (sA : m5CpaShadowStTy.denote) :
    (aeadCpaM5_1KeyKindProg S b).run1 false
        (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inr t)) >>= k) (f + 1) sA =
      ((aeadCpaM5_1KeyKindProg S b).handlePre.eval
          (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= fun res =>
        match res with
        | .inl (v, s') => (aeadCpaM5_1KeyKindProg S b).run1 false (k ((authCodec S).rdec t v)) f s'
        | .inr (ch, p, s') => pure (.paused t ch p s' k)) := by
  unfold TwoStageCostedReduction.run1
  rw [construct_query_bind]
  dsimp only
  refine bind_congr fun res => ?_
  cases res with
  | inl p => cases p; rfl
  | inr q => rcases q with ⟨ch, p, s'⟩; rfl

private theorem runCpaChooseM5_query_bind_inl {S : Setup} (qTot idx : ℕ) (secb : Bool)
    (uq : unifSpec.Domain) (k : unifSpec.Range uq → OracleComp (unifSpec + authSpec S) Bool)
    (n : ℕ) (hn : n ≤ qTot)
    (hB : (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inl uq)) >>= k).IsQueryBoundP
      (fun q => isGameQuery q = true) n)
    (sS : AuthM5CpaState S) :
    runCpaChooseM5 S qTot idx secb
        (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inl uq)) >>= k) n hn hB sS =
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        runCpaChooseM5 S qTot idx secb (k u) n hn
          (by
            rw [isQueryBoundP_query_bind_iff] at hB
            have h := hB.2 u; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h) sS) := by
  unfold runCpaChooseM5
  rw [construct_query_bind]
  rfl

private theorem runCpaChooseM5_query_bind_inr {S : Setup} (qTot idx : ℕ) (secb : Bool)
    (t : AuthQuery S) (k : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
    (n : ℕ) (hn : n ≤ qTot)
    (hB : (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inr t)) >>= k).IsQueryBoundP
      (fun q => isGameQuery q = true) n)
    (sS : AuthM5CpaState S) :
    runCpaChooseM5 S qTot idx secb
        (liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inr t)) >>= k) n hn hB sS =
      (cpaChooseStepPrim S idx t sS >>= fun res =>
        match res with
        | .inl (resp, s') =>
          runCpaChooseM5 S qTot idx secb (k resp) (n - 1) (by omega)
            (by
              rw [isQueryBoundP_query_bind_iff] at hB
              have h := hB.2 resp; simp only [isGameQuery, ↓reduceIte] at h; exact h) s'
        | .inr (ad, m0, m1, pd) =>
          pure (ad, m0, m1, .paused secb idx pd sS k (fun u => by
            rw [isQueryBoundP_query_bind_iff] at hB
            have h := hB.2 u; simp only [isGameQuery, ↓reduceIte] at h
            exact h.mono (by omega)))) := by
  unfold runCpaChooseM5
  rw [construct_query_bind]
  rfl

private theorem run1_cpaM5_bind_eq {S : Setup} {b : QueryBudget} {idx : ℕ} {secb : Bool}
    (Prim : Primitives)
    (K : Bytes → Bytes → Bytes → (Option Bytes → OracleComp PrimBaseSpec Bool) → ProbComp Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (c : Fin 4 → ℕ) (fuel n : ℕ) (hn : n ≤ b.q_total)
      (hB : oa.IsQueryBoundP (fun q => isGameQuery q = true) n)
      (sA : m5CpaShadowStTy.denote) (sS : AuthM5CpaState S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      authSimBounds b 3 - c 3 ≤ fuel →
      AuthM5CpaInv b idx secb c sA sS →
      (simulateQ (primBaseImpl Prim)
        ((aeadCpaM5_1KeyKindProg S b).run1 false oa fuel sA >>= fun mA =>
          match mA with
          | .done b' s' =>
            (aeadCpaM5_1KeyKindProg S b).chDone.eval (.cons s' (.cons b' .nil)) >>= fun ch =>
              pure (ch.1, ch.2.1, ch.2.2, mA)
          | .paused _ ch _ _ _ => pure (ch.1, ch.2.1, ch.2.2, mA)) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)) =
      (simulateQ (primBaseImpl Prim)
        (runCpaChooseM5 S b.q_total idx secb oa n hn hB sS) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)) := by
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro c fuel n hn hB sA sS _ _ _ hInv
    simp only [TwoStageCostedReduction.run1, runCpaChooseM5, construct_pure, pure_bind]
    change simulateQ (primBaseImpl Prim) (cpaM5KindChDoneC.eval (.cons sA (.cons b' .nil)) >>= _) >>= _ = _
    rw [cpaM5KindChDoneC_eval, pure_bind, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
    refine congrArg (K [] [] []) (funext fun ct? => ?_)
    exact eval2_cpaM5_done b' sA sS ct? hInv
  | query_bind q k ih =>
    intro c fuel n hn hB sA sS hc hRem hFuel hInv
    rcases q with uq | t
    · rw [run1_query_bind_inl, runCpaChooseM5_query_bind_inl]
      rw [bind_assoc, simulateQ_bind, simulateQ_bind, bind_assoc, bind_assoc]
      refine bind_congr fun u => ?_
      exact ih u c fuel n hn _ sA sS hc (isQueryBoundP_coin_byPred hRem u) hFuel hInv
    · obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hRem
      have hpos3 : 0 < authSimBounds b 3 - c 3 := hpos 3 trivial
      cases fuel with
      | zero => omega
      | succ f =>
        have hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j := fun j hp => by
          have := hc j; have := hpos j hp; omega
        have hc' : ∀ j, bumpPred (authSimPred S) c t j ≤ authSimBounds b j := by
          intro j; simp only [bumpPred_apply]
          split_ifs with hp
          · exact hroom j hp
          · simpa using hc j
        have hRem' : ∀ u j, (k u).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
            (authSimBounds b j - bumpPred (authSimPred S) c t j) := by
          intro u j
          refine (hcont u j).mono ?_
          simp only [decPred, bumpPred_apply]
          split_ifs with hp <;> omega
        have hFuel' : authSimBounds b 3 - bumpPred (authSimPred S) c t 3 ≤ f := by
          have hP3 : authSimPred S 3 t := trivial
          simp only [bumpPred_apply, hP3, ↓reduceIte]; omega
        rw [run1_query_bind_inr_succ, runCpaChooseM5_query_bind_inr]
        rw [bind_assoc, simulateQ_bind, simulateQ_bind, bind_assoc, bind_assoc]
        let kA_prob : m5CpaPreAtomTy.denote → ProbComp Bool := fun resA =>
          match resA with
          | .inl (v, sA') =>
            simulateQ (primBaseImpl Prim)
              ((aeadCpaM5_1KeyKindProg S b).run1 false (k ((authCodec S).rdec t v)) f sA' >>= fun mA =>
                match mA with
                | .done b' s' =>
                  (aeadCpaM5_1KeyKindProg S b).chDone.eval (.cons s' (.cons b' .nil)) >>= fun ch =>
                    pure (ch.1, ch.2.1, ch.2.2, mA)
                | .paused _ ch _ _ _ => pure (ch.1, ch.2.1, ch.2.2, mA)) >>= fun r =>
              K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)
          | .inr (chA, pA, sA') =>
            K chA.1 chA.2.1 chA.2.2
              (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 (.paused t chA pA sA' k) ct? b.q_total false)
        let kS_prob : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S) →
            ProbComp Bool := fun resS =>
          match resS with
          | .inl (resp, sS') =>
            simulateQ (primBaseImpl Prim)
              (runCpaChooseM5 S b.q_total idx secb (k resp) (n - 1) (by omega)
                (by
                  rw [isQueryBoundP_query_bind_iff] at hB
                  have h := hB.2 resp; simp only [isGameQuery, ↓reduceIte] at h; exact h) sS') >>= fun r =>
              K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)
          | .inr (ad, m0, m1, pd) =>
            K ad m0 m1
              (fun ct? => cpaDistM5Prim S b.q_total
                (.paused secb idx pd sS k (fun u => by
                  rw [isQueryBoundP_query_bind_iff] at hB
                  have h := hB.2 u; simp only [isGameQuery, ↓reduceIte] at h
                  exact h.mono (by omega))) ct?)
        have hLHS_eq :
            (simulateQ (primBaseImpl Prim)
                ((aeadCpaM5_1KeyKindProg S b).handlePre.eval
                  (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>=
              fun x =>
                simulateQ (primBaseImpl Prim)
                  ((match x with
                    | .inl (v, s') =>
                      (aeadCpaM5_1KeyKindProg S b).run1 false (k ((authCodec S).rdec t v)) f s'
                    | .inr (ch, p, s') => pure (.paused t ch p s' k)) >>= fun mA =>
                    match mA with
                    | .done b' s'' =>
                      (aeadCpaM5_1KeyKindProg S b).chDone.eval (.cons s'' (.cons b' .nil)) >>= fun ch =>
                        pure (ch.1, ch.2.1, ch.2.2, mA)
                    | .paused _ ch _ _ _ => pure (ch.1, ch.2.1, ch.2.2, mA)) >>= fun r =>
                K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)) =
            (simulateQ (primBaseImpl Prim)
                ((cpaM5KindHandlePreC S (AuthKindFuels.ofBudget S b)).eval
                  (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA_prob) := by
          refine bind_congr fun x => ?_
          cases x with
          | inl p => rfl
          | inr q =>
            rcases q with ⟨ch, p, s'⟩
            simp only [kA_prob, pure_bind, simulateQ_pure]
        have hRHS_eq :
            (simulateQ (primBaseImpl Prim) (cpaChooseStepPrim S idx t sS) >>= fun x =>
              simulateQ (primBaseImpl Prim)
                (match x with
                  | .inl (resp, s') =>
                    runCpaChooseM5 S b.q_total idx secb (k resp) (n - 1) (by omega)
                      (by
                        rw [isQueryBoundP_query_bind_iff] at hB
                        have h := hB.2 resp; simp only [isGameQuery, ↓reduceIte] at h; exact h) s'
                  | .inr (ad, m0, m1, pd) =>
                    pure (ad, m0, m1, .paused secb idx pd sS k (fun u => by
                      rw [isQueryBoundP_query_bind_iff] at hB
                      have h := hB.2 u; simp only [isGameQuery, ↓reduceIte] at h
                      exact h.mono (by omega)))) >>= fun r =>
              K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)) =
            (simulateQ (primBaseImpl Prim) (cpaChooseStepPrim S idx t sS) >>= kS_prob) := by
          refine bind_congr fun x => ?_
          cases x with
          | inl p => rfl
          | inr q =>
            rcases q with ⟨ad, m0, m1, pd⟩
            simp only [kS_prob, simulateQ_pure, pure_bind]
        rw [hLHS_eq, hRHS_eq]
        have hPrimEq :
            ((cpaM5KindHandlePreC S (AuthKindFuels.ofBudget S b)).eval
                (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>=
              fun resA => embedUnif (kA_prob resA)) =
            (cpaChooseStepPrim S idx t sS >>= fun resS => embedUnif (kS_prob resS)) := by
          refine cpaM5KindHandlePreC_sim_bind sA sS t hInv hroom _ _ ?_ ?_
          · intro pA pS hR hInv'
            refine congrArg embedUnif ?_
            dsimp only [kA_prob, kS_prob]
            rw [hR]
            exact ih pS.1 (bumpPred (authSimPred S) c t) f (n - 1) (by omega) _ pA.2 pS.2
              hc' (hRem' pS.1) hFuel' hInv'
          · intro ad m0 m1 pA sA' pd hPInv
            refine congrArg embedUnif ?_
            dsimp only [kA_prob, kS_prob]
            refine congrArg (K ad m0 m1) (funext fun ct? => ?_)
            exact eval2_cpaM5_paused t (ad, (m0, m1)) pA sA' pd sS k _ (hRem') hc' hPInv ct?
        have hSim := congrArg (simulateQ (primBaseImpl Prim)) hPrimEq
        simp only [simulateQ_bind, simulateQ_embedUnif] at hSim
        exact hSim

/-! ## Section 6: Exported `aeadIndCpaExp` Equality -/

/-- Exact experiment equality between the kind-split Audit M5 CPA reduction
    `aeadCpaM5_1KeyKindAdv S b A` and the clamped reference `aeadCpaReductionAuthM5_1Key_clamped S b A`. -/
theorem aeadCpaM5_1KeyKindProg_aeadIndCpaExp_eq (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    aeadIndCpaExp Prim (aeadCpaM5_1KeyKindAdv S b A) =
      aeadIndCpaExp Prim (aeadCpaReductionAuthM5_1Key_clamped S b A) := by
  unfold aeadIndCpaExp aeadCpaM5_1KeyKindAdv aeadCpaReductionAuthM5_1Key_clamped
  dsimp only
  refine bind_congr fun bit => ?_
  refine bind_congr fun mk => ?_
  let K : Bytes → Bytes → Bytes → (Option Bytes → OracleComp PrimBaseSpec Bool) → ProbComp Bool :=
    fun ad m0 m1 distComp =>
      if m0.length != m1.length then do let coin ← $ᵗ Bool; return coin
      else do
        let ct := Prim.aeadEnc mk ad (if bit then m1 else m0)
        let b' ← simulateQ (primBaseImpl Prim) (distComp (some ct))
        return (b' == bit)
  have hEval1 :
      (do let r ← (aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false
          pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) =
      (embedUnif (sampleIndexRange (min b.q_total S.N_send_tot)) >>= fun idx =>
       embedUnif ($ᵗ Bool) >>= fun secb =>
       (aeadCpaM5_1KeyKindProg S b).run1 false A.1.run b.q_total
         ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
           (emptyRoBothAvlE (Γ := [])).eval .nil),
          embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb (AuthM5CpaState.empty S secb))) >>= fun mA =>
         match mA with
         | .done b' s' =>
           (aeadCpaM5_1KeyKindProg S b).chDone.eval (.cons s' (.cons b' .nil)) >>= fun ch =>
             pure (ch.1, ch.2.1, ch.2.2, mA)
         | .paused _ ch _ _ _ => pure (ch.1, ch.2.1, ch.2.2, mA)) := by
    dsimp only [TwoStageCostedReduction.eval1, aeadCpaM5_1KeyKindProg]
    rw [cpaM5KindInitC_eval S b]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun idx => ?_
    refine bind_congr fun secb => ?_
    refine bind_congr fun mA => ?_
    cases mA with
    | done b' s' => simp only [bind_assoc, pure_bind]
    | paused t ch p s' k => simp only [pure_bind]
  have hLHS :
      (simulateQ (primBaseImpl Prim)
          (do let r ← (aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false
              pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)) =
      (simulateQ (primBaseImpl Prim) (embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))) >>= fun idx =>
       simulateQ (primBaseImpl Prim) (embedUnif ($ᵗ Bool)) >>= fun secb =>
       simulateQ (primBaseImpl Prim)
         ((aeadCpaM5_1KeyKindProg S b).run1 false A.1.run b.q_total
           ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
             (emptyRoBothAvlE (Γ := [])).eval .nil),
            embedVal m5CpaMetaTy (m5CpaMetaToVal idx secb (AuthM5CpaState.empty S secb))) >>= fun mA =>
           match mA with
           | .done b' s' =>
             (aeadCpaM5_1KeyKindProg S b).chDone.eval (.cons s' (.cons b' .nil)) >>= fun ch =>
               pure (ch.1, ch.2.1, ch.2.2, mA)
           | .paused _ ch _ _ _ => pure (ch.1, ch.2.1, ch.2.2, mA)) >>= fun r =>
         K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)) := by
    rw [hEval1]
    simp only [bind_assoc, simulateQ_bind]
  have hRHS :
      (simulateQ (primBaseImpl Prim)
          (do let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
              let secb ← embedUnif ($ᵗ Bool)
              runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
                (AuthM5CpaState.empty S secb)) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)) =
      (simulateQ (primBaseImpl Prim) (embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))) >>= fun idx =>
       simulateQ (primBaseImpl Prim) (embedUnif ($ᵗ Bool)) >>= fun secb =>
       simulateQ (primBaseImpl Prim)
         (runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
           (AuthM5CpaState.empty S secb)) >>= fun r =>
         K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)) := by
    simp only [bind_assoc, simulateQ_bind]
  rw [show
      (simulateQ (primBaseImpl Prim)
          (do let r ← (aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false
              pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) >>= fun (ad, m0, m1, st) =>
        if (m0.length != m1.length) = true then do let coin ← $ᵗ Bool; pure coin
        else do
          let b' ← simulateQ (primBaseImpl Prim)
            ((aeadCpaM5_1KeyKindProg S b).eval2 st (some (Prim.aeadEnc mk ad (if bit = true then m1 else m0))) b.q_total false)
          pure (b' == bit)) =
      (simulateQ (primBaseImpl Prim)
          (do let r ← (aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false
              pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => (aeadCpaM5_1KeyKindProg S b).eval2 r.2.2.2 ct? b.q_total false)) from rfl]
  rw [show
      (simulateQ (primBaseImpl Prim)
          (do let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
              let secb ← embedUnif ($ᵗ Bool)
              runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
                (AuthM5CpaState.empty S secb)) >>= fun (ad, m0, m1, st) =>
        if (m0.length != m1.length) = true then do let coin ← $ᵗ Bool; pure coin
        else do
          let b' ← simulateQ (primBaseImpl Prim)
            (cpaDistM5Prim S b.q_total st (some (Prim.aeadEnc mk ad (if bit = true then m1 else m0))))
          pure (b' == bit)) =
      (simulateQ (primBaseImpl Prim)
          (do let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
              let secb ← embedUnif ($ᵗ Bool)
              runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
                (AuthM5CpaState.empty S secb)) >>= fun r =>
        K r.1 r.2.1 r.2.2.1 (fun ct? => cpaDistM5Prim S b.q_total r.2.2.2 ct?)) from rfl]
  rw [hLHS, hRHS]
  refine bind_congr fun idx => ?_
  refine bind_congr fun secb => ?_
  exact run1_cpaM5_bind_eq Prim K A.1.run (fun _ => 0) b.q_total b.q_total le_rfl A.2.2.2.2.2.1 _ _
    (fun _ => Nat.zero_le _)
    (fun j => by simpa [Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    (by change b.q_total - 0 ≤ b.q_total; omega)
    (authM5CpaInv_empty S b idx secb)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSim
