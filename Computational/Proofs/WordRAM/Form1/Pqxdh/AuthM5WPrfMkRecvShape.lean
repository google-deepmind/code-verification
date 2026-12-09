/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

/-!
# Reflective Shape, `CompCapsOKMk`, `NoDh`, & Phase Closers for `Auth.mkRecv` (`AuthM5WPrfMkRecvShape`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `m5MkRecv_init_ok`, `m5MkRecv_handle_ok`, and `m5MkRecv_finish_ok` for `M5MkArmPack`,
reusing all 5 base arms and `m5SlotSendClosedHC` from `AuthM5WPrfShapeShared` across `liftPrimComp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkRecvShape

open OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk compRename embedTy mapComp tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB
  m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotResLegTy
  m5SlotShadowStTy prfMkRecvInitLegC prfMkRecvKindFinishC prfMkRecvKindInitC slotBaseArmChalC
  slotForgedAtomE slotHaltedAtomE slotRoArmC slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (m5SlotRecvChalClosedHC
  m5SlotSendClosedHC m5SlotShadowStHTy mkRecvArm_recvH mkRecvArm_sendH prfMkRecv1KeyKindProgH
  prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5MkRecvR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (mkRecvH_inRange)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB compNoDhB_rename exprNoDhB
  isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuMkShortDom EnvCkShp LN TyCk
  UnboundedAuthSide.toParam mkM0 mkM0_bounds tyCkLeB tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOKGen CompCapsOKMk ExprCapsOK
  compCapsListMk compCapsOKMk_of_capsList evalCompCk evalCompGen evalCompMk evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckRecvQShp ckSendQShp optAll
  ren2_02)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (ckRespRoBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (noQueriesB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5ArmStepCertMk M5MkRecvReach
  compCapsOKGen_dispatchAuthQ_iff evalCompGen_dispatchAuthQ_isSome evalCompGen_ite_isSome
  ge6_of_ge64 m5Mk_finish_ok_of_certs m5Mk_handle_ok_of_certs m5Mk_init_ok_of_certs
  m5Mk_stepOut_of_dispatch m5RespShp m5ShShp m5SlotMetaShp m5SlotStShp m5SlotStShp_capOk
  m5SlotStShp_norm m5SlotSt_noDh m5Slot_stepOut_ite_halted m5StShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared (chkSlotPostMkL chkSlotPostMkT
  compCapsOKGen_liftM5Comp1 compCapsOKGen_shadowBindC compCapsOKMk_mapComp_liftPrim
  compNoDhB_liftM5Comp1 compNoDhB_mapComp_liftPrim compNoDhB_shadowBindC dhCap evalCompMk_bind_ret
  evalCompMk_liftM5Comp1 evalCompMk_liftM5Comp1_sh evalCompMk_mapComp_liftPrim
  evalCompMk_shadowArmC evalCompMk_shadowBindC isSome_of_stepCertMk isSome_of_true m5BaseWrap
  m5Base_caps_b1 m5Base_caps_b12 m5Base_caps_b2 m5Base_caps_b3 m5Base_caps_b4 m5Base_cert_b1
  m5Base_cert_b12 m5Base_cert_b2 m5Base_cert_b3 m5Base_cert_b4 m5Base_noDh_b1 m5Base_noDh_b12
  m5Base_noDh_b2 m5Base_noDh_b3 m5Base_noDh_b4 m5SlotSend_caps_ok m5SlotSend_noDh
  m5SlotSend_post_loose_ok m5SlotSend_post_tight_ok m5SlotStShp_meta m5SlotStShp_mst
  m5SlotStShp_rebuild_base m5SlotStShp_sh optAll_true optBind_congr stepSt_prod)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide pqChalAnsBudget)

/-! ## §1. `mkRecv` Leaf `kernel_rfl` Reflective Certs -/

private theorem cert_mkRecv_recv_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkSlotPostMkT K_cap
      (evalCompMk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), ckRecvQShp), m5ShShp)) .nil)
        (mapComp tlPrfMk (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_recv_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkSlotPostMkL K_cap
      (evalCompMk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), ckRecvQShp), m5ShShp)) .nil)
        (mapComp tlPrfMk (m5SlotRecvChalClosedHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_ro1_T (S : Setup) (K_cap : ℕ) :
    (evalCompMk 30000 true false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotRoArmC aiPrfMk K_cap))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_ro1_L (S : Setup) (K_cap : ℕ) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompMk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotRoArmC aiPrfMk K_cap))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_ro2_T (S : Setup) (K_cap : ℕ) :
    (evalCompMk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotRoRootArmC aiPrfMk K_cap))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_ro2_L (S : Setup) (K_cap : ℕ) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompMk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotRoRootArmC aiPrfMk K_cap))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkRecv_init (S : Setup) (b : QueryBudget) :
    optAll (fun o => tyCkLeB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompMk 932068 false false (.cons (t := .unit) () .nil) (prfMkRecvKindInitCH S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkRecv_recv_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlPrfMk (m5SlotRecvChalClosedHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem mkRecv_ro1_noDh (K_cap : ℕ) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoArmC aiPrfMk K_cap)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkRecv_ro2_noDh (K_cap : ℕ) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoRootArmC aiPrfMk K_cap)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkRecv_syncMeta_noDh (K_cap : ℕ) (a : Ty pqAtomicSig) :
    compNoDhB (slotSyncMetaC (I := pqPrfMkIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2))) = true := by
  have h2 : compNoDhB (slotSyncMetaC (I := pqPrfMkIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) = true := by
    as_aux_lemma => kernel_rfl
  have hRen : slotSyncMetaC (I := pqPrfMkIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)) =
      compRename ren2_02
        (slotSyncMetaC (I := pqPrfMkIface) K_cap .v0 (.snd (.fst .v1))) := rfl
  rw [hRen, compNoDhB_rename]; exact h2

private theorem caps_mkRecv_initH (S : Setup) (b : QueryBudget) :
    compCapsListMk (prfMkRecvKindInitCH S b) =
      some ([min b.q_total S.N_recv_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkRecv_recv_T (S : Setup) (K_on K_ro : ℕ) :
    compCapsListMk (mapComp tlPrfMk (m5SlotRecvChalClosedHC S K_on K_ro true)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_ro, K_on, K_ro, K_ro, K_ro, K_on, K_on, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkRecv_recv_F (S : Setup) (K_on K_ro : ℕ) :
    compCapsListMk (mapComp tlPrfMk (m5SlotRecvChalClosedHC S K_on K_ro false)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_ro, K_on, K_ro, K_ro, K_ro, K_on, K_on, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotSyncMetaMk (K_cap : ℕ) :
    compCapsListMk (slotSyncMetaC (I := pqPrfMkIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) =
      some ([1, avlHeightCap K_cap, avlHeightCap K_cap, 1, avlHeightCap K_cap, avlHeightCap K_cap],
        [avlHeightCap K_cap, avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotRoMk (K_cap : ℕ) :
    compCapsListMk (slotRoArmC (Γ := [authQueryAtomicTy]) aiPrfMk K_cap) =
      some ([avlHeightCap K_cap, avlHeightCap K_cap], [avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotRoRootMk (K_cap : ℕ) :
    compCapsListMk (slotRoRootArmC (Γ := [authQueryAtomicTy]) aiPrfMk K_cap) =
      some ([avlHeightCap K_cap, avlHeightCap K_cap], [avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

/-! ## §2. `mkRecv` Arm Assembly -/

private theorem slotSyncMetaMk_ren (K_cap : ℕ) (a : Ty pqAtomicSig) :
    slotSyncMetaC (I := pqPrfMkIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)) =
    compRename ren2_02
      (slotSyncMetaC (I := pqPrfMkIface) K_cap
        (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) := by
  as_aux_lemma => kernel_rfl

private theorem evalCompMk_slotSyncMeta_eq (S : Setup) (K_cap cap : ℕ) (tg : Bool)
    (a : Ty pqAtomicSig) (sa : TyCk a) (o1 : TyCk (embedTy m5SlotResLegTy)) :
    evalCompMk cap tg false
        (.cons o1 (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil))))
        (slotSyncMetaC K_cap .v0 (.snd (.fst .v2))) =
      evalCompMk cap tg false
        (.cons o1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
        (slotSyncMetaC K_cap .v0 (.snd (.fst .v1))) :=
  (congrArg (evalCompMk cap tg false
      (.cons o1 (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil)))))
    (slotSyncMetaMk_ren K_cap a)).trans
    (evalCompGen_rename _ ren2_02 (.cons o1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem mkRecv_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)},
      Var Γ₁ authM5StateTy → Var Γ₂ arg →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    (hCert : AuthM5WPrfShapeShared.chkM5BaseB sa (m5BaseWrap step) = true) :
    (evalCompMk 30000 true false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => step mst x)))).isSome = true ∧
    M5ArmStepCertMk m5SlotStShp (S := S) sa
      (shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => step mst x))) := by
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => step mst x))) =
      Option.map (fun (o : TyCk (embedTy RSM5)) =>
        (o.1, (((o.2, m5SlotStShp.1.1.2), m5SlotMetaShp), m5ShShp)))
        (evalCompCk cap tg false (.cons (m5StShp, sa) .nil)
          (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (m5BaseWrap step))) := by
    intro cap tg
    refine (evalCompMk_shadowArmC sa m5SlotStShp (ckQShp S) _).trans ?_
    rw [m5SlotStShp_sh]
    dsimp only [slotBaseArmChalC, liftM5PrimChal1]
    have hE : evalExprCk false false
        (.cons sa (.cons m5SlotStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
        (.pair (.fst (.fst .v1)) .v0) = some (m5StShp, sa) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5SlotStShp_mst]
    have hL := (evalCompMk_liftM5Comp1 (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5SlotStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5BaseWrap step))
      (.pair (.fst (.fst .v1)) .v0) (m5StShp, sa) hE).trans
      (evalCompMk_mapComp_liftPrim (m5BaseWrap step) cap tg false (.cons (m5StShp, sa) .nil))
    have hB := evalCompMk_bind_ret (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5SlotStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
      (liftM5Comp1 tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5BaseWrap step))
        (.pair (.fst (.fst .v1)) .v0))
      (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)))
      _ (fun o => (o.1, ((o.2, m5SlotStShp.1.1.2), m5SlotMetaShp))) hL
      (fun o => by
        simp only [Expr.v0, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
        rw [m5SlotStShp_meta])
    exact (congrArg (Option.map (fun o => (o.1, (o.2, m5ShShp)))) hB).trans (Option.map_map _ _ _)
  obtain ⟨hT, hL⟩ := Bool.and_eq_true_iff.1 hCert
  obtain ⟨oT, hoT⟩ := isSome_of_true hT
  obtain ⟨oL, hoL, hpL⟩ := optAll_true hL
  have ⟨hsr, hsm⟩ := Bool.and_eq_true_iff.1 hpL
  have hT_eq := eqEval 30000 true; rw [hoT] at hT_eq
  have hL_eq := eqEval 932068 false; rw [hoL] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (oL.1, (((oL.2, m5SlotStShp.1.1.2), m5SlotMetaShp), m5ShShp)),
    hL_eq, hsr, m5SlotStShp_rebuild_base hsm⟩

private theorem mkRecv_onlineArm_ok (S : Setup) (F : AuthKindFuels) {a : Ty pqSig} (sa : TyCk (embedTy a))
    (cLeg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod (.prod authM5StateTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.m5SlotMetaTy) a)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod m5SlotResLegTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (hT : chkSlotPostMkT F.K_cap
      (evalCompMk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
        (mapComp tlPrfMk cLeg)) = true)
    (hL : chkSlotPostMkL F.K_cap
      (evalCompMk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
        (mapComp tlPrfMk cLeg)) = true) :
    let arm : Comp pqAtomicOps pqPrfMkIface [embedTy a, m5SlotShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStHTy) :=
      shadowBindC
        (liftM5Comp1 tlPrfMk cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (evalCompMk 30000 true false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil))) arm).isSome = true ∧
    M5ArmStepCertMk m5SlotStShp (S := S) sa arm := by
  intro arm
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil))) arm =
      Option.bind
        (evalCompMk cap tg false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
          (mapComp tlPrfMk cLeg))
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompMk cap tg false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
            (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v1))))) := by
    intro cap tg
    dsimp only [arm]
    refine (evalCompMk_shadowBindC sa m5SlotStShp (ckQShp S) _ _).trans ?_
    rw [m5SlotStShp_sh]
    have hE : evalExprCk false false
        (.cons sa (.cons m5SlotStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) =
        some ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) := by
      simp only [Expr.v0, Expr.v1, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5SlotStShp_mst, m5SlotStShp_meta]
    exact optBind_congr
      (evalCompMk_liftM5Comp1_sh (cap := cap) (tg := tg) (oneLip := false)
        (.cons sa (.cons m5SlotStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) hE)
      (fun o1 => congrArg (Option.map (fun (o2 : _ × _) => (o2.1, (o2.2, o1.2))))
        (evalCompMk_slotSyncMeta_eq S F.K_cap cap tg (embedTy a) sa o1.1))
  obtain ⟨o1T, ho1T, hT2⟩ := optAll_true hT
  obtain ⟨o2T, ho2T⟩ := isSome_of_true hT2
  obtain ⟨o1L, ho1L, hL2⟩ := optAll_true hL
  obtain ⟨o2L, ho2L, hpL⟩ := optAll_true hL2
  simp only [Bool.and_eq_true] at hpL
  have hT_eq := eqEval 30000 true
  rw [ho1T] at hT_eq; dsimp only [Option.bind] at hT_eq; rw [ho2T] at hT_eq
  have hL_eq := eqEval 932068 false
  rw [ho1L] at hL_eq; dsimp only [Option.bind] at hL_eq; rw [ho2L] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (o2L.1, (o2L.2, o1L.2)), hL_eq,
    hpL.1.1, by rw [stepSt_prod]; exact Bool.and_eq_true_iff.2 ⟨hpL.1.2, hpL.2⟩⟩

private theorem mkRecv_arm11_ok (S : Setup) :
    (evalCompMk 30000 true false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    M5ArmStepCertMk m5SlotStShp (S := S) (a := .unit) ()
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1))) := by
  have hL : optAll (fun o => tyCkStepStB authRT o.1 m5RespShp && tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompMk 932068 false false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))) = true := by
    as_aux_lemma => kernel_rfl
  have hT : (evalCompMk 30000 true false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true := by
    as_aux_lemma => kernel_rfl
  obtain ⟨o, ho, hp⟩ := optAll_true hL
  exact ⟨hT, o, ho, (Bool.and_eq_true_iff.1 hp).1, (Bool.and_eq_true_iff.1 hp).2⟩

private theorem mkRecv_handle_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (prfMkRecvKindHandleCH S F) = true := by
  have hd1 : isDhSecretsTy (.prod (authCodec S).R m5SlotShadowStHTy) = false := by
    as_aux_lemma => kernel_rfl
  have hd2 : isDhSecretsTy m5SlotShadowStHTy = false := by
    as_aux_lemma => kernel_rfl
  have hd3 : isDhSecretsTy (.prod m5SlotShadowStTy shA) = false := hd2
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      compNoDhB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) = true →
      compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy]) (slotBaseArmChalC step)) = true :=
    fun {arg} step h => by
      have hL := (compNoDhB_mapComp_liftPrim (m5BaseWrap (fun mst x => step mst x))).trans h
      have hdPair : isDhSecretsTy (.prod
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5AtomicTy
          (embedTy arg)) = false := by
        cases embedTy arg with
        | prod _ u => cases u with | prod _ _ => rfl | _ => rfl
        | _ => rfl
      have hdOut : isDhSecretsTy (.prod
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
          m5SlotShadowStTy) = false := by as_aux_lemma => kernel_rfl
      have hdSt : isDhSecretsTy m5SlotShadowStTy = false := by as_aux_lemma => kernel_rfl
      have hdM5 : isDhSecretsTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5ShadowStTy = false := by
        as_aux_lemma => kernel_rfl
      have hdOutH : isDhSecretsTy (.prod
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
          (.prod m5SlotShadowStTy shA)) = false := hd1
      simp only [shadowArmC, slotBaseArmChalC, liftM5PrimChal1, liftM5Comp1, compNoDhB, exprNoDhB,
        compNoDhB_rename, Expr.v0, Expr.v1, Expr.v2, hd3, hdPair, hdOut, hdSt, hdM5, hdOutH,
        Bool.not_false, Bool.true_and, Bool.and_true]
      exact (compNoDhB_rename _ _).trans hL
  have hSend : ∀ opk, compNoDhB (mkRecvArm_sendH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    have h1 := (compNoDhB_mapComp_liftPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)).trans
      (m5SlotSend_noDh S F.K_on F.K_ro opk)
    dsimp only [mkRecvArm_sendH, liftM5PrimChal1]
    exact compNoDhB_shadowBindC hd1 hd3 _ _
      (compNoDhB_liftM5Comp1 tlPrfMk _ _ he h1)
      (mkRecv_syncMeta_noDh F.K_cap authSendQAtomicTy)
  have hRecv : ∀ opk, compNoDhB (mkRecvArm_recvH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [mkRecvArm_recvH]
    exact compNoDhB_shadowBindC hd1 hd3 _ _
      (compNoDhB_liftM5Comp1 tlPrfMk _ _ he (mkRecv_recv_noDh S F.K_on F.K_ro opk))
      (mkRecv_syncMeta_noDh F.K_cap authRecvQAtomicTy)
  have hA11 : compNoDhB (shadowArmC (a := .unit) (σR := m5SlotShadowStTy) (sh := shA)
      (I := pqPrfMkIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) = true := by
    as_aux_lemma => kernel_rfl
  have hHalt : exprNoDhB (slotHaltedAtomE (.fst .v0) :
      Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] .bool) = true := by
    as_aux_lemma => kernel_rfl
  have hRetHalt : exprNoDhB (.pair aNoneAtomicE .v0 :
      Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)) = true := by
    as_aux_lemma => kernel_rfl
  unfold prfMkRecvKindHandleCH dispatchAuthQ
  simp only [compNoDhB, Bool.and_eq_true, and_assoc]
  exact ⟨hHalt, hRetHalt, rfl,
    hBase _ (m5Base_noDh_b1 false F.K_on),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b2 false F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b3 false F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b4 false F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hSend true),
    rfl, (compNoDhB_rename _ _).trans (hSend false),
    rfl, (compNoDhB_rename _ _).trans (hRecv true),
    rfl, (compNoDhB_rename _ _).trans (hRecv false),
    rfl, (compNoDhB_rename _ _).trans (mkRecv_ro1_noDh F.K_cap),
    rfl, (compNoDhB_rename _ _).trans (mkRecv_ro2_noDh F.K_cap),
    rfl, (compNoDhB_rename _ _).trans hA11,
    (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b12 false))⟩

private theorem mkRecv_handle_caps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) :
    CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) := by
  set F := AuthKindFuels.ofBudget S b
  set M0 := mkM0 b
  set H := avlHeightCap F.K_cap
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, hHM0, _, _, hDh, _⟩ := mkM0_bounds hs
  have hSync : ∀ (a : Ty pqAtomicSig), CompCapsOKMk M0 H
      (slotSyncMetaC (I := pqPrfMkIface) F.K_cap
        (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, (authCodec S).Q]) .v0 (.snd (.fst .v2))) :=
    fun a => by
      change CompCapsOKGen _ M0 H
        (slotSyncMetaC (I := pqPrfMkIface) F.K_cap
          (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)))
      rw [slotSyncMetaMk_ren F.K_cap a, compCapsOKGen_rename]
      exact compCapsOKMk_of_capsList h32 _ (caps_slotSyncMetaMk F.K_cap)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact le_rfl)
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2.CompCapsOK M0 H
        (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) →
      CompCapsOKMk M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy]) (slotBaseArmChalC step)) :=
    fun step h => by
      simp only [shadowArmC, slotBaseArmChalC, liftM5PrimChal1, CompCapsOKMk,
        CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, Expr.v0, Expr.v1, Expr.v2, true_and, and_true]
      exact compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK])
        ((compCapsOKMk_mapComp_liftPrim (m5BaseWrap (fun mst x => step mst x))).2 h)
  have hSend : ∀ opk, CompCapsOKMk M0 H (mkRecvArm_sendH S F opk) := fun opk => by
    dsimp only [mkRecvArm_sendH, liftM5PrimChal1]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2])
        ((compCapsOKMk_mapComp_liftPrim _).2 (m5SlotSend_caps_ok S opk h32 hKon hKro)))
      (hSync authSendQAtomicTy)
  have hRecv : ∀ opk, CompCapsOKMk M0 H (mkRecvArm_recvH S F opk) := fun opk => by
    have h1 : CompCapsOKMk M0 H (mapComp tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)) := by
      cases opk
      · exact compCapsOKMk_of_capsList h32 _ (caps_mkRecv_recv_F S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
      · exact compCapsOKMk_of_capsList h32 _ (caps_mkRecv_recv_T S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
    dsimp only [mkRecvArm_recvH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1)
      (hSync authRecvQAtomicTy)
  have hRo1 : CompCapsOKMk M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoArmC aiPrfMk F.K_cap)) := by
    simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
    exact compCapsOKMk_of_capsList h32 _ (caps_slotRoMk F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo2 : CompCapsOKMk M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoRootArmC aiPrfMk F.K_cap)) := by
    simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
    exact compCapsOKMk_of_capsList h32 _ (caps_slotRoRootMk F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hA11 : CompCapsOKMk M0 H (shadowArmC (a := .unit) (σR := m5SlotShadowStTy) (sh := shA)
      (I := pqPrfMkIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) := by
    simp only [shadowArmC, aNoneAtomicE, CompCapsOKMk, CompCapsOKGen, ExprCapsOK,
      compCapsOKGen_rename, Expr.v1, and_true]
  unfold prfMkRecvKindHandleCH
  refine ⟨by simp [ExprCapsOK, Expr.v0],
    by simp [aNoneAtomicE, CompCapsOKGen, ExprCapsOK, Expr.v0], ?_⟩
  exact compCapsOKGen_dispatchAuthQ_iff.mpr
    ⟨hBase _ (m5Base_caps_b1 false h32 hKon), hBase _ (m5Base_caps_b2 false h32 hKon),
     hBase _ (m5Base_caps_b3 false h32 hKon), hBase _ (m5Base_caps_b4 false h32 hKon),
     hSend true, hSend false, hRecv true, hRecv false,
     hRo1, hRo2, hA11, hBase _ (m5Base_caps_b12 false h32)⟩

/-! ## §3. Exported `init_ok`, `handle_ok`, and `finish_ok` for `M5MkArmPack` (`mkRecv`) -/

private theorem canonM5MkRecvR_handle (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkRecvR S b w hw).handle =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem mkRecv_init_noQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    noQueriesB (reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
      (canonPrfMkC tightWidths (prfMkRecv1KeyKindProgH S b).init)) = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, shadowInitC, prfMkRecvKindInitC,
    prfMkRecvInitLegC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
    mapComp, canonPrfMkC, mapQueryComp, reSampC, noQueriesB]
  rfl

theorem m5MkRecv_init_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) (u : Unit) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkRecvR S b w hw0).init (.cons u .nil) ∧
    (∀ (A : AnsPred (auMkJ w hw6)) (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop),
      compQFit A Q (canonM5MkRecvR S b w hw0).init (.cons u .nil)) ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0)
        (wireEval (canonM5MkRecvR S b w hw0).init (.cons u .nil)),
      M5MkRecvReach S b n 0 v.2) := by
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hQle : min b.q_total S.N_recv_tot ≤ mkM0 b := by
    have h1 : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
    have h2 : 8 * b.q_total + 4096 ≤ mkM0 b := Nat.le_max_right _ _
    omega
  have hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (prfMkRecvKindInitCH S b) :=
    compCapsOKMk_of_capsList h32 _ (caps_mkRecv_initH S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  obtain ⟨oRaw, hoRaw, hleRaw⟩ := optAll_true (cert_mkRecv_init S b)
  exact m5Mk_init_ok_of_certs hsU m5SlotStShp (prfMkRecvKindInitCH S b) (mkRecvH_inRange S b).init
    (mkRecv_init_noQ S b w (pos64 hsU.1.1)) hCaps ⟨oRaw, hoRaw, hleRaw⟩ u

set_option linter.style.haveILetI false in
theorem m5MkRecv_handle_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {s : m5SlotShadowStHTy.denote} (hR : M5MkRecvReach S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkRecvR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval (canonM5MkRecvR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ M5MkRecvReach S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5MkRecvR S b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonM5MkRecvR S b w hw0).handle ρ := by
  intro hw0 hw6; letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec; intro ρ
  rw [canonM5MkRecvR_handle]
  set F := AuthKindFuels.ofBudget S b
  have ⟨t1, c1⟩ := mkRecv_baseArm_ok S (arg := .nat) LN.lit0 (m5InitPrin1KeyB false F.K_on) (m5Base_cert_b1 false F.K_on)
  have ⟨t2, c2⟩ := mkRecv_baseArm_ok S (arg := .nat) LN.lit0 (m5CorruptB false F.K_on) (m5Base_cert_b2 false F.K_on)
  have ⟨t3, c3⟩ := mkRecv_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (m5GenSpkB false F.K_on) (m5Base_cert_b3 false F.K_on)
  have ⟨t4, c4⟩ := mkRecv_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (m5GenOpkB false F.K_on) (m5Base_cert_b4 false F.K_on)
  have hSendT : ∀ opk, chkSlotPostMkT F.K_cap
      (evalCompMk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), ckSendQShp), m5ShShp)) .nil)
        (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (m5SlotSendClosedHC S F.K_on F.K_ro opk)))) = true := fun opk =>
    (congrArg (chkSlotPostMkT F.K_cap)
      (evalCompMk_mapComp_liftPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk) 30000 true false _)).trans
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_tight_ok S F.K_on F.K_ro F.K_cap opk)).2
  have hSendL : ∀ opk, chkSlotPostMkL F.K_cap
      (evalCompMk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), ckSendQShp), m5ShShp)) .nil)
        (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (m5SlotSendClosedHC S F.K_on F.K_ro opk)))) = true := fun opk =>
    (congrArg (chkSlotPostMkL F.K_cap)
      (evalCompMk_mapComp_liftPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk) 932068 false false _)).trans
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_loose_ok S F.K_on F.K_ro F.K_cap opk)).2
  have ⟨t5, c5⟩ :
      (evalCompMk 30000 true false (.cons ckSendQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (mkRecvArm_sendH S F true)).isSome = true ∧
      M5ArmStepCertMk m5SlotStShp (S := S) ckSendQShp (mkRecvArm_sendH S F true) :=
    mkRecv_onlineArm_ok S F ckSendQShp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5SlotSendClosedHC S F.K_on F.K_ro true))
      (hSendT true) (hSendL true)
  have ⟨t6, c6⟩ :
      (evalCompMk 30000 true false (.cons ckSendQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (mkRecvArm_sendH S F false)).isSome = true ∧
      M5ArmStepCertMk m5SlotStShp (S := S) ckSendQShp (mkRecvArm_sendH S F false) :=
    mkRecv_onlineArm_ok S F ckSendQShp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5SlotSendClosedHC S F.K_on F.K_ro false))
      (hSendT false) (hSendL false)
  have ⟨t7, c7⟩ :
      (evalCompMk 30000 true false (.cons ckRecvQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (mkRecvArm_recvH S F true)).isSome = true ∧
      M5ArmStepCertMk m5SlotStShp (S := S) ckRecvQShp (mkRecvArm_recvH S F true) :=
    mkRecv_onlineArm_ok S F ckRecvQShp (m5SlotRecvChalClosedHC S F.K_on F.K_ro true)
      (cert_mkRecv_recv_T S F.K_on F.K_ro F.K_cap true)
      (cert_mkRecv_recv_L S F.K_on F.K_ro F.K_cap true)
  have ⟨t8, c8⟩ :
      (evalCompMk 30000 true false (.cons ckRecvQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (mkRecvArm_recvH S F false)).isSome = true ∧
      M5ArmStepCertMk m5SlotStShp (S := S) ckRecvQShp (mkRecvArm_recvH S F false) :=
    mkRecv_onlineArm_ok S F ckRecvQShp (m5SlotRecvChalClosedHC S F.K_on F.K_ro false)
      (cert_mkRecv_recv_T S F.K_on F.K_ro F.K_cap false)
      (cert_mkRecv_recv_L S F.K_on F.K_ro F.K_cap false)
  have t9 := cert_mkRecv_ro1_T S F.K_cap
  obtain ⟨o9, ho9, hp9⟩ := optAll_true (cert_mkRecv_ro1_L S F.K_cap)
  simp only [Bool.and_eq_true] at hp9
  have c9 : M5ArmStepCertMk m5SlotStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1
      (shadowArmC (slotRoArmC aiPrfMk F.K_cap)) := ⟨o9, ho9, hp9.1.2, hp9.2⟩
  have t10 := cert_mkRecv_ro2_T S F.K_cap
  obtain ⟨o10, ho10, hp10⟩ := optAll_true (cert_mkRecv_ro2_L S F.K_cap)
  simp only [Bool.and_eq_true] at hp10
  have c10 : M5ArmStepCertMk m5SlotStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1
      (shadowArmC (slotRoRootArmC aiPrfMk F.K_cap)) := ⟨o10, ho10, hp10.1.2, hp10.2⟩
  have ⟨t11, c11⟩ := mkRecv_arm11_ok S
  have ⟨t12, c12⟩ := mkRecv_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (m5RegisterB false) (m5Base_cert_b12 false)
  have hCaps := mkRecv_handle_caps hsU
  have hCapsDisp : CompCapsOKMk (mkM0 b) (avlHeightCap F.K_cap)
      (dispatchAuthQ (.var (.succ .zero))
        (shadowArmC (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
        (shadowArmC (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u)))
        (shadowArmC (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x)))
        (shadowArmC (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x)))
        (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
        (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
        (shadowArmC (slotRoArmC aiPrfMk F.K_cap))
        (shadowArmC (slotRoRootArmC aiPrfMk F.K_cap))
        (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
        (shadowArmC (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk)))) := hCaps.2.2
  have hHaltE : (evalExprCk false false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (slotHaltedAtomE (.fst .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hRetT : (evalCompMk 30000 true false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (.ret (.pair aNoneAtomicE .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hRetL : (evalCompMk 932068 false false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (.ret (.pair aNoneAtomicE .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hLoose : (evalCompMk 932068 false false
      (.cons m5SlotStShp (.cons (ckQShp S) .nil)) (prfMkRecvKindHandleCH S F)).isSome = true := by
    dsimp only [prfMkRecvKindHandleCH]
    exact evalCompGen_ite_isSome hHaltE hRetL
      (evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
        (isSome_of_stepCertMk c1) (isSome_of_stepCertMk c2)
        (isSome_of_stepCertMk c3) (isSome_of_stepCertMk c4)
        (isSome_of_stepCertMk c5) (isSome_of_stepCertMk c6)
        (isSome_of_stepCertMk c7) (isSome_of_stepCertMk c8)
        (isSome_of_stepCertMk c9) (isSome_of_stepCertMk c10)
        (isSome_of_stepCertMk c11) (isSome_of_stepCertMk c12))
  have hTight : (evalCompMk 30000 true false
      (.cons m5SlotStShp (.cons (ckQShp S) .nil)) (prfMkRecvKindHandleCH S F)).isSome = true := by
    dsimp only [prfMkRecvKindHandleCH]
    exact evalCompGen_ite_isSome hHaltE hRetT
      (evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
        t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12)
  exact m5Mk_handle_ok_of_certs hsU hc m5SlotStShp m5SlotStShp_norm m5SlotStShp_capOk
    m5SlotSt_noDh (prfMkRecvKindHandleCH S F) (mkRecvH_inRange S b).handle
    (mkRecv_handle_noDh S F) hCaps hLoose hTight hR t ht
    (by
      dsimp only [prfMkRecvKindHandleCH]
      exact m5Slot_stepOut_ite_halted _ t
        (m5Mk_stepOut_of_dispatch hsU hc m5SlotStShp m5SlotStShp_norm m5SlotStShp_capOk
          _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
          ⟨o9, ho9, hp9.1.1⟩ ⟨o10, ho10, hp10.1.1⟩ hCapsDisp t))

set_option linter.style.haveILetI false in
theorem m5MkRecv_finish_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) {s : m5SlotShadowStHTy.denote}
    (hR : M5MkRecvReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [m5SlotShadowStHTy, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkRecvR S b w hw0).finish ρ ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5MkRecvR S b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonM5MkRecvR S b w hw0).finish ρ := by
  have hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      prfMkRecvKindFinishCH := by
    simp only [prfMkRecvKindFinishCH, shadowFstC, prfMkRecvKindFinishC, slotForgedAtomE,
      CompCapsOKMk, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, Expr.v0, and_true]
  have hLoose : (evalCompMk 932068 false false
      (.cons m5SlotStShp (.cons (t := .bool) () .nil)) prfMkRecvKindFinishCH).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hTight : (evalCompMk 30000 true false
      (.cons m5SlotStShp (.cons (t := .bool) () .nil)) prfMkRecvKindFinishCH).isSome = true := by
    as_aux_lemma => kernel_rfl
  exact m5Mk_finish_ok_of_certs hsU m5SlotStShp m5SlotStShp_capOk
    prfMkRecvKindFinishCH (mkRecvH_inRange S b).finish hCaps hLoose hTight hR bv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkRecvShape
