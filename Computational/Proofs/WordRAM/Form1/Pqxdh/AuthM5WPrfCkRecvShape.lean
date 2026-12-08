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
# Reflective Shape, `CompCapsOK`, `NoDh`, & Phase Closers for `Auth.ckRecv` (`AuthM5WPrfCkRecvShape`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `m5CkRecv_init_ok`, `m5CkRecv_handle_ok`, and `m5CkRecv_finish_ok` for `M5CkArmPack`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkRecvShape

open OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedTy mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotResLegTy
  m5SlotShadowStTy prfCkRecvInitLegC prfCkRecvKindFinishC prfCkRecvKindInitC slotBaseArmPrimC
  slotForgedAtomE slotHaltedAtomE slotRoArmC slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (ckRecvArm_recvH
  ckRecvArm_sendH m5SlotRecvPrimClosedHC m5SlotSendClosedHC m5SlotShadowStHTy
  prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_inRange)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB compNoDhB_rename exprNoDhB
  isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (EnvCkShp LN TyCk
  UnboundedAuthSide.toParam ckM0 ckM0_bounds tyCkLeB tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK CompCapsOKGen ExprCapsOK
  compCapsList compCapsOK_of_capsList evalCompCk evalCompGen evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckRecvQShp ckSendQShp optAll
  ren2_02)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (ckRespRoBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (noQueriesB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkShortDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5ArmStepCertCk M5CkRecvReach
  compCapsOKGen_dispatchAuthQ_iff evalCompGen_dispatchAuthQ_isSome
  evalCompGen_ite_isSome m5Ck_finish_ok_of_certs m5Ck_handle_ok_of_certs m5Ck_init_ok_of_certs
  m5Ck_stepOut_of_dispatch m5RespShp m5ShShp m5SlotMetaShp m5SlotStShp m5SlotStShp_capOk
  m5SlotStShp_norm m5SlotSt_noDh m5Slot_stepOut_ite_halted m5StShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared (chkSlotPostCkL chkSlotPostCkT
  compCapsOKGen_liftM5Comp1 compCapsOKGen_shadowBindC compNoDhB_liftM5Comp1 compNoDhB_shadowBindC
  dhCap evalCompCk_liftM5Comp1 evalCompCk_liftM5Comp1_sh evalCompCk_shadowBindC
  evalCompGen_shadowArmC isSome_of_stepCertCk isSome_of_true m5BaseWrap m5Base_caps_b1
  m5Base_caps_b12 m5Base_caps_b2 m5Base_caps_b3 m5Base_caps_b4 m5Base_cert_b1 m5Base_cert_b12
  m5Base_cert_b2 m5Base_cert_b3 m5Base_cert_b4 m5Base_noDh_b1 m5Base_noDh_b12 m5Base_noDh_b2
  m5Base_noDh_b3 m5Base_noDh_b4 m5SlotSend_caps_ok m5SlotSend_noDh m5SlotSend_post_loose_ok
  m5SlotSend_post_tight_ok m5SlotStShp_meta m5SlotStShp_mst m5SlotStShp_rebuild_base
  m5SlotStShp_sh optAll_true optBind_congr stepSt_prod)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampPhase1 needsClamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqPrimAnsBudget)

/-! ## §1. `ckRecv` Leaf `kernel_rfl` Reflective Certs -/

private theorem cert_ckRecv_recv_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkSlotPostCkT K_cap
      (evalCompCk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), ckRecvQShp), m5ShShp)) .nil)
        (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_recv_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkSlotPostCkL K_cap
      (evalCompCk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), ckRecvQShp), m5ShShp)) .nil)
        (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_ro1_T (S : Setup) (K_cap : ℕ) :
    (evalCompCk 30000 true false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotRoArmC aiAuthPrim K_cap))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_ro1_L (S : Setup) (K_cap : ℕ) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompCk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotRoArmC aiAuthPrim K_cap))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_ro2_T (S : Setup) (K_cap : ℕ) :
    (evalCompCk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotRoRootArmC aiAuthPrim K_cap))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_ro2_L (S : Setup) (K_cap : ℕ) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotRoRootArmC aiAuthPrim K_cap))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_init_raw (S : Setup) (b : QueryBudget) :
    optAll (fun o => tyCkLeB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (.const 32, .const 32) .nil)
        (prfCkRecvKindInitCH S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckRecv_init_clamp (S : Setup) (b : QueryBudget) :
    (evalCompCk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
      (clampPhase1 (prfCkRecvKindInitCH S b))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem ckRecv_recv_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem ckRecv_ro1_noDh (K_cap : ℕ) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoArmC aiAuthPrim K_cap)) = true := by
  as_aux_lemma => kernel_rfl

private theorem ckRecv_ro2_noDh (K_cap : ℕ) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoRootArmC aiAuthPrim K_cap)) = true := by
  as_aux_lemma => kernel_rfl

private theorem ckRecv_syncMeta_noDh (K_cap : ℕ) (a : Ty pqAtomicSig) :
    compNoDhB (slotSyncMetaC (I := pqAuthPrimIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2))) = true := by
  have h2 : compNoDhB (slotSyncMetaC (I := pqAuthPrimIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) = true := by
    as_aux_lemma => kernel_rfl
  have hRen : slotSyncMetaC (I := pqAuthPrimIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)) =
      compRename ren2_02
        (slotSyncMetaC (I := pqAuthPrimIface) K_cap .v0 (.snd (.fst .v1))) := rfl
  rw [hRen, compNoDhB_rename]; exact h2

private theorem caps_ckRecv_initH (S : Setup) (b : QueryBudget) :
    compCapsList (prfCkRecv1KeyKindProgH S b).init =
      some ([min b.q_total S.N_recv_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckRecv_initH_clamp (S : Setup) (b : QueryBudget) :
    compCapsList (clampPhase1 (prfCkRecv1KeyKindProgH S b).init) =
      some ([min b.q_total S.N_recv_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckRecv_recv_T (S : Setup) (K_on K_ro : ℕ) :
    compCapsList (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S K_on K_ro true)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_ro, K_on, K_ro, K_ro, K_ro, K_on, K_on, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckRecv_recv_F (S : Setup) (K_on K_ro : ℕ) :
    compCapsList (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S K_on K_ro false)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_ro, K_on, K_ro, K_ro, K_ro, K_on, K_on, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotSyncMeta (K_cap : ℕ) :
    compCapsList (slotSyncMetaC (I := pqAuthPrimIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) =
      some ([1, avlHeightCap K_cap, avlHeightCap K_cap, 1, avlHeightCap K_cap, avlHeightCap K_cap],
        [avlHeightCap K_cap, avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotRo (K_cap : ℕ) :
    compCapsList (slotRoArmC (Γ := [authQueryAtomicTy]) aiAuthPrim K_cap) =
      some ([avlHeightCap K_cap, avlHeightCap K_cap], [avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_slotRoRoot (K_cap : ℕ) :
    compCapsList (slotRoRootArmC (Γ := [authQueryAtomicTy]) aiAuthPrim K_cap) =
      some ([avlHeightCap K_cap, avlHeightCap K_cap], [avlHeightCap K_cap]) := by
  as_aux_lemma => kernel_rfl

/-! ## §2. `ckRecv` Arm Assembly -/

private theorem ckRecv_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)},
      Var Γ₁ authM5StateTy → Var Γ₂ arg →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    (hCert : AuthM5WPrfShapeShared.chkM5BaseB sa (m5BaseWrap step) = true) :
    (evalCompCk 30000 true false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (slotBaseArmPrimC (fun mst x => step mst x)))).isSome = true ∧
    M5ArmStepCertCk m5SlotStShp (S := S) sa
      (shadowArmC (sh := shA) (slotBaseArmPrimC (fun mst x => step mst x))) := by
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (slotBaseArmPrimC (fun mst x => step mst x))) =
      Option.map (fun (o : TyCk (embedTy RSM5)) =>
        (o.1, (((o.2, m5SlotStShp.1.1.2), m5SlotMetaShp), m5ShShp)))
        (evalCompCk cap tg false (.cons (m5StShp, sa) .nil)
          (mapComp tlAuthPrim (m5BaseWrap step))) := by
    intro cap tg
    dsimp only [evalCompCk]
    refine (evalCompGen_shadowArmC sa m5SlotStShp (ckQShp S) _).trans ?_
    rw [m5SlotStShp_sh]
    dsimp only [slotBaseArmPrimC, evalCompGen]
    have hE : evalExprCk false false
        (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil)))
        (.pair (.fst (.fst .v1)) .v0) = some (m5StShp, sa) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5SlotStShp_mst]
    have hL := evalCompCk_liftM5Comp1 (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil)))
      (m5BaseWrap step) (.pair (.fst (.fst .v1)) .v0) (m5StShp, sa) hE
    dsimp only [evalCompCk] at hL
    rw [hL]
    cases evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutCk cap)
        (AuthCkSimBase2.qArgCkChk tg) false (.cons (m5StShp, sa) .nil)
        (mapComp tlAuthPrim (m5BaseWrap step)) with
    | none => rfl
    | some o =>
        simp only [Expr.v0, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
        rw [m5SlotStShp_meta]
  obtain ⟨hT, hL⟩ := Bool.and_eq_true_iff.1 hCert
  obtain ⟨oT, hoT⟩ := isSome_of_true hT
  obtain ⟨oL, hoL, hpL⟩ := optAll_true hL
  have ⟨hsr, hsm⟩ := Bool.and_eq_true_iff.1 hpL
  have hT_eq := eqEval 30000 true; rw [hoT] at hT_eq
  have hL_eq := eqEval 932068 false; rw [hoL] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (oL.1, (((oL.2, m5SlotStShp.1.1.2), m5SlotMetaShp), m5ShShp)),
    hL_eq, hsr, m5SlotStShp_rebuild_base hsm⟩

private theorem slotSyncMeta_ren (K_cap : ℕ) (a : Ty pqAtomicSig) :
    slotSyncMetaC (I := pqAuthPrimIface) K_cap
      (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)) =
    compRename ren2_02
      (slotSyncMetaC (I := pqAuthPrimIface) K_cap
        (Γ := [embedTy m5SlotResLegTy, m5SlotShadowStTy]) .v0 (.snd (.fst .v1))) := by
  as_aux_lemma => kernel_rfl

private theorem evalCompCk_slotSyncMeta_eq (S : Setup) (K_cap cap : ℕ) (tg : Bool)
    (a : Ty pqAtomicSig) (sa : TyCk a) (o1 : TyCk (embedTy m5SlotResLegTy)) :
    evalCompCk cap tg false
        (.cons o1 (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil))))
        (slotSyncMetaC K_cap .v0 (.snd (.fst .v2))) =
      evalCompCk cap tg false
        (.cons o1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
        (slotSyncMetaC K_cap .v0 (.snd (.fst .v1))) :=
  (congrArg (evalCompCk cap tg false
      (.cons o1 (.cons sa (.cons m5SlotStShp.1 (.cons (ckQShp S) .nil)))))
    (slotSyncMeta_ren K_cap a)).trans
    (evalCompGen_rename _ ren2_02 (.cons o1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem ckRecv_onlineArm_ok (S : Setup) (F : AuthKindFuels) {a : Ty pqSig} (sa : TyCk (embedTy a))
    (cLeg : Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.m5SlotMetaTy) a)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod m5SlotResLegTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (hT : chkSlotPostCkT F.K_cap
      (evalCompCk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
        (mapComp tlAuthPrim cLeg)) = true)
    (hL : chkSlotPostCkL F.K_cap
      (evalCompCk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
        (mapComp tlAuthPrim cLeg)) = true) :
    let arm : Comp pqAtomicOps pqAuthPrimIface [embedTy a, m5SlotShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStHTy) :=
      shadowBindC
        (liftM5Comp1 tlAuthPrim cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (evalCompCk 30000 true false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil))) arm).isSome = true ∧
    M5ArmStepCertCk m5SlotStShp (S := S) sa arm := by
  intro arm
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons sa (.cons m5SlotStShp (.cons (ckQShp S) .nil))) arm =
      Option.bind
        (evalCompCk cap tg false (.cons ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) .nil)
          (mapComp tlAuthPrim cLeg))
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompCk cap tg false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
            (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v1))))) := by
    intro cap tg
    dsimp only [arm]
    refine (evalCompCk_shadowBindC sa m5SlotStShp (ckQShp S) _ _).trans ?_
    rw [m5SlotStShp_sh]
    have hE : evalExprCk false false
        (.cons sa (.cons m5SlotStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) =
        some ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) := by
      simp only [Expr.v0, Expr.v1, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5SlotStShp_mst, m5SlotStShp_meta]
    exact optBind_congr
      (evalCompCk_liftM5Comp1_sh (cap := cap) (tg := tg) (oneLip := false)
        (.cons sa (.cons m5SlotStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        cLeg (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        ((((m5StShp, m5SlotMetaShp), sa), m5ShShp)) hE)
      (fun o1 => congrArg (Option.map (fun (o2 : _ × _) => (o2.1, (o2.2, o1.2))))
        (evalCompCk_slotSyncMeta_eq S F.K_cap cap tg (embedTy a) sa o1.1))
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

private theorem ckRecv_arm11_ok (S : Setup) :
    (evalCompCk 30000 true false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    M5ArmStepCertCk m5SlotStShp (S := S) (a := .unit) ()
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1))) := by
  have hL : optAll (fun o => tyCkStepStB authRT o.1 m5RespShp && tyCkStepStB m5SlotShadowStHTy o.2 m5SlotStShp)
      (evalCompCk 932068 false false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))) = true := by
    as_aux_lemma => kernel_rfl
  have hT : (evalCompCk 30000 true false (.cons (t := .unit) () (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true := by
    as_aux_lemma => kernel_rfl
  obtain ⟨o, ho, hp⟩ := optAll_true hL
  exact ⟨hT, o, ho, (Bool.and_eq_true_iff.1 hp).1, (Bool.and_eq_true_iff.1 hp).2⟩

private theorem ckRecv_handle_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (prfCkRecvKindHandleCH S F) = true := by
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
      compNoDhB (mapComp tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) = true →
      compNoDhB (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy]) (slotBaseArmPrimC step)) = true :=
    fun {arg} step h => by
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
      simp only [shadowArmC, slotBaseArmPrimC, liftM5Comp1, compNoDhB, exprNoDhB, compNoDhB_rename,
        Expr.v0, Expr.v1, Expr.v2, hd3, hdPair, hdOut, hdSt, hdM5, hdOutH, Bool.not_false,
        Bool.true_and, Bool.and_true]
      exact h
  have hSend : ∀ opk, compNoDhB (ckRecvArm_sendH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [ckRecvArm_sendH]
    exact compNoDhB_shadowBindC hd1 hd3 _ _
      (compNoDhB_liftM5Comp1 tlAuthPrim _ _ he (m5SlotSend_noDh S F.K_on F.K_ro opk))
      (ckRecv_syncMeta_noDh F.K_cap authSendQAtomicTy)
  have hRecv : ∀ opk, compNoDhB (ckRecvArm_recvH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [ckRecvArm_recvH]
    exact compNoDhB_shadowBindC hd1 hd3 _ _
      (compNoDhB_liftM5Comp1 tlAuthPrim _ _ he (ckRecv_recv_noDh S F.K_on F.K_ro opk))
      (ckRecv_syncMeta_noDh F.K_cap authRecvQAtomicTy)
  have hA11 : compNoDhB (shadowArmC (a := .unit) (σR := m5SlotShadowStTy) (sh := shA)
      (I := pqAuthPrimIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) = true := by
    as_aux_lemma => kernel_rfl
  have hHalt : exprNoDhB (slotHaltedAtomE (.fst .v0) :
      Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] .bool) = true := by
    as_aux_lemma => kernel_rfl
  have hRetHalt : exprNoDhB (.pair aNoneAtomicE .v0 :
      Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)) = true := by
    as_aux_lemma => kernel_rfl
  unfold prfCkRecvKindHandleCH dispatchAuthQ
  simp only [compNoDhB, Bool.and_eq_true, and_assoc]
  exact ⟨hHalt, hRetHalt, rfl,
    hBase _ (m5Base_noDh_b1 false F.K_on),
    rfl, by rw [compNoDhB_rename]; exact hBase _ (m5Base_noDh_b2 false F.K_on),
    rfl, by rw [compNoDhB_rename]; exact hBase _ (m5Base_noDh_b3 false F.K_on),
    rfl, by rw [compNoDhB_rename]; exact hBase _ (m5Base_noDh_b4 false F.K_on),
    rfl, by rw [compNoDhB_rename]; exact hSend true,
    rfl, by rw [compNoDhB_rename]; exact hSend false,
    rfl, by rw [compNoDhB_rename]; exact hRecv true,
    rfl, by rw [compNoDhB_rename]; exact hRecv false,
    rfl, by rw [compNoDhB_rename]; exact ckRecv_ro1_noDh F.K_cap,
    rfl, by rw [compNoDhB_rename]; exact ckRecv_ro2_noDh F.K_cap,
    rfl, by rw [compNoDhB_rename]; exact hA11,
    by rw [compNoDhB_rename]; exact hBase _ (m5Base_noDh_b12 false)⟩

private theorem ckRecv_handle_caps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) :
    CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)) := by
  set F := AuthKindFuels.ofBudget S b
  set M0 := ckM0 b
  set H := avlHeightCap F.K_cap
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, hHM0, _, hDh, _⟩ := ckM0_bounds hs
  have hSync : ∀ (a : Ty pqAtomicSig), CompCapsOK M0 H
      (slotSyncMetaC (I := pqAuthPrimIface) F.K_cap
        (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, (authCodec S).Q]) .v0 (.snd (.fst .v2))) :=
    fun a => by
      change CompCapsOKGen _ M0 H
        (slotSyncMetaC (I := pqAuthPrimIface) F.K_cap
          (Γ := [embedTy m5SlotResLegTy, a, m5SlotShadowStTy, authQueryAtomicTy]) .v0 (.snd (.fst .v2)))
      rw [slotSyncMeta_ren F.K_cap a, compCapsOKGen_rename]
      exact compCapsOK_of_capsList h32 _ (caps_slotSyncMeta F.K_cap)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact le_rfl)
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) →
      CompCapsOK M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy]) (slotBaseArmPrimC step)) :=
    fun step h => by
      simp only [shadowArmC, slotBaseArmPrimC, CompCapsOK, CompCapsOKGen, ExprCapsOK,
        compCapsOKGen_rename, Expr.v0, Expr.v1, Expr.v2, true_and, and_true]
      exact compCapsOKGen_liftM5Comp1 tlAuthPrim _ _ (by simp [ExprCapsOK]) h
  have hSend : ∀ opk, CompCapsOK M0 H (ckRecvArm_sendH S F opk) := fun opk => by
    dsimp only [ckRecvArm_sendH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlAuthPrim _ _
        (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2])
        (m5SlotSend_caps_ok S opk h32 hKon hKro))
      (hSync authSendQAtomicTy)
  have hRecv : ∀ opk, CompCapsOK M0 H (ckRecvArm_recvH S F opk) := fun opk => by
    have h1 : CompCapsOK M0 H (mapComp tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) := by
      cases opk
      · exact compCapsOK_of_capsList h32 _ (caps_ckRecv_recv_F S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
      · exact compCapsOK_of_capsList h32 _ (caps_ckRecv_recv_T S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
    dsimp only [ckRecvArm_recvH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlAuthPrim _ _
        (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1)
      (hSync authRecvQAtomicTy)
  have hRo1 : CompCapsOK M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoArmC aiAuthPrim F.K_cap)) := by
    simp only [shadowArmC, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOK_of_capsList h32 _ (caps_slotRo F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo2 : CompCapsOK M0 H (shadowArmC (sh := shA) (Γ := [authQueryAtomicTy])
      (slotRoRootArmC aiAuthPrim F.K_cap)) := by
    simp only [shadowArmC, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOK_of_capsList h32 _ (caps_slotRoRoot F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hA11 : CompCapsOK M0 H (shadowArmC (a := .unit) (σR := m5SlotShadowStTy) (sh := shA)
      (I := pqAuthPrimIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) := by
    simp only [shadowArmC, aNoneAtomicE, CompCapsOK, CompCapsOKGen, ExprCapsOK,
      compCapsOKGen_rename, Expr.v1, and_true]
  unfold prfCkRecvKindHandleCH
  refine ⟨by simp [ExprCapsOK, Expr.v0],
    by simp [aNoneAtomicE, CompCapsOKGen, ExprCapsOK, Expr.v0], ?_⟩
  exact compCapsOKGen_dispatchAuthQ_iff.mpr
    ⟨hBase _ (m5Base_caps_b1 false h32 hKon), hBase _ (m5Base_caps_b2 false h32 hKon),
     hBase _ (m5Base_caps_b3 false h32 hKon), hBase _ (m5Base_caps_b4 false h32 hKon),
     hSend true, hSend false, hRecv true, hRecv false,
     hRo1, hRo2, hA11, hBase _ (m5Base_caps_b12 false h32)⟩

/-! ## §4. Exported `init_ok`, `handle_ok`, and `finish_ok` for `M5CkArmPack` (`ckRecv`) -/

private theorem canonM5CkRecvR_handle (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkRecvR S b w hw).handle =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem ckRecv_init_noQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    noQueriesB (reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (clampPhase1 (prfCkRecv1KeyKindProgH S b).init))) = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, shadowInitC, prfCkRecvKindInitC,
    prfCkRecvInitLegC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    clampPhase1, needsClamp, Bool.or_self, ite_true,
    mapComp, compRename, canonAuthPrimC, mapQueryComp, reSampC, noQueriesB]
  rfl

theorem m5CkRecv_init_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 := pos64 hsU.1.1
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkRecvR S b w hw0).init (.cons x .nil) ∧
    (∀ (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop),
      compQFit A Q (canonM5CkRecvR S b w hw0).init (.cons x .nil)) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0)
        (wireEval (canonM5CkRecvR S b w hw0).init (.cons x .nil)),
      M5CkRecvReach S b n 0 v.2) := by
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hQle : min b.q_total S.N_recv_tot ≤ ckM0 b := by
    have h1 : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
    have h2 : 8 * b.q_total + 4096 ≤ ckM0 b := Nat.le_max_right _ _
    omega
  have hCapsRaw : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (prfCkRecv1KeyKindProgH S b).init :=
    compCapsOK_of_capsList h32 _ (caps_ckRecv_initH S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  have hCapsClamp : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (clampPhase1 (prfCkRecv1KeyKindProgH S b).init) :=
    compCapsOK_of_capsList h32 _ (caps_ckRecv_initH_clamp S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  obtain ⟨oRaw, hoRaw, hleRaw⟩ := optAll_true (cert_ckRecv_init_raw S b)
  exact m5Ck_init_ok_of_certs hsU (prfCkRecv1KeyKindProgH S b) m5SlotStShp
    (ckRecvH_inRange S b) (ckRecv_init_noQ S b w (pos64 hsU.1.1))
    hCapsRaw hCapsClamp ⟨oRaw, hoRaw, hleRaw⟩ (cert_ckRecv_init_clamp S b) x hx

set_option linter.style.haveILetI false in
theorem m5CkRecv_handle_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {s : m5SlotShadowStHTy.denote} (hR : M5CkRecvReach S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkRecvR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval (canonM5CkRecvR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ M5CkRecvReach S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5CkRecvR S b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonM5CkRecvR S b w hw0).handle ρ := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ
  rw [canonM5CkRecvR_handle]
  set F := AuthKindFuels.ofBudget S b
  have ⟨t1, c1⟩ := ckRecv_baseArm_ok S (arg := .nat) LN.lit0 (m5InitPrin1KeyB false F.K_on) (m5Base_cert_b1 false F.K_on)
  have ⟨t2, c2⟩ := ckRecv_baseArm_ok S (arg := .nat) LN.lit0 (m5CorruptB false F.K_on) (m5Base_cert_b2 false F.K_on)
  have ⟨t3, c3⟩ := ckRecv_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (m5GenSpkB false F.K_on) (m5Base_cert_b3 false F.K_on)
  have ⟨t4, c4⟩ := ckRecv_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (m5GenOpkB false F.K_on) (m5Base_cert_b4 false F.K_on)
  have ⟨t5, c5⟩ :
      (evalCompCk 30000 true false (.cons ckSendQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (ckRecvArm_sendH S F true)).isSome = true ∧
      M5ArmStepCertCk m5SlotStShp (S := S) ckSendQShp (ckRecvArm_sendH S F true) :=
    ckRecv_onlineArm_ok S F ckSendQShp (m5SlotSendClosedHC S F.K_on F.K_ro true)
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_tight_ok S F.K_on F.K_ro F.K_cap true)).1
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_loose_ok S F.K_on F.K_ro F.K_cap true)).1
  have ⟨t6, c6⟩ :
      (evalCompCk 30000 true false (.cons ckSendQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (ckRecvArm_sendH S F false)).isSome = true ∧
      M5ArmStepCertCk m5SlotStShp (S := S) ckSendQShp (ckRecvArm_sendH S F false) :=
    ckRecv_onlineArm_ok S F ckSendQShp (m5SlotSendClosedHC S F.K_on F.K_ro false)
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_tight_ok S F.K_on F.K_ro F.K_cap false)).1
      (Bool.and_eq_true_iff.1 (m5SlotSend_post_loose_ok S F.K_on F.K_ro F.K_cap false)).1
  have ⟨t7, c7⟩ :
      (evalCompCk 30000 true false (.cons ckRecvQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (ckRecvArm_recvH S F true)).isSome = true ∧
      M5ArmStepCertCk m5SlotStShp (S := S) ckRecvQShp (ckRecvArm_recvH S F true) :=
    ckRecv_onlineArm_ok S F ckRecvQShp (m5SlotRecvPrimClosedHC S F.K_on F.K_ro true)
      (cert_ckRecv_recv_T S F.K_on F.K_ro F.K_cap true)
      (cert_ckRecv_recv_L S F.K_on F.K_ro F.K_cap true)
  have ⟨t8, c8⟩ :
      (evalCompCk 30000 true false (.cons ckRecvQShp (.cons m5SlotStShp (.cons (ckQShp S) .nil)))
        (ckRecvArm_recvH S F false)).isSome = true ∧
      M5ArmStepCertCk m5SlotStShp (S := S) ckRecvQShp (ckRecvArm_recvH S F false) :=
    ckRecv_onlineArm_ok S F ckRecvQShp (m5SlotRecvPrimClosedHC S F.K_on F.K_ro false)
      (cert_ckRecv_recv_T S F.K_on F.K_ro F.K_cap false)
      (cert_ckRecv_recv_L S F.K_on F.K_ro F.K_cap false)
  have t9 := cert_ckRecv_ro1_T S F.K_cap
  obtain ⟨o9, ho9, hp9⟩ := optAll_true (cert_ckRecv_ro1_L S F.K_cap)
  simp only [Bool.and_eq_true] at hp9
  have c9 : M5ArmStepCertCk m5SlotStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1
      (shadowArmC (slotRoArmC aiAuthPrim F.K_cap)) := ⟨o9, ho9, hp9.1.2, hp9.2⟩
  have t10 := cert_ckRecv_ro2_T S F.K_cap
  obtain ⟨o10, ho10, hp10⟩ := optAll_true (cert_ckRecv_ro2_L S F.K_cap)
  simp only [Bool.and_eq_true] at hp10
  have c10 : M5ArmStepCertCk m5SlotStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1
      (shadowArmC (slotRoRootArmC aiAuthPrim F.K_cap)) := ⟨o10, ho10, hp10.1.2, hp10.2⟩
  have ⟨t11, c11⟩ := ckRecv_arm11_ok S
  have ⟨t12, c12⟩ := ckRecv_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (m5RegisterB false) (m5Base_cert_b12 false)
  have hCaps := ckRecv_handle_caps hsU
  have hCapsDisp : CompCapsOK (ckM0 b) (avlHeightCap F.K_cap)
      (dispatchAuthQ (.var (.succ .zero))
        (shadowArmC (slotBaseArmPrimC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
        (shadowArmC (slotBaseArmPrimC (fun mst u => m5CorruptB false F.K_on mst u)))
        (shadowArmC (slotBaseArmPrimC (fun mst x => m5GenSpkB false F.K_on mst x)))
        (shadowArmC (slotBaseArmPrimC (fun mst x => m5GenOpkB false F.K_on mst x)))
        (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
        (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
        (shadowArmC (slotRoArmC aiAuthPrim F.K_cap))
        (shadowArmC (slotRoRootArmC aiAuthPrim F.K_cap))
        (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
        (shadowArmC (slotBaseArmPrimC (fun mst sk => m5RegisterB false mst sk)))) := hCaps.2.2
  have hHaltE : (evalExprCk false false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (slotHaltedAtomE (.fst .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hRetT : (evalCompCk 30000 true false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (.ret (.pair aNoneAtomicE .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hRetL : (evalCompCk 932068 false false (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (.ret (.pair aNoneAtomicE .v0))).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hLoose : (evalCompCk 932068 false false
      (.cons m5SlotStShp (.cons (ckQShp S) .nil)) (prfCkRecvKindHandleCH S F)).isSome = true := by
    dsimp only [prfCkRecvKindHandleCH]
    exact evalCompGen_ite_isSome hHaltE hRetL
      (evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
        (isSome_of_stepCertCk c1) (isSome_of_stepCertCk c2)
        (isSome_of_stepCertCk c3) (isSome_of_stepCertCk c4)
        (isSome_of_stepCertCk c5) (isSome_of_stepCertCk c6)
        (isSome_of_stepCertCk c7) (isSome_of_stepCertCk c8)
        (isSome_of_stepCertCk c9) (isSome_of_stepCertCk c10)
        (isSome_of_stepCertCk c11) (isSome_of_stepCertCk c12))
  have hTight : (evalCompCk 30000 true false
      (.cons m5SlotStShp (.cons (ckQShp S) .nil)) (prfCkRecvKindHandleCH S F)).isSome = true := by
    dsimp only [prfCkRecvKindHandleCH]
    exact evalCompGen_ite_isSome hHaltE hRetT
      (evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
        t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12)
  exact m5Ck_handle_ok_of_certs hsU hc m5SlotStShp m5SlotStShp_norm m5SlotStShp_capOk
    m5SlotSt_noDh (prfCkRecvKindHandleCH S F) (ckRecvH_inRange S b).handle
    (ckRecv_handle_noDh S F) hCaps hLoose hTight hR t ht
    (by
      dsimp only [prfCkRecvKindHandleCH]
      exact m5Slot_stepOut_ite_halted _ t
        (m5Ck_stepOut_of_dispatch hsU hc m5SlotStShp m5SlotStShp_norm m5SlotStShp_capOk
          _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
          ⟨o9, ho9, hp9.1.1⟩ ⟨o10, ho10, hp10.1.1⟩ hCapsDisp t))

set_option linter.style.haveILetI false in
theorem m5CkRecv_finish_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) {s : m5SlotShadowStHTy.denote}
    (hR : M5CkRecvReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [m5SlotShadowStHTy, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkRecvR S b w hw0).finish ρ ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5CkRecvR S b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonM5CkRecvR S b w hw0).finish ρ := by
  have hCaps : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      prfCkRecvKindFinishCH := by
    simp only [prfCkRecvKindFinishCH, shadowFstC, prfCkRecvKindFinishC, slotForgedAtomE,
      CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, Expr.v0, and_true]
  have hLoose : (evalCompCk 932068 false false
      (.cons m5SlotStShp (.cons (t := .bool) () .nil)) prfCkRecvKindFinishCH).isSome = true := by
    as_aux_lemma => kernel_rfl
  have hTight : (evalCompCk 30000 true false
      (.cons m5SlotStShp (.cons (t := .bool) () .nil)) prfCkRecvKindFinishCH).isSome = true := by
    as_aux_lemma => kernel_rfl
  exact m5Ck_finish_ok_of_certs hsU m5SlotStShp m5SlotStShp_capOk
    prfCkRecvKindFinishCH (ckRecvH_inRange S b).finish hCaps hLoose hTight hR bv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkRecvShape
