/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

/-!
# Reflective Shape, `CompCapsOK`, `NoDh`, & Phase Closers for `Auth.ckSend` (`AuthM5WPrfCkSendShape`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `m5CkSend_init_ok`, `m5CkSend_handle_ok`, and `m5CkSend_finish_ok` for `M5CkArmPack`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkSendShape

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
  authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB
  m5RegisterB syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckAtomMstE
  ckAtomRebuildShadowE ckAtomSetMstE ckSendArm_roQuery ckSendArm_roRootQuery ckSendBaseArmC
  ckSendInitDslK ckSendKindFinishC ckSendKindInitC ckSendShadowStTy ckSendStTy
  syncCkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendArm_recvH
  ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH ckSendLegRecvHC
  ckSendLegSendHC ckSendShadowStHTy prfCkSend1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkSendR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_inRange)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5ArmStepCertCk M5CkSendReach
  compCapsOKGen_dispatchAuthQ_iff evalCompGen_dispatchAuthQ_isSome
  m5CkSendStShp m5CkSendStShp_capOk m5CkSendStShp_norm m5CkSendSt_noDh
  m5Ck_finish_ok_of_certs m5Ck_handle_ok_of_certs m5Ck_init_ok_of_certs m5Ck_stepOut_of_dispatch
  m5RespShp m5ShShp m5StShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared (compCapsOKGen_liftM5Comp1
  compCapsOKGen_shadowBindC compNoDhB_liftM5Comp1 compNoDhB_shadowBindC dhCap evalCompCk_bind_ret
  evalCompCk_liftM5Comp1 evalCompCk_liftM5Comp1_sh evalCompCk_shadowArmC evalCompCk_shadowBindC
  evalCompGen_shadowFstC finalizeM5T_loose_ok finalizeM5T_tight_ok isSome_of_stepCertCk
  isSome_of_true m5BaseWrap m5Base_caps_b1 m5Base_caps_b12 m5Base_caps_b2 m5Base_caps_b3
  m5Base_caps_b4 m5Base_cert_b1 m5Base_cert_b12 m5Base_cert_b2 m5Base_cert_b3 m5Base_cert_b4
  m5Base_noDh_b1 m5Base_noDh_b12 m5Base_noDh_b2 m5Base_noDh_b3 m5Base_noDh_b4 optAll_true
  optBind_congr stepSt_prod)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampPhase1 needsClamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqPrimAnsBudget)

/-! ## §1. `ckSend` Leaf `kernel_rfl` Reflective Certs -/

private def chkCkSendPostT (K_cap : ℕ)
    (cT : Option ((TyCk authRT × TyCk (embedTy ckSendStTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompCk 30000 true false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
      (syncCkSendShadowRespC K_cap .v0 (.snd .v1))).isSome) cT

private def chkCkSendPostL (K_cap : ℕ)
    (cL : Option ((TyCk authRT × TyCk (embedTy ckSendStTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 m5RespShp &&
      tyCkStepStB ckSendShadowStTy o2.2 m5CkSendStShp.1 &&
      tyCkStepStB shA o1.2 m5ShShp)
    (evalCompCk 932068 false false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
      (syncCkSendShadowRespC K_cap .v0 (.snd .v1)))) cL

private theorem cert_ckSend_send_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkCkSendPostT K_cap
      (evalCompCk 30000 true false (.cons ((m5CkSendStShp.1.1, ckSendQShp), m5ShShp) .nil)
        (mapComp tlAuthPrim (ckSendLegSendHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_ckSend_send_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkCkSendPostL K_cap
      (evalCompCk 932068 false false (.cons ((m5CkSendStShp.1.1, ckSendQShp), m5ShShp) .nil)
        (mapComp tlAuthPrim (ckSendLegSendHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private def chkCkRecvPostT (K_cap : ℕ)
    (cT : Option (TyCk (embedTy RSM5) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompCk 30000 true false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
      (.bind (syncM5ShadowRespC K_cap .v0 (.snd .v1))
        (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0)))))).isSome) cT

private def chkCkRecvPostL (K_cap : ℕ)
    (cL : Option (TyCk (embedTy RSM5) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 m5RespShp &&
      tyCkStepStB ckSendShadowStTy o2.2 m5CkSendStShp.1 &&
      tyCkStepStB shA o1.2 m5ShShp)
    (evalCompCk 932068 false false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
      (.bind (syncM5ShadowRespC K_cap .v0 (.snd .v1))
        (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))))) cL

private theorem cert_ckSend_recv_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkCkRecvPostT K_cap
      (evalCompCk 30000 true false (.cons ((m5StShp, ckRecvQShp), m5ShShp) .nil)
        (mapComp tlAuthPrim (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_ckSend_recv_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkCkRecvPostL K_cap
      (evalCompCk 932068 false false (.cons ((m5StShp, ckRecvQShp), m5ShShp) .nil)
        (mapComp tlAuthPrim (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_ckSend_ro1_T (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 30000 true false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (ckSendArm_roQuery S F))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckSend_ro1_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB ckSendShadowStHTy o.2 m5CkSendStShp)
      (evalCompCk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (ckSendArm_roQuery S F))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckSend_ro2_T (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (ckSendArm_roRootQuery S F))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckSend_ro2_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB ckSendShadowStHTy o.2 m5CkSendStShp)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (ckSendArm_roRootQuery S F))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckSend_init_raw (S : Setup) (b : QueryBudget) :
    optAll (fun o => tyCkLeB ckSendShadowStHTy o.2 m5CkSendStShp)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (.const 32, .const 32) .nil)
        (ckSendKindInitCH S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_ckSend_init_clamp (S : Setup) (b : QueryBudget) :
    (evalCompCk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
      (clampPhase1 (ckSendKindInitCH S b))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem ckSend_send_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlAuthPrim (ckSendLegSendHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem ckSend_recv_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlAuthPrim (ckSendLegRecvHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem ckSend_ro1_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (shadowArmC (sh := shA) (ckSendArm_roQuery S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem ckSend_ro2_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem ckSend_syncSend_noDh (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRT (embedTy ckSendStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hrs : exprNoDhB rsE = true) (hro : exprNoDhB roE = true) :
    compNoDhB (syncCkSendShadowRespC cap rsE roE) = true := by
  have hSync : compNoDhB (syncCkSendShadowRespC cap
      (Γ := [.prod authRT (embedTy ckSendStTy), roBothAvlTy]) .v0 .v1) = true := by
    as_aux_lemma => kernel_rfl
  unfold syncCkSendShadowRespC at hSync ⊢
  simp only [compNoDhB, exprNoDhB, hrs, hro] at hSync ⊢
  exact hSync

private theorem ckSend_syncM5_noDh (cap : ℕ) :
    compNoDhB (.bind (syncM5ShadowRespC (I := pqAuthPrimIface) cap
        (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0))))) = true := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_initH (S : Setup) (b : QueryBudget) :
    compCapsList (prfCkSend1KeyKindProgH S b).init = some ([min b.q_total S.N_send_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_initH_clamp (S : Setup) (b : QueryBudget) :
    compCapsList (clampPhase1 (prfCkSend1KeyKindProgH S b).init) =
      some ([min b.q_total S.N_send_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_send (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compCapsList (mapComp tlAuthPrim (ckSendLegSendHC S K_on K_ro opk)) =
      some ([K_on, K_on, dhCap S K_on, dhCap S K_on, K_on, dhCap S K_on, K_on, dhCap S K_on,
        K_on, dhCap S K_on, dhCap S K_on, K_on, K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro], []) := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem caps_ckSend_recv_T (S : Setup) (K_on K_ro : ℕ) :
    compCapsList (mapComp tlAuthPrim (ckSendLegRecvHC S K_on K_ro true)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_on, K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_recv_F (S : Setup) (K_on K_ro : ℕ) :
    compCapsList (mapComp tlAuthPrim (ckSendLegRecvHC S K_on K_ro false)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_on, K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_finishH (S : Setup) (F : AuthKindFuels) :
    compCapsList (ckSendKindFinishCH S F) =
      some ([dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        4 * dhCap S F.K_on, 4 * dhCap S F.K_on, 4 * dhCap S F.K_on, 4 * dhCap S F.K_on,
        4 * dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_syncCkSend (cap : ℕ) :
    compCapsList (syncCkSendShadowRespC cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy),
        authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) =
      some ([1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap],
        [avlHeightCap cap, avlHeightCap cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_syncM5 (cap : ℕ) :
    compCapsList (syncM5ShadowRespC (I := pqAuthPrimIface) cap
      (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) =
      some ([1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap],
        [avlHeightCap cap, avlHeightCap cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_ro1 (S : Setup) (F : AuthKindFuels) :
    compCapsList (ckSendArm_roQuery S F) =
      some ([avlHeightCap F.K_cap, avlHeightCap F.K_cap], [avlHeightCap F.K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_ckSend_ro2 (S : Setup) (F : AuthKindFuels) :
    compCapsList (ckSendArm_roRootQuery S F) =
      some ([avlHeightCap F.K_cap, avlHeightCap F.K_cap], [avlHeightCap F.K_cap]) := by
  as_aux_lemma => kernel_rfl

/-! ## §2. `ckSend` Arm Assembly -/

private theorem m5CkSendStShp_hdr_step :
    (tyCkStepStB .unit () m5CkSendStShp.1.1.1 &&
     tyCkStepStB .nat LN.stBase m5CkSendStShp.1.1.2.1 &&
     tyCkStepStB .nat LN.stBase m5CkSendStShp.1.1.2.2.1 &&
     tyCkStepStB (.prod (PB 32) (PB 32)) (.const 32, .const 32) m5CkSendStShp.1.1.2.2.2.1 &&
     tyCkStepStB roBothAvlTy m5CkSendStShp.1.2 m5CkSendStShp.1.2 &&
     tyCkStepStB shA m5ShShp m5ShShp) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CkSendStShp_rebuild_base {sm : TyCk (embedTy authM5StateTy)}
    (hsm : tyCkStepStB (embedTy authM5StateTy) sm m5StShp = true) :
    tyCkStepStB ckSendShadowStHTy
      ((((), (LN.stBase, (LN.stBase, ((.const 32, .const 32), sm)))), m5CkSendStShp.1.2), m5ShShp)
      m5CkSendStShp = true := by
  have h := m5CkSendStShp_hdr_step
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  change (((tyCkStepStB .unit () m5CkSendStShp.1.1.1 &&
    (tyCkStepStB .nat LN.stBase m5CkSendStShp.1.1.2.1 &&
     (tyCkStepStB .nat LN.stBase m5CkSendStShp.1.1.2.2.1 &&
      (tyCkStepStB (.prod (PB 32) (PB 32)) (.const 32, .const 32) m5CkSendStShp.1.1.2.2.2.1 &&
       tyCkStepStB (embedTy authM5StateTy) sm m5StShp)))) &&
    tyCkStepStB roBothAvlTy m5CkSendStShp.1.2 m5CkSendStShp.1.2) &&
    tyCkStepStB shA m5ShShp m5ShShp) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h1, h2, h3, h4, hsm⟩, h5⟩, h6⟩

private theorem m5CkSendStShp_c1 : m5CkSendStShp.1.1.1 = () := rfl
private theorem m5CkSendStShp_c2 : m5CkSendStShp.1.1.2.1 = LN.stBase := rfl
private theorem m5CkSendStShp_c3 : m5CkSendStShp.1.1.2.2.1 = LN.stBase := rfl
private theorem m5CkSendStShp_c4 : m5CkSendStShp.1.1.2.2.2.1 = (.const 32, .const 32) := rfl
private theorem m5CkSendStShp_mst : m5CkSendStShp.1.1.2.2.2.2 = m5StShp := rfl
private theorem m5CkSendStShp_sh : m5CkSendStShp.2 = m5ShShp := rfl

private theorem syncCkSend_ren (K_cap : ℕ) :
    syncCkSendShadowRespC K_cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy),
        authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2) =
    compRename ren2_02
      (syncCkSendShadowRespC K_cap
        (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy),
          ckSendShadowStTy]) .v0 (.snd .v1)) := by
  as_aux_lemma => kernel_rfl

private theorem syncM5Recv_ren (K_cap : ℕ) :
    Comp.bind (syncM5ShadowRespC (I := pqAuthPrimIface) K_cap
        (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))) =
    compRename ren2_02
      (Comp.bind (syncM5ShadowRespC (I := pqAuthPrimIface) K_cap
          (Γ := [embedTy RSM5, ckSendShadowStTy]) .v0 (.snd .v1))
        (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))) := by
  as_aux_lemma => kernel_rfl

private theorem evalCompCk_syncCkSend_eq (S : Setup) (K_cap cap : ℕ) (tg : Bool)
    (o1 : TyCk (embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy))) :
    evalCompCk cap tg false
        (.cons o1 (.cons ckSendQShp (.cons m5CkSendStShp.1 (.cons (ckQShp S) .nil))))
        (syncCkSendShadowRespC K_cap .v0 (.snd .v2)) =
      evalCompCk cap tg false
        (.cons o1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
        (syncCkSendShadowRespC K_cap .v0 (.snd .v1)) :=
  (congrArg (evalCompCk cap tg false
      (.cons o1 (.cons ckSendQShp (.cons m5CkSendStShp.1 (.cons (ckQShp S) .nil)))))
    (syncCkSend_ren K_cap)).trans
    (evalCompGen_rename _ ren2_02 (.cons o1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem evalCompCk_syncM5Recv_eq (S : Setup) (K_cap cap : ℕ) (tg : Bool)
    (o1 : TyCk (embedTy RSM5)) :
    evalCompCk cap tg false
        (.cons o1 (.cons ckRecvQShp (.cons m5CkSendStShp.1 (.cons (ckQShp S) .nil))))
        (.bind (syncM5ShadowRespC K_cap .v0 (.snd .v2))
          (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0))))) =
      evalCompCk cap tg false
        (.cons o1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
        (.bind (syncM5ShadowRespC K_cap .v0 (.snd .v1))
          (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))) :=
  (congrArg (evalCompCk cap tg false
      (.cons o1 (.cons ckRecvQShp (.cons m5CkSendStShp.1 (.cons (ckQShp S) .nil)))))
    (syncM5Recv_ren K_cap)).trans
    (evalCompGen_rename _ ren2_02 (.cons o1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem ckSend_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)},
      Var Γ₁ authM5StateTy → Var Γ₂ arg →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    (hCert : AuthM5WPrfShapeShared.chkM5BaseB sa (m5BaseWrap step) = true) :
    (evalCompCk 30000 true false (.cons sa (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst x => step mst x)))).isSome = true ∧
    M5ArmStepCertCk m5CkSendStShp (S := S) sa
      (shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst x => step mst x))) := by
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons sa (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst x => step mst x))) =
      Option.map (fun (o : TyCk (embedTy RSM5)) =>
        (o.1, ((((), (LN.stBase, (LN.stBase, ((.const 32, .const 32), o.2)))), m5CkSendStShp.1.2), m5ShShp)))
        (evalCompCk cap tg false (.cons (m5StShp, sa) .nil)
          (mapComp tlAuthPrim (m5BaseWrap step))) := by
    intro cap tg
    refine (evalCompCk_shadowArmC sa m5CkSendStShp (ckQShp S) _).trans ?_
    rw [m5CkSendStShp_sh]
    dsimp only [ckSendBaseArmC]
    have hE : evalExprCk false false
        (.cons sa (.cons m5CkSendStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
        (.pair (ckAtomMstE (.fst .v1)) .v0) = some (m5StShp, sa) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5CkSendStShp_mst]
    have hB := evalCompCk_bind_ret (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5CkSendStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
      (liftM5Comp1 tlAuthPrim (m5BaseWrap step) (.pair (ckAtomMstE (.fst .v1)) .v0))
      (.pair (.fst .v0) (.pair (ckAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2)))
      _ (fun o => (o.1, (((), (LN.stBase, (LN.stBase, ((.const 32, .const 32), o.2)))), m5CkSendStShp.1.2)))
      (evalCompCk_liftM5Comp1 _ (m5BaseWrap step) _ (m5StShp, sa) hE)
      (fun o => by
        simp only [Expr.v0, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
        rw [m5CkSendStShp_c1, m5CkSendStShp_c2, m5CkSendStShp_c3, m5CkSendStShp_c4])
    exact (congrArg (Option.map (fun o => (o.1, (o.2, m5ShShp)))) hB).trans (Option.map_map _ _ _)
  obtain ⟨hT, hL⟩ := Bool.and_eq_true_iff.1 hCert
  obtain ⟨oT, hoT⟩ := isSome_of_true hT
  obtain ⟨oL, hoL, hpL⟩ := optAll_true hL
  have ⟨hsr, hsm⟩ := Bool.and_eq_true_iff.1 hpL
  have hT_eq := eqEval 30000 true; rw [hoT] at hT_eq
  have hL_eq := eqEval 932068 false; rw [hoL] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (oL.1, ((((), (LN.stBase, (LN.stBase, ((.const 32, .const 32), oL.2)))), m5CkSendStShp.1.2), m5ShShp)),
    hL_eq, hsr, m5CkSendStShp_rebuild_base hsm⟩

private theorem ckSend_sendArm_ok (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (evalCompCk 30000 true false (.cons ckSendQShp (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (ckSendArm_sendH S F opk)).isSome = true ∧
    M5ArmStepCertCk m5CkSendStShp (S := S) ckSendQShp (ckSendArm_sendH S F opk) := by
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons ckSendQShp (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (ckSendArm_sendH S F opk) =
      Option.bind
        (evalCompCk cap tg false (.cons ((m5CkSendStShp.1.1, ckSendQShp), m5ShShp) .nil)
          (mapComp tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk)))
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompCk cap tg false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil))
            (syncCkSendShadowRespC F.K_cap .v0 (.snd .v1)))) := by
    intro cap tg
    dsimp only [ckSendArm_sendH]
    refine (evalCompCk_shadowBindC ckSendQShp m5CkSendStShp (ckQShp S) _ _).trans ?_
    rw [m5CkSendStShp_sh]
    have hE : evalExprCk false false
        (.cons ckSendQShp (.cons m5CkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (.pair (.pair (.fst .v1) .v0) .v2) =
        some ((m5CkSendStShp.1.1, ckSendQShp), m5ShShp) := by
      simp only [Expr.v0, Expr.v1, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
    exact optBind_congr
      (evalCompCk_liftM5Comp1_sh (cap := cap) (tg := tg) (oneLip := false)
        (.cons ckSendQShp (.cons m5CkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (ckSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2)
        ((m5CkSendStShp.1.1, ckSendQShp), m5ShShp) hE)
      (fun o1 => congrArg (Option.map (fun (o2 : _ × _) => (o2.1, (o2.2, o1.2))))
        (evalCompCk_syncCkSend_eq S F.K_cap cap tg o1.1))
  obtain ⟨o1T, ho1T, hT2⟩ := optAll_true (cert_ckSend_send_T S F.K_on F.K_ro F.K_cap opk)
  obtain ⟨o2T, ho2T⟩ := isSome_of_true hT2
  obtain ⟨o1L, ho1L, hL2⟩ := optAll_true (cert_ckSend_send_L S F.K_on F.K_ro F.K_cap opk)
  obtain ⟨o2L, ho2L, hpL⟩ := optAll_true hL2
  simp only [Bool.and_eq_true] at hpL
  have hT_eq := eqEval 30000 true
  rw [ho1T] at hT_eq; dsimp only [Option.bind] at hT_eq; rw [ho2T] at hT_eq
  have hL_eq := eqEval 932068 false
  rw [ho1L] at hL_eq; dsimp only [Option.bind] at hL_eq; rw [ho2L] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (o2L.1, (o2L.2, o1L.2)), hL_eq,
    hpL.1.1, by rw [stepSt_prod]; exact Bool.and_eq_true_iff.2 ⟨hpL.1.2, hpL.2⟩⟩

private theorem ckSend_recvArm_ok (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (evalCompCk 30000 true false (.cons ckRecvQShp (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (ckSendArm_recvH S F opk)).isSome = true ∧
    M5ArmStepCertCk m5CkSendStShp (S := S) ckRecvQShp (ckSendArm_recvH S F opk) := by
  let post2 : Comp pqAtomicOps pqAuthPrimIface [embedTy RSM5, ckSendShadowStTy]
      (.prod authRT ckSendShadowStTy) :=
    .bind (syncM5ShadowRespC F.K_cap .v0 (.snd .v1))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v2) (.snd .v0))))
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons ckRecvQShp (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (ckSendArm_recvH S F opk) =
      Option.bind
        (evalCompCk cap tg false (.cons ((m5StShp, ckRecvQShp), m5ShShp) .nil)
          (mapComp tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk)))
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompCk cap tg false (.cons o1.1 (.cons (t := ckSendShadowStTy) m5CkSendStShp.1 .nil)) post2)) := by
    intro cap tg
    dsimp only [ckSendArm_recvH]
    refine (evalCompCk_shadowBindC ckRecvQShp m5CkSendStShp (ckQShp S) _ _).trans ?_
    rw [m5CkSendStShp_sh]
    have hE : evalExprCk false false
        (.cons ckRecvQShp (.cons m5CkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2) =
        some ((m5StShp, ckRecvQShp), m5ShShp) := by
      simp only [Expr.v0, Expr.v1, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5CkSendStShp_mst]
    exact optBind_congr
      (evalCompCk_liftM5Comp1_sh (cap := cap) (tg := tg) (oneLip := false)
        (.cons ckRecvQShp (.cons m5CkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2)
        ((m5StShp, ckRecvQShp), m5ShShp) hE)
      (fun o1 => congrArg (Option.map (fun (o2 : _ × _) => (o2.1, (o2.2, o1.2))))
        (evalCompCk_syncM5Recv_eq S F.K_cap cap tg o1.1))
  obtain ⟨o1T, ho1T, hT2⟩ := optAll_true (cert_ckSend_recv_T S F.K_on F.K_ro F.K_cap opk)
  obtain ⟨o2T, ho2T⟩ := isSome_of_true hT2
  obtain ⟨o1L, ho1L, hL2⟩ := optAll_true (cert_ckSend_recv_L S F.K_on F.K_ro F.K_cap opk)
  obtain ⟨o2L, ho2L, hpL⟩ := optAll_true hL2
  simp only [Bool.and_eq_true] at hpL
  have hT_eq := eqEval 30000 true
  rw [ho1T] at hT_eq; dsimp only [Option.bind] at hT_eq; rw [ho2T] at hT_eq
  have hL_eq := eqEval 932068 false
  rw [ho1L] at hL_eq; dsimp only [Option.bind] at hL_eq; rw [ho2L] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (o2L.1, (o2L.2, o1L.2)), hL_eq,
    hpL.1.1, by rw [stepSt_prod]; exact Bool.and_eq_true_iff.2 ⟨hpL.1.2, hpL.2⟩⟩

private theorem ckSend_arm11_ok (S : Setup) :
    (evalCompCk 30000 true false (.cons (t := .unit) () (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    M5ArmStepCertCk m5CkSendStShp (S := S) (a := .unit) ()
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1))) := by
  have hL : optAll (fun o => tyCkStepStB authRT o.1 m5RespShp && tyCkStepStB ckSendShadowStHTy o.2 m5CkSendStShp)
      (evalCompCk 932068 false false (.cons (t := .unit) () (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))) = true := by
    as_aux_lemma => kernel_rfl
  have hT : (evalCompCk 30000 true false (.cons (t := .unit) () (.cons m5CkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true := by
    as_aux_lemma => kernel_rfl
  obtain ⟨o, ho, hp⟩ := optAll_true hL
  exact ⟨hT, o, ho, (Bool.and_eq_true_iff.1 hp).1, (Bool.and_eq_true_iff.1 hp).2⟩

private theorem ckSend_handle_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (ckSendKindHandleCH S F) = true := by
  have hd1 : isDhSecretsTy (.prod (authCodec S).R ckSendShadowStHTy) = false := by
    as_aux_lemma => kernel_rfl
  have hd2 : isDhSecretsTy ckSendShadowStHTy = false := by
    as_aux_lemma => kernel_rfl
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      compNoDhB (mapComp tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) = true →
      compNoDhB (shadowArmC (sh := shA) (ckSendBaseArmC S step)) = true := fun {arg} step h => by
    have hdPair : isDhSecretsTy (.prod
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5AtomicTy
        (embedTy arg)) = false := by
      cases embedTy arg with
      | prod _ u => cases u with | prod _ _ => rfl | _ => rfl
      | _ => rfl
    have hdOut : isDhSecretsTy (.prod (authCodec S).R ckSendShadowStTy) = false := by
      as_aux_lemma => kernel_rfl
    have hdSt : isDhSecretsTy ckSendShadowStTy = false := by
      as_aux_lemma => kernel_rfl
    have hdCk : isDhSecretsTy (embedTy ckSendStTy) = false := by
      as_aux_lemma => kernel_rfl
    have hdCk1 : isDhSecretsTy (.prod (embedTy .nat) (embedTy (.prod .nat (.prod (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) authM5StateTy)))) = false := by
      as_aux_lemma => kernel_rfl
    have hdCk2 : isDhSecretsTy (.prod (embedTy .nat) (embedTy (.prod (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) authM5StateTy))) = false := by
      as_aux_lemma => kernel_rfl
    have hdCk3 : isDhSecretsTy (.prod (embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) (embedTy authM5StateTy)) = false := by
      as_aux_lemma => kernel_rfl
    simp only [shadowArmC, ckSendBaseArmC, liftM5Comp1, ckAtomMstE, ckAtomSetMstE,
      compNoDhB, exprNoDhB, compNoDhB_rename, Expr.v0, Expr.v1, Expr.v2,
      hd1, hd2, hdPair, hdOut, hdSt, hdCk, hdCk1, hdCk2, hdCk3, Bool.not_false, Bool.true_and,
      Bool.and_true]
    exact h
  have hSend : ∀ opk, compNoDhB (ckSendArm_sendH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authSendQAtomicTy, ckSendShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.fst .v1) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    have h2 := ckSend_syncSend_noDh F.K_cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy),
        authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2) rfl rfl
    dsimp only [ckSendArm_sendH]
    exact compNoDhB_shadowBindC hd1 hd2 _ _
      (compNoDhB_liftM5Comp1 tlAuthPrim _ _ he (ckSend_send_noDh S F.K_on F.K_ro opk)) h2
  have hRecv : ∀ opk, compNoDhB (ckSendArm_recvH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authRecvQAtomicTy, ckSendShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [ckSendArm_recvH]
    exact compNoDhB_shadowBindC hd1 hd2 _ _
      (compNoDhB_liftM5Comp1 tlAuthPrim _ _ he (ckSend_recv_noDh S F.K_on F.K_ro opk))
      (ckSend_syncM5_noDh F.K_cap)
  have hA11 : compNoDhB (shadowArmC (a := .unit) (σR := ckSendShadowStTy) (sh := shA)
      (I := pqAuthPrimIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) = true := by
    as_aux_lemma => kernel_rfl
  unfold ckSendKindHandleCH dispatchAuthQ
  simp only [compNoDhB, Bool.and_eq_true, and_assoc]
  exact ⟨rfl,
    hBase _ (m5Base_noDh_b1 true F.K_on),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b2 true F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b3 true F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b4 true F.K_on)),
    rfl, (compNoDhB_rename _ _).trans (hSend true),
    rfl, (compNoDhB_rename _ _).trans (hSend false),
    rfl, (compNoDhB_rename _ _).trans (hRecv true),
    rfl, (compNoDhB_rename _ _).trans (hRecv false),
    rfl, (compNoDhB_rename _ _).trans (ckSend_ro1_noDh S F),
    rfl, (compNoDhB_rename _ _).trans (ckSend_ro2_noDh S F),
    rfl, (compNoDhB_rename _ _).trans hA11,
    (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b12 true))⟩

private theorem ckSend_handle_caps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) :
    CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)) := by
  set F := AuthKindFuels.ofBudget S b
  set M0 := ckM0 b
  set H := avlHeightCap F.K_cap
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, hHM0, _, hDh, _⟩ := ckM0_bounds hs
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) →
      CompCapsOK M0 H (shadowArmC (sh := shA) (ckSendBaseArmC S step)) := fun step h => by
    simp only [shadowArmC, ckSendBaseArmC, ckAtomMstE, ckAtomSetMstE,
      CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, Expr.v0, Expr.v1, Expr.v2,
      true_and, and_true]
    exact compCapsOKGen_liftM5Comp1 tlAuthPrim _ _ (by simp [ExprCapsOK]) h
  have hSend : ∀ opk, CompCapsOK M0 H (ckSendArm_sendH S F opk) := fun opk => by
    have h1 : CompCapsOK M0 H (mapComp tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk)) :=
      compCapsOK_of_capsList h32 _ (caps_ckSend_send S F.K_on F.K_ro opk)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun _ hx => False.elim (List.not_mem_nil hx))
    have h2 : CompCapsOK M0 H (syncCkSendShadowRespC F.K_cap
        (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT ckSendStTy),
          authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) :=
      compCapsOK_of_capsList h32 _ (caps_syncCkSend F.K_cap)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact le_rfl)
    dsimp only [ckSendArm_sendH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlAuthPrim _ _
        (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1) h2
  have hRecv : ∀ opk, CompCapsOK M0 H (ckSendArm_recvH S F opk) := fun opk => by
    have h1 : CompCapsOK M0 H (mapComp tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk)) := by
      cases opk
      · exact compCapsOK_of_capsList h32 _ (caps_ckSend_recv_F S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
      · exact compCapsOK_of_capsList h32 _ (caps_ckSend_recv_T S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
    have h2 : CompCapsOK M0 H (syncM5ShadowRespC (I := pqAuthPrimIface) F.K_cap
        (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) :=
      compCapsOK_of_capsList h32 _ (caps_syncM5 F.K_cap)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact le_rfl)
    dsimp only [ckSendArm_recvH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlAuthPrim _ _
        (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1)
      ⟨h2, by simp [CompCapsOKGen, ExprCapsOK, Expr.v0, Expr.v3]⟩
  have hRo1 : CompCapsOK M0 H (shadowArmC (sh := shA) (ckSendArm_roQuery S F)) := by
    simp only [shadowArmC, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOK_of_capsList h32 _ (caps_ckSend_ro1 S F)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo2 : CompCapsOK M0 H (shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)) := by
    simp only [shadowArmC, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOK_of_capsList h32 _ (caps_ckSend_ro2 S F)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hA11 : CompCapsOK M0 H (shadowArmC (a := .unit) (σR := ckSendShadowStTy) (sh := shA)
      (I := pqAuthPrimIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) := by
    simp only [shadowArmC, aNoneAtomicE, CompCapsOK, CompCapsOKGen, ExprCapsOK,
      compCapsOKGen_rename, Expr.v1, and_true]
  unfold ckSendKindHandleCH
  exact compCapsOKGen_dispatchAuthQ_iff.mpr
    ⟨hBase _ (m5Base_caps_b1 true h32 hKon), hBase _ (m5Base_caps_b2 true h32 hKon),
     hBase _ (m5Base_caps_b3 true h32 hKon), hBase _ (m5Base_caps_b4 true h32 hKon),
     hSend true, hSend false, hRecv true, hRecv false,
     hRo1, hRo2, hA11, hBase _ (m5Base_caps_b12 true h32)⟩

/-! ## §4. Exported `init_ok`, `handle_ok`, and `finish_ok` for `M5CkArmPack` (`ckSend`) -/

private theorem canonM5CkSendR_handle (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkSendR S b w hw).handle =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonAuthPrimC tightWidths (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem canonM5CkSendR_finish (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkSendR S b w hw).finish =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonAuthPrimC tightWidths (ckSendKindFinishCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem ckSend_init_noQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    noQueriesB (reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (clampPhase1 (prfCkSend1KeyKindProgH S b).init))) = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, shadowInitC, ckSendKindInitC,
    ckSendInitDslK, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    clampPhase1, needsClamp, Bool.or_self, ite_true,
    mapComp, compRename, canonAuthPrimC, mapQueryComp, reSampC, noQueriesB]
  rfl

theorem m5CkSend_init_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 := pos64 hsU.1.1
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkSendR S b w hw0).init (.cons x .nil) ∧
    (∀ (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop),
      compQFit A Q (canonM5CkSendR S b w hw0).init (.cons x .nil)) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0)
        (wireEval (canonM5CkSendR S b w hw0).init (.cons x .nil)),
      M5CkSendReach S b n 0 v.2) := by
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hQle : min b.q_total S.N_send_tot ≤ ckM0 b := by
    have h1 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
    have h2 : 8 * b.q_total + 4096 ≤ ckM0 b := Nat.le_max_right _ _
    omega
  have hCapsRaw : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (prfCkSend1KeyKindProgH S b).init :=
    compCapsOK_of_capsList h32 _ (caps_ckSend_initH S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  have hCapsClamp : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (clampPhase1 (prfCkSend1KeyKindProgH S b).init) :=
    compCapsOK_of_capsList h32 _ (caps_ckSend_initH_clamp S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  obtain ⟨oRaw, hoRaw, hleRaw⟩ := optAll_true (cert_ckSend_init_raw S b)
  exact m5Ck_init_ok_of_certs hsU (prfCkSend1KeyKindProgH S b) m5CkSendStShp
    (ckSendH_inRange S b) (ckSend_init_noQ S b w (pos64 hsU.1.1))
    hCapsRaw hCapsClamp ⟨oRaw, hoRaw, hleRaw⟩ (cert_ckSend_init_clamp S b) x hx

set_option linter.style.haveILetI false in
theorem m5CkSend_handle_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {s : ckSendShadowStHTy.denote} (hR : M5CkSendReach S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [ckSendShadowStHTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkSendR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval (canonM5CkSendR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ M5CkSendReach S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5CkSendR S b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonM5CkSendR S b w hw0).handle ρ := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ
  rw [canonM5CkSendR_handle]
  set F := AuthKindFuels.ofBudget S b
  have ⟨t1, c1⟩ := ckSend_baseArm_ok S (arg := .nat) LN.lit0 (m5InitPrin1KeyB true F.K_on) (m5Base_cert_b1 true F.K_on)
  have ⟨t2, c2⟩ := ckSend_baseArm_ok S (arg := .nat) LN.lit0 (m5CorruptB true F.K_on) (m5Base_cert_b2 true F.K_on)
  have ⟨t3, c3⟩ := ckSend_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (m5GenSpkB true F.K_on) (m5Base_cert_b3 true F.K_on)
  have ⟨t4, c4⟩ := ckSend_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (m5GenOpkB true F.K_on) (m5Base_cert_b4 true F.K_on)
  have ⟨t5, c5⟩ := ckSend_sendArm_ok S F true
  have ⟨t6, c6⟩ := ckSend_sendArm_ok S F false
  have ⟨t7, c7⟩ := ckSend_recvArm_ok S F true
  have ⟨t8, c8⟩ := ckSend_recvArm_ok S F false
  have t9 := cert_ckSend_ro1_T S F
  obtain ⟨o9, ho9, hp9⟩ := optAll_true (cert_ckSend_ro1_L S F)
  simp only [Bool.and_eq_true] at hp9
  have c9 : M5ArmStepCertCk m5CkSendStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1
      (shadowArmC (ckSendArm_roQuery S F)) := ⟨o9, ho9, hp9.1.2, hp9.2⟩
  have t10 := cert_ckSend_ro2_T S F
  obtain ⟨o10, ho10, hp10⟩ := optAll_true (cert_ckSend_ro2_L S F)
  simp only [Bool.and_eq_true] at hp10
  have c10 : M5ArmStepCertCk m5CkSendStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1
      (shadowArmC (ckSendArm_roRootQuery S F)) := ⟨o10, ho10, hp10.1.2, hp10.2⟩
  have ⟨t11, c11⟩ := ckSend_arm11_ok S
  have ⟨t12, c12⟩ := ckSend_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (m5RegisterB true) (m5Base_cert_b12 true)
  have hCaps := ckSend_handle_caps hsU
  have hLoose : (evalCompCk 932068 false false
      (.cons m5CkSendStShp (.cons (ckQShp S) .nil)) (ckSendKindHandleCH S F)).isSome = true := by
    dsimp only [ckSendKindHandleCH]
    exact evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
      (isSome_of_stepCertCk c1) (isSome_of_stepCertCk c2)
      (isSome_of_stepCertCk c3) (isSome_of_stepCertCk c4)
      (isSome_of_stepCertCk c5) (isSome_of_stepCertCk c6)
      (isSome_of_stepCertCk c7) (isSome_of_stepCertCk c8)
      (isSome_of_stepCertCk c9) (isSome_of_stepCertCk c10)
      (isSome_of_stepCertCk c11) (isSome_of_stepCertCk c12)
  have hTight : (evalCompCk 30000 true false
      (.cons m5CkSendStShp (.cons (ckQShp S) .nil)) (ckSendKindHandleCH S F)).isSome = true := by
    dsimp only [ckSendKindHandleCH]
    exact evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
      t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  exact m5Ck_handle_ok_of_certs hsU hc m5CkSendStShp m5CkSendStShp_norm m5CkSendStShp_capOk
    m5CkSendSt_noDh (ckSendKindHandleCH S F) (ckSendH_inRange S b).handle
    (ckSend_handle_noDh S F) hCaps hLoose hTight hR t ht
    (by
      dsimp only [ckSendKindHandleCH]
      exact m5Ck_stepOut_of_dispatch hsU hc m5CkSendStShp m5CkSendStShp_norm m5CkSendStShp_capOk
        _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        ⟨o9, ho9, hp9.1.1⟩ ⟨o10, ho10, hp10.1.1⟩ hCaps t)

set_option linter.style.haveILetI false in
theorem m5CkSend_finish_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) {s : ckSendShadowStHTy.denote}
    (hR : M5CkSendReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [ckSendShadowStHTy, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonM5CkSendR S b w hw0).finish ρ ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5CkSendR S b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonM5CkSendR S b w hw0).finish ρ := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ
  rw [canonM5CkSendR_finish]
  set F := AuthKindFuels.ofBudget S b
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, _, _, _, _, hDh, h4Dh⟩ := ckM0_bounds hs
  have hCaps : CompCapsOK (ckM0 b) (avlHeightCap F.K_cap) (ckSendKindFinishCH S F) :=
    compCapsOK_of_capsList h32 _ (caps_ckSend_finishH S F)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun _ hx => False.elim (List.not_mem_nil hx))
  have eqFin : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons m5CkSendStShp (.cons (t := .bool) () .nil))
        (ckSendKindFinishCH S F) =
      evalCompCk cap tg false (.cons (m5StShp, ((), ())) .nil)
        (mapComp tlAuthPrim (finalizeAuthM5ClosedKC true S F.K_on)) := by
    intro cap tg
    dsimp only [ckSendKindFinishCH, evalCompCk]
    refine (evalCompGen_shadowFstC m5CkSendStShp (b := .bool) () (ckSendKindFinishC S F)).trans ?_
    dsimp only [ckSendKindFinishC]
    have hE : evalExprCk false false (.cons m5CkSendStShp.1 (.cons (t := .bool) () .nil))
        (.pair (ckAtomMstE (.fst .v0)) (.pair (.fst (.fst .v0)) .v1)) =
        some (m5StShp, ((), ())) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5CkSendStShp_mst, m5CkSendStShp_c1]
    exact evalCompCk_liftM5Comp1 (.cons m5CkSendStShp.1 (.cons (t := .bool) () .nil))
      (finalizeAuthM5ClosedKC true S F.K_on) _ (m5StShp, ((), ())) hE
  exact m5Ck_finish_ok_of_certs hsU m5CkSendStShp m5CkSendStShp_capOk
    (ckSendKindFinishCH S F) (ckSendH_inRange S b).finish hCaps
    (by rw [eqFin 932068 false]; exact finalizeM5T_loose_ok S F.K_on)
    (by rw [eqFin 30000 true]; exact finalizeM5T_tight_ok S F.K_on) hR bv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkSendShape
