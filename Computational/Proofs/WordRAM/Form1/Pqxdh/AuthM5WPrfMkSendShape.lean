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
# Reflective Shape, `CompCapsOKMk`, `NoDh`, & Phase Closers for `Auth.mkSend` (`AuthM5WPrfMkSendShape`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `m5MkSend_init_ok`, `m5MkSend_handle_ok`, and `m5MkSend_finish_ok` for `M5MkArmPack`,
reusing all 5 base arms and `finalizeM5T_*` from `AuthM5WPrfShapeShared` across `liftPrimComp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkSendShape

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
  authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB
  m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (mkAtomMstE
  mkAtomSetMstE mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC mkSendInitDslK
  mkSendKindFinishC mkSendKindInitC mkSendShadowStTy mkSendStTy syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (mkSendArm_recvH
  mkSendArm_sendH mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC
  mkSendLegSendHC mkSendShadowStHTy prfMkSend1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5MkSendR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (mkSendH_inRange)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB compNoDhB_rename exprNoDhB
  isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuMkShortDom EnvCkShp LN TyCk
  UnboundedAuthSide.toParam mkM0 mkM0_bounds tyCkLeB tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOKGen CompCapsOKMk ExprCapsOK
  compCapsListMk compCapsOKMk_of_capsList evalCompGen evalCompMk evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckRecvQShp ckSendQShp optAll
  ren2_02)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (ckRespRoBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (noQueriesB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5ArmStepCertMk M5MkSendReach
  compCapsOKGen_dispatchAuthQ_iff evalCompGen_dispatchAuthQ_isSome ge6_of_ge64 m5MkSendStShp
  m5MkSendStShp_capOk m5MkSendStShp_norm m5MkSendSt_noDh m5Mk_finish_ok_of_certs
  m5Mk_handle_ok_of_certs m5Mk_init_ok_of_certs m5Mk_stepOut_of_dispatch m5RespShp m5ShShp m5StShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared (compCapsOKGen_liftM5Comp1
  compCapsOKGen_shadowBindC compCapsOKMk_mapComp_liftPrim compNoDhB_liftM5Comp1
  compNoDhB_mapComp_liftPrim compNoDhB_shadowBindC dhCap evalCompGen_shadowFstC
  evalCompMk_bind_ret evalCompMk_liftM5Comp1 evalCompMk_liftM5Comp1_sh evalCompMk_mapComp_liftPrim
  evalCompMk_shadowArmC evalCompMk_shadowBindC finalizeM5T_loose_ok finalizeM5T_tight_ok
  isSome_of_stepCertMk isSome_of_true m5BaseWrap m5Base_caps_b1 m5Base_caps_b12 m5Base_caps_b2
  m5Base_caps_b3 m5Base_caps_b4 m5Base_cert_b1 m5Base_cert_b12 m5Base_cert_b2 m5Base_cert_b3
  m5Base_cert_b4 m5Base_noDh_b1 m5Base_noDh_b12 m5Base_noDh_b2 m5Base_noDh_b3 m5Base_noDh_b4
  optAll_true optBind_congr stepSt_prod)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide pqChalAnsBudget)

/-! ## §1. `mkSend` Leaf `kernel_rfl` Reflective Certs -/

private def chkMkSendPostT (K_cap : ℕ)
    (cT : Option ((TyCk authRT × TyCk (embedTy mkSendStTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompMk 30000 true false (.cons o1.1 (.cons (t := mkSendShadowStTy) m5MkSendStShp.1 .nil))
      (syncMkSendShadowRespC K_cap .v0 (.snd .v1))).isSome) cT

private def chkMkSendPostL (K_cap : ℕ)
    (cL : Option ((TyCk authRT × TyCk (embedTy mkSendStTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 m5RespShp &&
      tyCkStepStB mkSendShadowStTy o2.2 m5MkSendStShp.1 &&
      tyCkStepStB shA o1.2 m5ShShp)
    (evalCompMk 932068 false false (.cons o1.1 (.cons (t := mkSendShadowStTy) m5MkSendStShp.1 .nil))
      (syncMkSendShadowRespC K_cap .v0 (.snd .v1)))) cL

private theorem cert_mkSend_send_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkMkSendPostT K_cap
      (evalCompMk 30000 true false (.cons ((m5MkSendStShp.1.1, ckSendQShp), m5ShShp) .nil)
        (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkSend_send_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkMkSendPostL K_cap
      (evalCompMk 932068 false false (.cons ((m5MkSendStShp.1.1, ckSendQShp), m5ShShp) .nil)
        (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkSend_recv_T (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkMkSendPostT K_cap
      (evalCompMk 30000 true false (.cons ((m5MkSendStShp.1.1, ckRecvQShp), m5ShShp) .nil)
        (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkSend_recv_L (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    chkMkSendPostL K_cap
      (evalCompMk 932068 false false (.cons ((m5MkSendStShp.1.1, ckRecvQShp), m5ShShp) .nil)
        (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem cert_mkSend_ro1_T (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 30000 true false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (mkSendArm_roQuery S F))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkSend_ro1_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB mkSendShadowStHTy o.2 m5MkSendStShp)
      (evalCompMk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (mkSendArm_roQuery S F))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkSend_ro2_T (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F))).isSome = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkSend_ro2_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 ckRespRoBound &&
      tyCkStepStB authRT o.1 m5RespShp &&
      tyCkStepStB mkSendShadowStHTy o.2 m5MkSendStShp)
      (evalCompMk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F))) = true := by
  as_aux_lemma => kernel_rfl

private theorem cert_mkSend_init (S : Setup) (b : QueryBudget) :
    optAll (fun o => tyCkLeB mkSendShadowStHTy o.2 m5MkSendStShp)
      (evalCompMk 932068 false false (.cons (t := .unit) () .nil) (mkSendKindInitCH S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkSend_send_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem mkSend_recv_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem mkSend_ro1_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (shadowArmC (sh := shA) (mkSendArm_roQuery S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkSend_ro2_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem mkSend_sync_noDh (cap : ℕ) (a : Ty pqAtomicSig) :
    compNoDhB (syncMkSendShadowRespC cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
        a, mkSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) = true := by
  have h2 : compNoDhB (syncMkSendShadowRespC cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
        mkSendShadowStTy]) .v0 (.snd .v1)) = true := by
    as_aux_lemma => kernel_rfl
  have hRen : syncMkSendShadowRespC cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
        a, mkSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2) =
      compRename ren2_02 (syncMkSendShadowRespC cap .v0 (.snd .v1)) := rfl
  rw [hRen, compNoDhB_rename]; exact h2

private theorem caps_mkSend_initH (S : Setup) (b : QueryBudget) :
    compCapsListMk (mkSendKindInitCH S b) = some ([min b.q_total S.N_send_tot], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkSend_send (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compCapsListMk (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk)) =
      some ([K_on, K_on, dhCap S K_on, dhCap S K_on, K_on, dhCap S K_on, K_on, dhCap S K_on,
        K_on, dhCap S K_on, dhCap S K_on, K_on, K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro], []) := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem caps_mkSend_recv_T (S : Setup) (K_on K_ro : ℕ) :
    compCapsListMk (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro true)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_on, K_on, K_on, K_ro, K_ro, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkSend_recv_F (S : Setup) (K_on K_ro : ℕ) :
    compCapsListMk (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro false)) =
      some ([K_on, dhCap S K_on, K_on, K_on, K_on, K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro, K_on, K_on, K_on, K_ro, K_ro, K_on, K_on,
        dhCap S K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkSend_finishH (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mkSendKindFinishCH S F) =
      some ([dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        4 * dhCap S F.K_on, 4 * dhCap S F.K_on, 4 * dhCap S F.K_on, 4 * dhCap S F.K_on,
        4 * dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on], []) := by
  as_aux_lemma => kernel_rfl

private theorem caps_syncMkSend (cap : ℕ) :
    compCapsListMk (syncMkSendShadowRespC cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
        mkSendShadowStTy]) .v0 (.snd .v1)) =
      some ([1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap],
        [avlHeightCap cap, avlHeightCap cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkSend_ro1 (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mkSendArm_roQuery S F) =
      some ([avlHeightCap F.K_cap, avlHeightCap F.K_cap], [avlHeightCap F.K_cap]) := by
  as_aux_lemma => kernel_rfl

private theorem caps_mkSend_ro2 (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mkSendArm_roRootQuery S F) =
      some ([avlHeightCap F.K_cap, avlHeightCap F.K_cap], [avlHeightCap F.K_cap]) := by
  as_aux_lemma => kernel_rfl

/-! ## §2. `mkSend` Arm Assembly -/

private theorem m5MkSendStShp_hdr_step :
    (tyCkStepStB .unit () m5MkSendStShp.1.1.1 &&
     tyCkStepStB .nat LN.stBase m5MkSendStShp.1.1.2.1 &&
     tyCkStepStB .nat LN.stBase m5MkSendStShp.1.1.2.2.1 &&
     tyCkStepStB (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
       m5MkSendStShp.1.1.2.2.2.1 m5MkSendStShp.1.1.2.2.2.1 &&
     tyCkStepStB roBothAvlTy m5MkSendStShp.1.2 m5MkSendStShp.1.2 &&
     tyCkStepStB shA m5ShShp m5ShShp) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5MkSendStShp_rebuild_base {sm : TyCk (embedTy authM5StateTy)}
    (hsm : tyCkStepStB (embedTy authM5StateTy) sm m5StShp = true) :
    tyCkStepStB mkSendShadowStHTy
      ((((), (LN.stBase, (LN.stBase, (m5MkSendStShp.1.1.2.2.2.1, sm)))), m5MkSendStShp.1.2), m5ShShp)
      m5MkSendStShp = true := by
  have h := m5MkSendStShp_hdr_step
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  change (((tyCkStepStB .unit () m5MkSendStShp.1.1.1 &&
    (tyCkStepStB .nat LN.stBase m5MkSendStShp.1.1.2.1 &&
     (tyCkStepStB .nat LN.stBase m5MkSendStShp.1.1.2.2.1 &&
      (tyCkStepStB (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
          m5MkSendStShp.1.1.2.2.2.1 m5MkSendStShp.1.1.2.2.2.1 &&
       tyCkStepStB (embedTy authM5StateTy) sm m5StShp)))) &&
    tyCkStepStB roBothAvlTy m5MkSendStShp.1.2 m5MkSendStShp.1.2) &&
    tyCkStepStB shA m5ShShp m5ShShp) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h1, h2, h3, h4, hsm⟩, h5⟩, h6⟩

private theorem m5MkSendStShp_c1 : m5MkSendStShp.1.1.1 = () := rfl
private theorem m5MkSendStShp_c2 : m5MkSendStShp.1.1.2.1 = LN.stBase := rfl
private theorem m5MkSendStShp_c3 : m5MkSendStShp.1.1.2.2.1 = LN.stBase := rfl
private theorem m5MkSendStShp_mst : m5MkSendStShp.1.1.2.2.2.2 = m5StShp := rfl
private theorem m5MkSendStShp_sh : m5MkSendStShp.2 = m5ShShp := rfl

private theorem syncMkSend_ren (K_cap : ℕ) (a : Ty pqAtomicSig) :
    syncMkSendShadowRespC K_cap
      (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
        a, mkSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2) =
    compRename ren2_02
      (syncMkSendShadowRespC K_cap
        (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
          mkSendShadowStTy]) .v0 (.snd .v1)) := by
  as_aux_lemma => kernel_rfl

private theorem evalCompMk_syncMkSend_eq (S : Setup) (K_cap cap : ℕ) (tg : Bool)
    (a : Ty pqAtomicSig) (sa : TyCk a)
    (o1 : TyCk (embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy))) :
    evalCompMk cap tg false
        (.cons o1 (.cons sa (.cons m5MkSendStShp.1 (.cons (ckQShp S) .nil))))
        (syncMkSendShadowRespC K_cap .v0 (.snd .v2)) =
      evalCompMk cap tg false
        (.cons o1 (.cons (t := mkSendShadowStTy) m5MkSendStShp.1 .nil))
        (syncMkSendShadowRespC K_cap .v0 (.snd .v1)) :=
  (congrArg (evalCompMk cap tg false
      (.cons o1 (.cons sa (.cons m5MkSendStShp.1 (.cons (ckQShp S) .nil)))))
    (syncMkSend_ren K_cap a)).trans
    (evalCompGen_rename _ ren2_02 (.cons o1 (.cons (t := mkSendShadowStTy) m5MkSendStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem mkSend_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)},
      Var Γ₁ authM5StateTy → Var Γ₂ arg →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] →
      Comp pqxdhOps pqPrimIface Δ RSM5)
    (hCert : AuthM5WPrfShapeShared.chkM5BaseB sa (m5BaseWrap step) = true) :
    (evalCompMk 30000 true false (.cons sa (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (mkSendBaseArmC S (fun mst x => step mst x)))).isSome = true ∧
    M5ArmStepCertMk m5MkSendStShp (S := S) sa
      (shadowArmC (sh := shA) (mkSendBaseArmC S (fun mst x => step mst x))) := by
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (mkSendBaseArmC S (fun mst x => step mst x))) =
      Option.map (fun (o : TyCk (embedTy RSM5)) =>
        (o.1, ((((), (LN.stBase, (LN.stBase, (m5MkSendStShp.1.1.2.2.2.1, o.2)))), m5MkSendStShp.1.2), m5ShShp)))
        (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2.evalCompCk cap tg false (.cons (m5StShp, sa) .nil)
          (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (m5BaseWrap step))) := by
    intro cap tg
    refine (evalCompMk_shadowArmC sa m5MkSendStShp (ckQShp S) _).trans ?_
    rw [m5MkSendStShp_sh]
    dsimp only [mkSendBaseArmC, liftM5PrimChal1]
    have hE : evalExprCk false false
        (.cons sa (.cons m5MkSendStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
        (.pair (mkAtomMstE (.fst .v1)) .v0) = some (m5StShp, sa) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5MkSendStShp_mst]
    have hL := (evalCompMk_liftM5Comp1 (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5MkSendStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5BaseWrap step))
      (.pair (mkAtomMstE (.fst .v1)) .v0) (m5StShp, sa) hE).trans
      (evalCompMk_mapComp_liftPrim (m5BaseWrap step) cap tg false (.cons (m5StShp, sa) .nil))
    have hB := evalCompMk_bind_ret (cap := cap) (tg := tg) (oneLip := false)
      (.cons sa (.cons m5MkSendStShp.1 (.cons (t := (authCodec S).Q) (ckQShp S) .nil)))
      (liftM5Comp1 tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (m5BaseWrap step))
        (.pair (mkAtomMstE (.fst .v1)) .v0))
      (.pair (.fst .v0) (.pair (mkAtomSetMstE (.fst .v2) (.snd .v0)) (.snd .v2)))
      _ (fun o => (o.1, (((), (LN.stBase, (LN.stBase, (m5MkSendStShp.1.1.2.2.2.1, o.2)))), m5MkSendStShp.1.2))) hL
      (fun o => by
        simp only [Expr.v0, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
        rw [m5MkSendStShp_c1, m5MkSendStShp_c2, m5MkSendStShp_c3])
    exact (congrArg (Option.map (fun o => (o.1, (o.2, m5ShShp)))) hB).trans (Option.map_map _ _ _)
  obtain ⟨hT, hL⟩ := Bool.and_eq_true_iff.1 hCert
  obtain ⟨oT, hoT⟩ := isSome_of_true hT
  obtain ⟨oL, hoL, hpL⟩ := optAll_true hL
  have ⟨hsr, hsm⟩ := Bool.and_eq_true_iff.1 hpL
  have hT_eq := eqEval 30000 true; rw [hoT] at hT_eq
  have hL_eq := eqEval 932068 false; rw [hoL] at hL_eq
  refine ⟨by rw [hT_eq]; rfl,
    (oL.1, ((((), (LN.stBase, (LN.stBase, (m5MkSendStShp.1.1.2.2.2.1, oL.2)))), m5MkSendStShp.1.2), m5ShShp)),
    hL_eq, hsr, m5MkSendStShp_rebuild_base hsm⟩

private theorem mkSend_onlineArm_ok (S : Setup) (F : AuthKindFuels) {a : Ty pqSig} (sa : TyCk (embedTy a))
    (cLeg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod mkSendStTy a) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (hT : chkMkSendPostT F.K_cap
      (evalCompMk 30000 true false (.cons ((m5MkSendStShp.1.1, sa), m5ShShp) .nil)
        (mapComp tlPrfMk cLeg)) = true)
    (hL : chkMkSendPostL F.K_cap
      (evalCompMk 932068 false false (.cons ((m5MkSendStShp.1.1, sa), m5ShShp) .nil)
        (mapComp tlPrfMk cLeg)) = true) :
    let arm : Comp pqAtomicOps pqPrfMkIface [embedTy a, mkSendShadowStHTy, authQueryAtomicTy]
        (.prod (authCodec S).R mkSendShadowStHTy) :=
      shadowBindC
        (liftM5Comp1 tlPrfMk cLeg (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))
    (evalCompMk 30000 true false (.cons sa (.cons m5MkSendStShp (.cons (ckQShp S) .nil))) arm).isSome = true ∧
    M5ArmStepCertMk m5MkSendStShp (S := S) sa arm := by
  intro arm
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons m5MkSendStShp (.cons (ckQShp S) .nil))) arm =
      Option.bind
        (evalCompMk cap tg false (.cons ((m5MkSendStShp.1.1, sa), m5ShShp) .nil)
          (mapComp tlPrfMk cLeg))
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompMk cap tg false (.cons o1.1 (.cons (t := mkSendShadowStTy) m5MkSendStShp.1 .nil))
            (syncMkSendShadowRespC F.K_cap .v0 (.snd .v1)))) := by
    intro cap tg
    dsimp only [arm]
    refine (evalCompMk_shadowBindC sa m5MkSendStShp (ckQShp S) _ _).trans ?_
    rw [m5MkSendStShp_sh]
    have hE : evalExprCk false false
        (.cons sa (.cons m5MkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        (.pair (.pair (.fst .v1) .v0) .v2) =
        some ((m5MkSendStShp.1.1, sa), m5ShShp) := by
      simp only [Expr.v0, Expr.v1, Expr.v2, evalExprCk, EnvCkShp.get, Option.map]
    exact optBind_congr
      (evalCompMk_liftM5Comp1_sh (cap := cap) (tg := tg) (oneLip := false)
        (.cons sa (.cons m5MkSendStShp.1 (.cons m5ShShp (.cons (ckQShp S) .nil))))
        cLeg (.pair (.pair (.fst .v1) .v0) .v2) ((m5MkSendStShp.1.1, sa), m5ShShp) hE)
      (fun o1 => congrArg (Option.map (fun (o2 : _ × _) => (o2.1, (o2.2, o1.2))))
        (evalCompMk_syncMkSend_eq S F.K_cap cap tg (embedTy a) sa o1.1))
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

private theorem mkSend_arm11_ok (S : Setup) :
    (evalCompMk 30000 true false (.cons (t := .unit) () (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    M5ArmStepCertMk m5MkSendStShp (S := S) (a := .unit) ()
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1))) := by
  have hL : optAll (fun o => tyCkStepStB authRT o.1 m5RespShp && tyCkStepStB mkSendShadowStHTy o.2 m5MkSendStShp)
      (evalCompMk 932068 false false (.cons (t := .unit) () (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))) = true := by
    as_aux_lemma => kernel_rfl
  have hT : (evalCompMk 30000 true false (.cons (t := .unit) () (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1)))).isSome = true := by
    as_aux_lemma => kernel_rfl
  obtain ⟨o, ho, hp⟩ := optAll_true hL
  exact ⟨hT, o, ho, (Bool.and_eq_true_iff.1 hp).1, (Bool.and_eq_true_iff.1 hp).2⟩

private theorem mkSend_handle_noDh (S : Setup) (F : AuthKindFuels) :
    compNoDhB (mkSendKindHandleCH S F) = true := by
  have hd1 : isDhSecretsTy (.prod (authCodec S).R mkSendShadowStHTy) = false := by
    as_aux_lemma => kernel_rfl
  have hd2 : isDhSecretsTy mkSendShadowStHTy = false := by
    as_aux_lemma => kernel_rfl
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
        [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      compNoDhB (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (m5BaseWrap (fun mst x => step mst x))) = true →
      compNoDhB (shadowArmC (sh := shA) (mkSendBaseArmC S step)) = true := fun {arg} step h => by
    have hL := (compNoDhB_mapComp_liftPrim (m5BaseWrap (fun mst x => step mst x))).trans h
    have hdPair : isDhSecretsTy (.prod
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5AtomicTy
        (embedTy arg)) = false := by
      cases embedTy arg with
      | prod _ u => cases u with | prod _ _ => rfl | _ => rfl
      | _ => rfl
    have hdOut : isDhSecretsTy (.prod (authCodec S).R mkSendShadowStTy) = false := by
      as_aux_lemma => kernel_rfl
    have hdSt : isDhSecretsTy mkSendShadowStTy = false := by
      as_aux_lemma => kernel_rfl
    have hdMk : isDhSecretsTy (embedTy mkSendStTy) = false := by
      as_aux_lemma => kernel_rfl
    have hdMk1 : isDhSecretsTy (.prod (embedTy .nat) (embedTy (.prod .nat (.prod
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy
        authM5StateTy)))) = false := by as_aux_lemma => kernel_rfl
    have hdMk2 : isDhSecretsTy (.prod (embedTy .nat) (embedTy (.prod
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy
        authM5StateTy))) = false := by as_aux_lemma => kernel_rfl
    have hdMk3 : isDhSecretsTy (.prod (embedTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
        (embedTy authM5StateTy)) = false := by as_aux_lemma => kernel_rfl
    simp only [shadowArmC, mkSendBaseArmC, liftM5PrimChal1, liftM5Comp1, mkAtomMstE, mkAtomSetMstE,
      compNoDhB, exprNoDhB, compNoDhB_rename, Expr.v0, Expr.v1, Expr.v2,
      hd1, hd2, hdPair, hdOut, hdSt, hdMk, hdMk1, hdMk2, hdMk3, Bool.not_false, Bool.true_and,
      Bool.and_true]
    exact (compNoDhB_rename _ _).trans hL
  have hSend : ∀ opk, compNoDhB (mkSendArm_sendH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authSendQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.fst .v1) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [mkSendArm_sendH]
    exact compNoDhB_shadowBindC hd1 hd2 _ _
      (compNoDhB_liftM5Comp1 tlPrfMk _ _ he (mkSend_send_noDh S F.K_on F.K_ro opk))
      (mkSend_sync_noDh F.K_cap authSendQAtomicTy)
  have hRecv : ∀ opk, compNoDhB (mkSendArm_recvH S F opk) = true := fun opk => by
    have he : exprNoDhB
        (Γ := [authRecvQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy])
        (.pair (.pair (.fst .v1) .v0) .v2) = true := by
      as_aux_lemma => kernel_rfl
    dsimp only [mkSendArm_recvH]
    exact compNoDhB_shadowBindC hd1 hd2 _ _
      (compNoDhB_liftM5Comp1 tlPrfMk _ _ he (mkSend_recv_noDh S F.K_on F.K_ro opk))
      (mkSend_sync_noDh F.K_cap authRecvQAtomicTy)
  have hA11 : compNoDhB (shadowArmC (a := .unit) (σR := mkSendShadowStTy) (sh := shA)
      (I := pqPrfMkIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) = true := by
    as_aux_lemma => kernel_rfl
  unfold mkSendKindHandleCH dispatchAuthQ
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
    rfl, (compNoDhB_rename _ _).trans (mkSend_ro1_noDh S F),
    rfl, (compNoDhB_rename _ _).trans (mkSend_ro2_noDh S F),
    rfl, (compNoDhB_rename _ _).trans hA11,
    (compNoDhB_rename _ _).trans (hBase _ (m5Base_noDh_b12 true))⟩

private theorem mkSend_handle_caps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) :
    CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)) := by
  set F := AuthKindFuels.ofBudget S b
  set M0 := mkM0 b
  set H := avlHeightCap F.K_cap
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, hHM0, _, _, hDh, _⟩ := mkM0_bounds hs
  have hSync : ∀ (a : Ty pqAtomicSig), CompCapsOKMk M0 H
      (syncMkSendShadowRespC F.K_cap
        (Γ := [embedTy (.prod _root_.SignalPqxdh.LegacyCosted.authRT mkSendStTy),
          a, mkSendShadowStTy, authQueryAtomicTy]) .v0 (.snd .v2)) := fun a => by
    rw [syncMkSend_ren F.K_cap a, CompCapsOKMk, compCapsOKGen_rename]
    exact compCapsOKMk_of_capsList h32 _ (caps_syncMkSend F.K_cap)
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
      CompCapsOKMk M0 H (shadowArmC (sh := shA) (mkSendBaseArmC S step)) := fun step h => by
    simp only [shadowArmC, mkSendBaseArmC, liftM5PrimChal1, mkAtomMstE, mkAtomSetMstE,
      CompCapsOKMk, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, Expr.v0, Expr.v1, Expr.v2,
      true_and, and_true]
    exact compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK])
      ((compCapsOKMk_mapComp_liftPrim (m5BaseWrap (fun mst x => step mst x))).2 h)
  have hSend : ∀ opk, CompCapsOKMk M0 H (mkSendArm_sendH S F opk) := fun opk => by
    have h1 : CompCapsOKMk M0 H (mapComp tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk)) :=
      compCapsOKMk_of_capsList h32 _ (caps_mkSend_send S F.K_on F.K_ro opk)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun _ hx => False.elim (List.not_mem_nil hx))
    dsimp only [mkSendArm_sendH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1)
      (hSync authSendQAtomicTy)
  have hRecv : ∀ opk, CompCapsOKMk M0 H (mkSendArm_recvH S F opk) := fun opk => by
    have h1 : CompCapsOKMk M0 H (mapComp tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk)) := by
      cases opk
      · exact compCapsOKMk_of_capsList h32 _ (caps_mkSend_recv_F S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
      · exact compCapsOKMk_of_capsList h32 _ (caps_mkSend_recv_T S F.K_on F.K_ro)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun _ hx => False.elim (List.not_mem_nil hx))
    dsimp only [mkSendArm_recvH]
    exact compCapsOKGen_shadowBindC _ _
      (compCapsOKGen_liftM5Comp1 tlPrfMk _ _ (by simp [ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]) h1)
      (hSync authRecvQAtomicTy)
  have hRo1 : CompCapsOKMk M0 H (shadowArmC (sh := shA) (mkSendArm_roQuery S F)) := by
    simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOKMk_of_capsList h32 _ (caps_mkSend_ro1 S F)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo2 : CompCapsOKMk M0 H (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F)) := by
    simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename,
      true_and, and_true]
    exact compCapsOKMk_of_capsList h32 _ (caps_mkSend_ro2 S F)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hA11 : CompCapsOKMk M0 H (shadowArmC (a := .unit) (σR := mkSendShadowStTy) (sh := shA)
      (I := pqPrfMkIface) (Γ := [authQueryAtomicTy]) (.ret (.pair aNoneAtomicE .v1))) := by
    simp only [shadowArmC, aNoneAtomicE, CompCapsOKMk, CompCapsOKGen, ExprCapsOK,
      compCapsOKGen_rename, Expr.v1, and_true]
  unfold mkSendKindHandleCH
  exact compCapsOKGen_dispatchAuthQ_iff.mpr
    ⟨hBase _ (m5Base_caps_b1 true h32 hKon), hBase _ (m5Base_caps_b2 true h32 hKon),
     hBase _ (m5Base_caps_b3 true h32 hKon), hBase _ (m5Base_caps_b4 true h32 hKon),
     hSend true, hSend false, hRecv true, hRecv false,
     hRo1, hRo2, hA11, hBase _ (m5Base_caps_b12 true h32)⟩

/-! ## §3. Exported `init_ok`, `handle_ok`, and `finish_ok` for `M5MkArmPack` (`mkSend`) -/

private theorem canonM5MkSendR_handle (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkSendR S b w hw).handle =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonPrfMkC tightWidths (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem canonM5MkSendR_finish (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkSendR S b w hw).finish =
      reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
        (canonPrfMkC tightWidths (mkSendKindFinishCH S (AuthKindFuels.ofBudget S b))) := rfl

private theorem mkSend_init_noQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    noQueriesB (reSampC (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw)
      (canonPrfMkC tightWidths (prfMkSend1KeyKindProgH S b).init)) = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, shadowInitC, mkSendKindInitC,
    mkSendInitDslK, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
    mapComp, canonPrfMkC, mapQueryComp, reSampC, noQueriesB]
  rfl

theorem m5MkSend_init_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n) (u : Unit) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkSendR S b w hw0).init (.cons u .nil) ∧
    (∀ (A : AnsPred (auMkJ w hw6)) (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop),
      compQFit A Q (canonM5MkSendR S b w hw0).init (.cons u .nil)) ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0)
        (wireEval (canonM5MkSendR S b w hw0).init (.cons u .nil)),
      M5MkSendReach S b n 0 v.2) := by
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hQle : min b.q_total S.N_send_tot ≤ mkM0 b := by
    have h1 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
    have h2 : 8 * b.q_total + 4096 ≤ mkM0 b := Nat.le_max_right _ _
    omega
  have hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (mkSendKindInitCH S b) :=
    compCapsOKMk_of_capsList h32 _ (caps_mkSend_initH S b)
      (by intro y hy; simp at hy; subst hy; exact hQle)
      (fun _ hy => False.elim (List.not_mem_nil hy))
  obtain ⟨oRaw, hoRaw, hleRaw⟩ := optAll_true (cert_mkSend_init S b)
  exact m5Mk_init_ok_of_certs hsU m5MkSendStShp (mkSendKindInitCH S b) (mkSendH_inRange S b).init
    (mkSend_init_noQ S b w (pos64 hsU.1.1)) hCaps ⟨oRaw, hoRaw, hleRaw⟩ u

set_option linter.style.haveILetI false in
theorem m5MkSend_handle_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {s : mkSendShadowStHTy.denote} (hR : M5MkSendReach S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [mkSendShadowStHTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkSendR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval (canonM5MkSendR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ M5MkSendReach S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5MkSendR S b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonM5MkSendR S b w hw0).handle ρ := by
  intro hw0 hw6; letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec; intro ρ
  rw [canonM5MkSendR_handle]
  set F := AuthKindFuels.ofBudget S b
  have ⟨t1, c1⟩ := mkSend_baseArm_ok S (arg := .nat) LN.lit0 (m5InitPrin1KeyB true F.K_on) (m5Base_cert_b1 true F.K_on)
  have ⟨t2, c2⟩ := mkSend_baseArm_ok S (arg := .nat) LN.lit0 (m5CorruptB true F.K_on) (m5Base_cert_b2 true F.K_on)
  have ⟨t3, c3⟩ := mkSend_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (m5GenSpkB true F.K_on) (m5Base_cert_b3 true F.K_on)
  have ⟨t4, c4⟩ := mkSend_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (m5GenOpkB true F.K_on) (m5Base_cert_b4 true F.K_on)
  have ⟨t5, c5⟩ :
      (evalCompMk 30000 true false (.cons ckSendQShp (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (mkSendArm_sendH S F true)).isSome = true ∧
      M5ArmStepCertMk m5MkSendStShp (S := S) ckSendQShp (mkSendArm_sendH S F true) :=
    mkSend_onlineArm_ok S F ckSendQShp (mkSendLegSendHC S F.K_on F.K_ro true)
      (cert_mkSend_send_T S F.K_on F.K_ro F.K_cap true)
      (cert_mkSend_send_L S F.K_on F.K_ro F.K_cap true)
  have ⟨t6, c6⟩ :
      (evalCompMk 30000 true false (.cons ckSendQShp (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (mkSendArm_sendH S F false)).isSome = true ∧
      M5ArmStepCertMk m5MkSendStShp (S := S) ckSendQShp (mkSendArm_sendH S F false) :=
    mkSend_onlineArm_ok S F ckSendQShp (mkSendLegSendHC S F.K_on F.K_ro false)
      (cert_mkSend_send_T S F.K_on F.K_ro F.K_cap false)
      (cert_mkSend_send_L S F.K_on F.K_ro F.K_cap false)
  have ⟨t7, c7⟩ :
      (evalCompMk 30000 true false (.cons ckRecvQShp (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (mkSendArm_recvH S F true)).isSome = true ∧
      M5ArmStepCertMk m5MkSendStShp (S := S) ckRecvQShp (mkSendArm_recvH S F true) :=
    mkSend_onlineArm_ok S F ckRecvQShp (mkSendLegRecvHC S F.K_on F.K_ro true)
      (cert_mkSend_recv_T S F.K_on F.K_ro F.K_cap true)
      (cert_mkSend_recv_L S F.K_on F.K_ro F.K_cap true)
  have ⟨t8, c8⟩ :
      (evalCompMk 30000 true false (.cons ckRecvQShp (.cons m5MkSendStShp (.cons (ckQShp S) .nil)))
        (mkSendArm_recvH S F false)).isSome = true ∧
      M5ArmStepCertMk m5MkSendStShp (S := S) ckRecvQShp (mkSendArm_recvH S F false) :=
    mkSend_onlineArm_ok S F ckRecvQShp (mkSendLegRecvHC S F.K_on F.K_ro false)
      (cert_mkSend_recv_T S F.K_on F.K_ro F.K_cap false)
      (cert_mkSend_recv_L S F.K_on F.K_ro F.K_cap false)
  have t9 := cert_mkSend_ro1_T S F
  obtain ⟨o9, ho9, hp9⟩ := optAll_true (cert_mkSend_ro1_L S F)
  simp only [Bool.and_eq_true] at hp9
  have c9 : M5ArmStepCertMk m5MkSendStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1
      (shadowArmC (mkSendArm_roQuery S F)) := ⟨o9, ho9, hp9.1.2, hp9.2⟩
  have t10 := cert_mkSend_ro2_T S F
  obtain ⟨o10, ho10, hp10⟩ := optAll_true (cert_mkSend_ro2_L S F)
  simp only [Bool.and_eq_true] at hp10
  have c10 : M5ArmStepCertMk m5MkSendStShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1
      (shadowArmC (mkSendArm_roRootQuery S F)) := ⟨o10, ho10, hp10.1.2, hp10.2⟩
  have ⟨t11, c11⟩ := mkSend_arm11_ok S
  have ⟨t12, c12⟩ := mkSend_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (m5RegisterB true) (m5Base_cert_b12 true)
  have hCaps := mkSend_handle_caps hsU
  have hLoose : (evalCompMk 932068 false false
      (.cons m5MkSendStShp (.cons (ckQShp S) .nil)) (mkSendKindHandleCH S F)).isSome = true := by
    dsimp only [mkSendKindHandleCH]
    exact evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
      (isSome_of_stepCertMk c1) (isSome_of_stepCertMk c2)
      (isSome_of_stepCertMk c3) (isSome_of_stepCertMk c4)
      (isSome_of_stepCertMk c5) (isSome_of_stepCertMk c6)
      (isSome_of_stepCertMk c7) (isSome_of_stepCertMk c8)
      (isSome_of_stepCertMk c9) (isSome_of_stepCertMk c10)
      (isSome_of_stepCertMk c11) (isSome_of_stepCertMk c12)
  have hTight : (evalCompMk 30000 true false
      (.cons m5MkSendStShp (.cons (ckQShp S) .nil)) (mkSendKindHandleCH S F)).isSome = true := by
    dsimp only [mkSendKindHandleCH]
    exact evalCompGen_dispatchAuthQ_isSome _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _
      t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  exact m5Mk_handle_ok_of_certs hsU hc m5MkSendStShp m5MkSendStShp_norm m5MkSendStShp_capOk
    m5MkSendSt_noDh (mkSendKindHandleCH S F) (mkSendH_inRange S b).handle
    (mkSend_handle_noDh S F) hCaps hLoose hTight hR t ht
    (by
      dsimp only [mkSendKindHandleCH]
      exact m5Mk_stepOut_of_dispatch hsU hc m5MkSendStShp m5MkSendStShp_norm m5MkSendStShp_capOk
        _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        ⟨o9, ho9, hp9.1.1⟩ ⟨o10, ho10, hp10.1.1⟩ hCaps t)

set_option linter.style.haveILetI false in
theorem m5MkSend_finish_ok {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) {s : mkSendShadowStHTy.denote}
    (hR : M5MkSendReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [mkSendShadowStHTy, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonM5MkSendR S b w hw0).finish ρ ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonM5MkSendR S b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonM5MkSendR S b w hw0).finish ρ := by
  intro hw0 hw6; letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec; intro ρ
  rw [canonM5MkSendR_finish]
  set F := AuthKindFuels.ofBudget S b
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨h32, _, _, _, _, _, _, hKon, _, _, _, _, _, hDh, h4Dh⟩ := mkM0_bounds hs
  have hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap F.K_cap) (mkSendKindFinishCH S F) :=
    compCapsOKMk_of_capsList h32 _ (caps_mkSend_finishH S F)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun _ hx => False.elim (List.not_mem_nil hx))
  have eqFin : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons m5MkSendStShp (.cons (t := .bool) () .nil))
        (mkSendKindFinishCH S F) =
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2.evalCompCk cap tg false
        (.cons (m5StShp, ((), ())) .nil)
        (mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim (finalizeAuthM5ClosedKC true S F.K_on)) := by
    intro cap tg
    dsimp only [mkSendKindFinishCH, evalCompMk]
    refine (evalCompGen_shadowFstC m5MkSendStShp (b := .bool) () (mkSendKindFinishC S F)).trans ?_
    dsimp only [mkSendKindFinishC, liftM5PrimChal1]
    have hE : evalExprCk false false (.cons m5MkSendStShp.1 (.cons (t := .bool) () .nil))
        (.pair (mkAtomMstE (.fst .v0)) (.pair (.fst (.fst .v0)) .v1)) =
        some (m5StShp, ((), ())) := by
      simp only [Expr.v0, Expr.v1, evalExprCk, EnvCkShp.get, Option.map]
      rw [m5MkSendStShp_mst, m5MkSendStShp_c1]
    have hL := evalCompMk_liftM5Comp1 (cap := cap) (tg := tg) (oneLip := false)
      (.cons m5MkSendStShp.1 (.cons (t := .bool) () .nil))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (finalizeAuthM5ClosedKC true S F.K_on))
      (.pair (mkAtomMstE (.fst .v0)) (.pair (.fst (.fst .v0)) .v1)) (m5StShp, ((), ())) hE
    exact hL.trans (evalCompMk_mapComp_liftPrim (finalizeAuthM5ClosedKC true S F.K_on) cap tg false
      (.cons (m5StShp, ((), ())) .nil))
  exact m5Mk_finish_ok_of_certs hsU m5MkSendStShp m5MkSendStShp_capOk
    (mkSendKindFinishCH S F) (mkSendH_inRange S b).finish hCaps
    (by rw [eqFin 932068 false]; exact finalizeM5T_loose_ok S F.K_on)
    (by rw [eqFin 30000 true]; exact finalizeM5T_tight_ok S F.K_on) hR bv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkSendShape
