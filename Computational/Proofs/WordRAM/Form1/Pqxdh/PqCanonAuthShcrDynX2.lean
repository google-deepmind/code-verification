/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Per-Arm & Full-Phase Bit-Linear `dynX` / `CompXB` Bounds for `Auth.shcr` (`PqCanonAuthShcrDynX2`)

Untrusted, proof-side only (`Computational/Proofs/`). Completes the per-arm and full-phase sharp
bit-linear `dynX (pqAuthBitsSiteD w hw0 capG)` and `CompXB` bounds for `Auth.shcr`
(`canonAuShcrR2 S b w hw0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Sig TwoStageCostedReduction
  Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes HandshakeHdr PreKeyBundleInput PreKeyMsg QueryBudget Setup
  SetupFits32 authMaxMsgLen authMaxWireLen authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedCtx embedTy embedVar
  exprRename liftRen mapComp mapExpr mapSamp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlHeightCap avlInsertAtPathC avlSearchB192C avlSearchPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authBaseShadowStTy authQueryAtomicTy
   authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy baseRoCacheE baseRootRoCacheE
   baseSetRoCacheE baseSetRootRoCacheE corruptKB dispatchAuthQ emptyRoBothAvlE genOpkKB
   initPrin1KeyFuelB initPrin1KeyKB liftExpr1 liftExpr2 registerKB roBaseShadowArmC roBothAvlTy
   roRootBaseShadowArmC roRootShadowStepC roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (dropShadow0 dropShadow1 liftAuthPrim1 shcrAuth1KeyKindProgH shcrBaseArmC shcrKindChDoneC
   shcrKindFinishC shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC
   syncShcrShadowRespC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT ansBridgeReSamp
  canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2 castPB mapQueryComp tightWidths widenAeadDom
  widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (canonAuShcrNatRC2_ec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB (canonAuShcrR2_pqAuthMFOpB
  compXB_exactX_pqAuthPrimG emptyRoBothAvlE_exprExtra_le pqAuthPrim_gsuppFiniteAllG
  pqECNatAuthPrimG pqECNatAuthPrimG_sampX shcr_exactX_cd_eq_zero shcr_exactX_init_le_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (InGsuppL ShcrBaseKeyBounds
  ShcrPauseKeyBounds ShcrStKeyBounds ansG avlSearch192Cost avlSearchPair32Cost buildSecretsCost
  dynX_bind_le dynX_bind_ret_le dynX_bind_ret_zero dynX_bind_zero_tail dynX_caseOpt_le
  dynX_caseSum_le dynX_caseSum_zero dynX_findM_le dynX_hkdfOrRoC_true_le dynX_ite_le
  dynX_q_aeadDec_le dynX_q_aeadEnc_le dynX_q_chainKdfNext_le dynX_q_chainKdfSeed_le
  dynX_q_deriveMsgKeys_le dynX_q_isCanonical_le dynX_q_kemDecaps_le dynX_q_kemEncaps_le
  dynX_q_kemKeyGen_le dynX_q_pow8_le dynX_q_sigSign1569_le dynX_q_sigSign33_le
  dynX_q_spqrInitRecv_le dynX_q_spqrInitSend_le dynX_q_x25519Base_le dynX_q_x25519_le
  dynX_roBaseShadowArmC_le dynX_roRootBaseShadowArmC_le dynX_rootRoC_le dynX_sampleBytes32_le
  dynX_sampleRandom64_le dynX_syncShcrShadowRespC_le dynX_trL_bind_le dynX_trL_bind_le_add
  dynX_trL_bind_zero_tail dynX_trL_caseOpt_le dynX_trL_caseOpt_zero dynX_trL_ite_le
  dynX_trL_ite_zero dynX_trL_letV_le' dynX_trL_letV_zero dynX_trL_letV_zero' dynX_trL_ret_le
  envConsL eval_buildSecretsE_len_le eval_encEC_len_le eval_encKEM_len_le eval_firstMsgADE_len_le
  eval_getDBytes_len_le eval_mapExpr_and eval_mapExpr_bool eval_mapExpr_bytesAppend
  eval_mapExpr_bytesCons eval_mapExpr_bytesLen eval_mapExpr_bytesVarint eval_mapExpr_cons
  eval_mapExpr_eCaseOpt eval_mapExpr_eqN eval_mapExpr_fst eval_mapExpr_inl eval_mapExpr_inr
  eval_mapExpr_ite eval_mapExpr_letE eval_mapExpr_litBytes eval_mapExpr_nat eval_mapExpr_nil
  eval_mapExpr_none eval_mapExpr_not eval_mapExpr_pair eval_mapExpr_snd eval_mapExpr_some
  eval_mapExpr_unit eval_mapExpr_v_step eval_mapExpr_v_vz eval_mapExpr_var_vs eval_mapExpr_var_vz
  ewL ewL_and ewL_anyB_fuel_le ewL_buildSecretsE_le ewL_bytesLen_le ewL_encEC_le ewL_encKEM_le
  ewL_eqN ewL_eq_zero_of_noOp ewL_findB_fuel_le ewL_firstMsgADE_le ewL_fst ewL_getDBytes_le
  ewL_inl ewL_inr ewL_ite_branches_zero ewL_kyberCheckE_le ewL_letE_zero ewL_nat ewL_none
  ewL_not ewL_optSnd_eq ewL_optU32Eq_le ewL_pair ewL_sendGuardE_eq_zero ewL_snd ewL_u32Beq_le
  ewL_u32OfNat_le ewL_v exactX_le_bitsDynX_ec exprWork_eq_zero_of_opsB firstMsgADCost firstMsgADLen
  gsupp_hkdfOrRoC_true gsupp_q_aeadDec_len gsupp_q_chainKdfNext_len gsupp_q_chainKdfSeed_len
  gsupp_q_deriveMsgKeys_len gsupp_q_kemDecaps_len gsupp_q_kemEncaps_len gsupp_q_kemKeyGen_len
  gsupp_q_spqrInitRecv_len gsupp_q_x25519Base_len gsupp_q_x25519_len gsupp_sampleBytes32_len
  gsupp_sampleDrKey96_len gsupp_sampleRandom64_len hkdfOrRoCost inGsuppL_bind inGsuppL_caseOpt
  inGsuppL_ite inGsuppL_letV inGsuppL_letV' inGsuppL_ret inGsuppL_ret_none inGsuppL_ret_some
  kyberCheckCost lIface lOps lSig legacyNoOpB mapExpr_eFind_mem mapExpr_findB_mem
  mem_gsupp_trL_bind mem_gsupp_trL_caseOpt mem_gsupp_trL_letV mem_gsupp_trL_ret not_some_eq_none
  op_pbytesEq_le_right op_pbytesTakeK_le pauseValTy pbytesCatCost pbytesConsCost pbytesEqCost
  pbytesLenCost pbytesLitCost pqAuthBitsQ pqAuthBitsSiteD pu32EqCost pu32OfNatCost qBits1 qBits2
  qBits3 qBitsAead qBitsOpt2 roArmCost roRootArmCost rootRoCost sampBytes32Cost sampDrKey96Cost
  sampRandom64Cost shcrValTy stValTy syncRoBothCost trL trShcr transport_prop)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid (
  checkSigsCost checkSigsHCost dynX_checkSigsC_le dynX_checkSigsHC_le dynX_findHonestC_le
  dynX_koskSenderOkC_le dynX_preCheckC_le dynX_preCheckHC_le dynX_shcrFinC_eq_zero
  dynX_shcrFinishSendKC_le dynX_tryPauseC_le findHonestCost gsupp_hkdfOrRoC_true_32
  gsupp_preCheckC_some gsupp_preCheckHC_some gsupp_rootRoC gsupp_rootRoC_32 gsupp_shcrFinC
  gsupp_shcrFinishSendKC gsupp_tryPauseC_some koskSenderOkCost preCheckCost preCheckHCost roDrLTy
  rtOutLTy shcrFinishSendCost tryPauseCost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (canonAuthPrimC_compRename
  dynX_compRename envReindex envReindex_get reSampC_compRename_gen wireEval_compRename)

local notation "exprWork" => Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork

local macro "shcr_ev" h:term : tactic => `(tactic|
  simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_v_step, eval_mapExpr_v_vz] using $h)

local macro "shcr_evf" x:ident "," h:term : tactic => `(tactic|
  simpa only [$x:ident, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_v_step, eval_mapExpr_v_vz] using $h)

local macro "shcr_eval_exact " h:term : tactic => `(tactic| (
  simp only [eval_mapExpr_v_step, eval_mapExpr_v_vz, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_var_vs, eval_mapExpr_var_vz]
  exact $h))

theorem shcrBase_widenRoRt {L_ecPk L_kemPk L_kemSk L_ro L_rt L_ro' L_rt' : Nat} {v : stValTy}
    (h : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_ro L_rt v) (h1 : L_ro ≤ L_ro') (h2 : L_rt ≤ L_rt') :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_ro' L_rt' v :=
  ⟨h.prin_ok, h.spks_ok, h.opks_ok, fun e he => ⟨(h.ro_ok e he).1.trans h1, (h.ro_ok e he).2⟩,
   fun e he => ⟨(h.root_ok e he).1.trans h2, (h.root_ok e he).2.1.trans h2, (h.root_ok e he).2.2⟩⟩

theorem shcrSt_widen {L_ecPk L_kemPk L_kemSk L_ro L_rt L_rr L_ro' L_rt' L_rr' : Nat}
    {v : shcrValTy} (h : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_ro L_rt L_rr v)
    (h1 : L_ro ≤ L_ro') (h2 : L_rt ≤ L_rt') (h3 : L_rr ≤ L_rr') :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_ro' L_rt' L_rr' v :=
  ⟨shcrBase_widenRoRt h.base_ok h1 h2, h.tpk_ok, h.tsk_ok, fun r hr => (h.rr_ok r hr).trans h3⟩

@[simp] private theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl
@[simp] private theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S} (x : t.denote) (ρ : Env Γ)
    (v : Var Γ u) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl
@[simp] private theorem embedVar_zero {Γ : List (Ty lSig)} {t : Ty lSig} :
    embedVar (.zero : Var (t :: Γ) t) = .zero := rfl
@[simp] private theorem embedVar_succ {Γ : List (Ty lSig)} {t u : Ty lSig} (v : Var Γ u) :
    embedVar (.succ v : Var (t :: Γ) u) = .succ (embedVar v) := rfl
@[simp] private theorem wk1_zero {x : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1
      (.zero : Var [x] x) = (.zero : Var (x :: Γ) x) := rfl
@[simp] private theorem wk2_zero {x z : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2
      (.zero : Var [x, z] x) = (.zero : Var (x :: z :: Γ) x) := rfl
@[simp] private theorem wk2_succ {x z : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2
      (.succ .zero : Var [x, z] z) = (.succ .zero : Var (x :: z :: Γ) z) := rfl

/-! ## 0. Public Cost Definitions & Clamping / Query-Shape Definitions -/

@[expose] def shcrRenClamp1 {t₀ : Ty pqAtomicSig} :
    ∀ {u : Ty pqAtomicSig}, Var [t₀] u → Var [t₀, t₀] u
  | _, .zero => .zero

@[expose] def shcrRenClamp3 {t₀ t₁ t₂ : Ty pqAtomicSig} :
    ∀ {u : Ty pqAtomicSig}, Var [t₀, t₁, t₂] u → Var [t₂, t₀, t₁, t₂] u
  | _, .zero => .succ .zero
  | _, .succ .zero => .succ (.succ .zero)
  | _, .succ (.succ .zero) => .zero

@[expose] def shcrClampPhase1 {k₁ k₂ : ℕ+} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [.prod (PB k₁) (PB k₂)] out) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB k₁) (PB k₂)] out :=
  .bind (.ret (.pair
      (.op (O := pqAtomicOps) (.pbytesTakeK k₁ k₁) (.fst (.var .zero)))
      (.op (O := pqAtomicOps) (.pbytesTakeK k₂ k₂) (.snd (.var .zero)))))
    (compRename shcrRenClamp1 c)

@[expose] def shcrClampPhase3 {t₀ t₁ : Ty pqAtomicSig} {k₁ k₂ : ℕ+} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PB k₁) (PB k₂)] out) :
    Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PB k₁) (PB k₂)] out :=
  .bind (.ret (.pair
      (.op (O := pqAtomicOps) (.pbytesTakeK k₁ k₁) (.fst (.var (.succ (.succ .zero)))))
      (.op (O := pqAtomicOps) (.pbytesTakeK k₂ k₂) (.snd (.var (.succ (.succ .zero)))))))
    (compRename shcrRenClamp3 c)

@[expose] def clampPairCost (k₁ k₂ L₁ L₂ : Nat) : Nat :=
  (1377 * (k₁ + k₁) + 1377 * ((L₁ + 31) / 32 + (k₁ + 31) / 32 + 2)) +
  (1377 * (k₂ + k₂) + 1377 * ((L₂ + 31) / 32 + (k₂ + 31) / 32 + 2))

@[expose] def initPrin1KeyCost (w capXB : Nat) : Nat := sampBytes32Cost + qBits1 w 32 capXB
@[expose] def genOpkCost (w capXB : Nat) : Nat := sampBytes32Cost + qBits1 w 32 capXB
@[expose] def registerCost (w capXB capPow8 : Nat) : Nat :=
  pbytesLenCost + (qBits1 w 32 capXB + qBits1 w (capXB / 9) capPow8)

@[expose] def genSpkCost (w Nb : Nat) (capG : AuthPTag → Nat) : Nat :=
  let capXB := capG (.inl .x25519Base); let capSign := capG (.inl (.sigSign 1569))
  let capKg := capG (.inl .kemKeyGen)
  sampBytes32Cost + (qBits1 w 32 capXB + (sampRandom64Cost +
  ((pbytesConsCost 32 (capXB / 9) + 6 + qBits3 w 32 (capXB / 9 + 1) 64 capSign) +
  (sampRandom64Cost + (qBits1 w 64 capKg + (sampRandom64Cost +
  ((pbytesConsCost 1568 (capKg / 9) + qBits3 w 32 (capKg / 9 + 1) 64 capSign) + 2 * pu32OfNatCost Nb)))))))

@[expose] def shcrGenSpkTargetCost (w L_kemPk Nb : Nat) (capG : AuthPTag → Nat) : Nat :=
  let capXB := capG (.inl .x25519Base); let capSign := capG (.inl (.sigSign 1569))
  sampBytes32Cost + (qBits1 w 32 capXB + (sampRandom64Cost +
  ((pbytesConsCost 32 (capXB / 9) + 6 + qBits3 w 32 (capXB / 9 + 1) 64 capSign) +
  (sampRandom64Cost + ((pbytesConsCost 1568 L_kemPk + qBits3 w 32 (L_kemPk + 1) 64 capSign) +
    2 * pu32OfNatCost Nb)))))

@[expose] def shcrGenSpkCost (w L_kemPk Nb : Nat) (capG : AuthPTag → Nat) : Nat :=
  max (genSpkCost w Nb capG) (shcrGenSpkTargetCost w L_kemPk Nb capG)

@[expose] def shcrSendHCost (w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  let capPow8 := capG (.inl .pow8); let capVer := capG (.inl (.sigVerify 1569))
  let capEncaps := capG (.inl .kemEncaps)
  preCheckHCost w K_on L_qIk L_qSpk L_qOpk L_pt L_ecPk capPow8 + (4 * sampBytes32Cost +
  (checkSigsHCost w K_on L_qIk L_qSpk L_qPqspk L_qSig L_ecPk capPow8 capVer +
  (qBits2 w L_qPqspk 32 capEncaps +
   shcrFinishSendCost w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk (capEncaps / 9) L_pt capG)))

@[expose] def shcrResumeCost (w K_on1 K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  3 * sampBytes32Cost + shcrFinishSendCost w K_on1 K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt capG

@[expose] def recvTailCost (w K_on K_ro L_ecPk L_kemSk L_qCt L_qPq L_qAeadCt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  let capCan := capG (.inl .isCanonical); let capDec := capG (.inl .kemDecaps)
  let L_ss := capDec / 9; let capX := capG (.inl .x25519); let L_dh := capX / 9
  let L_sec := 32 + L_dh + L_dh + L_dh + L_dh + L_ss
  let capSeed := capG (.inr .chainKdfSeed); let capNext := capG (.inr .chainKdfNext)
  let capSpqr := capG (.inr (.spqrInitRecv 32 8192)); let L_spqrOpt := capSpqr / 9
  let capDmk := capG (.inr (.deriveMsgKeys 32)); let L_mk := capDmk / 9
  let capAead := capG (.inr (.aeadDec 8318 8192 32)); let L_ad := firstMsgADLen 32 L_ecPk 32 L_qPq
  2 * qBits1 w 32 capCan + (kyberCheckCost w K_on 32 + (qBits2 w L_kemSk L_qCt capDec +
  ((4 * qBits2 w 32 32 capX + pbytesLitCost 32 0) +
  ((buildSecretsCost L_dh L_dh L_dh L_dh L_ss + hkdfOrRoCost w K_ro L_sec) +
  (qBits2 w 32 32 capX + (rootRoCost w K_ro 32 L_dh + (qBits1 w 32 capSeed + (qBits1 w 32 capNext +
  (qBits2 w 32 L_qPq capSpqr + (qBitsOpt2 w (capSeed / 9) L_spqrOpt capDmk +
  ((firstMsgADCost 32 L_ecPk 32 L_qPq + qBitsAead w L_mk L_ad L_qAeadCt capAead + 6) +
   findHonestCost w K_on 32 L_ecPk (capG (.inl .pow8)))))))))))))

@[expose] def ShcrRecvRespSpec (capG : AuthPTag → Nat)
    (r : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.authRespTy).denote) : Prop :=
  r = .inl () ∨ r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) ∨
  (∃ dr rk ck pt, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (dr, rk, ck, pt))))))))) ∧
    dr.1.length ≤ 32 ∧ dr.2.1.length ≤ 32 ∧ dr.2.2.length ≤ 32 ∧
    rk.length ≤ 32 ∧ ck.length ≤ capG (.inr .chainKdfNext) / 9 ∧
    pt.length ≤ capG (.inr (.aeadDec 8318 8192 32)) / 9)

@[expose] def recvGuardCost (Nb1 Nb2 : Nat) : Nat :=
  2 * pu32OfNatCost Nb1 + pu32OfNatCost Nb2 + 3 * pu32EqCost + 3 * pbytesLenCost

@[expose] def recvCost (w K_on K_ro L_ecPk L_kemSk Nb1 Nb2 L_qCt L_qPq L_qAeadCt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  recvGuardCost Nb1 Nb2 + (koskSenderOkCost w K_on 32 L_ecPk (capG (.inl .pow8)) +
   recvTailCost w K_on K_ro L_ecPk L_kemSk L_qCt L_qPq L_qAeadCt capG)

@[expose] def shcrAcceptCost (w K_on K_ro L_ecPk L_kemSk Nb1 Nb2 L_qCt L_qPq L_qAeadCt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  recvCost w K_on K_ro L_ecPk L_kemSk Nb1 Nb2 L_qCt L_qPq L_qAeadCt capG +
  qBits2 w L_kemSk L_qCt (capG (.inl .kemDecaps))

@[expose] def AuthQParamShort (Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt
    L_ro L_rt : Nat) : authQueryAtomicTy.denote → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl v)) => bits v.2 ≤ Nb
  | .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inr (.inr (.inl v))))
  | .inr (.inr (.inr (.inr (.inr (.inl v))))) =>
      v.2.2.1.1.length ≤ L_qIk ∧ v.2.2.1.2.2.1.length ≤ L_qSpk ∧ v.2.2.1.2.2.2.1.length ≤ L_qSig ∧
      (∀ o, v.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk) ∧
      v.2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk ∧ v.2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig ∧
      v.2.2.2.1.length ≤ L_pt ∧ v.2.2.2.2.length ≤ L_pt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))) =>
      bits v.2.1 ≤ Nb ∧ bits v.2.2.1 ≤ Nb ∧ v.2.2.2.1.2.2.2.2.2.length ≤ L_qCt ∧
      v.2.2.2.2.2.1.length ≤ L_qPq ∧ v.2.2.2.2.2.2.length ≤ L_qAeadCt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec)))))))) => sec.length ≤ L_ro
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp))))))))) =>
      inp.1.length ≤ L_rt ∧ inp.2.length ≤ L_rt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))))) => True

@[expose] def shcrPostOnlineCost (w : Nat) (F : AuthKindFuels)
    (L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt
     L_qCt L_qPq L_qAeadCt : Nat) (capG : AuthPTag → Nat) : Nat :=
  let L_roSend := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)
  let L_roRecv := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9)
  let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
  max (initPrin1KeyCost w (capG (.inl .x25519Base)))
    (max (shcrGenSpkCost w L_kemPk Nb capG)
      (max (registerCost w (capG (.inl .x25519Base)) (capG (.inl .pow8)))
        (max (shcrSendHCost w F.K_on F.K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt capG +
                syncRoBothCost w F.K_cap L_roSend L_rtSync)
          (shcrAcceptCost w F.K_on F.K_ro L_ecPk L_kemSk Nb Nb L_qCt L_qPq L_qAeadCt capG +
           syncRoBothCost w F.K_cap L_roRecv L_rtSync))))

@[expose] def shcrOffArmCost (w cap L_ro L_rt : Nat) : Nat :=
  max (roArmCost w cap L_ro) (roRootArmCost w cap L_rt)

@[expose] def shcrPreOnlineCost (w : Nat) (F : AuthKindFuels)
    (L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt
     L_qCt L_qPq L_qAeadCt : Nat) (capG : AuthPTag → Nat) : Nat :=
  tryPauseCost w F.K_on L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_ecPk
    (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))) +
  shcrPostOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk
    L_qSig L_pt L_qCt L_qPq L_qAeadCt capG

@[expose] def shcrFinishBitsIterCost (w capDec Lsk Lct Lss Lct2 Lpk : Nat) : Nat :=
  qBits2 w Lsk Lct capDec +
  (pbytesEqCost w 32 32 Lss + pbytesEqCost w 1568 1568 Lct2 + pbytesEqCost w 1568 1568 Lpk)

structure InGsuppShcr {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) (y : t.denote) : Prop where
  mem : y ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 capG)
    (wireEval (trShcr hw0 c) ρ)

/-! ## 1. Wire Query Bounds -/

section WireQueryBounds

private theorem bits_lt_two_pow32 {k : Nat} (hk : k < 2 ^ 32) : bits k ≤ 32 := by
  unfold bits; by_cases h0 : k = 0
  · subst h0; simp
  · have := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hk; omega

private theorem bundle_encode_sum_le (bu : PreKeyBundleInput) :
    9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
      (match bu.opkB? with | none => 0 | some o => o.2.length) +
      bu.pqspkB.length + bu.pqspkSig.length) ≤ (BitCodec.encode bu).length := by
  change 9 * _ ≤ (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
    BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
    BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
  simp only [List.length_append, bytes_encode_length]
  cases hop : bu.opkB? with
  | none => dsimp only; omega
  | some p =>
      dsimp only
      have hp : (BitCodec.encode (some p)).length = (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length := rfl
      rw [hp, List.length_cons, List.length_append, bytes_encode_length]; omega

private theorem preKeyMsg_encode_sum_le (m : PreKeyMsg) :
    9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
      m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ (BitCodec.encode m).length := by
  change 9 * _ ≤ ((BitCodec.encode m.hdr.ikAPk ++ BitCodec.encode m.hdr.ekAPk ++
    BitCodec.encode m.hdr.spkId ++ BitCodec.encode m.hdr.opkId? ++
    BitCodec.encode m.hdr.pqspkId ++ BitCodec.encode m.hdr.kemCt) ++
    BitCodec.encode m.ephAPk ++ BitCodec.encode m.pqRatchetMsg ++ BitCodec.encode m.aeadCt).length
  simp only [List.length_append, bytes_encode_length]; omega

theorem authQParamShort_of_encQ {S : Setup} (hS : SetupFits32 S) (q : AuthQuery S) (n : Nat)
    (hn : (BitCodec.encode q).length ≤ n) :
    AuthQParamShort 32 (n / 9) (n / 9) (n / 9) (n / 9) (n / 9) (n / 9) (n / 9) (n / 9) (n / 9)
      (n / 9) (n / 9) ((authCodec S).qenc q) := by
  cases q with
  | initPrin _ | corruptIK _ | genOPK _ _ _ | revealDhSecrets | registerKey _ => trivial
  | genSPK u j => exact bits_lt_two_pow32 (lt_of_lt_of_le j.isLt hS.2.1)
  | sendOPK u i bu m0 m1 | sendNoOPK u i bu m0 m1 =>
      have hbu := bundle_encode_sum_le bu
      change (BitCodec.encode (_ : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at hn
      simp only [List.length_append, bytes_encode_length] at hn
      dsimp only [AuthQParamShort, authCodec, _root_.SignalPqxdh.Costed.authQenc, _root_.ReductionDsl.bundleV]
      refine ⟨by omega, by omega, by omega, fun o ho => ?_, by omega, by omega, by omega, by omega⟩
      rw [ho] at hbu; dsimp only at hbu; omega
  | recvOPK k j o msg =>
      have hm := preKeyMsg_encode_sum_le msg
      change (BitCodec.encode (6 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode msg).length ≤ n at hn
      simp only [List.length_append] at hn
      dsimp only [AuthQParamShort, authCodec, _root_.SignalPqxdh.Costed.authQenc,
        _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV]
      exact ⟨bits_lt_two_pow32 (lt_of_lt_of_le j.isLt hS.2.1),
        bits_lt_two_pow32 (lt_of_lt_of_le o.isLt hS.2.2.1), by omega, by omega, by omega⟩
  | recvNoOPK k j l msg =>
      have hm := preKeyMsg_encode_sum_le msg
      change (BitCodec.encode (7 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode msg).length ≤ n at hn
      simp only [List.length_append] at hn
      dsimp only [AuthQParamShort, authCodec, _root_.SignalPqxdh.Costed.authQenc,
        _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV]
      exact ⟨bits_lt_two_pow32 (lt_of_lt_of_le j.isLt hS.2.1),
        bits_lt_two_pow32 (lt_of_lt_of_le l.isLt hS.2.2.2.1), by omega, by omega, by omega⟩
  | roQuery sec =>
      change (BitCodec.encode (8 : Nat) ++ BitCodec.encode sec).length ≤ n at hn
      rw [List.length_append, bytes_encode_length] at hn
      dsimp only [AuthQParamShort, authCodec, _root_.SignalPqxdh.Costed.authQenc]; omega
  | roRootQuery rk dh =>
      change (BitCodec.encode (9 : Nat) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ n at hn
      simp only [List.length_append, bytes_encode_length] at hn
      dsimp only [AuthQParamShort, authCodec, _root_.SignalPqxdh.Costed.authQenc]; exact ⟨by omega, by omega⟩

end WireQueryBounds

/-! ## 2. `trShcr` Renaming, `InGsuppShcr`, `liftAuthPrim1`, `shcrBaseArmC`, & `dispatchAuthQ` -/

section RenamingAndLift

private theorem trShcr_compRename {w : Nat} (hw0 : 0 < w) {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    trShcr hw0 (compRename ξ c) = compRename ξ (trShcr hw0 c) := by
  unfold trShcr; rw [canonAuthPrimC_compRename, reSampC_compRename_gen]

private theorem env_ext_get : ∀ {Γ : List (Ty pqAtomicSig)} (e₁ e₂ : Env Γ),
    (∀ {t} (v : Var Γ t), e₁.get v = e₂.get v) → e₁ = e₂
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons x₁ r₁, .cons x₂ r₂, h => by
      have hx : x₁ = x₂ := h .zero; subst hx
      exact congrArg (Env.cons x₁) (env_ext_get r₁ r₂ fun v => h (.succ v))

private theorem envReindex_eq_of_get {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Δ) (ρ' : Env Γ)
    (h : ∀ {t} (v : Var Γ t), ρ.get (ξ v) = ρ'.get v) : envReindex ξ ρ = ρ' :=
  env_ext_get _ _ fun v => (envReindex_get ξ ρ v).trans (h v)

variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "AG" => ansG hw0 capG
local notation "DS" => pqAuthBitsSiteD w hw0 capG

private theorem dynX_trShcr_rename_le {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (ρ : Env Δ) (ρ' : Env Γ) {C : Nat} (hρ : ∀ {u} (v : Var Γ u), ρ.get (ξ v) = ρ'.get v)
    (hc : dynX AG DS (trShcr hw0 c) ρ' ≤ C) :
    dynX AG DS (trShcr hw0 (compRename ξ c)) ρ ≤ C := by
  rw [trShcr_compRename, dynX_compRename, envReindex_eq_of_get ξ ρ ρ' hρ]; exact hc

private theorem mem_gsupp_trShcr_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (ρ : Env Δ) (ρ' : Env Γ) {y : t.denote} (hρ : ∀ {u} (v : Var Γ u), ρ.get (ξ v) = ρ'.get v)
    (hy : y ∈ gsupp _ AG (wireEval (trShcr hw0 (compRename ξ c)) ρ)) :
    y ∈ gsupp _ AG (wireEval (trShcr hw0 c) ρ') := by
  rwa [trShcr_compRename, wireEval_compRename, envReindex_eq_of_get ξ ρ ρ' hρ] at hy

theorem dynX_trShcr_bind_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b)
    (ρ : Env Γ) {m n : Nat} (hc : dynX AG DS (trShcr hw0 c) ρ ≤ m)
    (hk : ∀ x ∈ gsupp _ AG (wireEval (trShcr hw0 c) ρ), dynX AG DS (trShcr hw0 k) (.cons x ρ) ≤ n) :
    dynX AG DS (trShcr hw0 (.bind c k)) ρ ≤ m + n := dynX_bind_le hc hk

theorem dynX_trShcr_bind_zero_tail {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b)
    (ρ : Env Γ) {m : Nat} (hc : dynX AG DS (trShcr hw0 c) ρ ≤ m)
    (hk : ∀ x ∈ gsupp _ AG (wireEval (trShcr hw0 c) ρ), dynX AG DS (trShcr hw0 k) (.cons x ρ) ≤ 0) :
    dynX AG DS (trShcr hw0 (.bind c k)) ρ ≤ m := dynX_bind_zero_tail hc hk

theorem dynX_trShcr_ret_zero {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) (he : exprOpsB (fun _ => false) e = true) :
    dynX AG DS (trShcr hw0 (.ret e)) ρ ≤ 0 := (exprWork_eq_zero_of_opsB _ e he ρ).le

theorem dynX_trShcr_wrapRet_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (e : Expr pqAtomicOps (a :: Γ) b)
    (ρ : Env Γ) {m : Nat} (hc : dynX AG DS (trShcr hw0 c) ρ ≤ m)
    (he : exprOpsB (fun _ => false) e = true) :
    dynX AG DS (trShcr hw0 (.bind c (.ret e))) ρ ≤ m :=
  dynX_trShcr_bind_zero_tail hw0 capG c (.ret e) ρ hc fun x _ => dynX_trShcr_ret_zero hw0 capG e (.cons x ρ) he

theorem dynX_trShcr_bind_inGsuppShcr {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b)
    (ρ : Env Γ) {m n : Nat} (hc : dynX AG DS (trShcr hw0 c) ρ ≤ m)
    (hk : ∀ x, InGsuppShcr hw0 capG c ρ x → dynX AG DS (trShcr hw0 k) (.cons x ρ) ≤ n) :
    dynX AG DS (trShcr hw0 (.bind c k)) ρ ≤ m + n := dynX_bind_le hc fun x hx => hk x ⟨hx⟩

private theorem dynX_trL_bind_inGsuppL {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m n : Nat}
    (hc : dynX AG DS (trL hw0 c) ρ ≤ m)
    (hk : ∀ x, InGsuppL hw0 capG c ρ x → dynX AG DS (trL hw0 k) (envConsL x ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind c k)) ρ ≤ m + n := dynX_trL_bind_le hw0 capG c k ρ hc fun x hx => hk x ⟨hx⟩

private theorem inGsuppL_congr {Γ : List (Ty lSig)} {t : Ty lSig} {c1 c2 : Comp lOps lIface Γ t}
    (heq : c1 = c2) {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (h : InGsuppL hw0 capG c1 ρ y) : InGsuppL hw0 capG c2 ρ y := heq ▸ h

theorem inGsuppShcr_bind {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b)
    (ρ : Env Γ) {y : b.denote} (hy : InGsuppShcr hw0 capG (.bind c k) ρ y) :
    ∃ x, InGsuppShcr hw0 capG c ρ x ∧ InGsuppShcr hw0 capG k (.cons x ρ) y :=
  let ⟨x, hx, hk⟩ := mem_gsupp_bind hy.mem; ⟨x, ⟨hx⟩, ⟨hk⟩⟩

theorem inGsuppShcr_ret {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) {y : a.denote}
    (hy : InGsuppShcr hw0 capG (.ret e) ρ y) : y = e.eval ρ := mem_gsupp_pure hy.mem

theorem inGsuppShcr_caseOpt {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt a)) (kn : Comp pqAtomicOps pqAuthPrimIface Γ b)
    (ks : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b) (ρ : Env Γ) {y : b.denote}
    (hy : InGsuppShcr hw0 capG (.caseOpt e kn ks) ρ y) :
    (e.eval ρ = none ∧ InGsuppShcr hw0 capG kn ρ y) ∨
    ∃ v, e.eval ρ = some v ∧ InGsuppShcr hw0 capG ks (.cons v ρ) y := by
  have hy0 := hy.mem; dsimp only [trShcr, reSampC, canonAuthPrimC, mapQueryComp, wireEval] at hy0
  cases h : e.eval ρ with
  | none => rw [h] at hy0; exact .inl ⟨rfl, ⟨hy0⟩⟩
  | some v => rw [h] at hy0; exact .inr ⟨v, rfl, ⟨hy0⟩⟩

private theorem inGsuppShcr_caseSum {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b)) (kl : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) r)
    (kr : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) r) (ρ : Env Γ) {y : r.denote}
    (hy : InGsuppShcr hw0 capG (.caseSum e kl kr) ρ y) :
    (∃ vl, e.eval ρ = .inl vl ∧ InGsuppShcr hw0 capG kl (.cons vl ρ) y) ∨
    (∃ vr, e.eval ρ = .inr vr ∧ InGsuppShcr hw0 capG kr (.cons vr ρ) y) := by
  have hy0 := hy.mem; dsimp only [trShcr, reSampC, canonAuthPrimC, mapQueryComp, wireEval] at hy0
  cases h : e.eval ρ with
  | inl vl => rw [h] at hy0; exact .inl ⟨vl, rfl, ⟨hy0⟩⟩
  | inr vr => rw [h] at hy0; exact .inr ⟨vr, rfl, ⟨hy0⟩⟩

theorem inGsuppShcr_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (ρ : Env Δ) (ρ' : Env Γ) {y : t.denote} (hρ : ∀ {u} (v : Var Γ u), ρ.get (ξ v) = ρ'.get v)
    (hy : InGsuppShcr hw0 capG (compRename ξ c) ρ y) : InGsuppShcr hw0 capG c ρ' y :=
  ⟨mem_gsupp_trShcr_rename hw0 capG ξ c ρ ρ' hρ hy.mem⟩

theorem dynX_liftAuthPrim1_le {a r : Ty lSig} (c : Comp lOps lIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {C : Nat}
    (he : exprWork (DS).f e ρ = 0)
    (hc : dynX AG DS (trL hw0 c) (envConsL (a := a) (Γ := []) (e.eval ρ) .nil) ≤ C) :
    dynX AG DS (trShcr hw0 (liftAuthPrim1 c e)) ρ ≤ C :=
  dynX_bind_ret_zero he.le <| dynX_trShcr_rename_le hw0 capG _ _ _ _
    (fun v => by cases v with | zero => rfl | succ w => nomatch w) hc

theorem gsupp_liftAuthPrim1 {a r : Ty lSig} (c : Comp lOps lIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {y : (embedTy r).denote} (hy : InGsuppShcr hw0 capG (liftAuthPrim1 c e) ρ y) :
    InGsuppL hw0 capG c (envConsL (a := a) (Γ := []) (e.eval ρ) .nil) y := by
  unfold liftAuthPrim1 at hy
  obtain ⟨v, hv, hk⟩ := inGsuppShcr_bind hw0 capG _ _ _ hy
  have hvEq := inGsuppShcr_ret hw0 capG _ _ hv
  exact ⟨mem_gsupp_trShcr_rename hw0 capG _ _ (.cons v ρ)
    (envConsL (a := a) (Γ := []) (e.eval ρ) .nil)
    (fun u => by cases u with | zero => exact hvEq | succ w => nomatch w) hk.mem⟩

theorem dynX_shcrBaseArmC_le (S : Setup) {arg : Ty lSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty lSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy → Var Γ₂ arg →
      Comp lOps lIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS)
    {Γ : List (Ty pqAtomicSig)} (x : (embedTy arg).denote)
    (sr : (Ty.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy).denote)
    (ρ : Env Γ) {C : Nat}
    (hstep : dynX AG DS
      (trL hw0 (step (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy,
          .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg])
        (Γ₂ := [arg, _root_.SignalPqxdh.Security.ReductionDsl.authStateTy,
          .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg]) .vz .vz))
      (envConsL (a := arg) x (envConsL (a := _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) sr.1.1
        (envConsL (a := .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg) (Γ := [])
          (sr.1.1, x) .nil))) ≤ C) :
    dynX AG DS (trShcr hw0 (shcrBaseArmC S step)) (.cons x (.cons sr ρ)) ≤ C :=
  dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl <|
    dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <| dynX_trL_letV_zero hw0 capG _ _ _ le_rfl hstep) rfl

private theorem gsupp_shcrBaseArmC (S : Setup) {arg : Ty lSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty lSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy → Var Γ₂ arg →
      Comp lOps lIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS)
    {Γ : List (Ty pqAtomicSig)} (x : (embedTy arg).denote)
    (sr : (Ty.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy).denote)
    (ρ : Env Γ) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt sr.1)
    (hstep : ∀ rsOut, InGsuppL hw0 capG
        (step (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy,
            .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg])
          (Γ₂ := [arg, _root_.SignalPqxdh.Security.ReductionDsl.authStateTy,
            .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg]) .vz .vz)
        (envConsL (a := arg) x (envConsL (a := _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) sr.1.1
          (envConsL (a := .prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg) (Γ := [])
            (sr.1.1, x) .nil))) rsOut →
      ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey rsOut.2)
    {out : (Ty.prod authRespAtomicTy
      (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy)).denote}
    (hout : InGsuppShcr hw0 capG (shcrBaseArmC S step) (.cons x (.cons sr ρ)) out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 := by
  unfold shcrBaseArmC at hout
  obtain ⟨rsOut, hrs0, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  have hbase := hstep rsOut (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _
    (gsupp_liftAuthPrim1 hw0 capG _ _ _ hrs0)))
  rw [show out.2.1 = (rsOut.2, sr.1.2) from congrArg (fun p => p.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)]
  exact ⟨hbase, hs.tpk_ok, hs.tsk_ok, hs.rr_ok⟩

theorem dynX_dispatchAuthQ_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out) (ρ : Env Γ) {C : Nat}
    (hq0 : exprWork (DS).f qE ρ = 0)
    (h0  : ∀ v, qE.eval ρ = .inl v → dynX AG DS (trShcr hw0 a0) (.cons v ρ) ≤ C)
    (h1  : ∀ v, qE.eval ρ = .inr (.inl v) → dynX AG DS (trShcr hw0 a1) (.cons v ρ) ≤ C)
    (h2  : ∀ v, qE.eval ρ = .inr (.inr (.inl v)) → dynX AG DS (trShcr hw0 a2) (.cons v ρ) ≤ C)
    (h3  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inl v))) → dynX AG DS (trShcr hw0 a3) (.cons v ρ) ≤ C)
    (h4  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inl v)))) → dynX AG DS (trShcr hw0 a4) (.cons v ρ) ≤ C)
    (h5  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl v))))) → dynX AG DS (trShcr hw0 a5) (.cons v ρ) ≤ C)
    (h6  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))) → dynX AG DS (trShcr hw0 a6) (.cons v ρ) ≤ C)
    (h7  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))) → dynX AG DS (trShcr hw0 a7) (.cons v ρ) ≤ C)
    (h8  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))) → dynX AG DS (trShcr hw0 a8) (.cons v ρ) ≤ C)
    (h9  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))))) → dynX AG DS (trShcr hw0 a9) (.cons v ρ) ≤ C)
    (h10 : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))))) → dynX AG DS (trShcr hw0 a10) (.cons v ρ) ≤ C)
    (h11 : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))) → dynX AG DS (trShcr hw0 a11) (.cons v ρ) ≤ C) :
    dynX AG DS (trShcr hw0 (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ ≤ C := by
  unfold dispatchAuthQ
  refine dynX_caseSum_zero hq0.le h0 fun r1 hr1 =>
    dynX_caseSum_zero le_rfl (fun v hv => by rw [show r1 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a1 _ _ (by intro _ u; cases u <;> rfl) (h1 v hr1)) fun r2 hr2 => by
      rw [show r1 = .inr r2 from hr2] at hr1
      refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r2 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a2 _ _ (by intro _ u; cases u <;> rfl) (h2 v hr1)) fun r3 hr3 => by
        rw [show r2 = .inr r3 from hr3] at hr1
        refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r3 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a3 _ _ (by intro _ u; cases u <;> rfl) (h3 v hr1)) fun r4 hr4 => by
          rw [show r3 = .inr r4 from hr4] at hr1
          refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r4 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a4 _ _ (by intro _ u; cases u <;> rfl) (h4 v hr1)) fun r5 hr5 => by
            rw [show r4 = .inr r5 from hr5] at hr1
            refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r5 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a5 _ _ (by intro _ u; cases u <;> rfl) (h5 v hr1)) fun r6 hr6 => by
              rw [show r5 = .inr r6 from hr6] at hr1
              refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r6 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a6 _ _ (by intro _ u; cases u <;> rfl) (h6 v hr1)) fun r7 hr7 => by
                rw [show r6 = .inr r7 from hr7] at hr1
                refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r7 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a7 _ _ (by intro _ u; cases u <;> rfl) (h7 v hr1)) fun r8 hr8 => by
                  rw [show r7 = .inr r8 from hr8] at hr1
                  refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r8 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a8 _ _ (by intro _ u; cases u <;> rfl) (h8 v hr1)) fun r9 hr9 => by
                    rw [show r8 = .inr r9 from hr9] at hr1
                    refine dynX_caseSum_zero le_rfl (fun v hv => by rw [show r9 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a9 _ _ (by intro _ u; cases u <;> rfl) (h9 v hr1)) fun r10 hr10 => by
                      rw [show r9 = .inr r10 from hr10] at hr1
                      exact dynX_caseSum_zero le_rfl
                        (fun v hv => by rw [show r10 = .inl v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a10 _ _ (by intro _ u; cases u <;> rfl) (h10 v hr1))
                        (fun v hv => by rw [show r10 = .inr v from hv] at hr1; exact dynX_trShcr_rename_le hw0 capG _ a11 _ _ (by intro _ u; cases u <;> rfl) (h11 v hr1))

theorem gsupp_dispatchAuthQ {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out)
    (ρ : Env Γ) {P : out.denote → Prop} {y : out.denote}
    (hy : InGsuppShcr hw0 capG (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ y)
    (h0  : ∀ v, qE.eval ρ = .inl v → InGsuppShcr hw0 capG a0 (.cons v ρ) y → P y)
    (h1  : ∀ v, qE.eval ρ = .inr (.inl v) → InGsuppShcr hw0 capG a1 (.cons v ρ) y → P y)
    (h2  : ∀ v, qE.eval ρ = .inr (.inr (.inl v)) → InGsuppShcr hw0 capG a2 (.cons v ρ) y → P y)
    (h3  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inl v))) → InGsuppShcr hw0 capG a3 (.cons v ρ) y → P y)
    (h4  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inl v)))) → InGsuppShcr hw0 capG a4 (.cons v ρ) y → P y)
    (h5  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl v))))) → InGsuppShcr hw0 capG a5 (.cons v ρ) y → P y)
    (h6  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))) → InGsuppShcr hw0 capG a6 (.cons v ρ) y → P y)
    (h7  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))) → InGsuppShcr hw0 capG a7 (.cons v ρ) y → P y)
    (h8  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))) → InGsuppShcr hw0 capG a8 (.cons v ρ) y → P y)
    (h9  : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))))) → InGsuppShcr hw0 capG a9 (.cons v ρ) y → P y)
    (h10 : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))))) → InGsuppShcr hw0 capG a10 (.cons v ρ) y → P y)
    (h11 : ∀ v, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))) → InGsuppShcr hw0 capG a11 (.cons v ρ) y → P y) :
    P y := by
  unfold dispatchAuthQ at hy
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ ρ hy with ⟨v, hv, hy⟩ | ⟨r1, hr1, hy⟩; · exact h0 v hv hy
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r2, hr2, hy⟩
  · rw [show r1 = .inl v from hv] at hr1; exact h1 v hr1 (inGsuppShcr_rename hw0 capG _ a1 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r1 = .inr r2 from hr2] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r3, hr3, hy⟩
  · rw [show r2 = .inl v from hv] at hr1; exact h2 v hr1 (inGsuppShcr_rename hw0 capG _ a2 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r2 = .inr r3 from hr3] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r4, hr4, hy⟩
  · rw [show r3 = .inl v from hv] at hr1; exact h3 v hr1 (inGsuppShcr_rename hw0 capG _ a3 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r3 = .inr r4 from hr4] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r5, hr5, hy⟩
  · rw [show r4 = .inl v from hv] at hr1; exact h4 v hr1 (inGsuppShcr_rename hw0 capG _ a4 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r4 = .inr r5 from hr5] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r6, hr6, hy⟩
  · rw [show r5 = .inl v from hv] at hr1; exact h5 v hr1 (inGsuppShcr_rename hw0 capG _ a5 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r5 = .inr r6 from hr6] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r7, hr7, hy⟩
  · rw [show r6 = .inl v from hv] at hr1; exact h6 v hr1 (inGsuppShcr_rename hw0 capG _ a6 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r6 = .inr r7 from hr7] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r8, hr8, hy⟩
  · rw [show r7 = .inl v from hv] at hr1; exact h7 v hr1 (inGsuppShcr_rename hw0 capG _ a7 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r7 = .inr r8 from hr8] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r9, hr9, hy⟩
  · rw [show r8 = .inl v from hv] at hr1; exact h8 v hr1 (inGsuppShcr_rename hw0 capG _ a8 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r8 = .inr r9 from hr9] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨r10, hr10, hy⟩
  · rw [show r9 = .inl v from hv] at hr1; exact h9 v hr1 (inGsuppShcr_rename hw0 capG _ a9 _ _ (by intro _ u; cases u <;> rfl) hy)
  rw [show r9 = .inr r10 from hr10] at hr1
  rcases inGsuppShcr_caseSum hw0 capG _ _ _ _ hy with ⟨v, hv, hy⟩ | ⟨v, hv, hy⟩
  · rw [show r10 = .inl v from hv] at hr1; exact h10 v hr1 (inGsuppShcr_rename hw0 capG _ a10 _ _ (by intro _ u; cases u <;> rfl) hy)
  · rw [show r10 = .inr v from hv] at hr1; exact h11 v hr1 (inGsuppShcr_rename hw0 capG _ a11 _ _ (by intro _ u; cases u <;> rfl) hy)

private theorem dynX_shcrClampPhase3_le {t₀ t₁ : Ty pqAtomicSig} {k₁ k₂ : ℕ+} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PB k₁) (PB k₂)] out)
    (a : t₀.denote) (b : t₁.denote) (y : Bytes × Bytes) {L₁ L₂ C : Nat}
    (h₁ : y.1.length ≤ L₁) (h₂ : y.2.length ≤ L₂)
    (hc : dynX AG DS (trShcr hw0 c) (.cons a (.cons b (.cons (y.1.take k₁.val, y.2.take k₂.val) .nil))) ≤ C) :
    dynX AG DS (trShcr hw0 (shcrClampPhase3 c)) (.cons a (.cons b (.cons y .nil))) ≤
      clampPairCost k₁.val k₂.val L₁ L₂ + C := by
  refine dynX_bind_ret_le ?_ (dynX_trShcr_rename_le hw0 capG _ _ _ _ (fun v => by
    cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w) hc)
  have t1 := op_pbytesTakeK_le hw0 capG k₁ k₁ y.1 h₁; have t2 := op_pbytesTakeK_le hw0 capG k₂ k₂ y.2 h₂
  change (0 + (DS).f (.pbytesTakeK k₁ k₁) y.1) + (0 + (DS).f (.pbytesTakeK k₂ k₂) y.2) ≤ _
  unfold clampPairCost; omega

end RenamingAndLift

/-! ## 3. Per-Arm `dynX` Bounds & `ShcrStKeyBounds` Guarded-Support Preservation -/

section PerArmBounds

open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy authStateTy handshakeHdrTy opkEntryTy
  preKeyBundleTy preKeyMsgTy principalEntryTy sessionIdTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy RS SCS aBundle aCorr aInitPrin
  aNone aPk aRecvHonest aRecvUnfresh bindV buIkB buMk buOpkB buPqspkB buPqspkId buPqspkSig buSpkB
  buSpkId buSpkSig buildSecretsE caseOptV checkSigsHC corruptB eAny eCaseOpt eFind eMap
  emptyAuthStE encEC encKEM findHonestC firstMsgADE genOpkB genSpkB getDBytes hdEkAPk hdIkAPk
  hdKemCt hdOpkId hdPqspkId hdSpkId hkdfOrRoC koskSenderOkC kyberCheckE letV nat2Eq nat3Eq natEq
  oeConsumed oeMk oeOpkPk oeOpkSk oeUpd onBase optU32Eq pauseTy pdBu pdSid peIkAPk peIkSignPk peMk
  peSecIKA0 peSecIKAsign peUpd pmAeadCt pmEphAPk pmHdr pmPqMsg preCheckHC recvQTy registerB rootRoC
  rs sbMk sbPqspkPk sbPqspkSk sbSpkSk scBase scChosen scCnt scIR scMk scRR scSIdx scTB scTPk scTSk
  scUpd sendGuardE sendQTy shcrFinC shcrGenSpkB shcrStTy stAdv stKyb stMk stOpks stPrin stRo stRoot
  stSpks stUpd stUsedN stUsedO tryPauseC v)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
  (recvKB recvTailKC shcrAcceptKB shcrFinishSendKC shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH (shcrSendKC)

variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "AG" => ansG hw0 capG
local notation "DS" => pqAuthBitsSiteD w hw0 capG

private theorem emptyAuthStE_keyBounds {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat} (secb : Bool) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey
      ((mapExpr (emptyAuthStE (.bool secb : Expr lOps [] .bool))).eval .nil) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ h; dsimp only [emptyAuthStE, stMk, mapExpr, Expr.eval] at h; nomatch h)

private theorem gsupp_shcrKindInitC_stKeyBounds (S : Setup) (b : QueryBudget) (x : Bytes × Bytes)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hx1 : x.1.length ≤ L_kemPk) (hx2 : x.2.length ≤ L_kemSk)
    {out : Unit × (shcrValTy × roBothAvlTy.denote)}
    (hout : out ∈ gsupp _ AG (wireEval (trShcr hw0 (shcrKindInitC S b)) (.cons x .nil))) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 := by
  obtain ⟨u, hu0, hret⟩ := mem_gsupp_bind hout
  refine transport_prop (ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt)
    (congrArg (fun p => p.2.1) (mem_gsupp_pure hret)) ?_
  have hu : InGsuppL hw0 capG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC S b.q_total)
      (envConsL x .nil) u := ⟨hu0⟩
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC] at hu
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0
  · simp only [h0, ↓reduceIte, bindV] at hu
    obtain ⟨secb, _, hu⟩ := inGsuppL_bind hw0 capG _ _ _ hu
    exact transport_prop _ (congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hu))
      ⟨emptyAuthStE_keyBounds secb, hx1, hx2, fun _ h => nomatch h⟩
  · simp only [h0, ↓reduceIte, bindV] at hu
    obtain ⟨_, _, hu⟩ := inGsuppL_bind hw0 capG _ _ _ hu
    obtain ⟨_, _, hu⟩ := inGsuppL_bind hw0 capG _ _ _ hu
    obtain ⟨_, _, hu⟩ := inGsuppL_bind hw0 capG _ _ _ hu
    obtain ⟨secb, _, hu⟩ := inGsuppL_bind hw0 capG _ _ _ hu
    exact transport_prop _ (congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hu))
      ⟨emptyAuthStE_keyBounds secb, hx1, hx2, fun _ h => nomatch h⟩

private theorem stBaseStay {Γ₁ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ]
    (e : Expr lOps Δ authRespTy) (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote} (h : InGsuppL hw0 capG (.ret (rs e (v st))) ρ out) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 :=
  transport_prop _ (congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ h)) hst

private theorem stShcrStay {Γ₁ Δ : List (Ty lSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (e : Expr lOps Δ authRespTy) (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    {out : (embedTy SCS).denote} (h : InGsuppL hw0 capG (.ret (.pair e (v s))) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 :=
  transport_prop _ (congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ h)) hs

private theorem shcrBaseKeyBounds_stMk' {Γ : List (Ty lSig)}
    (secb hasWon : Expr lOps Γ .bool) (prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv : _)
    (ρ : Env (embedCtx Γ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hprin : ∀ p ∈ (mapExpr prin).eval ρ, p.2.1.length ≤ 32 ∧ p.2.2.1.length ≤ L_ecPk ∧ p.2.2.2.1.length ≤ 32 ∧ p.2.2.2.2.1.length ≤ L_ecPk)
    (hspks : ∀ b ∈ (mapExpr spks).eval ρ, b.2.1.length ≤ 32 ∧ b.2.2.1.length ≤ L_ecPk ∧ b.2.2.2.2.1.length ≤ L_kemSk ∧ b.2.2.2.2.2.1.length ≤ L_kemPk)
    (hopks : ∀ o ∈ (mapExpr opks).eval ρ, o.2.1.length ≤ 32 ∧ o.2.2.1.length ≤ L_ecPk)
    (hro : ∀ e ∈ (mapExpr ro).eval ρ, e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32)
    (hroot : ∀ e ∈ (mapExpr root).eval ρ, e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey
      ((mapExpr (stMk secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv)).eval ρ) :=
  ⟨hprin, hspks, hopks, hro, hroot⟩

theorem dynX_initPrin1KeyFuelB_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (initPrin1KeyFuelB K st u)) ρ ≤ initPrin1KeyCost w (capG (.inl .x25519Base)) := by
  unfold initPrin1KeyFuelB initPrin1KeyCost bindV; dsimp only [Comp.iteC]
  exact dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_eq_zero_of_noOp hw0 capG _ rfl ρ).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_bind_le hw0 capG _ _ ρ (dynX_sampleBytes32_le hw0 capG ρ) fun _ hs0 =>
      dynX_trL_bind_zero_tail hw0 capG _ _ _ ((dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl
        (by shcr_ev (gsupp_sampleBytes32_len hw0 capG ρ hs0).le)).trans (Nat.zero_add _).le)
        fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_initPrin1KeyFuelB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk) {out : (embedTy RS).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trL hw0 (initPrin1KeyFuelB K st u)) ρ)) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  have hout : InGsuppL hw0 capG (initPrin1KeyFuelB K st u) ρ out := ⟨hout0⟩
  unfold initPrin1KeyFuelB bindV at hout; dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, hout⟩
  · exact stBaseStay hw0 capG st _ ρ hst h
  obtain ⟨_, hs0, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, hik, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  have hs0L := (gsupp_sampleBytes32_len hw0 capG ρ hs0.mem).le
  have hikL := (gsupp_q_x25519Base_len hw0 capG _ _ hik.mem).trans hEcFit
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (by shcr_evf stSpks, hst.spks_ok)
    (by shcr_evf stOpks, hst.opks_ok) (by shcr_evf stRo, hst.ro_ok) (by shcr_evf stRoot, hst.root_ok)
  rintro p (_ | ⟨_, hp⟩); · exact ⟨hs0L, hikL, hs0L, hikL⟩
  exact hst.prin_ok p (by simpa only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using (hp : p ∈ _))

theorem dynX_corruptB_eq_zero (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (corruptB K st u)) ρ ≤ 0 := by
  unfold corruptB caseOptV
  exact dynX_trL_caseOpt_zero hw0 capG _ _ _ ρ (ewL_eq_zero_of_noOp hw0 capG _ rfl ρ).le
    (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) (fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le)

private theorem gsupp_corruptB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote} (hout0 : out ∈ gsupp _ AG (wireEval (trL hw0 (corruptB K st u)) ρ)) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  have hout : InGsuppL hw0 capG (corruptB K st u) ρ out := ⟨hout0⟩
  unfold corruptB caseOptV at hout
  rcases inGsuppL_caseOpt hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, _, hout⟩
  · exact stBaseStay hw0 capG st _ ρ hst h
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (by shcr_evf stSpks, hst.spks_ok)
    (by shcr_evf stOpks, hst.opks_ok) (by shcr_evf stRo, hst.ro_ok) (by shcr_evf stRoot, hst.root_ok)
  intro p hp
  change p ∈ List.map _ (List.take K (((mapExpr (v st)).eval _).2.2.1)) at hp
  simp only [eval_mapExpr_v_step] at hp
  obtain ⟨q, hqTake, rfl⟩ := List.mem_map.mp hp
  have hqok := hst.prin_ok q (List.mem_of_mem_take hqTake)
  dsimp only [peUpd, peMk, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, mapExpr, Expr.eval, Env.get, envConsL]
  split_ifs <;> exact hqok

theorem dynX_genOpkB_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (genOpkB K st x)) ρ ≤ genOpkCost w (capG (.inl .x25519Base)) := by
  unfold genOpkB genOpkCost bindV; dsimp only [Comp.iteC]
  exact dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_eq_zero_of_noOp hw0 capG _ rfl ρ).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_bind_le hw0 capG _ _ ρ (dynX_sampleBytes32_le hw0 capG ρ) fun _ hsk =>
      dynX_trL_bind_zero_tail hw0 capG _ _ _ ((dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl
        (by shcr_ev (gsupp_sampleBytes32_len hw0 capG ρ hsk).le)).trans (Nat.zero_add _).le)
        fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_genOpkB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk) {out : (embedTy RS).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trL hw0 (genOpkB K st x)) ρ)) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  have hout : InGsuppL hw0 capG (genOpkB K st x) ρ out := ⟨hout0⟩
  unfold genOpkB bindV at hout; dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, hout⟩
  · exact stBaseStay hw0 capG st _ ρ hst h
  obtain ⟨_, hsk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, hpk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
    (by shcr_evf stSpks, hst.spks_ok) ?_ (by shcr_evf stRo, hst.ro_ok) (by shcr_evf stRoot, hst.root_ok)
  rintro o (_ | ⟨_, ho⟩)
  · exact ⟨(gsupp_sampleBytes32_len hw0 capG ρ hsk.mem).le, (gsupp_q_x25519Base_len hw0 capG _ _ hpk.mem).trans hEcFit⟩
  · exact hst.opks_ok o (by simpa only [stOpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using (ho : o ∈ _))

private theorem registerGuard_extract {l : Nat} (h : (!(decide (l = 32))) = false) : l ≤ 32 := by
  cases h0 : decide (l = 32) <;> simp_all

theorem dynX_registerB_le {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (registerB st sk)) ρ ≤
      registerCost w (capG (.inl .x25519Base)) (capG (.inl .pow8)) := by
  unfold registerB registerCost bindV; dsimp only [Comp.iteC]
  refine dynX_trL_ite_le hw0 capG _ _ _ ρ
    (by simp only [natEq, Expr.boolNot, Expr.litNat, ewL_not, ewL_eqN, ewL_nat]
        have := ewL_bytesLen_le hw0 capG (v sk) ρ (ma := 0) (ewL_v hw0 capG sk ρ).le; omega)
    (fun _ => Nat.zero_le _) fun hg => ?_
  simp only [natEq, Expr.boolNot, Expr.litNat, eval_mapExpr_not, eval_mapExpr_eqN, eval_mapExpr_bytesLen, eval_mapExpr_nat] at hg
  exact dynX_trL_bind_le hw0 capG _ _ ρ ((dynX_q_x25519Base_le hw0 capG (v sk) ρ (me := 0) le_rfl (registerGuard_extract hg)).trans (Nat.zero_add _).le) fun _ hpk =>
    dynX_trL_bind_zero_tail hw0 capG _ _ _ ((dynX_q_pow8_le hw0 capG _ _ (me := 0) le_rfl
      (by shcr_ev gsupp_q_x25519Base_len hw0 capG (v sk) ρ hpk)).trans (Nat.zero_add _).le)
      fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_registerB {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote} (hout0 : out ∈ gsupp _ AG (wireEval (trL hw0 (registerB st sk)) ρ)) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  have hout : InGsuppL hw0 capG (registerB st sk) ρ out := ⟨hout0⟩
  unfold registerB bindV at hout; dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, hout⟩
  · exact stBaseStay hw0 capG st _ ρ hst h
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  exact shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
    (by shcr_evf stSpks, hst.spks_ok) (by shcr_evf stOpks, hst.opks_ok) (by shcr_evf stRo, hst.ro_ok) (by shcr_evf stRoot, hst.root_ok)

private theorem dynX_sigSign33_encEC_le {Δ : List (Ty lSig)} (skE pkE : Expr lOps Δ (B 32))
    (rE : Expr lOps Δ (B 64)) (ρ : Env (embedCtx Δ)) {Lpk : Nat}
    (zsk : ewL hw0 capG skE ρ = 0) (zpk : ewL hw0 capG pkE ρ = 0) (zr : ewL hw0 capG rE ρ = 0)
    (hsk : ((mapExpr skE).eval ρ).length ≤ 32) (hpk : ((mapExpr pkE).eval ρ).length ≤ Lpk)
    (hr : ((mapExpr rE).eval ρ).length ≤ 64) :
    dynX AG DS (trL hw0 (.queryPrim (.sigSign 33) (.pair skE (.pair (encEC pkE) rE)))) ρ ≤
      pbytesConsCost 32 Lpk + 6 + qBits3 w 32 (Lpk + 1) 64 (capG (.inl (.sigSign 1569))) :=
  dynX_q_sigSign33_le hw0 capG _ ρ (me := pbytesConsCost 32 Lpk)
    (by simp only [ewL_pair, zsk, zr, Nat.zero_add, Nat.add_zero]
        exact (ewL_encEC_le hw0 capG pkE ρ (mpk := 0) zpk.le hpk).trans (Nat.zero_add _).le)
    hsk (eval_encEC_len_le pkE ρ hpk) hr

private theorem dynX_sigSign1569_encKEM_le {Δ : List (Ty lSig)} (skE : Expr lOps Δ (B 32))
    (pkE : Expr lOps Δ (B 1568)) (rE : Expr lOps Δ (B 64)) (ρ : Env (embedCtx Δ)) {Lpk : Nat}
    (zsk : ewL hw0 capG skE ρ = 0) (zpk : ewL hw0 capG pkE ρ = 0) (zr : ewL hw0 capG rE ρ = 0)
    (hsk : ((mapExpr skE).eval ρ).length ≤ 32) (hpk : ((mapExpr pkE).eval ρ).length ≤ Lpk)
    (hr : ((mapExpr rE).eval ρ).length ≤ 64) :
    dynX AG DS (trL hw0 (.queryPrim (.sigSign 1569) (.pair skE (.pair (encKEM pkE) rE)))) ρ ≤
      pbytesConsCost 1568 Lpk + qBits3 w 32 (Lpk + 1) 64 (capG (.inl (.sigSign 1569))) :=
  dynX_q_sigSign1569_le hw0 capG _ ρ (me := pbytesConsCost 1568 Lpk)
    (by simp only [ewL_pair, zsk, zr, Nat.zero_add, Nat.add_zero]
        exact (ewL_encKEM_le hw0 capG pkE ρ (mpk := 0) zpk.le hpk).trans (Nat.zero_add _).le)
    hsk (eval_encKEM_len_le pkE ρ hpk) hr

private theorem dynX_genSpkB_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hx2 : bits ((mapExpr (v x)).eval ρ).2 ≤ Nb) :
    dynX AG DS (trL hw0 (genSpkB K st x)) ρ ≤ genSpkCost w Nb capG := by
  unfold genSpkB genSpkCost bindV caseOptV; dsimp only [Comp.iteC]
  refine dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_eq_zero_of_noOp hw0 capG _ rfl ρ).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_caseOpt_zero hw0 capG _ _ _ ρ (ewL_eq_zero_of_noOp hw0 capG _ rfl ρ).le (fun _ => Nat.zero_le _) fun uE huE => ?_
  have huEmem0 := mapExpr_eFind_mem _ _ _ ρ huE; simp only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd] at huEmem0
  have huSignSk : uE.2.2.2.1.length ≤ 32 := (hst.prin_ok uE huEmem0).2.2.1
  refine dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hsk =>
    dynX_trL_bind_le hw0 capG _ _ _ ((dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ hsk).le)).trans (Nat.zero_add _).le) fun _ hpk =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleRandom64_le hw0 capG _) fun _ hr1 =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sigSign33_encEC_le hw0 capG _ _ _ _ rfl rfl rfl (by shcr_evf peSecIKAsign, huSignSk) (by shcr_ev gsupp_q_x25519Base_len hw0 capG _ _ hpk) (by shcr_ev (gsupp_sampleRandom64_len hw0 capG _ hr1).le)) fun _ _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleRandom64_le hw0 capG _) fun _ hseed =>
    dynX_trL_bind_le hw0 capG _ _ _ ((dynX_q_kemKeyGen_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev (gsupp_sampleRandom64_len hw0 capG _ hseed).le)).trans (Nat.zero_add _).le) fun _ hkp =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleRandom64_le hw0 capG _) fun _ hr2 =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sigSign1569_encKEM_le hw0 capG _ _ _ _ rfl (by rw [ewL_fst, ewL_v]) rfl (by shcr_evf peSecIKAsign, huSignSk) (by shcr_ev (gsupp_q_kemKeyGen_len hw0 capG _ _ hkp).1) (by shcr_ev (gsupp_sampleRandom64_len hw0 capG _ hr2).le)) fun _ _ =>
    dynX_trL_ret_le hw0 capG _ _ ?_
  dsimp only [rs]; rw [ewL_pair, ewL_eq_zero_of_noOp hw0 capG (stUpd _ (spks := _) (adv := _)) rfl]
  unfold aBundle buMk; simp only [ewL_inl, ewL_inr, ewL_pair, ewL_fst, ewL_snd, ewL_none, ewL_v, Nat.zero_add, Nat.add_zero]
  exact (Nat.add_le_add (ewL_u32OfNat_le hw0 capG (.snd (v x)) _ (mk := 0) le_rfl (by shcr_ev hx2))
    (ewL_u32OfNat_le hw0 capG (.snd (v x)) _ (mk := 0) le_rfl (by shcr_ev hx2))).trans (by omega)

private theorem gsupp_genSpkB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hKemPkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemPk)
    (hKemSkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemSk) {out : (embedTy RS).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trL hw0 (genSpkB K st x)) ρ)) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  have hout : InGsuppL hw0 capG (genSpkB K st x) ρ out := ⟨hout0⟩
  unfold genSpkB bindV caseOptV at hout; dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stBaseStay hw0 capG st _ ρ hst h
  rcases inGsuppL_caseOpt hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stBaseStay hw0 capG st _ ρ hst h
  obtain ⟨_, hsk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, hpk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, hkp, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  have hkpL := gsupp_q_kemKeyGen_len hw0 capG _ _ hkp.mem
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok) ?_
    (by shcr_evf stOpks, hst.opks_ok) (by shcr_evf stRo, hst.ro_ok) (by shcr_evf stRoot, hst.root_ok)
  rintro b (_ | ⟨_, hb⟩)
  · exact ⟨(gsupp_sampleBytes32_len hw0 capG _ hsk.mem).le, (gsupp_q_x25519Base_len hw0 capG _ _ hpk.mem).trans hEcFit,
      hkpL.2.trans hKemSkFit, hkpL.1.trans hKemPkFit⟩
  · exact hst.spks_ok b (by simpa only [stSpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using (hb : b ∈ _))

private theorem dynX_onBase_le {Γ₁ Δ : List (Ty lSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp lOps lIface (authStateTy :: Δ) RS)
    (ρ : Env (embedCtx Δ)) {C : Nat}
    (hbr : dynX AG DS (trL hw0 (br .vz)) (envConsL ((mapExpr (v s)).eval ρ).1 ρ) ≤ C) :
    dynX AG DS (trL hw0 (onBase s br)) ρ ≤ C := by
  unfold onBase bindV letV
  exact dynX_trL_bind_zero_tail hw0 capG _ _ ρ (dynX_trL_letV_zero hw0 capG _ _ ρ le_rfl hbr)
    fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_onBase {Γ₁ Δ : List (Ty lSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp lOps lIface (authStateTy :: Δ) RS)
    (ρ : Env (embedCtx Δ)) {P : stValTy → Prop}
    (hbr : ∀ rsOut, InGsuppL hw0 capG (br .vz) (envConsL ((mapExpr (v s)).eval ρ).1 ρ) rsOut → P rsOut.2)
    {out : (embedTy SCS).denote} (hout : InGsuppL hw0 capG (onBase s br) ρ out) :
    P out.2.1 ∧ out.2.2 = ((mapExpr (v s)).eval ρ).2 := by
  unfold onBase bindV letV at hout
  obtain ⟨r, hr, hout⟩ := inGsuppL_bind hw0 capG _ _ ρ hout
  have heq := congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)
  simp only [scUpd, scMk, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, eval_mapExpr_pair,
    eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz, Prod.mk.eta] at heq
  rw [heq]; exact ⟨hbr r (inGsuppL_letV hw0 capG _ _ ρ hr), rfl⟩

theorem dynX_shcrGenSpkB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hx2 : bits ((mapExpr (v x)).eval ρ).2 ≤ Nb) :
    dynX AG DS (trL hw0 (shcrGenSpkB S K s x)) ρ ≤ shcrGenSpkCost w L_kemPk Nb capG := by
  unfold shcrGenSpkB shcrGenSpkCost caseOptV bindV; dsimp only [Comp.iteC]
  refine dynX_trL_caseOpt_zero hw0 capG _ _ _ ρ le_rfl
    (fun _ => (dynX_onBase_le hw0 capG s _ ρ (dynX_genSpkB_le hw0 capG K .vz x _ hs.base_ok (by shcr_ev hx2))).trans (Nat.le_max_left _ _))
    fun bPair _ => dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le
      (fun _ => (dynX_onBase_le hw0 capG s _ _ (dynX_genSpkB_le hw0 capG K .vz x _ (by shcr_ev hs.base_ok) (by shcr_ev hx2))).trans (Nat.le_max_left _ _)) fun _ => ?_
  refine (?_ : dynX _ _ _ _ ≤ shcrGenSpkTargetCost w L_kemPk Nb capG).trans (Nat.le_max_right _ _)
  unfold shcrGenSpkTargetCost
  refine dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun uE huE => ?_
  have huEmem0 := mapExpr_eFind_mem _ _ _ _ huE
  simp only [stPrin, scBase, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at huEmem0
  have huSignSk : uE.2.2.2.1.length ≤ 32 := (hs.base_ok.prin_ok uE huEmem0).2.2.1
  refine dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hsk =>
    dynX_trL_bind_le hw0 capG _ _ _ ((dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ hsk).le)).trans (Nat.zero_add _).le) fun _ hpk =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleRandom64_le hw0 capG _) fun _ hr1 =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sigSign33_encEC_le hw0 capG _ _ _ _ rfl rfl rfl (by shcr_evf peSecIKAsign, huSignSk) (by shcr_ev gsupp_q_x25519Base_len hw0 capG _ _ hpk) (by shcr_ev (gsupp_sampleRandom64_len hw0 capG _ hr1).le)) fun _ _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleRandom64_le hw0 capG _) fun _ hr2 =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sigSign1569_encKEM_le hw0 capG _ _ _ _ rfl rfl rfl (by shcr_evf peSecIKAsign, huSignSk) (by shcr_evf scTPk, hs.tpk_ok) (by shcr_ev (gsupp_sampleRandom64_len hw0 capG _ hr2).le)) fun _ _ =>
    dynX_trL_ret_le hw0 capG _ _ ?_
  rw [ewL_pair, ewL_eq_zero_of_noOp hw0 capG (scUpd _ (base := _)) rfl]
  unfold aBundle buMk; simp only [ewL_inl, ewL_inr, ewL_pair, ewL_fst, ewL_snd, ewL_none, ewL_v, Nat.zero_add, Nat.add_zero]
  exact (Nat.add_le_add (ewL_u32OfNat_le hw0 capG (.snd (v x)) _ (mk := 0) le_rfl (by shcr_ev hx2))
    (ewL_u32OfNat_le hw0 capG (.snd (v x)) _ (mk := 0) le_rfl (by shcr_ev hx2))).trans (by omega)

private theorem gsupp_shcrGenSpkB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hKemPkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemPk)
    (hKemSkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemSk) {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 capG (shcrGenSpkB S K s x) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 := by
  unfold shcrGenSpkB caseOptV bindV at hout; dsimp only [Comp.iteC] at hout
  rcases inGsuppL_caseOpt hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨bPair, _, hout⟩
  · obtain ⟨hb, ht⟩ := gsupp_onBase hw0 capG s (fun g => genSpkB K g x) ρ
      (fun _ hrs => gsupp_genSpkB hw0 capG K _ _ _ (by shcr_ev hs.base_ok) hEcFit hKemPkFit hKemSkFit hrs.mem) h
    exact ⟨hb, ht ▸ hs.tpk_ok, ht ▸ hs.tsk_ok, ht ▸ hs.rr_ok⟩
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩
  · obtain ⟨hb, ht⟩ := gsupp_onBase hw0 capG s (fun g => genSpkB K g x) (envConsL bPair ρ)
      (fun _ hrs => gsupp_genSpkB hw0 capG K _ _ _ (by shcr_ev hs.base_ok) hEcFit hKemPkFit hKemSkFit hrs.mem) h
    have ht' : out.2.2 = ((mapExpr (v s)).eval ρ).2 := ht.trans (by simp only [eval_mapExpr_v_step])
    exact ⟨hb, ht' ▸ hs.tpk_ok, ht' ▸ hs.tsk_ok, ht' ▸ hs.rr_ok⟩
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stShcrStay hw0 capG s _ _ (by shcr_ev hs) h
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stShcrStay hw0 capG s _ _ (by shcr_ev hs) h
  obtain ⟨_, hsk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, hpk, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine ⟨⟨by shcr_evf stPrin, hs.base_ok.prin_ok, ?_, by shcr_evf stOpks, hs.base_ok.opks_ok,
    by shcr_evf stRo, hs.base_ok.ro_ok, by shcr_evf stRoot, hs.base_ok.root_ok⟩,
    by shcr_evf scTPk, hs.tpk_ok, by shcr_evf scTSk, hs.tsk_ok, by shcr_evf scRR, hs.rr_ok⟩
  rintro b (_ | ⟨_, hb⟩)
  · dsimp only [scTSk, scTPk, sbMk, mapExpr, Expr.eval, Env.get, envConsL]; simp only [eval_mapExpr_v_step]
    exact ⟨(gsupp_sampleBytes32_len hw0 capG _ hsk.mem).le, (gsupp_q_x25519Base_len hw0 capG _ _ hpk.mem).trans hEcFit, hs.tsk_ok, hs.tpk_ok⟩
  · exact hs.base_ok.spks_ok b (by simpa only [stSpks, scBase, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using (hb : b ∈ _))

private theorem add_mul2 (a t : Nat) : 2 * a + t = a + (a + t) := by omega
private theorem add_mul3 (a t : Nat) : 3 * a + t = a + (a + (a + t)) := by omega
private theorem add_mul4 (a t : Nat) : 4 * a + t = a + (a + (a + (a + t))) := by omega
private theorem add_mul4_p (a p t : Nat) : (4 * a + p) + t = a + (a + (a + ((a + p) + t))) := by omega
private theorem le_of_zero_add_le {a b : Nat} (h : a ≤ 0 + b) : a ≤ b := by omega

private theorem step_letV {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 capG (letV e k) ρ out) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppL hw0 capG (k .vz) (envConsL x ρ) out :=
  inGsuppL_letV' hw0 capG e (k .vz) ρ h

private theorem step_bindV {Γ : List (Ty lSig)} {a b : Ty lSig} {c : Comp lOps lIface Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 capG (bindV c k) ρ out) :
    ∃ x, InGsuppL hw0 capG c ρ x ∧ InGsuppL hw0 capG (k .vz) (envConsL x ρ) out :=
  inGsuppL_bind hw0 capG c (k .vz) ρ h

private theorem step_caseOptV {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ (.opt a)}
    {kn : Comp lOps lIface Γ b} {ks : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote} (h : InGsuppL hw0 capG (caseOptV e kn ks) ρ out) :
    ((mapExpr e).eval ρ = none ∧ InGsuppL hw0 capG kn ρ out) ∨
    ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppL hw0 capG (ks .vz) (envConsL v ρ) out :=
  inGsuppL_caseOpt hw0 capG e kn (ks .vz) ρ h

private def shcrSendAfterSamplers (S : Setup) (K_on K_ro : Nat)
    {Γ_s Γ_st Γ_d Γ_ekSk Γ_coins Γ_ephSk Γ_spqr Δ : List (Ty lSig)}
    (s : Var Γ_s shcrStTy) (st : Var Γ_st authStateTy) (d : Var Γ_d pauseTy)
    (ekSk : Var Γ_ekSk (B 32)) (coins : Var Γ_coins (B 32)) (ephSk : Var Γ_ephSk (B 32))
    (spqrCoins : Var Γ_spqr (B 32)) [Ext Γ_s Δ] [Ext Γ_st Δ] [Ext Γ_d Δ] [Ext Γ_ekSk Δ]
    [Ext Γ_coins Δ] [Ext Γ_ephSk Δ] [Ext Γ_spqr Δ] : Comp lOps lIface Δ SCS :=
  letV (pdBu (v d)) fun bu => bindV (checkSigsHC S K_on st bu) fun ok =>
  .iteC (.boolNot (v ok)) (.ret (.pair aNone (v s))) <|
  bindV (.queryPrim .kemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc) (.ret (.pair aNone (scUpd (v s) (cnt := .add (scCnt (v s)) (.litNat 1))))) fun sc =>
  letV (.pair (v ekSk) (.pair (v ephSk) (v spqrCoins))) fun ks =>
  bindV (shcrFinishSendKC K_on K_ro st d ks sc) fun out => shcrFinC s (pdSid (v d)) (buPqspkB (v bu)) sc out

private theorem shcrSendKC_eq (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    shcrSendKC S K_on K_ro opk s x =
      (.iteC (sendGuardE opk (v x)) (.ret (.pair aNone (v s))) <| letV (scBase (v s)) fun st =>
      bindV (preCheckHC S K_on opk st x) fun pc => caseOptV (v pc) (.ret (.pair aNone (v s))) fun d =>
      bindV .sampleBytes32 fun ekSk => bindV .sampleBytes32 fun coins =>
      bindV .sampleBytes32 fun ephSk => bindV .sampleBytes32 fun spqrCoins =>
      shcrSendAfterSamplers S K_on K_ro s st d ekSk coins ephSk spqrCoins : Comp lOps lIface Δ SCS) := by
  delta shcrSendKC shcrSendAfterSamplers; rfl

private theorem dynX_shcrSendAfterSamplers_le (S : Setup) (K_on K_ro : Nat)
    {Γ_s Γ_st Γ_d Γ_ekSk Γ_coins Γ_ephSk Γ_spqr Δ : List (Ty lSig)}
    (s : Var Γ_s shcrStTy) (st : Var Γ_st authStateTy) (d : Var Γ_d pauseTy)
    (ekSk : Var Γ_ekSk (B 32)) (coins : Var Γ_coins (B 32)) (ephSk : Var Γ_ephSk (B 32))
    (spqrCoins : Var Γ_spqr (B 32)) [Ext Γ_s Δ] [Ext Γ_st Δ] [Ext Γ_d Δ] [Ext Γ_ekSk Δ]
    [Ext Γ_coins Δ] [Ext Γ_ephSk Δ] [Ext Γ_spqr Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hdB : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v d)).eval ρ))
    (hekSkL : ((mapExpr (v ekSk)).eval ρ).length ≤ 32) (hcoinsL : ((mapExpr (v coins)).eval ρ).length ≤ 32)
    (hephSkL : ((mapExpr (v ephSk)).eval ρ).length ≤ 32) (hspqrL : ((mapExpr (v spqrCoins)).eval ρ).length ≤ 32) :
    dynX AG DS (trL hw0 (shcrSendAfterSamplers S K_on K_ro s st d ekSk coins ephSk spqrCoins)) ρ ≤
      checkSigsHCost w K_on L_qIk L_qSpk L_qPqspk L_qSig L_ecPk (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))) +
      (qBits2 w L_qPqspk 32 (capG (.inl .kemEncaps)) +
       shcrFinishSendCost w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk (capG (.inl .kemEncaps) / 9) L_pt capG) := by
  unfold shcrSendAfterSamplers letV caseOptV bindV; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_letV_zero' hw0 capG _ _ ρ le_rfl fun buV hbuV => ?_
  simp only [pdBu, eval_mapExpr_fst, eval_mapExpr_snd] at hbuV
  refine dynX_trL_bind_le hw0 capG _ _ _ (dynX_checkSigsHC_le hw0 capG S K_on _ _ _
      (L_kemPk := L_kemPk) (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
      (by shcr_ev hstVB) (by shcr_ev (hbuV ▸ hdB.bu_ik)) (by shcr_ev (hbuV ▸ hdB.bu_spk))
      (by shcr_ev (hbuV ▸ hdB.bu_spkSig)) (by shcr_ev (hbuV ▸ hdB.bu_pqspk)) (by shcr_ev (hbuV ▸ hdB.bu_pqspkSig)))
    fun _ _ => dynX_trL_ite_zero hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (le_of_zero_add_le <| dynX_q_kemEncaps_le hw0 capG _ _ (me := 0) le_rfl
      (by shcr_evf buPqspkB, (hbuV ▸ hdB.bu_pqspk)) (by shcr_ev hcoinsL)) fun enc henc =>
    dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun sc hscEq => ?_
  simp only [eval_mapExpr_v_vz] at hscEq
  have hsc1 := (gsupp_q_kemEncaps_len hw0 capG _ _ (hscEq ▸ henc)).1
  refine dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun ksV hksV => ?_
  simp only [eval_mapExpr_pair, eval_mapExpr_v_step] at hksV
  have hstVBMax := shcrBase_widenRoRt hstVB
    (Nat.le_max_left _ (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
    (Nat.le_max_left _ (max 32 (capG (.inl .x25519) / 9)))
  exact dynX_trL_bind_zero_tail hw0 capG _ _ _
    (dynX_shcrFinishSendKC_le hw0 capG K_on K_ro st d .vz .vz _ (L_kemSk := L_kemSk) (L_qPqspk := L_qPqspk) (L_qSig := L_qSig)
      (by shcr_ev hstVBMax) (by shcr_ev hdB) (by shcr_ev (hksV ▸ hekSkL)) (by shcr_ev (hksV ▸ hephSkL))
      (by shcr_ev (hksV ▸ hspqrL)) (by shcr_ev hsc1) (Nat.le_max_right _ _)
      ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩)
    fun _ _ => dynX_shcrFinC_eq_zero hw0 capG _ _ _ _ _ rfl rfl _

private theorem dynX_shcrSendKC_le (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk)
    (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.1.length ≤ L_qSig)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hPqspk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt)
    (hM1 : ((mapExpr (v x)).eval ρ).2.2.2.2.length ≤ L_pt) :
    dynX AG DS (trL hw0 (shcrSendKC S K_on K_ro opk s x)) ρ ≤
      shcrSendHCost w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt capG := by
  rw [shcrSendKC_eq]; unfold shcrSendHCost letV caseOptV bindV; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_sendGuardE_eq_zero hw0 capG opk (v x) rfl ρ).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun stV hstV => ?_
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV := hstV ▸ hs.base_ok
  refine dynX_trL_bind_le hw0 capG _ _ _ (dynX_preCheckHC_le hw0 capG S K_on opk .vz x _
      (L_kemPk := L_kemPk) (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
      (by shcr_ev hstVB) (by shcr_ev hIk) (by shcr_ev hSpk) (by shcr_ev hOpk) (by shcr_ev hM0)) fun pc hpc0 =>
    dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => Nat.zero_le _) fun d hdEq => ?_
  simp only [eval_mapExpr_v_vz] at hdEq
  have hdB := gsupp_preCheckHC_some hw0 capG S K_on opk .vz x _
    (L_kemPk := L_kemPk) (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
    (by shcr_ev hstVB) (by shcr_ev hIk) (by shcr_ev hSpk) (by shcr_ev hSpkSig) (by shcr_ev hOpk)
    (by shcr_ev hPqspk) (by shcr_ev hPqspkSig) (by shcr_ev hM0) (by shcr_ev hM1) (hdEq ▸ hpc0)
  rw [add_mul4]
  exact dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hek =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hco =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ heph =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hsp =>
    dynX_shcrSendAfterSamplers_le hw0 capG S K_on K_ro s .vz .vz .vz .vz .vz .vz _
      (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey) (by shcr_ev hstVB) (by shcr_ev hdB)
      (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ hek).le) (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ hco).le)
      (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ heph).le) (by shcr_ev (gsupp_sampleBytes32_len hw0 capG _ hsp).le)

private theorem gsupp_shcrSendAfterSamplers (S : Setup) (K_on K_ro : Nat)
    {Γ_s Γ_st Γ_d Γ_ekSk Γ_coins Γ_ephSk Γ_spqr Δ : List (Ty lSig)}
    (s : Var Γ_s shcrStTy) (st : Var Γ_st authStateTy) (d : Var Γ_d pauseTy)
    (ekSk : Var Γ_ekSk (B 32)) (coins : Var Γ_coins (B 32)) (ephSk : Var Γ_ephSk (B 32))
    (spqrCoins : Var Γ_spqr (B 32)) [Ext Γ_s Δ] [Ext Γ_st Δ] [Ext Γ_d Δ] [Ext Γ_ekSk Δ]
    [Ext Γ_coins Δ] [Ext Γ_ephSk Δ] [Ext Γ_spqr Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 capG (shcrSendAfterSamplers S K_on K_ro s st d ekSk coins ephSk spqrCoins) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 := by
  revert hout; delta shcrSendAfterSamplers; intro hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stShcrStay hw0 capG s _ _ (by shcr_ev hs) h
  obtain ⟨enc, henc, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, h⟩ | ⟨sc, hscEq, hout⟩
  · rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ h)]
    exact ⟨by shcr_evf scBase, hs.base_ok, by shcr_evf scTPk, hs.tpk_ok, by shcr_evf scTSk, hs.tsk_ok, by shcr_evf scRR, hs.rr_ok⟩
  simp only [eval_mapExpr_v_vz] at hscEq
  have hsc1 := (gsupp_q_kemEncaps_len hw0 capG _ _ (hscEq ▸ henc.mem)).1
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, hfinOut, hout⟩ := step_bindV hw0 capG hout
  have hfinB := gsupp_shcrFinishSendKC hw0 capG _ _ _ _ _ _ _ (by shcr_ev hstVB) (by shcr_ev hsc1) hRoFit hRtFit hfinOut
  exact gsupp_shcrFinC hw0 capG _ _ _ _ _ _ (by shcr_ev hs) (by shcr_ev hfinB) hout.mem

theorem gsupp_shcrSendKC (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) {out : (embedTy SCS).denote}
    (hout0 : InGsuppL hw0 capG (shcrSendKC S K_on K_ro opk s x) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 := by
  have hout := inGsuppL_congr hw0 capG (shcrSendKC_eq S K_on K_ro opk s x) hout0
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stShcrStay hw0 capG s _ ρ hs h
  obtain ⟨stV, hstV, hout⟩ := step_letV hw0 capG hout; simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV := hstV ▸ hs.base_ok
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stShcrStay hw0 capG s _ _ (by shcr_ev hs) h
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  exact gsupp_shcrSendAfterSamplers hw0 capG S K_on K_ro s .vz .vz .vz .vz .vz .vz _ (by shcr_ev hs) (by shcr_ev hstVB) hRoFit hRtFit hout

private theorem dynX_shcrResumeKC_le (K_on1 K_ro : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_ss L_pt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hd : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v d)).eval ρ))
    (hsc1 : ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss) :
    dynX AG DS (trL hw0 (shcrResumeKC K_on1 K_ro sc d s)) ρ ≤
      shcrResumeCost w K_on1 K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt capG := by
  unfold shcrResumeKC shcrResumeCost letV bindV; dsimp only [Comp.letC]
  refine dynX_trL_letV_zero' hw0 capG _ _ ρ le_rfl fun stV hstV => ?_
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVBMax := shcrBase_widenRoRt (hstV ▸ hs.base_ok)
    (Nat.le_max_left _ (32 + 4 * (capG (.inl .x25519) / 9) + L_ss))
    (Nat.le_max_left _ (max 32 (capG (.inl .x25519) / 9)))
  rw [add_mul3]
  refine dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hek =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ heph =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ hsp =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun ksV hksV => ?_
  simp only [eval_mapExpr_pair, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hksV
  exact dynX_trL_bind_zero_tail hw0 capG _ _ _
    (dynX_shcrFinishSendKC_le hw0 capG K_on1 K_ro _ _ _ _ _ (L_kemSk := L_kemSk) (L_qPqspk := L_qPqspk) (L_qSig := L_qSig)
      (by shcr_ev hstVBMax) (by shcr_ev hd)
      (by shcr_ev (hksV ▸ (gsupp_sampleBytes32_len hw0 capG _ hek).le))
      (by shcr_ev (hksV ▸ (gsupp_sampleBytes32_len hw0 capG _ heph).le))
      (by shcr_ev (hksV ▸ (gsupp_sampleBytes32_len hw0 capG _ hsp).le))
      (by shcr_ev hsc1) (Nat.le_max_right _ _)
      ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩)
    fun _ _ => dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_shcrFinC_eq_zero hw0 capG _ _ _ _ _ rfl rfl _)
      fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_shcrResumeKC (K_on1 K_ro : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_ss : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hsc1 : ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 capG (shcrResumeKC K_on1 K_ro sc d s) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 := by
  revert hout; delta shcrResumeKC; intro hout
  obtain ⟨stV, hstV, hout⟩ := step_letV hw0 capG hout; simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV := hstV ▸ hs.base_ok
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, hfinOut, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, hr, hout⟩ := step_bindV hw0 capG hout
  have hfinB := gsupp_shcrFinishSendKC hw0 capG _ _ _ _ _ _ _ (by shcr_ev hstVB) (by shcr_ev hsc1) hRoFit hRtFit hfinOut
  have hrB := gsupp_shcrFinC hw0 capG _ _ _ _ _ _ (by shcr_ev hs) (by shcr_ev hfinB) hr.mem
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  exact ⟨by shcr_evf scBase, hrB.base_ok, by shcr_evf scTPk, hrB.tpk_ok, by shcr_evf scTSk, hrB.tsk_ok, by shcr_evf scRR, hrB.rr_ok⟩

private theorem recvGuard_extract {b0 : Bool} {l1 l2 l3 : Nat}
    (h : (!((((b0 && decide (l1 = 32)) && decide (l2 = 32)) && decide (l3 = 32)))) = false) :
    l1 ≤ 32 ∧ l2 ≤ 32 ∧ l3 ≤ 32 := by
  cases h1 : decide (l1 = 32) <;> cases h2 : decide (l2 = 32) <;> cases h3 : decide (l3 = 32) <;> cases b0 <;> simp_all

section RecvTail
attribute [local irreducible] hkdfOrRoC rootRoC findHonestC

private theorem dynX_recvTailKC_le (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : Expr lOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qCt L_qPq L_qAeadCt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (zoSk : ewL hw0 capG oSk? ρ = 0) (hoSk : ∀ b, (mapExpr oSk?).eval ρ = some b → b.length ≤ 32)
    (hkSk : ((mapExpr (v kE)).eval ρ).1.length ≤ 32) (hkPk : ((mapExpr (v kE)).eval ρ).2.1.length ≤ L_ecPk)
    (hbSpkSk : ((mapExpr (v bE)).eval ρ).1.length ≤ 32) (hbPqSk : ((mapExpr (v bE)).eval ρ).2.2.2.1.length ≤ L_kemSk)
    (hIk32 : ((mapExpr (v x)).eval ρ).2.2.2.1.1.length ≤ 32) (hEk32 : ((mapExpr (v x)).eval ρ).2.2.2.1.2.1.length ≤ 32)
    (hEph32 : ((mapExpr (v x)).eval ρ).2.2.2.2.1.length ≤ 32) (hCt : ((mapExpr (v x)).eval ρ).2.2.2.1.2.2.2.2.2.length ≤ L_qCt)
    (hPq : ((mapExpr (v x)).eval ρ).2.2.2.2.2.1.length ≤ L_qPq) (hAct : ((mapExpr (v x)).eval ρ).2.2.2.2.2.2.length ≤ L_qAeadCt) :
    dynX AG DS (trL hw0 (recvTailKC S K_on K_ro opk st x kE bE oSk?)) ρ ≤
      recvTailCost w K_on K_ro L_ecPk L_kemSk L_qCt L_qPq L_qAeadCt capG := by
  unfold recvTailKC recvTailCost letV caseOptV bindV; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_letV_zero' hw0 capG oSk? _ ρ zoSk.le fun oSkV hoSkV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun msgV hmsgV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun hdrV hhdrV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ => ?_
  have hoSkVL : ∀ b, oSkV = some b → b.length ≤ 32 := hoSkV ▸ hoSk
  simp only [eval_mapExpr_snd, eval_mapExpr_v_step] at hmsgV; simp only [pmHdr, eval_mapExpr_fst, eval_mapExpr_v_vz] at hhdrV
  have hmEph : msgV.2.1.length ≤ 32 := hmsgV ▸ hEph32; have hmPq : msgV.2.2.1.length ≤ L_qPq := hmsgV ▸ hPq
  have hmAct : msgV.2.2.2.length ≤ L_qAeadCt := hmsgV ▸ hAct
  have hhIk : hdrV.1.length ≤ 32 := hhdrV ▸ hmsgV ▸ hIk32; have hhEk : hdrV.2.1.length ≤ 32 := hhdrV ▸ hmsgV ▸ hEk32
  have hhCt : hdrV.2.2.2.2.2.length ≤ L_qCt := hhdrV ▸ hmsgV ▸ hCt
  rw [add_mul2]
  refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_isCanonical_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf hdEkAPk, hhEk)) (Nat.zero_add _).le fun _ _ =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_isCanonical_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf pmEphAPk, hmEph)) (Nat.zero_add _).le fun _ _ =>
    dynX_trL_letV_le' hw0 capG _ _ _ (ewL_kyberCheckE_le hw0 capG K_on _ _ _ rfl rfl (by shcr_evf hdEkAPk, hhEk)) fun _ _ =>
    dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_kemDecaps_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf sbPqspkSk, hbPqSk) (by shcr_evf hdKemCt, hhCt)) (Nat.zero_add _).le fun ss? hss?0 =>
    dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => Nat.zero_le _) fun ss hssEq => ?_
  simp only [eval_mapExpr_v_vz] at hssEq
  have hssL := gsupp_q_kemDecaps_len hw0 capG _ _ (transport_prop (InGsuppL hw0 capG _ _) hssEq.symm ⟨hss?0⟩).mem
  clear hss?0 hssEq; rw [add_mul4_p]
  refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf sbSpkSk, hbSpkSk) (by shcr_evf hdIkAPk, hhIk)) (Nat.zero_add _).le fun _ hdh1 =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf peSecIKA0, hkSk) (by shcr_evf hdEkAPk, hhEk)) (Nat.zero_add _).le fun _ hdh2 =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf sbSpkSk, hbSpkSk) (by shcr_evf hdEkAPk, hhEk)) (Nat.zero_add _).le fun _ hdh3 =>
    dynX_trL_bind_le hw0 capG _ _ _ (m := qBits2 w 32 32 (capG (.inl .x25519)) + pbytesLitCost 32 0) ?_ fun dh4? hdh4?0 => ?_
  · cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)
    · simp only [↓reduceIte]
      refine dynX_trL_bind_zero_tail hw0 capG _ _ _ ((dynX_q_x25519_le hw0 capG _ _ (me := pbytesLitCost 32 0) (L₁ := 32) (L₂ := 32) ?_
        (by simp only [eval_mapExpr_pair]; exact eval_getDBytes_len_le _ _ fun b hb => hoSkVL b (by shcr_ev hb)) (by shcr_evf hdEkAPk, hhEk)).trans (by omega))
        fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le
      change ewL hw0 capG (getDBytes _) _ + 0 ≤ pbytesLitCost 32 0; rw [Nat.add_zero]
      exact (ewL_getDBytes_le hw0 capG _ _ (mo := 0) le_rfl).trans (Nat.zero_add _).le
  · have hdh1L := gsupp_q_x25519_len hw0 capG _ _ hdh1; have hdh2L := gsupp_q_x25519_len hw0 capG _ _ hdh2
    have hdh3L := gsupp_q_x25519_len hw0 capG _ _ hdh3
    have hdh4?L : ∀ b, dh4? = some b → b.length ≤ capG (.inl .x25519) / 9 := by
      have hdh4G : InGsuppL hw0 capG _ _ dh4? := ⟨hdh4?0⟩
      cases opk
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdh4G; have heq := inGsuppL_ret hw0 capG _ _ hdh4G
        simp only [Expr.noneE, eval_mapExpr_none] at heq; intro b hb; exact False.elim (not_some_eq_none (hb.symm.trans heq))
      · simp only [↓reduceIte] at hdh4G; obtain ⟨_, hdh4, hret⟩ := inGsuppL_bind hw0 capG _ _ _ hdh4G
        have heq := inGsuppL_ret hw0 capG _ _ hret; simp only [Expr.someE, eval_mapExpr_some, eval_mapExpr_v_vz] at heq
        intro b hb; cases Option.some.inj (hb.symm.trans heq); exact gsupp_q_x25519_len hw0 capG _ _ hdh4.mem
    let L_dh := capG (.inl .x25519) / 9; let L_ss := capG (.inl .kemDecaps) / 9
    let L_sec := 32 + L_dh + L_dh + L_dh + L_dh + L_ss
    refine dynX_trL_bind_le hw0 capG _ _ _
      (dynX_hkdfOrRoC_true_le hw0 capG K_ro st _ _ (msec := buildSecretsCost L_dh L_dh L_dh L_dh L_ss) (Lsec := L_sec)
        ((ewL_buildSecretsE_le hw0 capG _ _ _ _ _ _ (mdh4 := 0) (L1 := L_dh) (L2 := L_dh) (L3 := L_dh) (L4 := L_dh) (Lss := L_ss)
          rfl rfl rfl le_rfl rfl (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L)
          (fun b hb => hdh4?L b (by shcr_ev hb)) (by shcr_ev hssL)).trans (by omega))
        (eval_buildSecretsE_len_le _ _ _ _ _ _ (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L)
          (fun b hb => hdh4?L b (by shcr_ev hb)) (by shcr_ev hssL))) fun _ hdr => ?_
    have hdrL := gsupp_hkdfOrRoC_true_32 hw0 capG K_ro st _ _ (by shcr_ev hst) ⟨hdr⟩
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf sbSpkSk, hbSpkSk) (by shcr_evf pmEphAPk, hmEph)) (Nat.zero_add _).le fun _ hdhR =>
      dynX_trL_bind_le hw0 capG _ _ _ (dynX_rootRoC_le hw0 capG K_ro st _ _ _ rfl rfl (by shcr_ev hdrL.1) (by shcr_ev gsupp_q_x25519_len hw0 capG _ _ hdhR)) fun _ hrkOut => ?_
    have hrkOutL := gsupp_rootRoC_32 hw0 capG K_ro st _ _ _ (by shcr_ev hst) ⟨hrkOut⟩
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_chainKdfSeed_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hrkOutL.2)) (Nat.zero_add _).le fun _ hmkSeed =>
      dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_chainKdfNext_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hrkOutL.2)) (Nat.zero_add _).le fun _ _ =>
      dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_spqrInitRecv_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hdrL.2.2) (by shcr_evf pmPqMsg, hmPq)) (Nat.zero_add _).le fun sp? hsp?0 =>
      dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun _ hspEq => ?_
    simp only [eval_mapExpr_v_vz] at hspEq
    have hspL := gsupp_q_spqrInitRecv_len hw0 capG _ _ (transport_prop (InGsuppL hw0 capG _ _) hspEq.symm ⟨hsp?0⟩).mem
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_deriveMsgKeys_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev gsupp_q_chainKdfSeed_len hw0 capG _ _ hmkSeed) (fun b hb => hspL b (by shcr_ev hb))) (Nat.zero_add _).le fun _ hmk =>
      dynX_trL_bind_le hw0 capG _ _ _ (dynX_q_aeadDec_le hw0 capG _ _ (me := firstMsgADCost 32 L_ecPk 32 L_qPq)
        (by change 0 + (ewL hw0 capG (firstMsgADE _ _ _ _) _ + 0) ≤ _; rw [Nat.zero_add, Nat.add_zero]
            exact ewL_firstMsgADE_le hw0 capG _ _ _ _ _ rfl rfl rfl rfl (by shcr_evf hdIkAPk, hhIk) (by shcr_evf peIkAPk, hkPk) (by shcr_evf pmEphAPk, hmEph) (by shcr_evf pmPqMsg, hmPq))
        (by shcr_ev gsupp_q_deriveMsgKeys_len hw0 capG _ _ hmk)
        (eval_firstMsgADE_len_le _ _ _ _ _ (by shcr_evf hdIkAPk, hhIk) (by shcr_evf peIkAPk, hkPk) (by shcr_evf pmEphAPk, hmEph) (by shcr_evf pmPqMsg, hmPq))
        (by shcr_evf pmAeadCt, hmAct)) fun _ _ =>
      dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun _ _ =>
        dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_findHonestC_le hw0 capG S K_on st _ _ rfl (by shcr_evf hdIkAPk, hhIk) fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1)
          fun _ _ => dynX_trL_letV_zero hw0 capG _ _ _ (by cases opk <;> exact (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private def recvTailAfterRk (S : Setup) (K_on : Nat) (opk : Bool)
    {Γ_st Γ_kE Γ_msg Γ_hdr Γ_kjo Γ_kc Γ_dr Γ_rk Δ : List (Ty lSig)}
    (st : Var Γ_st authStateTy) (kE : Var Γ_kE principalEntryTy) (msg : Var Γ_msg preKeyMsgTy)
    (hdr : Var Γ_hdr handshakeHdrTy) (kjo : Var Γ_kjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γ_kc (.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))))
    (dr : Var Γ_dr roDrLTy) (rkOut : Var Γ_rk rtOutLTy) [Ext Γ_st Δ] [Ext Γ_kE Δ] [Ext Γ_msg Δ]
    [Ext Γ_hdr Δ] [Ext Γ_kjo Δ] [Ext Γ_kc Δ] [Ext Γ_dr Δ] [Ext Γ_rk Δ] : Comp lOps lIface Δ RS :=
  bindV (.queryPrim .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
  bindV (.queryPrim .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
  bindV (.queryPrim (.spqrInitRecv 32 authMaxWireLen) (.pair (.snd (.snd (.fst (v dr)))) (pmPqMsg (v msg)))) fun sp? =>
  caseOptV (v sp?) (.ret (rs aNone (stUpd (v st) (ro := .snd (v dr)) (root := .snd (v rkOut))))) fun sp =>
  bindV (.queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v sp)))) fun mk =>
  bindV (.queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
      (.pair (v mk) (.pair (firstMsgADE (hdIkAPk (v hdr)) (peIkAPk (v kE)) (pmEphAPk (v msg)) (pmPqMsg (v msg))) (pmAeadCt (v msg))))) fun pt? =>
  caseOptV (v pt?) (.ret (rs aNone (stUpd (v st) (ro := .snd (v dr)) (root := .snd (v rkOut))))) fun pt =>
  bindV (findHonestC S K_on st (hdIkAPk (v hdr))) fun snd? =>
  letV (if opk then
      stUpd (v st) (opks := eMap K_on (stOpks (v st)) fun e =>
          .ite (nat3Eq (.fst (v e)) (v kjo)) (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
        (usedO := .listCons (v kjo) (stUsedO (v st))) (kyb := .snd (v kc)) (ro := .snd (v dr)) (root := .snd (v rkOut))
    else stUpd (v st) (usedN := .listCons (v kjo) (stUsedN (v st))) (kyb := .snd (v kc)) (ro := .snd (v dr)) (root := .snd (v rkOut))) fun st' =>
  .ret (rs (eCaseOpt (v snd?) (aRecvUnfresh (.fst (v dr)) (.fst (.fst (v rkOut))) (v ck11) (v pt)) fun _ => aRecvHonest) (v st'))

private def recvTailAfterSs (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ_st Γ_kE Γ_bE Γ_oSk Γ_msg Γ_hdr Γ_kjo Γ_kc Γ_ss Δ : List (Ty lSig)}
    (st : Var Γ_st authStateTy) (kE : Var Γ_kE principalEntryTy) (bE : Var Γ_bE spkBundleEntryTy)
    (oSk? : Var Γ_oSk (.opt (B 32))) (msg : Var Γ_msg preKeyMsgTy) (hdr : Var Γ_hdr handshakeHdrTy)
    (kjo : Var Γ_kjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γ_kc (.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))))
    (ss : Var Γ_ss (B 32)) [Ext Γ_st Δ] [Ext Γ_kE Δ] [Ext Γ_bE Δ] [Ext Γ_oSk Δ] [Ext Γ_msg Δ]
    [Ext Γ_hdr Δ] [Ext Γ_kjo Δ] [Ext Γ_kc Δ] [Ext Γ_ss Δ] : Comp lOps lIface Δ RS :=
  bindV (.queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdIkAPk (v hdr)))) fun dh1 =>
  bindV (.queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdEkAPk (v hdr)))) fun dh2 =>
  bindV (.queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdEkAPk (v hdr)))) fun dh3 =>
  bindV (if opk then bindV (.queryPrim .x25519 (.pair (getDBytes (v oSk?)) (hdEkAPk (v hdr)))) fun dh4 => .ret (.someE (v dh4)) else .ret .noneE) fun dh4? =>
  bindV (hkdfOrRoC K_ro true st (buildSecretsE (v dh1) (v dh2) (v dh3) (v dh4?) (v ss))) fun dr =>
  bindV (.queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pmEphAPk (v msg)))) fun dhR =>
  bindV (rootRoC K_ro st (.fst (.fst (v dr))) (v dhR)) fun rkOut =>
  recvTailAfterRk S K_on opk st kE msg hdr kjo kc dr rkOut

private theorem recvTailKC_eq (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) (kE : Var Γ₃ principalEntryTy)
    (bE : Var Γ₄ spkBundleEntryTy) (oSk? : Expr lOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    recvTailKC S K_on K_ro opk st x kE bE oSk? =
      (letV oSk? fun oSk? => letV (.snd (.snd (.snd (v x)))) fun msg => letV (pmHdr (v msg)) fun hdr =>
      letV (.pair (.fst (v x)) (.pair (.fst (.snd (v x))) (.fst (.snd (.snd (v x)))))) fun kjo =>
      bindV (.queryPrim .isCanonical (hdEkAPk (v hdr))) fun can =>
      bindV (.queryPrim .isCanonical (pmEphAPk (v msg))) fun canE =>
      letV (kyberCheckE K_on (stKyb (v st)) (.pair (.fst (v x)) (.pair (hdPqspkId (v hdr)) (.pair (hdSpkId (v hdr)) (hdEkAPk (v hdr)))))) fun kc =>
      .iteC (.boolOr (.boolOr (.boolNot (.fst (v kc))) (.boolNot (v can))) (.boolNot (v canE))) (.ret (rs aNone (v st))) <|
      bindV (.queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdKemCt (v hdr)))) fun ss? =>
      caseOptV (v ss?) (.ret (rs aNone (v st))) fun ss =>
      recvTailAfterSs S K_on K_ro opk st kE bE oSk? msg hdr kjo kc ss : Comp lOps lIface Δ RS) := by
  delta recvTailKC recvTailAfterSs recvTailAfterRk; rfl

private theorem gsupp_recvTailAfterRk_core (S : Setup) (K_on : Nat) (opk : Bool)
    {Γ_st Γ_kE Γ_msg Γ_hdr Γ_kjo Γ_kc Γ_dr Γ_rk Δ : List (Ty lSig)}
    (st : Var Γ_st authStateTy) (kE : Var Γ_kE principalEntryTy) (msg : Var Γ_msg preKeyMsgTy)
    (hdr : Var Γ_hdr handshakeHdrTy) (kjo : Var Γ_kjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γ_kc (.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))))
    (dr : Var Γ_dr roDrLTy) (rkOut : Var Γ_rk rtOutLTy) [Ext Γ_st Δ] [Ext Γ_kE Δ] [Ext Γ_msg Δ]
    [Ext Γ_hdr Δ] [Ext Γ_kjo Δ] [Ext Γ_kc Δ] [Ext Γ_dr Δ] [Ext Γ_rk Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hdr32 : ((mapExpr (v dr)).eval ρ).1.1.length ≤ 32 ∧ ((mapExpr (v dr)).eval ρ).1.2.1.length ≤ 32 ∧ ((mapExpr (v dr)).eval ρ).1.2.2.length ≤ 32)
    (hrk32 : ((mapExpr (v rkOut)).eval ρ).1.1.length ≤ 32) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 capG (recvTailAfterRk S K_on opk st kE msg hdr kjo kc dr rkOut) ρ out) :
    ShcrRecvRespSpec capG out.1 ∧
    ((∀ e ∈ ((mapExpr (v dr)).eval ρ).2, e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32) →
      (∀ e ∈ ((mapExpr (v rkOut)).eval ρ).2, e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32) →
      ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2) := by
  revert hout; delta recvTailAfterRk; intro hout
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨ck11, hck11, hout⟩ := step_bindV hw0 capG hout
  have hck11L := gsupp_q_chainKdfNext_len hw0 capG _ _ hck11.mem
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, h⟩ | ⟨_, _, hout⟩
  · have hret := inGsuppL_ret hw0 capG _ _ h
    refine ⟨.inl (congrArg Prod.fst hret), fun hro hrt => ?_⟩
    have hs := congrArg Prod.snd hret; rw [rs, eval_mapExpr_pair] at hs; dsimp only at hs
    rw [hs]; dsimp only [stUpd]
    exact shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
      (by shcr_evf stSpks, hst.spks_ok) (by shcr_evf stOpks, hst.opks_ok) (by shcr_ev hro) (by shcr_ev hrt)
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨pt?, hpt?, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, h⟩ | ⟨pt, hptEq, hout⟩
  · have hret := inGsuppL_ret hw0 capG _ _ h
    refine ⟨.inl (congrArg Prod.fst hret), fun hro hrt => ?_⟩
    have hs := congrArg Prod.snd hret; rw [rs, eval_mapExpr_pair] at hs; dsimp only at hs
    rw [hs]; dsimp only [stUpd]
    exact shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
      (by shcr_evf stSpks, hst.spks_ok) (by shcr_evf stOpks, hst.opks_ok) (by shcr_ev hro) (by shcr_ev hrt)
  simp only [eval_mapExpr_v_vz] at hptEq
  have hptL := gsupp_q_aeadDec_len hw0 capG _ _ (transport_prop (InGsuppL hw0 capG _ _) hptEq.symm hpt?).mem
  obtain ⟨snd?, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨st'V, hst'V, hout⟩ := step_letV hw0 capG hout
  have hret := inGsuppL_ret hw0 capG _ _ hout; constructor
  · have hf := congrArg Prod.fst hret
    simp only [rs, eval_mapExpr_pair, eval_mapExpr_eCaseOpt, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hf
    rw [hf]; cases snd? with
    | some _ => exact .inr (.inl rfl)
    | none =>
        refine .inr (.inr ⟨((mapExpr (v dr)).eval ρ).1, ((mapExpr (v rkOut)).eval ρ).1.1, ck11, pt,
          ?_, hdr32.1, hdr32.2.1, hdr32.2.2, hrk32, hck11L, hptL⟩)
        simp only [aRecvUnfresh, eval_mapExpr_inl, eval_mapExpr_inr, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_step, eval_mapExpr_v_vz]
  · intro hro hrt
    have hs := congrArg Prod.snd hret; simp only [rs, eval_mapExpr_pair, eval_mapExpr_v_vz] at hs
    rw [hs, hst'V]; cases opk
    · dsimp only [Bool.false_eq_true, ↓reduceIte, stUpd]
      exact shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
        (by shcr_evf stSpks, hst.spks_ok) (by shcr_evf stOpks, hst.opks_ok) (by shcr_ev hro) (by shcr_ev hrt)
    · dsimp only [↓reduceIte, stUpd]
      refine shcrBaseKeyBounds_stMk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by shcr_evf stPrin, hst.prin_ok)
        (by shcr_evf stSpks, hst.spks_ok) ?_ (by shcr_ev hro) (by shcr_ev hrt)
      intro o ho; change o ∈ List.map _ (List.take K_on (((mapExpr (v st)).eval _).2.2.2.2.1)) at ho
      simp only [eval_mapExpr_v_step] at ho; obtain ⟨q, hqTake, rfl⟩ := List.mem_map.mp ho
      have hqok := hst.opks_ok q (List.mem_of_mem_take hqTake)
      dsimp only [oeUpd, oeMk, oeOpkSk, oeOpkPk, mapExpr, Expr.eval, Env.get, envConsL]; split_ifs <;> exact hqok

private theorem gsupp_recvTailAfterSs_core (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ_st Γ_kE Γ_bE Γ_oSk Γ_msg Γ_hdr Γ_kjo Γ_kc Γ_ss Δ : List (Ty lSig)}
    (st : Var Γ_st authStateTy) (kE : Var Γ_kE principalEntryTy) (bE : Var Γ_bE spkBundleEntryTy)
    (oSk? : Var Γ_oSk (.opt (B 32))) (msg : Var Γ_msg preKeyMsgTy) (hdr : Var Γ_hdr handshakeHdrTy)
    (kjo : Var Γ_kjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γ_kc (.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))))
    (ss : Var Γ_ss (B 32)) [Ext Γ_st Δ] [Ext Γ_kE Δ] [Ext Γ_bE Δ] [Ext Γ_oSk Δ] [Ext Γ_msg Δ]
    [Ext Γ_hdr Δ] [Ext Γ_kjo Δ] [Ext Γ_kc Δ] [Ext Γ_ss Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 capG (recvTailAfterSs S K_on K_ro opk st kE bE oSk? msg hdr kjo kc ss) ρ out) :
    ShcrRecvRespSpec capG out.1 ∧
    (((mapExpr (v ss)).eval ρ).length ≤ capG (.inl .kemDecaps) / 9 →
      32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey →
      (32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) →
      ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2) := by
  revert hout; delta recvTailAfterSs; intro hout
  obtain ⟨_, hdh1, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, hdh2, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨_, hdh3, hout⟩ := step_bindV hw0 capG hout; obtain ⟨dh4?, hdh4G, hout⟩ := step_bindV hw0 capG hout
  have hdh1L := gsupp_q_x25519_len hw0 capG _ _ hdh1.mem; have hdh2L := gsupp_q_x25519_len hw0 capG _ _ hdh2.mem
  have hdh3L := gsupp_q_x25519_len hw0 capG _ _ hdh3.mem
  have hdh4?L : ∀ b, dh4? = some b → b.length ≤ capG (.inl .x25519) / 9 := by
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdh4G; have heq := inGsuppL_ret hw0 capG _ _ hdh4G
      simp only [Expr.noneE, eval_mapExpr_none] at heq; intro b hb; exact False.elim (not_some_eq_none (hb.symm.trans heq))
    · simp only [↓reduceIte] at hdh4G; obtain ⟨_, hdh4, hret⟩ := step_bindV hw0 capG hdh4G
      have heq := inGsuppL_ret hw0 capG _ _ hret; simp only [Expr.someE, eval_mapExpr_some, eval_mapExpr_v_vz] at heq
      intro b hb; cases Option.some.inj (hb.symm.trans heq); exact gsupp_q_x25519_len hw0 capG _ _ hdh4.mem
  obtain ⟨_, hdr', hout⟩ := step_bindV hw0 capG hout; have hdr32 := gsupp_hkdfOrRoC_true_32 hw0 capG K_ro st _ _ (by shcr_ev hst) hdr'
  obtain ⟨_, hdhR, hout⟩ := step_bindV hw0 capG hout; have hdhRL := gsupp_q_x25519_len hw0 capG _ _ hdhR.mem
  obtain ⟨_, hrkOut, hout⟩ := step_bindV hw0 capG hout; have hrk32 := gsupp_rootRoC_32 hw0 capG K_ro st _ _ _ (by shcr_ev hst) hrkOut
  have hcore := gsupp_recvTailAfterRk_core hw0 capG S K_on opk st kE msg hdr kjo kc .vz .vz _
    (by shcr_ev hst) (by shcr_ev hdr32) (by shcr_ev hrk32.1) hout
  refine ⟨hcore.1, fun hssL hRoFit hRtFit => hcore.2 ?_ ?_⟩
  · have hdrL := gsupp_hkdfOrRoC_true hw0 capG K_ro st _ _ (L_roKey := L_roKey)
      ((eval_buildSecretsE_len_le _ _ _ _ _ _ (L1 := capG (.inl .x25519) / 9) (L2 := capG (.inl .x25519) / 9)
        (L3 := capG (.inl .x25519) / 9) (L4 := capG (.inl .x25519) / 9) (Lss := capG (.inl .kemDecaps) / 9)
        (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L) (fun b hb => hdh4?L b (by shcr_ev hb)) (by shcr_ev hssL)).trans (by omega))
      (by shcr_ev hst.ro_ok) hdr'.mem
    shcr_ev hdrL.2
  · have hrkL := gsupp_rootRoC hw0 capG K_ro st _ _ _
      (by shcr_ev (hdr32.1.trans hRtFit.1)) (by shcr_ev (hdhRL.trans hRtFit.2)) (by shcr_ev hst.root_ok) hrkOut.mem
    shcr_ev hrkL.2

private theorem gsupp_recvTailKC_core (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : Expr lOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout0 : InGsuppL hw0 capG (recvTailKC S K_on K_ro opk st x kE bE oSk?) ρ out) :
    ShcrRecvRespSpec capG out.1 ∧
    (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey →
      (32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) →
      ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2) := by
  have hout := inGsuppL_congr hw0 capG (recvTailKC_eq S K_on K_ro opk st x kE bE oSk?) hout0
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩
  · exact ⟨.inl (congrArg Prod.fst (inGsuppL_ret hw0 capG _ _ h)), fun _ _ => stBaseStay hw0 capG st _ _ (by shcr_ev hst) h⟩
  obtain ⟨ss?, hss?, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, h⟩ | ⟨ss, hssEq, hout⟩
  · exact ⟨.inl (congrArg Prod.fst (inGsuppL_ret hw0 capG _ _ h)), fun _ _ => stBaseStay hw0 capG st _ _ (by shcr_ev hst) h⟩
  simp only [eval_mapExpr_v_vz] at hssEq
  have hssL := gsupp_q_kemDecaps_len hw0 capG _ _ (hssEq ▸ hss?.mem)
  have hcore := gsupp_recvTailAfterSs_core hw0 capG S K_on K_ro opk st kE bE .vz .vz .vz .vz .vz .vz _ (by shcr_ev hst) hout
  exact ⟨hcore.1, fun hRo hRt => hcore.2 (by shcr_ev hssL) hRo hRt⟩

theorem gsupp_recvTailKC_resp_spec (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : Expr lOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout0 : InGsuppL hw0 capG (recvTailKC S K_on K_ro opk st x kE bE oSk?) ρ out) :
    ShcrRecvRespSpec capG out.1 :=
  (gsupp_recvTailKC_core hw0 capG S K_on K_ro opk st x kE bE oSk? ρ hst hout0).1

end RecvTail

private theorem dynX_recvKB_le (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb1 Nb2 L_qCt L_qPq L_qAeadCt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hNb1 : bits ((mapExpr (v x)).eval ρ).2.1 ≤ Nb1) (hNb2 : bits ((mapExpr (v x)).eval ρ).2.2.1 ≤ Nb2)
    (hCt : ((mapExpr (v x)).eval ρ).2.2.2.1.2.2.2.2.2.length ≤ L_qCt)
    (hPq : ((mapExpr (v x)).eval ρ).2.2.2.2.2.1.length ≤ L_qPq)
    (hAct : ((mapExpr (v x)).eval ρ).2.2.2.2.2.2.length ≤ L_qAeadCt) :
    dynX AG DS (trL hw0 (recvKB S K_on K_ro opk st x)) ρ ≤
      recvCost w K_on K_ro L_ecPk L_kemSk Nb1 Nb2 L_qCt L_qPq L_qAeadCt capG := by
  unfold recvKB recvCost recvGuardCost letV caseOptV bindV; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_letV_zero' hw0 capG _ _ ρ le_rfl fun msgV hmsgV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun hdrV hhdrV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
    dynX_trL_ite_le hw0 capG _ _ _ _ ?_ (fun _ => Nat.zero_le _) fun hg => ?_
  · simp only [Expr.boolNot, Expr.boolAnd, natEq, Expr.litNat, ewL_not, ewL_and, ewL_eqN, ewL_nat, Nat.add_zero]
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (b := 0 + pu32OfNatCost Nb1 + pu32EqCost) (d := 0 + pu32OfNatCost Nb1 + pu32EqCost) ?_ ?_)
      (d := 0 + pu32OfNatCost Nb2 + pu32EqCost) ?_) (d := 0 + pbytesLenCost) (ewL_bytesLen_le hw0 capG _ _ (ma := 0) le_rfl))
      (d := 0 + pbytesLenCost) (ewL_bytesLen_le hw0 capG _ _ (ma := 0) le_rfl))
      (d := 0 + pbytesLenCost) (ewL_bytesLen_le hw0 capG _ _ (ma := 0) le_rfl)) (by omega)
    · refine ewL_u32Beq_le hw0 capG _ _ _ (ma := 0) (mb := pu32OfNatCost Nb1) le_rfl ?_
      rw [← Nat.zero_add (pu32OfNatCost Nb1)]; exact ewL_u32OfNat_le hw0 capG _ _ (mk := 0) le_rfl (by shcr_ev hNb1)
    · refine ewL_u32Beq_le hw0 capG _ _ _ (ma := 0) (mb := pu32OfNatCost Nb1) le_rfl ?_
      rw [← Nat.zero_add (pu32OfNatCost Nb1)]; exact ewL_u32OfNat_le hw0 capG _ _ (mk := 0) le_rfl (by shcr_ev hNb1)
    · cases opk
      · exact (ewL_optU32Eq_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl).trans (by omega)
      · refine ewL_optU32Eq_le hw0 capG _ _ _ (ma := 0) (mb := pu32OfNatCost Nb2) le_rfl ?_
        simp only [Expr.someE]; rw [← Nat.zero_add (pu32OfNatCost Nb2)]
        exact ewL_u32OfNat_le hw0 capG _ _ (mk := 0) le_rfl (by shcr_ev hNb2)
  · simp only [Expr.boolNot, Expr.boolAnd, natEq, Expr.litNat, eval_mapExpr_not, eval_mapExpr_and,
      eval_mapExpr_eqN, eval_mapExpr_bytesLen, eval_mapExpr_nat] at hg
    obtain ⟨hhIk0, hhEk0, hmEph0⟩ := recvGuard_extract hg
    simp only [hdIkAPk, hdEkAPk, pmEphAPk, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hhIk0 hhEk0 hmEph0
    simp only [eval_mapExpr_snd] at hmsgV; simp only [pmHdr, eval_mapExpr_fst, eval_mapExpr_v_vz] at hhdrV
    have hIk32 : ((mapExpr (v x)).eval ρ).2.2.2.1.1.length ≤ 32 := hmsgV.symm ▸ hhdrV.symm ▸ hhIk0
    have hEk32 : ((mapExpr (v x)).eval ρ).2.2.2.1.2.1.length ≤ 32 := hmsgV.symm ▸ hhdrV.symm ▸ hhEk0
    have hEph32 : ((mapExpr (v x)).eval ρ).2.2.2.2.1.length ≤ 32 := hmsgV.symm ▸ hmEph0
    refine dynX_trL_ite_zero hw0 capG _ _ _ _ (by cases opk <;> exact (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) (fun _ => Nat.zero_le _) fun _ =>
      dynX_trL_bind_le hw0 capG _ _ _ (dynX_koskSenderOkC_le hw0 capG S K_on st _ _ rfl (by shcr_evf hdIkAPk, hhIk0) fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1) fun _ _ =>
      dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun _ =>
      dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun kE hkE =>
      dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun bE hbE =>
      dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun kE' hkE' => dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun bE' hbE' => ?_
    have hkEok := hst.prin_ok kE (by have h := mapExpr_eFind_mem _ _ _ _ hkE; simp only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at h; exact h)
    have hbEok := hst.spks_ok bE (by have h := mapExpr_eFind_mem _ _ _ _ hbE; simp only [stSpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at h; exact h)
    simp only [eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hkE' hbE'
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact dynX_recvTailKC_le hw0 capG S K_on K_ro false st x _ _ _ _ (L_kemPk := L_kemPk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
        (by shcr_ev hst) rfl (fun _ h => nomatch h) (by shcr_ev (hkE' ▸ hkEok.1)) (by shcr_ev (hkE' ▸ hkEok.2.1))
        (by shcr_ev (hbE' ▸ hbEok.1)) (by shcr_ev (hbE' ▸ hbEok.2.2.1)) (by shcr_ev hIk32) (by shcr_ev hEk32)
        (by shcr_ev hEph32) (by shcr_ev hCt) (by shcr_ev hPq) (by shcr_ev hAct)
    · simp only [↓reduceIte]
      refine dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun oE hoE =>
        dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun _ => ?_
      have hoEok := (hst.opks_ok oE (by have h := mapExpr_eFind_mem _ _ _ _ hoE; simp only [stOpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at h; exact h)).1
      exact dynX_recvTailKC_le hw0 capG S K_on K_ro true st x _ _ _ _ (L_kemPk := L_kemPk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
        (by shcr_ev hst) (ewL_eq_zero_of_noOp hw0 capG _ rfl _)
        (fun b hb => by simp only [Expr.someE, oeOpkSk, eval_mapExpr_some, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_vz] at hb; cases Option.some.inj hb; exact hoEok)
        (by shcr_ev (hkE' ▸ hkEok.1)) (by shcr_ev (hkE' ▸ hkEok.2.1)) (by shcr_ev (hbE' ▸ hbEok.1))
        (by shcr_ev (hbE' ▸ hbEok.2.2.1)) (by shcr_ev hIk32) (by shcr_ev hEk32) (by shcr_ev hEph32)
        (by shcr_ev hCt) (by shcr_ev hPq) (by shcr_ev hAct)

private theorem gsupp_recvKB (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 capG (recvKB S K_on K_ro opk st x) ρ out) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2 := by
  unfold recvKB letV caseOptV bindV at hout; dsimp only [Comp.letC, Comp.iteC] at hout
  obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ ρ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
  obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout; obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte] at hout
    exact (gsupp_recvTailKC_core hw0 capG S K_on K_ro false st x _ _ _ _ (by shcr_ev hst) hout).2 hRoFit hRtFit
  · simp only [↓reduceIte] at hout
    rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
    rcases inGsuppL_ite hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, hout⟩; · exact stBaseStay hw0 capG st _ _ (by shcr_ev hst) h
    exact (gsupp_recvTailKC_core hw0 capG S K_on K_ro true st x _ _ _ _ (by shcr_ev hst) hout).2 hRoFit hRtFit

theorem dynX_shcrAcceptKB_le (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb1 Nb2 L_qCt L_qPq L_qAeadCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hNb1 : bits ((mapExpr (v x)).eval ρ).2.1 ≤ Nb1) (hNb2 : bits ((mapExpr (v x)).eval ρ).2.2.1 ≤ Nb2)
    (hCt : ((mapExpr (v x)).eval ρ).2.2.2.1.2.2.2.2.2.length ≤ L_qCt)
    (hPq : ((mapExpr (v x)).eval ρ).2.2.2.2.2.1.length ≤ L_qPq)
    (hAct : ((mapExpr (v x)).eval ρ).2.2.2.2.2.2.length ≤ L_qAeadCt) :
    dynX AG DS (trL hw0 (shcrAcceptKB S K_on K_ro opk s x)) ρ ≤
      shcrAcceptCost w K_on K_ro L_ecPk L_kemSk Nb1 Nb2 L_qCt L_qPq L_qAeadCt capG := by
  unfold shcrAcceptKB shcrAcceptCost letV caseOptV bindV; dsimp only [Comp.letC]
  have hsBaseMax := shcrBase_widenRoRt hs.base_ok
    (Nat.le_max_left _ (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9))
    (Nat.le_max_left _ (max 32 (capG (.inl .x25519) / 9)))
  refine dynX_trL_bind_inGsuppL hw0 capG _ _ ρ (dynX_onBase_le hw0 capG s _ ρ <|
      dynX_recvKB_le hw0 capG S K_on K_ro opk _ _ _ (L_kemPk := L_kemPk) (by shcr_ev hsBaseMax)
        (by shcr_ev hNb1) (by shcr_ev hNb2) (by shcr_ev hCt) (by shcr_ev hPq) (by shcr_ev hAct)) fun r hr =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun hdrV hhdrV =>
    dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun bE hbE => ?_
  have hrBase := (gsupp_onBase hw0 capG s _ ρ (fun _ hrs => gsupp_recvKB hw0 capG S K_on K_ro opk _ _ _ (by shcr_ev hsBaseMax)
    (Nat.le_max_right _ _) ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩ hrs) hr).1
  simp only [pmHdr, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hhdrV
  have hbPqSk : bE.2.2.2.2.1.length ≤ L_kemSk := (hrBase.spks_ok bE (by
    have h := mapExpr_eFind_mem _ _ _ _ hbE; simp only [stSpks, scBase, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at h; exact h)).2.2.1
  exact dynX_trL_bind_zero_tail hw0 capG _ _ _ (le_of_zero_add_le <| dynX_q_kemDecaps_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf sbPqspkSk, hbPqSk) (by shcr_evf hdKemCt, (hhdrV ▸ hCt)))
    fun _ _ => dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => Nat.zero_le _) fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

theorem gsupp_shcrAcceptKB (S : Setup) (K_on K_ro : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hCtRr : ((mapExpr (v x)).eval ρ).2.2.2.1.2.2.2.2.2.length ≤ L_rrCt)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 capG (shcrAcceptKB S K_on K_ro opk s x) ρ out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2 := by
  unfold shcrAcceptKB letV caseOptV bindV at hout; dsimp only [Comp.letC] at hout
  obtain ⟨r, hr, hout⟩ := inGsuppL_bind hw0 capG _ _ ρ hout
  obtain ⟨hrBase, hrTl⟩ := gsupp_onBase hw0 capG s _ ρ (fun _ hrs => gsupp_recvKB hw0 capG S K_on K_ro opk _ _ _ (by shcr_ev hs.base_ok) hRoFit hRtFit hrs) hr
  have hrSt : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt r.2 := ⟨hrBase, hrTl ▸ hs.tpk_ok, hrTl ▸ hs.tsk_ok, hrTl ▸ hs.rr_ok⟩
  obtain ⟨hdrV, hhdrV, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout
  simp only [pmHdr, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hhdrV
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩
  · exact transport_prop _ (by simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ h)) hrSt
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hout with ⟨_, h⟩ | ⟨_, _, hout⟩
  · exact transport_prop _ (by simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ h)) hrSt
  rw [congrArg Prod.snd (inGsuppL_ret hw0 capG _ _ hout)]
  refine ⟨by shcr_evf scBase, hrSt.base_ok, by shcr_evf scTPk, hrSt.tpk_ok, by shcr_evf scTSk, hrSt.tsk_ok, ?_⟩
  rintro rec (_ | ⟨_, hrec⟩); · exact hhdrV ▸ hCtRr
  simp only [scRR, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hrec; exact hrSt.rr_ok rec hrec

private theorem gsupp_syncShcrShadowRespC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    {out : (Ty.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)).denote}
    (hout : InGsuppShcr hw0 capG (syncShcrShadowRespC cap scsE roBothE) ρ out) :
    out.2.1 = (scsE.eval ρ).2 := by
  unfold syncShcrShadowRespC at hout
  obtain ⟨_, hp0, h1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, h2⟩ := inGsuppShcr_bind hw0 capG _ _ _ h1
  have hp0Eq := inGsuppShcr_ret hw0 capG _ _ hp0; have h2Eq := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ h2)
  dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1] at hp0Eq h2Eq; exact h2Eq.trans (congrArg (fun p => p.1.2) hp0Eq)

private theorem gsupp_roBaseShadowArmC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey (sE.eval ρ).1)
    (hsec : (secE.eval ρ).length ≤ L_roKey) {out : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hout : InGsuppShcr hw0 capG (roBaseShadowArmC aiAuthPrim cap sE secE) ρ out) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2.1 := by
  unfold roBaseShadowArmC roShadowStepC at hout
  obtain ⟨_, hp0, h1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout; obtain ⟨stepOut, hstep, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ h1
  have hp0Eq := inGsuppShcr_ret hw0 capG _ _ hp0; have hretEq := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)
  dsimp only [Expr.eval, env_get_zero, env_get_succ] at hp0Eq
  have hroStep : ∀ e ∈ stepOut.2.1, e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32 := by
    obtain ⟨_, hq0, hs1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hstep; have hq0Eq := inGsuppShcr_ret hw0 capG _ _ hq0
    obtain ⟨_, _, hs2⟩ := inGsuppShcr_bind hw0 capG _ _ _ hs1
    rcases inGsuppShcr_caseOpt hw0 capG _ _ _ _ hs2 with ⟨_, hmiss⟩ | ⟨_, _, hhit⟩
    · obtain ⟨_, hdk, hs3⟩ := inGsuppShcr_bind hw0 capG _ _ _ hmiss; obtain ⟨_, _, hs4⟩ := inGsuppShcr_bind hw0 capG _ _ _ hs3
      have hdkL := gsupp_sampleDrKey96_len hw0 capG _ hdk.mem; have hfin := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hs4)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, baseRoCacheE, liftExpr1, stRo, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk1_zero, env_get_zero, env_get_succ] at hq0Eq hfin
      rw [hfin, congrArg Prod.fst hq0Eq, congrArg (fun q => q.2.2.1) hq0Eq, hp0Eq]
      rintro e (_ | ⟨_, he⟩); · exact ⟨hsec, hdkL.1.le, hdkL.2.1.le, hdkL.2.2.le⟩
      exact hst.ro_ok e he
    · have hfin := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hhit)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, baseRoCacheE, liftExpr1, stRo, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk1_zero, env_get_zero, env_get_succ] at hq0Eq hfin
      rw [hfin, congrArg Prod.fst hq0Eq, hp0Eq]; exact hst.ro_ok
  dsimp only [baseSetRoCacheE, liftExpr2, stUpd, stMk, stPrin, stSpks, stOpks, stRoot, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk2_zero, wk2_succ, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ] at hretEq
  rw [hretEq, hp0Eq]; exact ⟨hst.prin_ok, hst.spks_ok, hst.opks_ok, hroStep, hst.root_ok⟩

private theorem gsupp_roRootBaseShadowArmC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey (sE.eval ρ).1)
    (hk1 : (inpE.eval ρ).1.length ≤ L_rtKey) (hk2 : (inpE.eval ρ).2.length ≤ L_rtKey)
    {out : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hout : InGsuppShcr hw0 capG (roRootBaseShadowArmC aiAuthPrim cap sE inpE) ρ out) :
    ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey out.2.1 := by
  unfold roRootBaseShadowArmC roRootShadowStepC at hout
  obtain ⟨_, hp0, h1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout; obtain ⟨stepOut, hstep, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ h1
  have hp0Eq := inGsuppShcr_ret hw0 capG _ _ hp0; have hretEq := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)
  dsimp only [Expr.eval, env_get_zero, env_get_succ] at hp0Eq
  have hrtStep : ∀ e ∈ stepOut.2.1, e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32 := by
    obtain ⟨_, hq0, hs1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hstep; have hq0Eq := inGsuppShcr_ret hw0 capG _ _ hq0
    obtain ⟨_, _, hs2⟩ := inGsuppShcr_bind hw0 capG _ _ _ hs1
    rcases inGsuppShcr_caseOpt hw0 capG _ _ _ _ hs2 with ⟨_, hmiss⟩ | ⟨_, _, hhit⟩
    · obtain ⟨_, hrkck, hs3⟩ := inGsuppShcr_bind hw0 capG _ _ _ hmiss
      obtain ⟨_, hrk, hc1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hrkck; obtain ⟨_, hck, hc2⟩ := inGsuppShcr_bind hw0 capG _ _ _ hc1
      have hc2Eq := inGsuppShcr_ret hw0 capG _ _ hc2
      dsimp only [Expr.eval, Expr.v0, Expr.v1, mapComp, mapExpr, env_get_zero, env_get_succ] at hc2Eq
      obtain ⟨_, _, hs4⟩ := inGsuppShcr_bind hw0 capG _ _ _ hs3; have hfin := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hs4)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, baseRootRoCacheE, liftExpr1, stRoot, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk1_zero, env_get_zero, env_get_succ] at hq0Eq hfin
      rw [hfin, congrArg Prod.fst hq0Eq, congrArg (fun q => q.2.2.1) hq0Eq, hp0Eq, hc2Eq]
      rintro e (_ | ⟨_, he⟩); · exact ⟨hk1, hk2, (gsupp_sampleBytes32_len hw0 capG _ hrk.mem).le, (gsupp_sampleBytes32_len hw0 capG _ hck.mem).le⟩
      exact hst.root_ok e he
    · have hfin := congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hhit)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, baseRootRoCacheE, liftExpr1, stRoot, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk1_zero, env_get_zero, env_get_succ] at hq0Eq hfin
      rw [hfin, congrArg Prod.fst hq0Eq, hp0Eq]; exact hst.root_ok
  dsimp only [baseSetRootRoCacheE, liftExpr2, stUpd, stMk, stPrin, stSpks, stOpks, stRo, v, Ext.wk, mapExpr, exprRename, liftRen, Var.vz, Var.vs, embedVar_zero, embedVar_succ, wk2_zero, wk2_succ, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ] at hretEq
  rw [hretEq, hp0Eq]; exact ⟨hst.prin_ok, hst.spks_ok, hst.opks_ok, hst.ro_ok, hrtStep⟩

end PerArmBounds

/-! ## 4. Full 6-Phase Parametric `L_*` `dynX` & Guarded-Support Theorems (`shcrKind*C`) -/

section AllSixPhases

open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (buPqspkB caseOptV corruptB eCaseOpt genOpkB
  letV pauseTy pdBu registerB scBase scChosen scRR scTPk scTSk shcrExtractC shcrReductionAuthProg
  shcrStTy v)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAcceptKB shcrResumeKC shcrSendKC)

private theorem kind0_not_ro {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 0) (sec : Bytes)
    (hv : ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) : False := by
  cases q <;> first | (simp [authQueryKind] at hk; done) | (dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hv; nomatch hv)

private theorem kind0_not_roRoot {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 0) (inp : Bytes × Bytes)
    (hv : ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp)))))))))) : False := by
  cases q <;> first | (simp [authQueryKind] at hk; done) | (dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hv; nomatch hv)

private theorem kind1_qenc_cases {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (∃ sec, ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) ∨
    (∃ inp, ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp)))))))))) := by
  cases q with | roQuery sec => exact .inl ⟨sec, rfl⟩ | roRootQuery rk dh => exact .inr ⟨(rk, dh), rfl⟩ | _ => simp [authQueryKind] at hk

variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "AG" => ansG hw0 capG
local notation "DS" => pqAuthBitsSiteD w hw0 capG

theorem shcrGenSpkPostArm_dynX_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (qv : authQueryAtomicTy.denote) (v2 : Nat × Nat)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1) (hv2 : bits v2.2 ≤ Nb) :
    dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s0 x0) (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (.cons (t := .prod .nat .nat) v2 (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := authQueryAtomicTy) qv .nil))) ≤
      shcrGenSpkCost w L_kemPk Nb capG :=
  dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl
    (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <|
      dynX_shcrGenSpkB_le hw0 capG S F.K_on _ _ _ (L_ecPk := L_ecPk) (L_kemSk := L_kemSk)
        (L_roKey := L_roKey) (L_rtKey := L_rtKey) (L_rrCt := L_rrCt) (by shcr_eval_exact hs) (by shcr_eval_exact hv2)))) rfl

private theorem shcrSendPostArm_gen_dynX_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (pairE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) authSendQAtomicTy))
    (roE : Expr pqAtomicOps (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :: Γ) roBothAvlTy)
    (ρ : Env Γ) (hp0 : exprWork (DS).f pairE ρ = 0)
    (hro0 : ∀ scsOut, exprWork (DS).f roE (.cons scsOut ρ) = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt (pairE.eval ρ).1)
    (hv : (pairE.eval ρ).2.2.2.1.1.length ≤ L_qIk ∧ (pairE.eval ρ).2.2.2.1.2.2.1.length ≤ L_qSpk ∧
      (pairE.eval ρ).2.2.2.1.2.2.2.1.length ≤ L_qSig ∧ (∀ o, (pairE.eval ρ).2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk) ∧
      (pairE.eval ρ).2.2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk ∧ (pairE.eval ρ).2.2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig ∧
      (pairE.eval ρ).2.2.2.2.1.length ≤ L_pt ∧ (pairE.eval ρ).2.2.2.2.2.length ≤ L_pt) :
    let L_roSend := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0) pairE)
      (syncShcrShadowRespC F.K_cap .v0 roE))) ρ ≤
      shcrSendHCost w F.K_on F.K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt capG +
      syncRoBothCost w F.K_cap L_roSend L_rtSync := by
  intro L_roSend L_rtSync
  have hsMax := shcrSt_widen (L_ro' := L_roSend) (L_rt' := L_rtSync) hs (Nat.le_max_left _ _) (Nat.le_max_left _ _) le_rfl
  refine dynX_trShcr_bind_inGsuppShcr hw0 capG _ _ _ (dynX_liftAuthPrim1_le hw0 capG _ _ _ hp0
    (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <| by
      dsimp only [shcrSendKC]
      exact dynX_shcrSendKC_le hw0 capG S F.K_on F.K_ro opk _ _ _ (L_kemSk := L_kemSk) (L_roKey := L_roSend) (L_rtKey := L_rtSync) (L_rrCt := L_rrCt)
        (by shcr_eval_exact hsMax) (by shcr_eval_exact hv.1) (by shcr_eval_exact hv.2.1) (by shcr_eval_exact hv.2.2.1)
        (by shcr_eval_exact hv.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.1)
        (by shcr_eval_exact hv.2.2.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.2.2)))) fun scsOut hscs0 => ?_
  have hscs3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs0))
  dsimp only [shcrSendKC] at hscs3
  have hscsB := gsupp_shcrSendKC hw0 capG S F.K_on F.K_ro opk _ _ _ (by shcr_eval_exact hsMax) (Nat.le_max_right _ _)
    ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩ hscs3
  exact dynX_syncShcrShadowRespC_le hw0 capG F.K_cap .v0 roE _ rfl (hro0 scsOut)
    (fun hd hhd => (hscsB.base_ok.ro_ok hd (List.mem_of_head? hhd)).1)
    (fun hd hhd => ⟨(hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).1, (hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).2.1⟩)

theorem shcrRecvPostArm_dynX_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : shcrValTy × roBothAvlTy.denote) (qv : authQueryAtomicTy.denote) (vRecv : authRecvQAtomicTy.denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qCt L_qPq L_qAeadCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hv : bits vRecv.2.1 ≤ Nb ∧ bits vRecv.2.2.1 ≤ Nb ∧ vRecv.2.2.2.1.2.2.2.2.2.length ≤ L_qCt ∧
      vRecv.2.2.2.2.2.1.length ≤ L_qPq ∧ vRecv.2.2.2.2.2.2.length ≤ L_qAeadCt) :
    let L_roRecv := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrAcceptKB S F.K_on F.K_ro opk s0 x0) (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (.cons vRecv (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := authQueryAtomicTy) qv .nil))) ≤
      shcrAcceptCost w F.K_on F.K_ro L_ecPk L_kemSk Nb Nb L_qCt L_qPq L_qAeadCt capG +
      syncRoBothCost w F.K_cap L_roRecv L_rtSync := by
  intro L_roRecv L_rtSync
  have hsMax := shcrSt_widen (L_ro' := L_roRecv) (L_rt' := L_rtSync) hs (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ L_qCt)
  refine dynX_trShcr_bind_inGsuppShcr hw0 capG _ _ _ (dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl
    (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <| by
      dsimp only [shcrAcceptKB]
      exact dynX_shcrAcceptKB_le hw0 capG S F.K_on F.K_ro opk _ _ _ (L_kemPk := L_kemPk) (L_roKey := L_roRecv)
        (L_rtKey := L_rtSync) (L_rrCt := max L_rrCt L_qCt) (by shcr_eval_exact hsMax) (by shcr_eval_exact hv.1)
        (by shcr_eval_exact hv.2.1) (by shcr_eval_exact hv.2.2.1) (by shcr_eval_exact hv.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2))))
    fun _ hscs0 => ?_
  have hscs3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs0))
  dsimp only [shcrAcceptKB] at hscs3
  have hscsB := gsupp_shcrAcceptKB hw0 capG S F.K_on F.K_ro opk _ _ _ (by shcr_eval_exact hsMax)
    (by shcr_eval_exact (hv.2.2.1.trans (Nat.le_max_right _ _))) (Nat.le_max_right _ _)
    ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩ hscs3
  exact dynX_syncShcrShadowRespC_le hw0 capG F.K_cap .v0 (.snd .v2) _ rfl rfl
    (fun hd hhd => (hscsB.base_ok.ro_ok hd (List.mem_of_head? hhd)).1)
    (fun hd hhd => ⟨(hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).1, (hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).2.1⟩)

private theorem shcrSendPreArm_dynX_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : shcrValTy × roBothAvlTy.denote) (qv : authQueryAtomicTy.denote) (vSend : authSendQAtomicTy.denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hv : vSend.2.2.1.1.length ≤ L_qIk ∧ vSend.2.2.1.2.2.1.length ≤ L_qSpk ∧ vSend.2.2.1.2.2.2.1.length ≤ L_qSig ∧
      (∀ o, vSend.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk) ∧ vSend.2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk ∧
      vSend.2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig ∧ vSend.2.2.2.1.length ≤ L_pt ∧ vSend.2.2.2.2.length ≤ L_pt) :
    dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S F.K_on opk s0 x0) fun p =>
         .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))) (.pair (.fst .v1) .v0))
      (.caseOpt .v0 (.bind (.bind (liftAuthPrim1
          (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0)
          (.pair (.fst .v2) .v1)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
        (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))))
      (.cons vSend (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := authQueryAtomicTy) qv .nil))) ≤
      shcrPreOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG := by
  unfold shcrPreOnlineCost
  refine dynX_trShcr_bind_le hw0 capG _ _ _
    (m := tryPauseCost w F.K_on L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_ecPk (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))))
    (n := shcrPostOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG)
    (dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <|
      dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_tryPauseC_le hw0 capG S F.K_on opk _ _ _
        (L_kemPk := L_kemPk) (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
        (by shcr_eval_exact hs.base_ok) (by shcr_eval_exact hv.1) (by shcr_eval_exact hv.2.1) (by shcr_eval_exact hv.2.2.1)
        (by shcr_eval_exact hv.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.1)
        (by shcr_eval_exact hv.2.2.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.2.2))
        fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le))) fun _ _ =>
    le_of_zero_add_le <| dynX_caseOpt_le (m := 0) le_rfl
      (fun _ => (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (shcrSendPostArm_gen_dynX_le hw0 capG S F opk (.pair (.fst .v2) .v1) (.snd .v3) _ rfl (fun _ => rfl) hs hv) rfl).trans
        ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))))
      (fun _ _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _))

abbrev shcrStBothTy : Ty pqAtomicSig := .prod (embedTy shcrStTy) roBothAvlTy

private theorem dynX_shcrKindHandle_online_gen (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt C : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q))
    (hPost : shcrPostOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG ≤ C)
    {out : Ty pqAtomicSig}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, shcrStBothTy, authQueryAtomicTy] (.prod authRespAtomicTy shcrStBothTy) →
      Comp pqAtomicOps pqAuthPrimIface [a, shcrStBothTy, authQueryAtomicTy] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} {c} {v0 : a.denote} {M},
      dynX AG DS (trShcr hw0 c) (.cons v0 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ M →
      dynX AG DS (trShcr hw0 (wrap c)) (.cons v0 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ M)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, shcrStBothTy, authQueryAtomicTy] out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface [PB 192, shcrStBothTy, authQueryAtomicTy] out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), shcrStBothTy, authQueryAtomicTy] out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, shcrStBothTy, authQueryAtomicTy] out)
    (h4 : ∀ v4, ((authCodec S).qenc q : authQueryAtomicTy.denote) = .inr (.inr (.inr (.inr (.inl v4)))) →
      dynX AG DS (trShcr hw0 a4) (.cons v4 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ C)
    (h5 : ∀ v5, ((authCodec S).qenc q : authQueryAtomicTy.denote) = .inr (.inr (.inr (.inr (.inr (.inl v5))))) →
      dynX AG DS (trShcr hw0 a5) (.cons v5 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ C)
    (h10 : ∀ v10, dynX AG DS (trShcr hw0 a10) (.cons v10 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ C) :
    dynX AG DS (trShcr hw0 (dispatchAuthQ (.var (.succ .zero))
      (wrap (shcrBaseArmC S (fun st u => initPrin1KeyKB F st u)))
      (wrap (shcrBaseArmC S (fun st u => corruptKB F st u)))
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s0 x0) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (wrap (shcrBaseArmC S (fun st x => genOpkKB F st x))) a4 a5
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrAcceptKB S F.K_on F.K_ro true s0 x0) (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrAcceptKB S F.K_on F.K_ro false s0 x0) (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      a8 a9 a10 (wrap (shcrBaseArmC S (fun st sk => registerKB st sk)))))
      (.cons (t := shcrStBothTy) s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc q) .nil)) ≤ C := by
  let qv : authQueryAtomicTy.denote := (authCodec S).qenc q
  refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero))
    _ _ _ _ _ _ _ _ _ _ _ _ (.cons (t := shcrStBothTy) s (.cons (t := authQueryAtomicTy) qv .nil)) rfl
    (fun _ _ => hWrap <| (dynX_shcrBaseArmC_le hw0 capG S (fun st u => initPrin1KeyKB F st u) _ s _ (by dsimp only [initPrin1KeyKB]; exact dynX_initPrin1KeyFuelB_le hw0 capG F.K_on .vz .vz _)).trans ((Nat.le_max_left _ _).trans hPost))
    (fun _ _ => hWrap <| (dynX_shcrBaseArmC_le hw0 capG S (fun st u => corruptKB F st u) _ s _ (by dsimp only [corruptKB]; exact dynX_corruptB_eq_zero hw0 capG F.K_on .vz .vz _)).trans (Nat.zero_le _))
    (fun v2 hv2 => by
      change qv = _ at hv2; have hq2 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq2; rw [hv2] at hq2
      exact hWrap <| (shcrGenSpkPostArm_dynX_le hw0 capG S F s qv v2 hs hq2).trans (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hPost))
    (fun _ _ => hWrap <| (dynX_shcrBaseArmC_le hw0 capG S (fun st x => genOpkKB F st x) _ s _ (by dsimp only [genOpkKB]; exact dynX_genOpkB_le hw0 capG F.K_on .vz .vz _)).trans ((Nat.le_max_left _ _).trans hPost))
    (fun v4 hv4 => h4 v4 hv4) (fun v5 hv5 => h5 v5 hv5)
    (fun v6 hv6 => by
      change qv = _ at hv6; have hq6 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq6; rw [hv6] at hq6
      exact hWrap <| (shcrRecvPostArm_dynX_le hw0 capG S F true s qv v6 hs hq6).trans (((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))).trans hPost))
    (fun v7 hv7 => by
      change qv = _ at hv7; have hq7 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq7; rw [hv7] at hq7
      exact hWrap <| (shcrRecvPostArm_dynX_le hw0 capG S F false s qv v7 hs hq7).trans (((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))).trans hPost))
    (fun v8 hv8 => False.elim (kind0_not_ro q hk v8 hv8))
    (fun v9 hv9 => False.elim (kind0_not_roRoot q hk v9 hv9))
    (fun v10 _ => h10 v10)
    (fun _ _ => hWrap <| (dynX_shcrBaseArmC_le hw0 capG S (fun st sk => registerKB st sk) _ s _ (by dsimp only [registerKB]; exact dynX_registerB_le hw0 capG .vz .vz _)).trans (((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))).trans hPost))

private theorem dynX_shcrKindHandle_offline_gen (S : Setup) (s : shcrValTy × roBothAvlTy.denote)
    (q : AuthQuery S) (hk : authQueryKind q = 1) {out : Ty pqAtomicSig}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} {C : Nat}
    (h8 : ∀ v8, ((authCodec S).qenc q : authQueryAtomicTy.denote) = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v8)))))))) →
      dynX AG DS (trShcr hw0 a8) (.cons v8 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ C)
    (h9 : ∀ v9, ((authCodec S).qenc q : authQueryAtomicTy.denote) = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v9))))))))) →
      dynX AG DS (trShcr hw0 a9) (.cons v9 (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ C) :
    dynX AG DS (trShcr hw0 (dispatchAuthQ (out := out) (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
      (.cons (t := shcrStBothTy) s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc q) .nil)) ≤ C := by
  have hOff := kind1_qenc_cases q hk
  exact dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero))
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (.cons (t := shcrStBothTy) s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc q) .nil)) rfl
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    h8 h9
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))
    (fun _ hv => by rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (change ((authCodec S).qenc q : authQueryAtomicTy.denote) = _ at hv; rw [h] at hv; nomatch hv))

theorem dynX_shcrKindHandlePostC_online_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    dynX AG DS (trShcr hw0 (shcrKindHandlePostC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil)) ≤
      shcrPostOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG :=
  dynX_shcrKindHandle_online_gen hw0 capG S F s q hk hs hq le_rfl id id _ _ _ _ _
    (fun v4 hv4 => by
      have hq4 := hq; rw [hv4] at hq4
      exact (shcrSendPostArm_gen_dynX_le hw0 capG S F true (.pair (.fst .v1) .v0) (.snd .v2)
        (.cons v4 (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil))) rfl (fun _ => rfl) hs hq4).trans
        ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))))
    (fun v5 hv5 => by
      have hq5 := hq; rw [hv5] at hq5
      exact (shcrSendPostArm_gen_dynX_le hw0 capG S F false (.pair (.fst .v1) .v0) (.snd .v2)
        (.cons v5 (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil))) rfl (fun _ => rfl) hs hq5).trans
        ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))))
    (fun _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _))

theorem dynX_shcrKindHandlePostC_offline_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1)
    {Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    dynX AG DS (trShcr hw0 (shcrKindHandlePostC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil)) ≤
      shcrOffArmCost w F.K_cap L_ro L_rt :=
  dynX_shcrKindHandle_offline_gen hw0 capG S s q hk
    (fun _ hv8 => by
      have hq8 := hq; rw [hv8] at hq8
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_roBaseShadowArmC_le hw0 capG F.K_cap _ _ _ rfl rfl hq8) rfl).trans (Nat.le_max_left _ _))
    (fun _ hv9 => by
      have hq9 := hq; rw [hv9] at hq9
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_roRootBaseShadowArmC_le hw0 capG F.K_cap _ _ _ rfl rfl hq9.1 hq9.2) rfl).trans (Nat.le_max_right _ _))

theorem dynX_shcrKindHandlePreC_online_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    dynX AG DS (trShcr hw0 (shcrKindHandlePreC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil)) ≤
      shcrPreOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG :=
  dynX_shcrKindHandle_online_gen hw0 capG S F s q hk hs hq (Nat.le_add_left _ _)
    (fun c => .bind c (.ret (.inl .v0))) (fun h => dynX_trShcr_wrapRet_le hw0 capG _ _ _ h rfl) _ _ _ _ _
    (fun v4 hv4 => by have hq4 := hq; rw [hv4] at hq4; exact shcrSendPreArm_dynX_le hw0 capG S F true s _ v4 hs hq4)
    (fun v5 hv5 => by have hq5 := hq; rw [hv5] at hq5; exact shcrSendPreArm_dynX_le hw0 capG S F false s _ v5 hs hq5)
    (fun _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _))

theorem dynX_shcrKindHandlePreC_offline_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1)
    {Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    dynX AG DS (trShcr hw0 (shcrKindHandlePreC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc q) .nil)) ≤
      shcrOffArmCost w F.K_cap L_ro L_rt :=
  dynX_shcrKindHandle_offline_gen hw0 capG S s q hk
    (fun _ hv8 => by
      have hq8 := hq; rw [hv8] at hq8
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_roBaseShadowArmC_le hw0 capG F.K_cap _ _ _ rfl rfl hq8) rfl) rfl).trans (Nat.le_max_left _ _))
    (fun _ hv9 => by
      have hq9 := hq; rw [hv9] at hq9
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (dynX_roRootBaseShadowArmC_le hw0 capG F.K_cap _ _ _ rfl rfl hq9.1 hq9.2) rfl) rfl).trans (Nat.le_max_right _ _))

private theorem gsupp_shcrInlWrap {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (ρ : Env Γ) {P : a.denote → Prop} {Q : b.denote → Prop}
    {out : (Ty.sum a b).denote} (hc : ∀ z, InGsuppShcr hw0 capG c ρ z → P z)
    (ho : InGsuppShcr hw0 capG (.bind c (.ret (.inl .v0))) ρ out) : Sum.elim P Q out := by
  obtain ⟨z, hz, hinl⟩ := inGsuppShcr_bind hw0 capG _ _ _ ho; rw [inGsuppShcr_ret hw0 capG _ _ hinl]; exact hc z hz

private theorem gsupp_postArm_send (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : shcrValTy × roBothAvlTy.denote) (qv : ((authCodec S).Q).denote) (vSend : authSendQAtomicTy.denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hRoEncFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    {out : (Ty.prod (authCodec S).R shcrStBothTy).denote}
    (ho : InGsuppShcr hw0 capG (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0) (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)))
      (.cons vSend (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil))) out) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 := by
  obtain ⟨_, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ ho
  rw [gsupp_syncShcrShadowRespC hw0 capG F.K_cap .v0 (.snd .v2) _ hsync]
  have h3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))
  dsimp only [shcrSendKC] at h3; exact gsupp_shcrSendKC hw0 capG S F.K_on F.K_ro opk _ _ _ (by shcr_eval_exact hs) hRoEncFit hRtFit h3

private theorem gsupp_sendPreArm (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : shcrValTy × roBothAvlTy.denote) (qv : ((authCodec S).Q).denote) (vSend : authSendQAtomicTy.denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hv : vSend.2.2.1.1.length ≤ L_qIk ∧ vSend.2.2.1.2.2.1.length ≤ L_qSpk ∧ vSend.2.2.1.2.2.2.1.length ≤ L_qSig ∧
      (∀ o, vSend.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk) ∧ vSend.2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk ∧
      vSend.2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig ∧ vSend.2.2.2.1.length ≤ L_pt ∧ vSend.2.2.2.2.length ≤ L_pt)
    (hRoEncFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    {out : (Ty.sum (.prod (authCodec S).R shcrStBothTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrStBothTy))).denote}
    (hout : InGsuppShcr hw0 capG (.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S F.K_on opk s0 x0) fun p =>
         .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))) (.pair (.fst .v1) .v0))
      (.caseOpt .v0 (.bind (.bind (liftAuthPrim1
          (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0)
          (.pair (.fst .v2) .v1)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
        (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
      (.cons vSend (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil))) out) :
    Sum.elim (fun p => ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt p.2.1)
      (fun p => p.1.length ≤ L_qPqspk ∧ ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt p.2.1 ∧
        ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt p.2.2.1) out := by
  obtain ⟨pOpt, hp0, hcase⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  rcases inGsuppShcr_caseOpt hw0 capG _ _ _ _ hcase with ⟨_, hnone⟩ | ⟨cdPair, hsome, hret⟩
  · refine gsupp_shcrInlWrap hw0 capG _ _ (fun _ hsync0 => ?_) hnone
    obtain ⟨_, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ hsync0
    rw [gsupp_syncShcrShadowRespC hw0 capG F.K_cap .v0 (.snd .v3) _ hsync]
    have h3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))
    dsimp only [shcrSendKC] at h3; exact gsupp_shcrSendKC hw0 capG S F.K_on F.K_ro opk _ _ _ (by shcr_eval_exact hs) hRoEncFit hRtFit h3
  · rw [show out = .inr (cdPair.1, cdPair.2, s) from inGsuppShcr_ret hw0 capG _ _ hret]; dsimp only [Sum.elim]
    obtain ⟨pVal, hpVal, hpRet⟩ := inGsuppL_bind hw0 capG _ _ _
      (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hp0)))
    have hpRetEq := inGsuppL_ret hw0 capG _ _ hpRet; rw [show pOpt = some cdPair from hsome] at hpRetEq
    simp only [buPqspkB, pdBu, eval_mapExpr_eCaseOpt, Expr.noneE, Expr.someE, eval_mapExpr_none,
      eval_mapExpr_some, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_vz] at hpRetEq
    cases hpValEq : pVal with
    | none => rw [hpValEq] at hpRetEq; cases hpRetEq
    | some dVal =>
        rw [hpValEq] at hpRetEq hpVal; have hpair := Option.some.inj hpRetEq
        let sendTy := _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy
        have hdB : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt dVal :=
          gsupp_tryPauseC_some hw0 capG S F.K_on opk
            (.vz : Var [shcrStTy, .prod shcrStTy sendTy] shcrStTy) (.vz : Var [sendTy, shcrStTy, .prod shcrStTy sendTy] sendTy) _
            (L_kemPk := L_kemPk) (L_kemSk := L_kemSk) (L_roKey := L_roKey) (L_rtKey := L_rtKey)
            (by shcr_eval_exact hs.base_ok) (by shcr_eval_exact hv.1) (by shcr_eval_exact hv.2.1) (by shcr_eval_exact hv.2.2.1)
            (by shcr_eval_exact hv.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.1)
            (by shcr_eval_exact hv.2.2.2.2.2.2.1) (by shcr_eval_exact hv.2.2.2.2.2.2.2) hpVal.mem
        exact ⟨congrArg Prod.fst hpair ▸ hdB.bu_pqspk, congrArg Prod.snd hpair ▸ hdB, hs⟩

private theorem gsupp_shcrKindHandle_gen (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (qv : ((authCodec S).Q).denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt qv)
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hKemPkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemPk) (hKemSkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemSk)
    (hRoDecFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    (hRoQFit : L_ro ≤ L_roKey) (hRtQFit : L_rt ≤ L_rtKey) (hCtFit : L_qCt ≤ L_rrCt)
    {out : Ty pqAtomicSig} {P : out.denote → Prop} {y : out.denote}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, shcrStBothTy, (authCodec S).Q] (.prod (authCodec S).R shcrStBothTy) →
      Comp pqAtomicOps pqAuthPrimIface [a, shcrStBothTy, (authCodec S).Q] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} {c : Comp pqAtomicOps pqAuthPrimIface [a, shcrStBothTy, (authCodec S).Q] (.prod (authCodec S).R shcrStBothTy)} {v0 : a.denote},
      (∀ z, InGsuppShcr hw0 capG c (.cons v0 (.cons s (.cons qv .nil))) z → ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt z.2.1) →
      InGsuppShcr hw0 capG (wrap c) (.cons v0 (.cons s (.cons qv .nil))) y → P y)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, shcrStBothTy, (authCodec S).Q] out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, shcrStBothTy, (authCodec S).Q] out)
    (h4 : ∀ v4, qv = .inr (.inr (.inr (.inr (.inl v4)))) → InGsuppShcr hw0 capG a4 (.cons v4 (.cons s (.cons qv .nil))) y → P y)
    (h5 : ∀ v5, qv = .inr (.inr (.inr (.inr (.inr (.inl v5))))) → InGsuppShcr hw0 capG a5 (.cons v5 (.cons s (.cons qv .nil))) y → P y)
    (h10 : ∀ v10, InGsuppShcr hw0 capG a10 (.cons v10 (.cons s (.cons qv .nil))) y → P y)
    (hy : InGsuppShcr hw0 capG (dispatchAuthQ (.var (.succ .zero))
      (wrap (shcrBaseArmC S (fun st u => initPrin1KeyKB F st u)))
      (wrap (shcrBaseArmC S (fun st u => corruptKB F st u)))
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s0 x0) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (wrap (shcrBaseArmC S (fun st x => genOpkKB F st x))) a4 a5
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrAcceptKB S F.K_on F.K_ro true s0 x0) (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (wrap (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 => shcrAcceptKB S F.K_on F.K_ro false s0 x0) (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (wrap (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))))
      (wrap (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))))
      a10 (wrap (shcrBaseArmC S (fun st sk => registerKB st sk))))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil)) y) : P y := by
  refine gsupp_dispatchAuthQ hw0 capG (Γ := [shcrStBothTy, (authCodec S).Q]) (out := out) (.var (.succ .zero))
    _ _ _ _ _ _ _ _ _ _ _ _ (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil)) (P := P) hy
    (fun _ _ => hWrap fun _ hz => gsupp_shcrBaseArmC hw0 capG S (fun st u => initPrin1KeyKB F st u) _ s _ hs (fun _ hrs => gsupp_initPrin1KeyFuelB hw0 capG F.K_on _ _ _ (by shcr_eval_exact hs.base_ok) hEcFit hrs.mem) hz)
    (fun _ _ => hWrap fun _ hz => gsupp_shcrBaseArmC hw0 capG S (fun st u => corruptKB F st u) _ s _ hs (fun _ hrs => gsupp_corruptB hw0 capG F.K_on _ _ _ (by shcr_eval_exact hs.base_ok) hrs.mem) hz)
    (fun _ _ => hWrap fun _ hz => by
      obtain ⟨_, hscs, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ hz
      rw [congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)]
      exact gsupp_shcrGenSpkB hw0 capG S F.K_on _ _ _ (by shcr_eval_exact hs) hEcFit hKemPkFit hKemSkFit
        (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))))
    (fun _ _ => hWrap fun _ hz => gsupp_shcrBaseArmC hw0 capG S (fun st x => genOpkKB F st x) _ s _ hs (fun _ hrs => gsupp_genOpkB hw0 capG F.K_on _ _ _ (by shcr_eval_exact hs.base_ok) hEcFit hrs.mem) hz)
    (fun v4 hv4 => h4 v4 hv4) (fun v5 hv5 => h5 v5 hv5)
    (fun _ hv6 => hWrap fun _ hz => by
      change qv = _ at hv6; have hq6 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq6; rw [hv6] at hq6
      obtain ⟨_, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ hz
      rw [gsupp_syncShcrShadowRespC hw0 capG F.K_cap .v0 (.snd .v2) _ hsync]
      have h3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))
      dsimp only [shcrAcceptKB] at h3; exact gsupp_shcrAcceptKB hw0 capG S F.K_on F.K_ro true _ _ _ (by shcr_eval_exact hs) (by shcr_eval_exact (hq6.2.2.1.trans hCtFit)) hRoDecFit hRtFit h3)
    (fun _ hv7 => hWrap fun _ hz => by
      change qv = _ at hv7; have hq7 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq7; rw [hv7] at hq7
      obtain ⟨_, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ hz
      rw [gsupp_syncShcrShadowRespC hw0 capG F.K_cap .v0 (.snd .v2) _ hsync]
      have h3 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))
      dsimp only [shcrAcceptKB] at h3; exact gsupp_shcrAcceptKB hw0 capG S F.K_on F.K_ro false _ _ _ (by shcr_eval_exact hs) (by shcr_eval_exact (hq7.2.2.1.trans hCtFit)) hRoDecFit hRtFit h3)
    (fun _ hv8 => hWrap fun _ hz => by
      change qv = _ at hv8; have hq8 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq8; rw [hv8] at hq8
      obtain ⟨_, hro, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ hz
      rw [congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)]
      exact ⟨gsupp_roBaseShadowArmC hw0 capG F.K_cap _ _ _ hs.base_ok (hq8.trans hRoQFit) hro, hs.tpk_ok, hs.tsk_ok, hs.rr_ok⟩)
    (fun _ hv9 => hWrap fun _ hz => by
      change qv = _ at hv9; have hq9 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq9; rw [hv9] at hq9
      obtain ⟨_, hrt, hret⟩ := inGsuppShcr_bind hw0 capG _ _ _ hz
      rw [congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ hret)]
      exact ⟨gsupp_roRootBaseShadowArmC hw0 capG F.K_cap _ _ _ hs.base_ok (hq9.1.trans hRtQFit) (hq9.2.trans hRtQFit) hrt, hs.tpk_ok, hs.tsk_ok, hs.rr_ok⟩)
    (fun v10 _ => h10 v10)
    (fun _ _ => hWrap fun _ hz => gsupp_shcrBaseArmC hw0 capG S (fun st sk => registerKB st sk) _ s _ hs (fun _ hrs => gsupp_registerB hw0 capG _ _ _ (by shcr_eval_exact hs.base_ok) hrs.mem) hz)

theorem gsupp_shcrKindHandlePostC (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (qv : ((authCodec S).Q).denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt qv)
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hKemPkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemPk) (hKemSkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemSk)
    (hRoEncFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRoDecFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    (hRoQFit : L_ro ≤ L_roKey) (hRtQFit : L_rt ≤ L_rtKey) (hCtFit : L_qCt ≤ L_rrCt)
    {out : (Ty.prod (authCodec S).R shcrStBothTy).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trShcr hw0 (shcrKindHandlePostC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil)))) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 :=
  gsupp_shcrKindHandle_gen hw0 capG S F s qv hs hq hEcFit hKemPkFit hKemSkFit hRoDecFit hRtFit hRoQFit hRtQFit hCtFit
    (out := .prod (authCodec S).R shcrStBothTy) (P := fun p => ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt p.2.1) (y := out)
    id (fun hc ho => hc out ho) _ _ _
    (fun v4 _ ho => gsupp_postArm_send hw0 capG S F true s qv v4 hs hRoEncFit hRtFit ho)
    (fun v5 _ ho => gsupp_postArm_send hw0 capG S F false s qv v5 hs hRoEncFit hRtFit ho)
    (fun _ ho => by rw [congrArg (fun z => z.2.1) (inGsuppShcr_ret hw0 capG _ _ ho)]; exact hs) ⟨hout0⟩

theorem gsupp_shcrKindHandlePreC (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (qv : ((authCodec S).Q).denote)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt qv)
    (hEcFit : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hKemPkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemPk) (hKemSkFit : capG (.inl .kemKeyGen) / 9 ≤ L_kemSk)
    (hRoEncFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_roKey)
    (hRoDecFit : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    (hRoQFit : L_ro ≤ L_roKey) (hRtQFit : L_rt ≤ L_rtKey) (hCtFit : L_qCt ≤ L_rrCt)
    {out : (Ty.sum (.prod (authCodec S).R shcrStBothTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrStBothTy))).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trShcr hw0 (shcrKindHandlePreC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := (authCodec S).Q) qv .nil)))) :
    Sum.elim (fun p => ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt p.2.1)
      (fun p => p.1.length ≤ L_qPqspk ∧ ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt p.2.1 ∧
        ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt p.2.2.1) out :=
  gsupp_shcrKindHandle_gen hw0 capG S F s qv hs hq hEcFit hKemPkFit hKemSkFit hRoDecFit hRtFit hRoQFit hRtQFit hCtFit
    (out := .sum (.prod (authCodec S).R shcrStBothTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrStBothTy))) (y := out)
    (fun c => .bind c (.ret (.inl .v0))) (fun hc ho => gsupp_shcrInlWrap hw0 capG _ _ hc ho) _ _ _
    (fun v4 hv4 ho => by have hq4 := hq; rw [hv4] at hq4; exact gsupp_sendPreArm hw0 capG S F true s qv v4 hs hq4 hRoEncFit hRtFit ho)
    (fun v5 hv5 ho => by have hq5 := hq; rw [hv5] at hq5; exact gsupp_sendPreArm hw0 capG S F false s qv v5 hs hq5 hRoEncFit hRtFit ho)
    (fun _ ho => by rw [inGsuppShcr_ret hw0 capG _ _ ho]; exact hs) ⟨hout0⟩

private theorem dynX_shcrKindResumeC_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (d : pauseValTy) (sc : Bytes × Bytes)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_ss L_pt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hd : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d) (hsc1 : sc.1.length ≤ L_ss) :
    let L_roRes := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + L_ss)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (shcrKindResumeC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := embedTy pauseTy) d (.cons (t := .prod (PB 32) (PB 1568)) sc .nil))) ≤
      shcrResumeCost w F.K_on1 F.K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt capG +
      syncRoBothCost w F.K_cap L_roRes L_rtSync := by
  intro L_roRes L_rtSync; unfold shcrKindResumeC
  have hsMax := shcrSt_widen (L_ro' := L_roRes) (L_rt' := L_rtSync) hs (Nat.le_max_left _ _) (Nat.le_max_left _ _) le_rfl
  refine dynX_trShcr_bind_inGsuppShcr hw0 capG _ _ _ (dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl
    (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl <| by
      dsimp only [shcrResumeKC]
      exact dynX_shcrResumeKC_le hw0 capG F.K_on1 F.K_ro _ _ _ _ (L_kemSk := L_kemSk) (L_roKey := L_roRes) (L_rtKey := L_rtSync)
        (L_rrCt := L_rrCt) (L_qPqspk := L_qPqspk) (L_qSig := L_qSig) (by shcr_eval_exact hsMax) (by shcr_eval_exact hd) (by shcr_eval_exact hsc1)))))
    fun _ hscs0 => ?_
  have hscs4 := inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs0)))
  dsimp only [shcrResumeKC] at hscs4
  have hscsB := gsupp_shcrResumeKC hw0 capG F.K_on1 F.K_ro _ _ _ _ (by shcr_eval_exact hsMax) (by shcr_eval_exact hsc1)
    (Nat.le_max_right _ _) ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩ hscs4
  exact dynX_syncShcrShadowRespC_le hw0 capG F.K_cap .v0 (.snd .v1) _ rfl rfl
    (fun hd0 hhd0 => (hscsB.base_ok.ro_ok hd0 (List.mem_of_head? hhd0)).1)
    (fun hd0 hhd0 => ⟨(hscsB.base_ok.root_ok hd0 (List.mem_of_head? hhd0)).1, (hscsB.base_ok.root_ok hd0 (List.mem_of_head? hhd0)).2.1⟩)

private theorem dynX_shcrClampPhase3_resume_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (d : pauseValTy) (y : Bytes × Bytes)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_y1 L_y2 : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hd : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d)
    (hy1 : y.1.length ≤ L_y1) (hy2 : y.2.length ≤ L_y2) :
    let L_roRes := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + 32)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (shcrClampPhase3 (shcrKindResumeC S F)))
      (.cons (t := shcrStBothTy) s (.cons (t := embedTy pauseTy) d (.cons (t := .prod (PB 32) (PB 1568)) y .nil))) ≤
      clampPairCost 32 1568 L_y1 L_y2 +
      (shcrResumeCost w F.K_on1 F.K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk 32 L_pt capG + syncRoBothCost w F.K_cap L_roRes L_rtSync) :=
  dynX_shcrClampPhase3_le hw0 capG (shcrKindResumeC S F) s d y hy1 hy2
    (dynX_shcrKindResumeC_le hw0 capG S F s d (y.1.take 32, y.2.take 1568) hs hd (List.length_take_le 32 y.1))

theorem gsupp_shcrKindResumeC (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (d : pauseValTy) (sc : Bytes × Bytes)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_ss : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1) (hsc1 : sc.1.length ≤ L_ss)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    {out : (Ty.prod (authCodec S).R shcrStBothTy).denote}
    (hout0 : out ∈ gsupp _ AG (wireEval (trShcr hw0 (shcrKindResumeC S F))
      (.cons (t := shcrStBothTy) s (.cons (t := embedTy pauseTy) d (.cons (t := .prod (PB 32) (PB 1568)) sc .nil))))) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 := by
  have hout := InGsuppShcr.mk (hw0 := hw0) (capG := capG) hout0
  unfold shcrKindResumeC at hout
  obtain ⟨_, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  rw [gsupp_syncShcrShadowRespC hw0 capG F.K_cap .v0 (.snd .v1) _ hsync]
  exact gsupp_shcrResumeKC hw0 capG F.K_on1 F.K_ro _ _ _ _ (by shcr_eval_exact hs) (by shcr_eval_exact hsc1) hRoFit hRtFit
    (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs))))

private theorem ew_letE_zero {opX : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t}
    {body : Expr pqAtomicOps (t :: Γ) u} {ρ : Env Γ} {C : Nat}
    (he : exprWork opX e ρ = 0) (hb : exprWork opX body (.cons (e.eval ρ) ρ) ≤ C) :
    exprWork opX (.letE e body) ρ ≤ C := by
  change exprWork opX e ρ + exprWork opX body (.cons (e.eval ρ) ρ) ≤ C; omega

private theorem ew_caseOpt_zero {opX : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ (.opt t)}
    {n : Expr pqAtomicOps Γ u} {s : Expr pqAtomicOps (t :: Γ) u} {ρ : Env Γ} {C : Nat}
    (he : exprWork opX e ρ = 0) (hn : e.eval ρ = none → exprWork opX n ρ ≤ C)
    (hs : ∀ v, e.eval ρ = some v → exprWork opX s (.cons v ρ) ≤ C) :
    exprWork opX (.caseOpt e n s) ρ ≤ C := by
  change exprWork opX e ρ + Option.elim (e.eval ρ) (exprWork opX n ρ) (fun v => exprWork opX s (.cons v ρ)) ≤ C
  rw [he, Nat.zero_add]; cases h : e.eval ρ with | none => exact hn h | some v => exact hs v h

private theorem dynX_shcrKindFinishC_bits_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (bb : Bool) (y : Bytes × Bytes) {Lsk Lct Lss Lct2 Lpk : Nat}
    (hsk : s.1.2.2.2.1.length ≤ Lsk) (hrr : ∀ r ∈ s.1.2.2.2.2.2.2.1, r.2.2.2.2.1.length ≤ Lct)
    (hss : y.1.length ≤ Lss) (hct2 : y.2.length ≤ Lct2) (hpk : s.1.2.2.1.length ≤ Lpk) :
    dynX AG DS (trShcr hw0 (shcrKindFinishC S F)) (.cons s (.cons bb (.cons y .nil))) ≤
      min F.K_on s.1.2.2.2.2.2.2.1.length * shcrFinishBitsIterCost w (capG (.inl .kemDecaps)) Lsk Lct Lss Lct2 Lpk := by
  unfold shcrKindFinishC shcrFinishBitsIterCost
  refine dynX_bind_ret_zero le_rfl <| dynX_trShcr_rename_le hw0 capG _ _ _ (.cons s.1 (.cons bb (.cons y .nil)))
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w) ?_
  change dynX AG DS (trL hw0 (shcrReductionAuthProg S F.K_on F.K_on).finish) (.cons s.1 (.cons bb (.cons y .nil))) ≤ _
  dsimp only [shcrReductionAuthProg, shcrExtractC]
  refine dynX_bind_zero_tail ?_ (fun opt _ => by rcases opt with _ | _ <;> exact le_rfl)
  have hrrEval : ((mapExpr (scRR (v (.vz : Var [shcrStTy, .bool, .prod (B 32) (B 1568)] shcrStTy)))).eval
      (envConsL (a := shcrStTy) s.1 (envConsL (a := .bool) bb (envConsL (a := .prod (B 32) (B 1568)) (Γ := []) y .nil)))) =
      s.1.2.2.2.2.2.2.1 := rfl
  refine (dynX_findM_le (m := 0) (c := qBits2 w Lsk Lct (capG (.inl .kemDecaps)) +
    (pbytesEqCost w 32 32 Lss + pbytesEqCost w 1568 1568 Lct2 + pbytesEqCost w 1568 1568 Lpk))
    le_rfl fun r hr => ?_).trans (by rw [hrrEval, Nat.zero_add])
  rw [hrrEval] at hr
  refine dynX_bind_le ((dynX_q_kemDecaps_le hw0 capG _ _ (me := 0) le_rfl hsk (hrr r hr)).trans (by omega)) fun dec _ => ?_
  let Γfin : List (Ty lSig) := [_root_.SignalPqxdh.LegacyCosted.PTag.kemDecaps.cod, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvRecTy, shcrStTy, .bool, .prod (B 32) (B 1568)]
  have h1 : exprWork (DS).f (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.optBytesEq
      (.var (.vz : Var Γfin (.opt (B 32)))) (.someE (.fst (.var (.vs (.vs (.vs (.vs .vz))) : Var Γfin (.prod (B 32) (B 1568))))))))
      (envConsL (a := _root_.SignalPqxdh.LegacyCosted.PTag.kemDecaps.cod) dec (envConsL (a := _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvRecTy) r
        (envConsL (a := shcrStTy) s.1 (envConsL (a := .bool) bb (envConsL (a := .prod (B 32) (B 1568)) (Γ := []) y .nil))))) ≤ pbytesEqCost w 32 32 Lss := by
    refine ew_letE_zero rfl (ew_letE_zero rfl (ew_letE_zero rfl (ew_caseOpt_zero rfl
      (fun _ => ew_caseOpt_zero rfl (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _))
      (fun d _ => ew_caseOpt_zero rfl (fun _ => Nat.zero_le _) fun _ hv0 => ?_))))
    cases Option.some.inj hv0.symm; change (0 + 0) + (DS).f (.pbytesEq 32 32) (d, y.1) ≤ _; rw [Nat.zero_add]
    exact op_pbytesEq_le_right hw0 capG 32 32 d y.1 Lss hss
  have h2 := op_pbytesEq_le_right hw0 capG 1568 1568 r.2.2.2.2.1 y.2 Lct2 hct2
  have h3 := op_pbytesEq_le_right hw0 capG 1568 1568 s.1.2.2.2.2.2.2.2.2 s.1.2.2.1 Lpk hpk
  change exprWork _ _ _ + (((0 + 0) + (DS).f (.pbytesEq 1568 1568) (r.2.2.2.2.1, y.2)) +
    max 0 ((0 + 0) + (DS).f (.pbytesEq 1568 1568) (s.1.2.2.2.2.2.2.2.2, s.1.2.2.1))) ≤ _
  simp only [Nat.zero_add]
  exact (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.max_le.mpr ⟨Nat.zero_le _, h3⟩))).trans (by unfold pbytesEqCost; pnat_omega)

private theorem dynX_shcrClampPhase3_finish_bits_le (S : Setup) (F : AuthKindFuels)
    (s : shcrValTy × roBothAvlTy.denote) (bb : Bool) (y : Bytes × Bytes) {Lsk Lct Lpk L_y1 L_y2 : Nat}
    (hsk : s.1.2.2.2.1.length ≤ Lsk) (hrr : ∀ r ∈ s.1.2.2.2.2.2.2.1, r.2.2.2.2.1.length ≤ Lct)
    (hpk : s.1.2.2.1.length ≤ Lpk) (hy1 : y.1.length ≤ L_y1) (hy2 : y.2.length ≤ L_y2) :
    dynX AG DS (trShcr hw0 (shcrClampPhase3 (shcrKindFinishC S F))) (.cons s (.cons bb (.cons y .nil))) ≤
      clampPairCost 32 1568 L_y1 L_y2 + min F.K_on s.1.2.2.2.2.2.2.1.length * shcrFinishBitsIterCost w (capG (.inl .kemDecaps)) Lsk Lct 32 1568 Lpk :=
  dynX_shcrClampPhase3_le hw0 capG (shcrKindFinishC S F) s bb y hy1 hy2
    (dynX_shcrKindFinishC_bits_le hw0 capG S F s bb (y.1.take 32, y.2.take 1568) hsk hrr (List.length_take_le 32 y.1) (List.length_take_le 1568 y.2) hpk)

theorem gsupp_shcrClampPhase1_init_stKeyBounds (S : Setup) (b : QueryBudget) (x : Bytes × Bytes)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat} (hPk : 1568 ≤ L_kemPk) (hSk : 3168 ≤ L_kemSk)
    {out : (Ty.prod .unit shcrStBothTy).denote}
    (hout0 : out ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) AG
      (wireEval (trShcr hw0 (shcrClampPhase1 (shcrKindInitC S b))) (.cons (t := .prod (PB 1568) (PB 3168)) x .nil))) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt out.2.1 := by
  have hout : InGsuppShcr hw0 capG (shcrClampPhase1 (shcrKindInitC S b)) _ out := ⟨hout0⟩; unfold shcrClampPhase1 at hout
  obtain ⟨xc, hxc, h1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  have hxcEq : xc = (x.1.take 1568, x.2.take 3168) := inGsuppShcr_ret hw0 capG _ _ hxc
  have h1' := inGsuppShcr_rename hw0 capG _ _ _ (.cons (t := .prod (PB 1568) (PB 3168)) (x.1.take 1568, x.2.take 3168) .nil)
    (fun v => by cases v with | zero => exact hxcEq | succ w => nomatch w) h1
  exact gsupp_shcrKindInitC_stKeyBounds hw0 capG S b _ ((List.length_take_le 1568 x.1).trans hPk) ((List.length_take_le 3168 x.2).trans hSk) h1'.mem

end AllSixPhases

/-! ## 5. `CompXB` Closers & `shcrAuPTagCapG` -/

section CompXBClosersAndWitnesses

@[expose] def shcrAuPTagCapG (cap : Nat) : AuthPTag → Nat
  | .inl .isCanonical | .inl (.sigVerify _) => 8
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => cap
  | .inl .kemKeyGen | .inl .kemEncaps => 2 ^ 18
  | _ => 2 ^ 17

theorem shcrAuPTagCapG_keyFits (cap : Nat) :
    shcrAuPTagCapG cap (.inl .x25519Base) / 9 = 14563 ∧
    shcrAuPTagCapG cap (.inl .x25519) / 9 = 14563 ∧
    shcrAuPTagCapG cap (.inl .kemKeyGen) / 9 = 29127 ∧
    shcrAuPTagCapG cap (.inl .kemEncaps) / 9 = 29127 ∧
    shcrAuPTagCapG cap (.inl .kemDecaps) / 9 = 14563 ∧
    32 + 4 * (shcrAuPTagCapG cap (.inl .x25519) / 9) + shcrAuPTagCapG cap (.inl .kemEncaps) / 9 = 87411 ∧
    32 + 4 * (shcrAuPTagCapG cap (.inl .x25519) / 9) + shcrAuPTagCapG cap (.inl .kemDecaps) / 9 = 72847 := by
  dsimp only [shcrAuPTagCapG]; norm_num

structure ShcrBitsEC {w : Nat} (hw : 64 ≤ w) (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))) : Prop where
  samp_le : ∀ s x, EC.sampX s x ≤ 6
  query_le : ∀ g x, EC.queryX g x ≤ pqAuthBitsQ w capG g x

theorem shcr_xRes_clamped_bits_ec (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))))
    (hEC : ShcrBitsEC hw capG EC)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_y1 L_y2 B_res : Nat}
    (hBnd : clampPairCost 32 1568 L_y1 L_y2 +
      (shcrResumeCost w (AuthKindFuels.ofBudget S b).K_on1 (AuthKindFuels.ofBudget S b).K_ro
        L_ecPk L_kemPk L_qIk L_qSpk L_qOpk 32 L_pt capG +
       syncRoBothCost w (AuthKindFuels.ofBudget S b).K_cap
        (max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + 32))
        (max L_rtKey (max 32 (capG (.inl .x25519) / 9)))) ≤ B_res) :
    ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
        (ansG (shcr_hw0 hw) capG) (pqAuthEMF w) EC (canonAuShcrR2 S b w (shcr_hw0 hw)).resume X ∧
      ∀ s d y, ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1 →
        ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d →
        y.1.length ≤ L_y1 → y.2.length ≤ L_y2 → X (.cons s (.cons d (.cons y .nil))) ≤ B_res :=
  ⟨_, compXB_exactX_pqAuthPrimG _ capG _ EC _, fun s d y hs hd hy1 hy2 =>
    (exactX_le_bitsDynX_ec hw capG EC hEC.samp_le hEC.query_le _
      (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB (canonAuShcrR2 S b w (shcr_hw0 hw))
        (canonAuShcrR2_pqAuthMFOpB S b (shcr_hw0 hw))).resume _).trans
      ((dynX_shcrClampPhase3_resume_le (shcr_hw0 hw) capG S _ s d y hs hd hy1 hy2).trans hBnd)⟩

theorem shcr_xFin_clamped_bits_ec (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))))
    (hEC : ShcrBitsEC hw capG EC) {Lsk Lct Lpk Mrr L_y1 L_y2 B_fin : Nat}
    (hBnd : clampPairCost 32 1568 L_y1 L_y2 +
      min (AuthKindFuels.ofBudget S b).K_on Mrr *
        shcrFinishBitsIterCost w (capG (.inl .kemDecaps)) Lsk Lct 32 1568 Lpk ≤ B_fin) :
    ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
        (ansG (shcr_hw0 hw) capG) (pqAuthEMF w) EC (canonAuShcrR2 S b w (shcr_hw0 hw)).finish X ∧
      ∀ s (bb : Bool) (y : Bytes × Bytes),
        s.1.2.2.2.1.length ≤ Lsk → (∀ r ∈ s.1.2.2.2.2.2.2.1, r.2.2.2.2.1.length ≤ Lct) →
        s.1.2.2.2.2.2.2.1.length ≤ Mrr → s.1.2.2.1.length ≤ Lpk → y.1.length ≤ L_y1 → y.2.length ≤ L_y2 →
        X (.cons s (.cons bb (.cons y .nil))) ≤ B_fin := by
  refine ⟨_, compXB_exactX_pqAuthPrimG _ capG _ EC _, fun s bb y hsk hrr hMrr hpk hy1 hy2 => ?_⟩
  have h1 := (exactX_le_bitsDynX_ec hw capG EC hEC.samp_le hEC.query_le _
    (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB (canonAuShcrR2 S b w (shcr_hw0 hw))
      (canonAuShcrR2_pqAuthMFOpB S b (shcr_hw0 hw))).finish _).trans
    (dynX_shcrClampPhase3_finish_bits_le (shcr_hw0 hw) capG S _ s bb y hsk hrr hpk hy1 hy2)
  exact h1.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : min _ s.1.2.2.2.2.2.2.1.length ≤ min _ Mrr)) _).trans hBnd)

end CompXBClosersAndWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2
