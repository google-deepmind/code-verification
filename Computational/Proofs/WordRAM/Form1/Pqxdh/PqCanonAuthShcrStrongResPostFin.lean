/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase

/-!
# `Auth.shcr` Strong `resume` & `postFin` Phase + Touched-Memory Closers (`PqCanonAuthShcrStrongResPostFin`)

Untrusted proof module (`std3` axioms only). Proves the `resume` and `postFin` components of
`AuShcrStrongPhasesQ` and `AuShcrTouchedQ` across both Regime A (`w = 64, n = 2 ^ 20`) and
Regime B (`w = 192, n = 2 ^ 130`, with zero wire-cap ceiling):

* `auShcr_res`: strong `PhaseOKG` for `resume` establishing game-response decoding and `auShcrInv₂`.
* `auShcr_reachRes`: `gsupp` reachability preservation `auShcrReachP → auShcrReach₂` on `resume`.
* `auShcr_postFin`: strong `PhaseOKG` for Stage-2 `finish` (`postFin`) with `cOut.decodeOut` equality.
* `auShcr_tRes`: touched-address `< canonSpace` and exact `encode (decR t out)` bit-roundtrip on `resume`.
* `auShcr_tPostFin`: touched-address `< canonSpace` and `cOut.decode = some _` witness on `postFin`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot packBits ramRunPhase wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var bits drKeyOfV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes QueryBudget Setup authMaxMsgLen authMaxWireLen
  authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag PB authCodec pqAuthPrimIface preKeyMsgOfV)
open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy preKeyBundleTy principalEntryTy
  sessionIdTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy SCS aNone aSendFresh aSendUnfresh
  bindV buIkB buOpkB buPqspkB buPqspkId buSpkB buSpkId buildSecretsE caseOptV eAny eCaseOpt
  firstMsgADE getDBytes hdMk hkdfOrRoC letV natEq optFst optSnd pauseTy pdBu pdM0 pdM1 pdSid pdUI
  peCorrupted peIkAPk peSecIKA0 rootRoC sbPqspkPk sbSpkPk scBase scMk scRR scTPk scTSk scUpd seMk
  shcrFinC shcrStTy stPrin stSpks stOpks stSess stUpd stUsedS v)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedTy liftRen mapExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (liftAuthPrim1
  shcrAuth1KeyKindProgH shcrKindChDoneC shcrKindFinishC shcrKindHandlePostC shcrKindHandlePreC
  shcrKindInitC shcrKindResumeC shcrResumeKC syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
  (shcrFinishSendKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t pbSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT GenOKCHT)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T phaseOKG_map_id
  phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre (AuthRespBytesLe
  authResponse_encode_length_le canonAuShcr_finish_mem canonAuShcr_noDhSecrets_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (canonAuShcrNatRC2_ec
  canonAuShcrNatRC2_eq_ec pbSer_time_le_prefix shcr_layoutOK_of_le shcr_layoutOK_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (InGsuppL
  ShcrBaseKeyBounds ShcrPauseKeyBounds ShcrStKeyBounds ansG avlSearch192Cost
  avlSearchPair32Cost buildSecretsCost envConsL eval_buildSecretsE_len_le eval_mapExpr_eCaseOpt
  eval_mapExpr_fst eval_mapExpr_none eval_mapExpr_pair eval_mapExpr_snd eval_mapExpr_some
  eval_mapExpr_v_step eval_mapExpr_v_vz eval_mapExpr_var_vs eval_mapExpr_var_vz
  firstMsgADCost firstMsgADLen gsupp_hkdfOrRoC_true
  gsupp_q_aeadEnc_len gsupp_q_chainKdfNext_len gsupp_q_spqrInitSend_len
  gsupp_q_x25519Base_len gsupp_q_x25519_len gsupp_sampleBytes32_len hkdfOrRoCost
  inGsuppL_bind inGsuppL_caseOpt inGsuppL_letV inGsuppL_letV' inGsuppL_ret
  lIface lOps lSig pauseValTy pbVarintCost
  pbytesCatCost pbytesConsCost pbytesEqCost pbytesLenCost pbytesLitCost pqAuthBitsQ qBits1 qBits2
  qBitsAead qBitsOpt2 rootRoCost sampBytes32Cost sampDrKey96Cost
  shcrValTy syncRoBothCost trL trShcr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid (ShcrFinishSendRespSpec
  gsupp_shcrFinishSendKC_resp_spec shcrFinishSendCost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (InGsuppShcr ShcrBitsEC
  clampPairCost gsupp_liftAuthPrim1 gsupp_shcrKindResumeC inGsuppShcr_bind inGsuppShcr_rename
  inGsuppShcr_ret shcrAuPTagCapG shcrAuPTagCapG_keyFits shcrClampPhase3 shcrFinishBitsIterCost
  shcrRenClamp3 shcrResumeCost shcr_xFin_clamped_bits_ec shcr_xRes_clamped_bits_ec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits (canonAuShcr_fitsFin
  canonAuShcr_fitsRes canonAuShcr_stInv_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrFB shcrHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns auShcrArm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrWidthHyps
  auShcrHB auShcrHm auShcrHp₁ auShcrHp₂ auShcrHp₂_add_fin_le_hm auShcrHp₂_le_hm auShcrInvP
  auShcrInv₂ auShcrReachP auShcrReach₂ auShcr_hw0 authKindCounts_one_le authKindCounts_zero_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes (AuShcrFinSt
  auShcr_fin_gen auShcr_hw8 auShcr_inOK_of_le auShcr_len_of_finSt auShcr_redGenOK2HT
  auShcr_tDone_aux genOKCHT_to_CFHT sentinelDecBytes sentinelDecBytes_encode snap_touched_lt_max)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonAuShcrG_redGenOK2HT
  canonSpace_lt_two_pow_w_of_ramWidthOK natFin2_phaseOKG_and_touched_at
  natRes_phaseOKG_and_touched_at pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK
  pqCanonTSMax pqCanon_overhead_slack_4x wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool layW_fin2Pair
  layW_pbPair natFin2PC natRC2 natResPC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authRSer authRSer_bits authRSer_time_le boolLay fin2PairLay fin2Pair_layEnc
  fin2Pair_layOK nativeWire_bytes_decodeOut pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits
  unitSer valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)

/-! ## 1. Per-Tag Answer Cap, `ShcrBitsEC`, & Transducer Unfolding Bridges -/

private theorem shcrAuPTagCapG_eq_auAuthPrimCapG (cap : ℕ) :
    shcrAuPTagCapG cap = auAuthPrimCapG cap := by
  funext g
  rcases g with t | t <;> cases t <;> rfl

private theorem ansG_eq_auShcrAns {w : ℕ} (hw0 : 0 < w) :
    ansG hw0 (shcrAuPTagCapG authAnsCap) = auShcrAns w hw0 := by
  unfold ansG auShcrAns
  rw [shcrAuPTagCapG_eq_auAuthPrimCapG]

private theorem auShcr_bitsEC {w : ℕ} (hw : 64 ≤ w) :
    ShcrBitsEC hw (auAuthPrimCapG authAnsCap)
      (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) where
  samp_le s x := by
    dsimp only [pqECNatAuthPrimG]
    exact (pqECNatReSampG_sampX w (auShcr_hw0 hw) (pqBaseSampFn w (auShcr_hw0 hw)) rfl
      (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) s x).le
  query_le g x := pqECNatReSampG_queryX_bits_le w (auShcr_hw0 hw) (pqBaseSampFn w (auShcr_hw0 hw))
    rfl (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) g x

attribute [local irreducible] canonAuShcrR2 in
private theorem auShcr_arm2T_res (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := auShcr_hw0 hw
    let hw8 := auShcr_hw8 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let pc := natResPC hw0 (shcrFB w n)
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.resume) F.shcrXR
      (compLen (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.resume) F.shcrTDR F.shcrTSR
      (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) (authRSer w []) 3
    let T := auShcrArm2T S b hw n
    T.resumeP = compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) pc Rd.resume ∧
    T.tRes = pc.tPre + (35 * Rd.resume.cost + F.shcrXR) + pc.tSuf + 1 := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  exact ⟨rfl, rfl⟩

/-! ## 2. Deserializer Slope & Serializer Time Helpers -/

private theorem pbPair_32_1568_ndesSlopeTD_le {S : Setup} {b : QueryBudget} {w n len : ℕ}
    (hw192 : w ≤ 192) (hlen : len ≤ authNIO n) :
    ndesSlopeTD (pbPairLay 32 1568) w len ≤ (canonAuthHeadlineFuels S b n).shcrTDR := by
  have hs : laySlope (pbPairLay 32 1568) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 1568) ≤ 5000 := by decide
  have hm := Nat.mul_le_mul hs hlen
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]; unfold ndesSlopeTD; omega

private theorem auShcr_tsr_le_tsMax (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTSR ≤ pqCanonTSMax (authNIO n) := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; omega

/-! ## 3. Guarded-Support `ShcrStKeyBounds` & Response Bit-Length Bounds on `resume` / `finish` -/

private theorem renClamp3_eq_shcrRenClamp3 {t₀ t₁ t₂ : Ty pqAtomicSig} :
    (@Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.renClamp3 t₀ t₁ t₂ :
        ∀ {u}, Var [t₀, t₁, t₂] u → Var [t₂, t₀, t₁, t₂] u) =
      @shcrRenClamp3 t₀ t₁ t₂ := by
  funext u idx
  cases idx with
  | zero => rfl
  | succ idx =>
      cases idx with
      | zero => rfl
      | succ idx =>
          cases idx with
          | zero => rfl
          | succ idx => nomatch idx

private theorem clampPhase3_eq_shcrClampPhase3 {t₀ t₁ : Ty pqAtomicSig} {k₁ k₂ : ℕ+}
    {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PB k₁) (PB k₂)] out) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampPhase3 c = shcrClampPhase3 c := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampPhase3 shcrClampPhase3
  rw [renClamp3_eq_shcrRenClamp3]
  rfl

private theorem gsupp_r2_to_shcrClamp3 {κ : Type} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn aIn aOut ch out : Ty pqAtomicSig} {w : ℕ} (hw0 : 0 < w)
    (capG : AuthPTag → ℕ)
    (R : _root_.ReductionDsl.TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd
      rIn aIn aOut ch (.prod (PB 32) (PB 1568)) out)
    (s : R.σ.denote) (pv : R.π.denote) (x₂ : Bytes × Bytes)
    {v : Cd.R.denote × R.σ.denote}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 capG)
      (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimR2 tightWidths
          (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampIn2 R))).resume
        (.cons s (.cons pv (.cons x₂ .nil))))) :
    v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 capG)
      (wireEval (trShcr hw0 R.resume)
        (.cons s (.cons pv (.cons (x₂.1.take 32, x₂.2.take 1568) .nil)))) := by
  have heq : (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimR2 tightWidths
        (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampIn2 R))).resume =
      trShcr hw0 (shcrClampPhase3 R.resume) :=
    congrArg (trShcr hw0) (clampPhase3_eq_shcrClampPhase3 R.resume)
  have hout : InGsuppShcr hw0 capG (shcrClampPhase3 R.resume)
      (.cons s (.cons pv (.cons x₂ .nil))) v := ⟨heq ▸ hv⟩
  unfold shcrClampPhase3 at hout
  obtain ⟨yc, hyc, h1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  have hycEq : yc = (x₂.1.take 32, x₂.2.take 1568) := inGsuppShcr_ret hw0 capG _ _ hyc
  exact (inGsuppShcr_rename hw0 capG _ _ _
    (.cons s (.cons pv (.cons (x₂.1.take 32, x₂.2.take 1568) .nil)))
    (fun idx => by
      cases idx with
      | zero => rfl
      | succ idx =>
          cases idx with
          | zero => rfl
          | succ idx =>
              cases idx with
              | zero => exact hycEq
              | succ idx => nomatch idx) h1).mem

attribute [local irreducible] shcrKindInitC shcrKindHandlePreC shcrKindChDoneC shcrKindHandlePostC
  shcrKindFinishC

attribute [local irreducible] shcrKindResumeC in
private theorem shcrAH_resume_eq (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).resume = shcrKindResumeC S (AuthKindFuels.ofBudget S b) :=
  rfl

attribute [local irreducible] shcrKindResumeC gsupp wireEval in
private theorem gsupp_clampPhase3_shcrKindResumeC {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw0 : 0 < w) (capG : AuthPTag → ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (pv : (canonAuShcrR2 S b w hw0).π.denote)
    (x₂ : Bytes × Bytes)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (ansG hw0 capG)
      (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))))) :
    v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 capG)
      (wireEval (trShcr hw0 (shcrKindResumeC S (AuthKindFuels.ofBudget S b)))
        (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
          (.cons (t := embedTy pauseTy) pv
            (.cons (t := .prod (PB 32) (PB 1568)) (x₂.1.take 32, x₂.2.take 1568) .nil)))) := by
  have h := gsupp_r2_to_shcrClamp3 hw0 capG (shcrAuth1KeyKindProgH S b) s pv x₂ hv
  rw [congrArg (trShcr hw0) (shcrAH_resume_eq S b)] at h
  exact h

attribute [local irreducible] shcrKindResumeC gsupp wireEval in
/-- **Public Theorem 2/5 (`auShcr_reachRes`):** `gsupp` reachability preservation for `resume`. -/
theorem auShcr_reachRes {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    ∀ rem t pv s, auShcrReachP S b (auShcr_hw0 h.hw64) n nQ rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume
          (.cons s (.cons pv (.cons x₂ .nil)))),
        auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ b.q_total rem v.2 := by
  intro rem t pv s hR x₂ _hx₂ v hv
  obtain ⟨hr0, hr1, hFitsP, _hPvB, hStB⟩ := hR
  refine ⟨le_rfl, Nat.le_of_lt hr0, hr1, ?_, ?_⟩
  · exact canonAuShcr_stInv_resume h.hw64 h.hw192 h.hS h.hwOK
      (le_trans (Nat.sub_le _ _) (authKindCounts_zero_le b))
      (le_trans (Nat.sub_le _ _) (authKindCounts_one_le b))
      s pv x₂ hFitsP hv
  · have hvRaw := gsupp_clampPhase3_shcrKindResumeC (auShcr_hw0 h.hw64)
      (auAuthPrimCapG authAnsCap) s pv x₂ hv
    have hxCap : (auAuthPrimCapG authAnsCap) (.inl .x25519) = 2 ^ 17 := rfl
    exact gsupp_shcrKindResumeC (auShcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap) S
      (AuthKindFuels.ofBudget S b) (s : shcrValTy × roBothAvlTy.denote) (pv : pauseValTy)
      (x₂.1.take 32, x₂.2.take 1568) hStB
      (List.length_take_le 32 x₂.1)
      (by rw [hxCap]; omega)
      ⟨by omega, by rw [hxCap]; omega⟩
      (out := (v : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote))) hvRaw

section ResumeRespBounds

private theorem authRespBytesLe_of_finishSendSpec {S : Setup} (capG : AuthPTag → ℕ)
    (t : AuthQuery S) {uPk sc2 : Bytes} {L_fixed L_spqr L_ct : ℕ}
    (h32 : 32 ≤ L_fixed) (hXbCap : capG (.inl .x25519Base) / 9 ≤ L_fixed)
    (hCkCap : capG (.inr .chainKdfNext) / 9 ≤ L_fixed)
    (hSpqrCap : capG (.inr (.spqrInitSend 32 8192)) / 9 ≤ L_spqr)
    (hAeadCap : capG (.inr (.aeadEnc 8318 4096 8184)) / 9 ≤ L_ct)
    (huPk : uPk.length ≤ L_fixed) (hsc2 : sc2.length ≤ L_fixed)
    {r : (authCodec S).R.denote} (h : ShcrFinishSendRespSpec capG uPk sc2 r) :
    AuthRespBytesLe L_fixed L_spqr 0 L_ct ((authCodec S).rdec t r) := by
  rcases h with rfl | ⟨wm, rfl, hik, hek, hsc, heph, hsp, hct⟩ |
      ⟨dr, rk, ck, wm, rfl, hd1, hd2, hd3, hrk, hck, hik, hek, hsc, heph, hsp, hct⟩
  · trivial
  · change AuthRespBytesLe L_fixed L_spqr 0 L_ct (.sendFreshResp (preKeyMsgOfV wm))
    exact ⟨by change wm.1.1.length ≤ _; rw [hik]; exact huPk, hek.trans hXbCap,
      by change wm.1.2.2.2.2.2.length ≤ _; rw [hsc]; exact hsc2, heph.trans hXbCap,
      hsp.trans hSpqrCap, hct.trans hAeadCap⟩
  · change AuthRespBytesLe L_fixed L_spqr 0 L_ct
      (.sendUnfreshResp (drKeyOfV dr) rk ck (preKeyMsgOfV wm))
    exact ⟨hd1.trans h32, hd2.trans h32, hd3.trans h32, hrk.trans h32, hck.trans hCkCap,
      by change wm.1.1.length ≤ _; rw [hik]; exact huPk, hek.trans hXbCap,
      by change wm.1.2.2.2.2.2.length ≤ _; rw [hsc]; exact hsc2, heph.trans hXbCap,
      hsp.trans hSpqrCap, hct.trans hAeadCap⟩

private theorem gsupp_shcrResumeKC_resp {S : Setup} {w : ℕ} (hw0 : 0 < w)
    (capG : AuthPTag → ℕ) (t : AuthQuery S) (K_on1 K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt
     L_ss L_spqr L_ct : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hd : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt
      ((mapExpr (v d)).eval ρ))
    (hsc1 : ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss)
    (hsc2 : ((mapExpr (v sc)).eval ρ).2.length ≤ L_ecPk)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    (h32 : 32 ≤ L_ecPk)
    (hXbCap : capG (.inl .x25519Base) / 9 ≤ L_ecPk)
    (hCkCap : capG (.inr .chainKdfNext) / 9 ≤ L_ecPk)
    (hSpqrCap : capG (.inr (.spqrInitSend 32 8192)) / 9 ≤ L_spqr)
    (hAeadCap : capG (.inr (.aeadEnc 8318 4096 8184)) / 9 ≤ L_ct)
    {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 capG (shcrResumeKC K_on1 K_ro sc d s) ρ out) :
    AuthRespBytesLe L_ecPk L_spqr 0 L_ct ((authCodec S).rdec t out.1) := by
  have _ := And.intro hsc1 (And.intro hRoFit hRtFit)
  revert hout
  delta shcrResumeKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrResumeKC
  intro hout
  obtain ⟨stV, hstV, hout⟩ := inGsuppL_letV' hw0 capG _ _ ρ hout
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV := hstV ▸ hs.base_ok
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  obtain ⟨_, _, hout⟩ := inGsuppL_letV' hw0 capG _ _ _ hout
  obtain ⟨finOut, hfinOut, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  have hfinResp : AuthRespBytesLe L_ecPk L_spqr 0 L_ct ((authCodec S).rdec t finOut.1) :=
    authRespBytesLe_of_finishSendSpec capG t h32 hXbCap hCkCap hSpqrCap hAeadCap
      (by simpa only [eval_mapExpr_v_step] using hd.ue_pk)
      (by simpa only [eval_mapExpr_v_step] using hsc2)
      (gsupp_shcrFinishSendKC_resp_spec hw0 capG K_on1 K_ro _ _ _ _ _
        (by simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hstVB) hfinOut)
  obtain ⟨r, hr, hout⟩ := inGsuppL_bind hw0 capG _ _ _ hout
  have houtFst : out.1 = r.1 := by
    simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_vz] using
      congrArg Prod.fst (inGsuppL_ret hw0 capG _ _ hout)
  rw [houtFst]
  unfold shcrFinC letV caseOptV at hr; dsimp only [Comp.letC] at hr
  obtain ⟨_, _, hr1⟩ := inGsuppL_letV' hw0 capG _ _ _ hr
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hr1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
  · have hrFst : r.1 = finOut.1 := by
      simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_step, eval_mapExpr_v_vz] using
        congrArg Prod.fst (inGsuppL_ret hw0 capG _ _ h)
    rwa [hrFst]

private def AuShcrRespFit (S : Setup) (t : AuthQuery S) (r : (authCodec S).R.denote) : Prop :=
  NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 17956937

attribute [local irreducible] shcrResumeKC gsupp wireEval in
private theorem auShcr_respFit_res {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (hw0 : 0 < w) {rem : Fin 2 → ℕ} (t : AuthQuery S)
    {pv : (canonAuShcrR2 S b w hw0).π.denote}
    {s : (canonAuShcrR2 S b w hw0).σ.denote}
    (hRch : auShcrReachP S b hw0 n nQ rem t pv s)
    (x₂ : Bytes × Bytes)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))))) :
    AuShcrRespFit S t v.1 := by
  obtain ⟨_, _, _, hPvB, hStB⟩ := hRch
  have hv0 : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil)))) := hv
  refine ⟨canonAuShcr_noDhSecrets_resume S b hw0 (auShcrAns w hw0) s pv x₂ v hv0, ?_⟩
  let capG := shcrAuPTagCapG authAnsCap
  have hv' := hv
  rw [← ansG_eq_auShcrAns] at hv'
  have hvRaw := gsupp_clampPhase3_shcrKindResumeC hw0 capG s pv x₂ hv'
  have hout : InGsuppShcr hw0 capG (shcrKindResumeC S (AuthKindFuels.ofBudget S b)) _ v := ⟨hvRaw⟩
  unfold shcrKindResumeC at hout
  obtain ⟨scs, hscs, hsync⟩ := inGsuppShcr_bind hw0 capG _ _ _ hout
  have hsync1 : v.1 = scs.1 := by
    unfold syncShcrShadowRespC at hsync
    obtain ⟨p0, hp0, hs1⟩ := inGsuppShcr_bind hw0 capG _ _ _ hsync
    have hp0Eq := inGsuppShcr_ret hw0 capG _ _ hp0
    obtain ⟨_, _, hs2⟩ := inGsuppShcr_bind hw0 capG _ _ _ hs1
    have hvEq := congrArg Prod.fst (inGsuppShcr_ret hw0 capG _ _ hs2)
    have hp0Fst : p0.1.1 = scs.1 := congrArg (fun q => q.1.1) hp0Eq
    exact hvEq.trans hp0Fst
  rw [hsync1]
  have h1 := gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs
  have h2 := inGsuppL_letV hw0 capG _ _ _ h1
  have h3 := inGsuppL_letV hw0 capG _ _ _ h2
  have h4 := inGsuppL_letV hw0 capG _ _ _ h3
  have hk := shcrAuPTagCapG_keyFits authAnsCap
  have hBytes : AuthRespBytesLe 14563 932067 0 932067 ((authCodec S).rdec t scs.1) :=
    gsupp_shcrResumeKC_resp hw0 capG t (AuthKindFuels.ofBudget S b).K_on1
      (AuthKindFuels.ofBudget S b).K_ro _ _ _ _
      (by simp only [eval_mapExpr_v_step, eval_mapExpr_v_vz, eval_mapExpr_fst,
            eval_mapExpr_snd, eval_mapExpr_var_vs, eval_mapExpr_var_vz]
          exact hStB)
      (by simp only [eval_mapExpr_v_step, eval_mapExpr_v_vz, eval_mapExpr_fst,
            eval_mapExpr_snd, eval_mapExpr_var_vs, eval_mapExpr_var_vz]
          exact hPvB)
      (by simp only [eval_mapExpr_v_vz, eval_mapExpr_fst,
            eval_mapExpr_snd, eval_mapExpr_var_vs, eval_mapExpr_var_vz]
          exact List.length_take_le 32 x₂.1)
      (by simp only [eval_mapExpr_v_vz, eval_mapExpr_fst,
            eval_mapExpr_snd, eval_mapExpr_var_vs, eval_mapExpr_var_vz]
          exact (List.length_take_le 1568 x₂.2).trans (by decide : 1568 ≤ 14563))
      (by rw [hk.2.1]; omega)
      ⟨by omega, by rw [hk.2.1]; omega⟩
      (by decide)
      (by rw [hk.1])
      (by dsimp only [capG, shcrAuPTagCapG]; decide)
      (by dsimp only [capG, shcrAuPTagCapG, authAnsCap]; decide)
      (by dsimp only [capG, shcrAuPTagCapG, authAnsCap]; decide)
      h4
  exact (authResponse_encode_length_le hBytes).trans (by decide)

private theorem auShcr_rSer_time_res_le (S : Setup) (b : QueryBudget) (w n : ℕ)
    (t : AuthQuery S) {r : (authCodec S).R.denote} (hr : AuShcrRespFit S t r) :
    5 + (authRSer w []).time r + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSR := by
  have ht := authRSer_time_le w (π := []) (by decide) t hr.1
  have hlen := hr.2
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

end ResumeRespBounds

/-! ## 4. `CompXB` Fuel Bounds (`shcrXR` & `shcrXF`) and `compFitsW` Wrappers -/

section CompXBBounds

attribute [local irreducible] shcrKindResumeC

private theorem pbytesConsCost_mono {m a b : ℕ} (h : a ≤ b) :
    pbytesConsCost m a ≤ pbytesConsCost m b := by
  unfold pbytesConsCost
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 1377
    (Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.div_le_div_right (Nat.add_le_add_right h 31))
        (Nat.div_le_div_right (Nat.add_le_add_right h 32))) 2)) _

private theorem pbytesCatCost_mono {m n a1 a2 b1 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    pbytesCatCost m n a1 b1 ≤ pbytesCatCost m n a2 b2 := by
  unfold pbytesCatCost
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 1377
    (Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.div_le_div_right (Nat.add_le_add_right ha 31))
          (Nat.div_le_div_right (Nat.add_le_add_right hb 31)))
        (Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add ha hb) 31))) 4)) _

private theorem firstMsgADCost_mono_ikB {LikA L1 L2 Leph Lpq : ℕ} (hL : L1 ≤ L2) :
    firstMsgADCost LikA L1 Leph Lpq ≤ firstMsgADCost LikA L2 Leph Lpq := by
  unfold firstMsgADCost
  dsimp only
  set be := bits (Leph + 1)
  set bp := bits Lpq
  have hc1 := pbytesConsCost_mono (m := 32) hL
  have hc2 := pbytesCatCost_mono (m := 33) (n := 33) (le_rfl : LikA + 1 ≤ LikA + 1)
    (by omega : L1 + 1 ≤ L2 + 1)
  have hc3 := pbytesCatCost_mono (m := 66) (n := 1)
    (by omega : LikA + L1 + 2 ≤ LikA + L2 + 2) (le_rfl : 1 ≤ 1)
  have hc4 := pbytesCatCost_mono (m := 67) (n := 44)
    (by omega : LikA + L1 + 3 ≤ LikA + L2 + 3) (le_rfl : be + Leph + 3 ≤ be + Leph + 3)
  have hc5 := pbytesCatCost_mono (m := 111) (n := 4)
    (by omega : LikA + L1 + be + Leph + 6 ≤ LikA + L2 + be + Leph + 6) (le_rfl : 4 ≤ 4)
  have hc6 := pbytesCatCost_mono (m := 115) (n := 8203)
    (by omega : LikA + L1 + be + Leph + 10 ≤ LikA + L2 + be + Leph + 10)
    (le_rfl : bp + Lpq + 2 ≤ bp + Lpq + 2)
  have s1 := Nat.add_le_add_left hc1 (pbytesConsCost 32 LikA)
  have s2 := Nat.add_le_add s1 hc2
  have s3 := Nat.add_le_add_right s2 (pbytesLitCost 1 1)
  have s4 := Nat.add_le_add s3 hc3
  have s5 := Nat.add_le_add_right s4
    (pbytesConsCost 32 Leph + pbytesLenCost + pbVarintCost (Leph + 1) +
      pbytesCatCost 10 33 (be + 1) (Leph + 1) + pbytesConsCost 43 (be + Leph + 2))
  have s6 := Nat.add_le_add s5 hc4
  have s7 := Nat.add_le_add_right s6 (pbytesLitCost 4 4)
  have s8 := Nat.add_le_add s7 hc5
  have s9 := Nat.add_le_add_right s8
    (pbytesLenCost + pbytesLitCost 8203 0 +
      (pbytesLenCost + pbVarintCost Lpq +
        pbytesCatCost 10 8192 (bp + 1) Lpq + pbytesConsCost 8202 (bp + Lpq + 1)))
  exact Nat.add_le_add s9 hc6

private theorem pbytesEqCost_le_at64 {w : ℕ} (hw64 : 64 ≤ w) (m n L : ℕ) :
    pbytesEqCost w m n L ≤ pbytesEqCost 64 m n L := by
  unfold pbytesEqCost
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 1377
    (Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1)) _

private theorem qBits1_mono_w {w : ℕ} (hw : w ≤ 192) (a c : ℕ) :
    qBits1 w a c ≤ qBits1 192 a c := by
  unfold qBits1; omega

private theorem qBits2_mono {w L1 L2 : ℕ} (hw : w ≤ 192) (hL : L1 ≤ L2) (a c : ℕ) :
    qBits2 w a L1 c ≤ qBits2 192 a L2 c := by
  unfold qBits2; omega

private theorem qBitsOpt2_mono_w {w : ℕ} (hw : w ≤ 192) (a b c : ℕ) :
    qBitsOpt2 w a b c ≤ qBitsOpt2 192 a b c := by
  unfold qBitsOpt2; omega

private theorem qBitsAead_mono {w a1 a2 p1 p2 : ℕ} (hw : w ≤ 192) (ha : a1 ≤ a2) (hp : p1 ≤ p2)
    (m c : ℕ) : qBitsAead w m a1 p1 c ≤ qBitsAead 192 m a2 p2 c := by
  unfold qBitsAead; omega

private theorem add_le_extra_r {a b c d e : ℕ} (h1 : a ≤ b) (h2 : c ≤ d + e) :
    a + c ≤ (b + d) + e := by omega

private theorem add_le_extra_both {a b e1 c d e2 : ℕ} (h1 : a ≤ b + e1) (h2 : c ≤ d + e2) :
    a + c ≤ (b + d) + (e1 + e2) := by omega

private theorem shcrResumeCost_mono_at {w K_on1 K_ro L : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hL : L ≤ 116508) :
    shcrResumeCost w K_on1 K_ro 14563 29127 L L L 32 L (shcrAuPTagCapG authAnsCap) ≤
      shcrResumeCost 192 0 0 14563 29127 116508 116508 116508 32 116508
        (shcrAuPTagCapG authAnsCap) +
      1377 * 1820 +
      K_ro * (pbytesEqCost 64 192 192 58316 +
        (pbytesEqCost 64 32 32 32 + pbytesEqCost 64 32 32 14563)) +
      K_on1 * (pbytesEqCost 64 32 32 14563 + pbytesEqCost 64 1568 1568 29127) := by
  let capG := shcrAuPTagCapG authAnsCap
  let capX := capG (.inl .x25519)
  let capXB := capG (.inl .x25519Base)
  let L_dh := capX / 9
  let L_xb := capXB / 9
  let L_sec := 32 + L_dh + L_dh + L_dh + L_dh + 32
  let capSeed := capG (.inr .chainKdfSeed)
  let capNext := capG (.inr .chainKdfNext)
  let capSpqr := capG (.inr (.spqrInitSend 32 8192))
  let L_spqr := capSpqr / 9
  let capDmk := capG (.inr (.deriveMsgKeys 32))
  let L_mk := capDmk / 9
  let capEnc := capG (.inr (.aeadEnc 8318 4096 8184))
  have hdhEq : L_dh = 14563 := by decide
  have hsecEq : L_sec = 58316 := by decide
  have hh1 : buildSecretsCost L_dh L_dh L_dh L_dh 32 + hkdfOrRoCost w K_ro L_sec ≤
      (buildSecretsCost L_dh L_dh L_dh L_dh 32 + hkdfOrRoCost 192 0 L_sec) +
        K_ro * pbytesEqCost 64 192 192 58316 := by
    rw [hsecEq]
    unfold hkdfOrRoCost
    rw [Nat.zero_mul, Nat.zero_add]
    have hm := Nat.mul_le_mul_left K_ro (pbytesEqCost_le_at64 hw64 192 192 58316)
    generalize buildSecretsCost L_dh L_dh L_dh L_dh 32 = bs
    generalize sampDrKey96Cost = sd
    generalize K_ro * pbytesEqCost w 192 192 58316 = x1 at hm ⊢
    generalize K_ro * pbytesEqCost 64 192 192 58316 = x2 at hm ⊢
    omega
  have hh2 : rootRoCost w K_ro 32 L_dh ≤
      rootRoCost 192 0 32 L_dh +
        K_ro * (pbytesEqCost 64 32 32 32 + pbytesEqCost 64 32 32 14563) := by
    rw [hdhEq]
    unfold rootRoCost
    rw [Nat.zero_mul, Nat.zero_add]
    have hm := Nat.mul_le_mul_left K_ro
      (Nat.add_le_add (pbytesEqCost_le_at64 hw64 32 32 32)
        (pbytesEqCost_le_at64 hw64 32 32 14563))
    generalize sampBytes32Cost + sampBytes32Cost = sb2
    generalize K_ro * (pbytesEqCost w 32 32 32 + pbytesEqCost w 32 32 14563) = y1 at hm ⊢
    generalize K_ro * (pbytesEqCost 64 32 32 32 + pbytesEqCost 64 32 32 14563) = y2 at hm ⊢
    omega
  have hon : K_on1 * pbytesEqCost w 32 32 14563 + K_on1 * pbytesEqCost w 1568 1568 29127 ≤
      (0 * pbytesEqCost 192 32 32 14563 + 0 * pbytesEqCost 192 1568 1568 29127) +
        K_on1 * (pbytesEqCost 64 32 32 14563 + pbytesEqCost 64 1568 1568 29127) := by
    simp only [Nat.zero_mul, Nat.zero_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left K_on1
      (Nat.add_le_add (pbytesEqCost_le_at64 hw64 32 32 14563)
        (pbytesEqCost_le_at64 hw64 1568 1568 29127))
  have hpPt : pbytesEqCost w 4096 4096 L ≤ pbytesEqCost 192 4096 4096 116508 + 1377 * 1820 := by
    have hLw : L / w ≤ 1820 :=
      (Nat.div_le_div_right hL).trans ((Nat.div_le_div_left hw64 (by decide)).trans (by decide))
    have h192 : 116508 / 192 = 606 := by decide
    unfold pbytesEqCost
    rw [h192]
    generalize L / w = dL at hLw ⊢
    omega
  have hadL : firstMsgADLen 14563 L L_xb L_spqr ≤ firstMsgADLen 14563 116508 L_xb L_spqr := by
    unfold firstMsgADLen
    generalize bits (L_xb + 1) = b1
    generalize bits L_spqr = b2
    omega
  have hadC := firstMsgADCost_mono_ikB (LikA := 14563) (Leph := L_xb) (Lpq := L_spqr) hL
  have t16 := add_le_extra_both hon hpPt
  have t15 := add_le_extra_r (Nat.add_le_add_right (qBitsAead_mono hw192 hadL hL L_mk capEnc) 6) t16
  have t14 := add_le_extra_r hadC t15
  have t13 := add_le_extra_r (qBitsOpt2_mono_w hw192 (capSeed / 9) L_spqr capDmk) t14
  have t12 := add_le_extra_r (qBits2_mono hw192 (le_rfl : 32 ≤ 32) 32 capSpqr) t13
  have t11 := add_le_extra_r (qBits1_mono_w hw192 32 capNext) t12
  have t10 := add_le_extra_r (qBits1_mono_w hw192 32 capSeed) t11
  have t9 := add_le_extra_both hh2 t10
  have t8 := add_le_extra_r (qBits2_mono hw192 hL 32 capX) t9
  have t7 := add_le_extra_r (qBits1_mono_w hw192 32 capXB) t8
  have t6 := add_le_extra_both hh1 t7
  have t5 := add_le_extra_r (Nat.add_le_add_left (qBits2_mono hw192 hL 32 capX) (pbytesLitCost 32 0)) t6
  have t4 := add_le_extra_r (qBits2_mono hw192 hL 32 capX) t5
  have t3 := add_le_extra_r (qBits2_mono hw192 hL 32 capX) t4
  have t2 := add_le_extra_r (qBits2_mono hw192 hL 32 capX) t3
  have t1 := add_le_extra_r (qBits1_mono_w hw192 32 capXB) t2
  have t0 : shcrResumeCost w K_on1 K_ro 14563 29127 L L L 32 L capG ≤
      shcrResumeCost 192 0 0 14563 29127 116508 116508 116508 32 116508 capG +
        (K_ro * pbytesEqCost 64 192 192 58316 +
          (K_ro * (pbytesEqCost 64 32 32 32 + pbytesEqCost 64 32 32 14563) +
            (K_on1 * (pbytesEqCost 64 32 32 14563 + pbytesEqCost 64 1568 1568 29127) +
              1377 * 1820))) :=
    add_le_extra_r (le_rfl : 3 * sampBytes32Cost ≤ 3 * sampBytes32Cost) t1
  exact t0.trans (le_of_eq (by dsimp only [capG]; ring))

private theorem bits_xb_eq : bits (2 ^ 17 / 9 + 1) = 14 := by
  have heq : 2 ^ 17 / 9 + 1 = 14564 := by decide
  rw [heq]
  have h1 : 13 ≤ Nat.log 2 14564 := Nat.le_log_of_pow_le (by decide) (by norm_num)
  have h2 : Nat.log 2 14564 < 14 := Nat.log_lt_of_lt_pow (by decide) (by norm_num)
  unfold bits; omega

private theorem bits_spqr_eq : bits (2 ^ 23 / 9) = 20 := by
  have heq : 2 ^ 23 / 9 = 932067 := by decide
  rw [heq]
  have h1 : 19 ≤ Nat.log 2 932067 := Nat.le_log_of_pow_le (by decide) (by norm_num)
  have h2 : Nat.log 2 932067 < 20 := Nat.log_lt_of_lt_pow (by decide) (by norm_num)
  unfold bits; omega

private theorem shcrResumeCost_const_ub :
    shcrResumeCost 192 0 0 14563 29127 116508 116508 116508 32 116508
      (shcrAuPTagCapG authAnsCap) + 1377 * 1820 ≤ 4000000000 := by
  dsimp only [shcrResumeCost, shcrFinishSendCost, shcrAuPTagCapG, authAnsCap,
    hkdfOrRoCost, rootRoCost, buildSecretsCost, firstMsgADCost, firstMsgADLen,
    qBits1, qBits2, qBitsOpt2, qBitsAead, pbytesConsCost, pbytesCatCost, pbytesLitCost,
    pbytesEqCost, pbVarintCost, pbytesLenCost, sampBytes32Cost, sampDrKey96Cost,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX.pbytesWidenCost]
  rw [bits_xb_eq, bits_spqr_eq]
  norm_num

private theorem clampPairCost_32_1568_le {S : Setup} {n : ℕ} {x₂ : Bytes × Bytes}
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    clampPairCost 32 1568 x₂.1.length x₂.2.length ≤ 5 * authNIO n + 15000000 := by
  have heq : ((shcrWire (authGame S)).cIn₂.encode x₂).length =
      (BitCodec.encode x₂.1 ++ BitCodec.encode x₂.2).length := rfl
  rw [heq, List.length_append, bytes_encode_length, bytes_encode_length] at hx₂
  set q1 := (x₂.1.length + 31) / 32
  set q2 := (x₂.2.length + 31) / 32
  have hq1 : 32 * q1 ≤ x₂.1.length + 31 := Nat.mul_div_le (x₂.1.length + 31) 32
  have hq2 : 32 * q2 ≤ x₂.2.length + 31 := Nat.mul_div_le (x₂.2.length + 31) 32
  unfold clampPairCost
  change (1377 * (32 + 32) + 1377 * (q1 + (32 + 31) / 32 + 2)) +
    (1377 * (1568 + 1568) + 1377 * (q2 + (1568 + 31) / 32 + 2)) ≤ _
  have hc1 : (32 + 31) / 32 = 1 := by decide
  have hc2 : (1568 + 31) / 32 = 49 := by decide
  rw [hc1, hc2]
  omega

private theorem syncRoBothCost_le_at {w K l1 l2 H : ℕ} (hw64 : 64 ≤ w)
    (hl1 : l1 ≤ 116508) (hl2 : l2 ≤ 116508) (hH : avlHeightCap K ≤ H) :
    syncRoBothCost w K l1 l2 ≤ 25000000 * H + 9600000 := by
  have hd1 : l1 / w ≤ 1820 :=
    (Nat.div_le_div_right hl1).trans ((Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num))
  have hd2 : l2 / w ≤ 1820 :=
    (Nat.div_le_div_right hl2).trans ((Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num))
  have hs1 : avlHeightCap K * (63 * l1 + 86) ≤ H * (63 * 116508 + 86) :=
    Nat.mul_le_mul hH (Nat.add_le_add_right (Nat.mul_le_mul_left 63 hl1) 86)
  have hs2 : avlHeightCap K * (2 * (63 * l2 + 86) + (1377 * 64 + 1377 * (l2 / w + 1))) ≤
      H * (2 * (63 * 116508 + 86) + (1377 * 64 + 1377 * (1820 + 1))) :=
    Nat.mul_le_mul hH
      (Nat.add_le_add
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 63 hl2) 86))
        (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right hd2 1)) (1377 * 64)))
  have ha1 : avlSearch192Cost w K l1 ≤
      H * (63 * 116508 + 86) + (1377 * 384 + 1377 * (1820 + 1)) := by
    unfold avlSearch192Cost
    exact Nat.add_le_add hs1
      (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right hd1 1)) (1377 * 384))
  have ha2 : avlSearchPair32Cost w K l2 ≤
      H * (2 * (63 * 116508 + 86) + (1377 * 64 + 1377 * (1820 + 1))) +
        2 * (1377 * 64 + 1377 * (1820 + 1)) := by
    unfold avlSearchPair32Cost
    exact Nat.add_le_add hs2
      (Nat.mul_le_mul_left 2
        (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right hd2 1)) (1377 * 64)))
  unfold syncRoBothCost
  refine (Nat.add_le_add (Nat.add_le_add_left ha1 6) (Nat.add_le_add_left ha2 12)).trans ?_
  have hc1 : 63 * 116508 + 86 = 7340090 := by norm_num
  have hc2 : 2 * (63 * 116508 + 86) + (1377 * 64 + 1377 * (1820 + 1)) = 17275825 := by norm_num
  have hc3 : 1377 * 384 + 1377 * (1820 + 1) = 3036285 := by norm_num
  have hc4 : 2 * (1377 * 64 + 1377 * (1820 + 1)) = 5191290 := by norm_num
  rw [hc1, hc2, hc3, hc4]
  omega

private theorem auShcr_compXB_res {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : AuShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20)
    {rem : Fin 2 → ℕ} {t : AuthQuery S}
    {pv : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).π.denote}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote}
    (hRch : auShcrReachP S b (auShcr_hw0 h.hw64) n nQ rem t pv s)
    {x₂ : Bytes × Bytes}
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    ∃ X, CompXB (I := kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume X ∧
      X (.cons s (.cons pv (.cons x₂ .nil))) ≤ (canonAuthHeadlineFuels S b n).shcrXR := by
  obtain ⟨hr0_lt, _, _, hPvB, hStB⟩ := hRch
  have hmOn1 : 1 ≤ authKindCounts b 0 := by omega
  have hBnd : clampPairCost 32 1568 x₂.1.length x₂.2.length +
      (shcrResumeCost w (AuthKindFuels.ofBudget S b).K_on1 (AuthKindFuels.ofBudget S b).K_ro
        14563 29127 (nQ / 9) (nQ / 9) (nQ / 9) 32 (nQ / 9) (auAuthPrimCapG authAnsCap) +
       syncRoBothCost w (AuthKindFuels.ofBudget S b).K_cap
        (max (max (nQ / 9) 87411) (32 + 4 * ((auAuthPrimCapG authAnsCap) (.inl .x25519) / 9) + 32))
        (max (max (nQ / 9) 14563) (max 32 ((auAuthPrimCapG authAnsCap) (.inl .x25519) / 9)))) ≤
      (canonAuthHeadlineFuels S b n).shcrXR := by
    rw [← shcrAuPTagCapG_eq_auAuthPrimCapG]
    let capG := shcrAuPTagCapG authAnsCap
    have hw64 := h.hw64; have hw192 := h.hw192; have hq192 := h.q192
    let mOn := authKindCounts b 0; let mOff := authKindCounts b 1
    have hmOnQ : mOn ≤ b.q_total := (authKindCounts_zero_le b).trans (Nat.min_le_right _ _)
    have hmOffQ : mOff ≤ b.q_total := authKindCounts_one_le b
    have hKon1 : (AuthKindFuels.ofBudget S b).K_on1 ≤ mOn + 1 := Nat.min_le_right _ _
    have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ mOff + mOn := Nat.min_le_right _ _
    have hClamp := clampPairCost_32_1568_le hx₂
    have hnq9 : nQ / 9 ≤ 116508 := (Nat.div_le_div_right hnQ).trans (by norm_num)
    have hResLe : shcrResumeCost w (AuthKindFuels.ofBudget S b).K_on1
        (AuthKindFuels.ofBudget S b).K_ro 14563 29127 (nQ / 9) (nQ / 9) (nQ / 9) 32 (nQ / 9)
        capG ≤ 4000000000 + 2500000 * (mOff + mOn) + 6000000 * (mOn + 1) := by
      have hm := shcrResumeCost_mono_at (K_on1 := (AuthKindFuels.ofBudget S b).K_on1)
        (K_ro := (AuthKindFuels.ofBudget S b).K_ro) hw64 hw192 hnq9
      have hc := shcrResumeCost_const_ub
      have hroM := Nat.mul_le_mul hKro (show pbytesEqCost 64 192 192 58316 +
        (pbytesEqCost 64 32 32 32 + pbytesEqCost 64 32 32 14563) ≤ 2500000 by norm_num [pbytesEqCost])
      have honM := Nat.mul_le_mul hKon1 (show pbytesEqCost 64 32 32 14563 +
        pbytesEqCost 64 1568 1568 29127 ≤ 6000000 by norm_num [pbytesEqCost])
      dsimp only [capG] at hm ⊢; omega
    have hx14 : capG (.inl .x25519) / 9 = 14563 := by decide
    have hLro : max (max (nQ / 9) 87411) (32 + 4 * (capG (.inl .x25519) / 9) + 32) ≤ 116508 := by
      rw [hx14]; omega
    have hLrt : max (max (nQ / 9) 14563) (max 32 (capG (.inl .x25519) / 9)) ≤ 116508 := by
      rw [hx14]; omega
    have hMin1 : min mOn 1 = 1 := Nat.min_eq_right hmOn1
    have hH : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤
        if mOn + mOff < 1024 then 24 else 388 := by
      split_ifs with hSmall
      · have hK : (AuthKindFuels.ofBudget S b).K_cap < 2 ^ 12 := by
          change mOff + 2 * mOn + 1 < 2 ^ 12; omega
        have := bits_le_of_lt_two_pow (by decide) hK; unfold avlHeightCap; omega
      · have hK : (AuthKindFuels.ofBudget S b).K_cap < 2 ^ 194 := by
          change mOff + 2 * mOn + 1 < 2 ^ 194; omega
        have := bits_le_of_lt_two_pow (by decide) hK; unfold avlHeightCap; omega
    have hSync := syncRoBothCost_le_at hw64 hLro hLrt hH
    have hSum := Nat.add_le_add hClamp (Nat.add_le_add hResLe hSync)
    refine hSum.trans ?_
    dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
    change _ ≤ 55 * (authNIO n + 1) + 1700000000 + 8800000000 * min mOn 1 +
      50000000 * mOn + 20000000 * mOff
    rw [hMin1]; split_ifs <;> omega
  obtain ⟨X, hX, hXle⟩ := shcr_xRes_clamped_bits_ec S b h.hw64 (auAuthPrimCapG authAnsCap)
    (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap) (auShcr_bitsEC h.hw64) hBnd
  exact ⟨X, hX, hXle s pv x₂ hStB hPvB le_rfl le_rfl⟩

attribute [local irreducible] compFitsW in
private theorem auShcr_fitsRes_of_reachP {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : AuShcrWidthHyps S b w n) {rem : Fin 2 → ℕ} {t : AuthQuery S}
    {pv : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).π.denote}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote}
    (hRch : auShcrReachP S b (auShcr_hw0 h.hw64) n nQ rem t pv s)
    (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    compFitsW (I := kiPrJ w (auShcr_hw0 h.hw64)) w sEnc
      (auShcrAns w (auShcr_hw0 h.hw64))
      (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume
      (.cons s (.cons pv (.cons x₂ .nil))) :=
  canonAuShcr_fitsRes h.hw64 h.hw192 h.hS h.hwOK
    (le_trans (Nat.sub_le _ _) (Nat.le_succ_of_le (authKindCounts_zero_le b)))
    (le_trans (Nat.sub_le _ _) (authKindCounts_one_le b))
    s pv x₂ hRch.2.2.1 hx₂

end CompXBBounds

/-! ## 5. Generic One-Shot `PhaseOKG ∧ (touched < B)` Closers & All 5 Public Theorems -/

section PhaseClosers

attribute [local irreducible] canonAuShcrR2

private theorem auShcrHp₁_step_res_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (n c0 c1 : ℕ) :
    auShcrHp₁ S b hw0 n c0 c1 +
      ((canonAuthHeadlineFuels S b n).shcrTDR +
        (35 * (canonAuShcrR2 S b w hw0).resume.cost +
          (canonAuthHeadlineFuels S b n).shcrXR)) ≤
      auShcrHp₂ S b hw0 n c0 c1 := by
  dsimp only [auShcrHp₁, auShcrHp₂]
  generalize (canonAuthHeadlineFuels S b n).shcrTDR +
    (35 * (canonAuShcrR2 S b w hw0).resume.cost +
      (canonAuthHeadlineFuels S b n).shcrXR) = R
  omega

set_option linter.style.haveILetI false in
private theorem auShcr_res_gen {S : Setup} {b : QueryBudget} {w n nQ B : ℕ}
    (h : AuShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20)
    (hB : canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) ≤ B)
    (rem : Fin 2 → ℕ) (t : AuthQuery S)
    {β : Type} (rd : (authCodec S).R.denote → β) (dec : List Bool → β)
    (hOut : ∀ r, AuShcrRespFit S t r → dec ((authRSer w []).bits r) = rd r)
    (snap : RAMSnapshot numRegs)
    (pv : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).π.denote)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hInv : auShcrInvP S b (auShcr_hw0 h.hw64) n rem t snap pv s)
    (hRch : auShcrReachP S b (auShcr_hw0 h.hw64) n nQ rem t pv s)
    (htch0 : ∀ a ∈ snap.touched, a < B)
    (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    let hw0 := auShcr_hw0 h.hw64
    let T := auShcrArm2T S b h.hw64 n
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (auShcrAns w hw0)
      T.resumeP T.tRes snap ((shcrWire (authGame S)).cIn₂.encode x₂)
      _ _ (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) _
      (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs)
          (q : β × (canonAuShcrR2 S b w hw0).σ.denote) =>
        dec p.1 = q.1 ∧ auShcrInv₂ S b hw0 n x₂ b.q_total rem p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec
          (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.resumeP T.tRes
          snap ((shcrWire (authGame S)).cIn₂.encode x₂)) →
      ∀ a ∈ c_end.touched, a < B) := by
  letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
  letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
  have hT := auShcr_arm2T_res S b h.hw64 n
  dsimp only at hT ⊢
  rw [hT.1, hT.2]
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  obtain ⟨X, hX, hxRes⟩ := auShcr_compXB_res h hnQ hRch hx₂
  have hg := genOKCHT_to_CFHT (J := kiPrJ w (auShcr_hw0 h.hw64))
    ((auShcr_redGenOK2HT S b h.hw64 h.hw192).resume hX)
  have hfits := auShcr_fitsRes_of_reachP h hRch x₂ hx₂
  have hin := auShcr_inOK_of_le h ((shcrWire (authGame S)).cIn₂.encode x₂)
    (hx₂.trans (Nat.le_succ _))
  have htS_le := auShcr_tsr_le_tsMax S b n
  have hboth := natRes_phaseOKG_and_touched_at (I := kiPrJ w (auShcr_hw0 h.hw64)) (B := B)
    (auShcr_hw0 h.hw64) RAMMacros.none sEnc
    (auShcrAns w (auShcr_hw0 h.hw64)) (pqAuthEMF w)
    (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
    (shcrFB w n) (auShcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
      (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume)
    (auShcrHp₁ S b (auShcr_hw0 h.hw64) n (authKindCounts b 0 - rem 0)
      (authKindCounts b 1 - rem 1))
    (auShcrHp₂ S b (auShcr_hw0 h.hw64) n (authKindCounts b 0 - rem 0)
      (authKindCounts b 1 - rem 1))
    (auShcrHm S b n)
    (canonAuthHeadlineFuels S b n).shcrXR
    (35 * (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume.cost +
      (canonAuthHeadlineFuels S b n).shcrXR)
    (canonAuthHeadlineFuels S b n).shcrTDR (canonAuthHeadlineFuels S b n).shcrTSR
    _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    (pbPairLay 32 1568) (layW_pbPair (auShcr_hw8 h.hw64) 32 1568) rfl
    (authRSer w []) (authRSer_t w [])
    (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume hg le_rfl
    rd dec (AuShcrRespFit S t) (fun _ hv => auShcr_respFit_res (auShcr_hw0 h.hw64) t hRch x₂ hv)
    (pqCanonHm_natWidthAt_of_ramWidthOK (auShcr_hw0 h.hw64) htS_le h.hwOK)
    (shcr_layoutOK_res S b h.hw64 n) (by decide)
    (auShcrHp₁_step_res_le S b (auShcr_hw0 h.hw64) n _ _)
    (auShcrHp₂_le_hm S b (auShcr_hw0 h.hw64) h.q192 (Nat.sub_le _ _) (Nat.sub_le _ _))
    (fun _ hr => auShcr_rSer_time_res_le S b w n t hr)
    hOut snap htch0 hNInv ((shcrWire (authGame S)).cIn₂.encode x₂) hin
    (pbPair_layEnc 32 1568 x₂).symm (pbPair_layOK 32 1568 x₂)
    (valFitsW_of_noNatList sEnc (pbPairLay 32 1568) rfl x₂
      (by rw [pbPair_layEnc]; exact hin.1))
    (pbPair_32_1568_ndesSlopeTD_le h.hw192 hx₂)
    (Nat.add_le_add_left hxRes _) le_rfl hfits
  exact ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, hx₂, hr0, hr1, hN⟩) hboth.1, hboth.2⟩

set_option linter.style.haveILetI false in
/-- **Public Theorem 1/5 (`auShcr_res`):** strong `PhaseOKG` for `resume`. -/
theorem auShcr_res {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ rem t snap pv s, auShcrInvP S b (auShcr_hw0 h.hw64) n rem t snap pv s →
      auShcrReachP S b (auShcr_hw0 h.hw64) n nQ rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.resumeP T.tRes snap ((shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).resume (.cons s (.cons pv (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (authCodec S).R.denote × (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote) =>
          (shcrWire (authGame S)).game.decR t p.1 = (authCodec S).rdec t q.1 ∧
            auShcrInv₂ S b (auShcr_hw0 h.hw64) n x₂ b.q_total rem p.2 q.2) := by
  letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
  letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
  dsimp only
  intro rem t snap pv s hI hR x₂ hx₂
  exact phaseOKG_map_id ((auShcr_res_gen h _hnQ
    (Nat.le_max_left (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) (snap.touched.sup id + 1))
    rem t ((authCodec S).rdec t) ((shcrWire (authGame S)).game.decR t)
    (fun r hr => by rw [authRSer_bits w [] t hr.1]; exact authGame_decR_encode S t _)
    snap pv s hI hR (snap_touched_lt_max _ snap) x₂ hx₂).1)

set_option linter.style.haveILetI false in
/-- **Public Theorem 3/5 (`auShcr_postFin`):** strong `PhaseOKG` for Stage-2 `finish` (`postFin`). -/
theorem auShcr_postFin {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ x₂ k rem snap s, auShcrInv₂ S b (auShcr_hw0 h.hw64) n x₂ k rem snap s →
      auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ k rem s → ∀ c : Bool,
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.finishP T.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (authGame S)).cOut.decodeOut p.1 = o) :=
  fun x₂ _ _ snap s hI hR c =>
    (auShcr_fin_gen h hnQ_n (Nat.le_max_left _ _) (shcrWire (authGame S)).cOut.decodeOut
      (fun o _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut [] o)
      (auShcrHp₂_add_fin_le_hm S b (auShcr_hw0 h.hw64) h.q192 (Nat.sub_le _ _) (Nat.sub_le _ _))
      c snap s hI.2.2.2 (AuShcrFinSt.of_reach₂ hR) (snap_touched_lt_max _ snap) x₂ hI.1).1

set_option linter.style.haveILetI false in
/-- **Public Theorem 4/5 (`auShcr_tRes`):** touched-address `< canonSpace` and response roundtrip
on `resume`. -/
theorem auShcr_tRes {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ rem t snap pv s, auShcrInvP S b hw0 n rem t snap pv s →
      auShcrReachP S b hw0 n nQ rem t pv s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.resumeP T2.tRes
            snap ((shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  dsimp only
  intro rem t snap pv s hI hR hT _hq x₂ hx₂ out c ho
  have hBoth := auShcr_res_gen h _hnQ le_rfl rem t
    (fun r => BitCodec.encode ((authCodec S).rdec t r)) id
    (fun r hr => authRSer_bits w [] t hr.1)
    snap pv s hI hR hT x₂ hx₂
  dsimp only at hBoth ho
  refine ⟨hBoth.2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, val, -, -, hrel⟩ :=
    phaseOKG_where_halts w RAMMacros.none sEnc (auShcrAns w hw0)
      (auShcrArm2T S b h.hw64 n).resumeP (auShcrArm2T S b h.hw64 n).tRes snap
      ((shcrWire (authGame S)).cIn₂.encode x₂)
      (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) _ _
      hBoth.1 (wireAnsPred (auShcrAns w hw0)) (fun _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout : out = BitCodec.encode ((authCodec S).rdec t val.1) := hrel.1
  rw [hout]
  exact congrArg BitCodec.encode (authGame_decR_encode S t ((authCodec S).rdec t val.1)).symm

set_option linter.style.haveILetI false in
/-- **Public Theorem 5/5 (`auShcr_tPostFin`):** touched-address `< canonSpace` and output
decodability on `postFin`. -/
theorem auShcr_tPostFin {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (_hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ x₂ k rem snap s, auShcrInv₂ S b hw0 n x₂ k rem snap s →
      auShcrReach₂ S b hw0 n nQ x₂ k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ c₀ : Bool, ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.finishP T2.tFin
            snap ((shcrWire (authGame S)).cAOut.encode c₀ ++
              (shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail) :=
  fun x₂ _ _ snap s hI hR hT _ c₀ _ _ _ ho =>
    let hFin := AuShcrFinSt.of_reach₂ hR
    auShcr_tDone_aux h c₀ snap s x₂
      (auShcr_fin_gen h hnQ_n le_rfl (sentinelDecBytes (max 1568 (n / 9)))
        (fun o _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode (max 1568 (n / 9)) o)
        (auShcrHp₂_add_fin_le_hm S b (auShcr_hw0 h.hw64) h.q192 (Nat.sub_le _ _) (Nat.sub_le _ _))
        c₀ snap s hI.2.2.2 hFin hT x₂ hI.1)
      (auShcr_len_of_finSt h hnQ_n s hFin c₀ x₂)
      ho

end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin
