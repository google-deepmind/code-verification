/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Native Serializer & `exactX` Closure for `KeyInd.shcr` (`PqCanonKiShcrExactX`)

Untrusted proof module (`std3` axioms only). Establishes:
1. **`ShcrRespFit` & native serializer step bounds (`§1`):** proves `30 + (pbSer w 1568 π).time c ≤ 26_000_000`
   and `30 + (keyIndRSer w π).time r ≤ 110_000_000` across all 6 phases of `canonKiShcrHR2` using only
   `LeafAll ShcrCap` (from `PqCanonKiShcrResClose`) plus local query-answer caps on `rBundle` and
   `rInitUnfresh`, and proves that any `.inr` pause in `handlePre` occurs on online kind `0`.
2. **`kiPX` (`exactX`) & per-kind `tB` / `stepFuel` bounds (`§2–§3`):** proves closed `exactX` bounds for
   `init`, `chDone`, `resume`, `finish`, `handlePre`, and `handlePost` (and per-kind `35 * costAtS + exactX`
   body bounds matching `canonKeyIndHeadlineFuels S b n`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ramWireMax stepFuel)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB PTag Sig Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrim castLegacySamp compRename embedCtx embedTy
  embedVar exprRename exprRename_eval finSidToNatExpr liftRen mapComp mapExpr mapKeyIndPrimTag
  mapOpExpr mapSamp mapSampCast mapSampH tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE dispatchKeyIndQ finPairToNatE finTripleToNatE initFinishPreRoC initPayToNatE
   keyIndCoreFuels ren2 ren3 ren4 ren5 ren6 roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
   shcrActiveGenSpkLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg shcrInitPrin1KeyLeg
   shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg shcrResumePreRoC
   shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE shcrSetRoRespC
   shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (coreAcceptPreRoCH initFinishPostRoCH shcrAccArmPostKH shcrAcceptPostRoCH shcrAcceptPreRoCH
   shcrInitArmPostKH shcrInitArmPreKH shcrInitiatePostRoCH shcrInitiatePreRoCH
   shcrKindHandlePostCH shcrKindHandlePreCH shcrKindResumeCH shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlHeightCap avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlTy sampleDrKey96AtomicC
   samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum
  compOpsB_rename exprOpsB_rename)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (EnvLeaf compLeaf exprLeaf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR2 mapQueryComp mapQueryRed2 tightWidths widenPBE widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (avlRebalanceStepE_noOp
  exprExtra_eq_zero_of_noOp exprExtra_exprRename loopX_le_mul nat_sSup_le_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase1 clampPhase3 needsClamp renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKiShcrHR2_costAtS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_exactX_cd_eq_zero
  kiShcr_exactX_init_le kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (ByteCap KiShcrWidthHyps LNLe
  ShcrCap ansLeaf_byteCap_prim ansLeaf_shcrCap
 
  gsupp_canonKiPrim_subset kiShcrNBase kiShcrNTop
  kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res opLeaf_shcrCap opShcrCapB pbSer_time_le_any primPullA
  shcrCap_clampIn2 shcrCap_keyIndQ shcrKH_sc_handlePost
  shcrKH_sc_handlePre shcrKH_sc_resume shcrWidthCap smpLeaf_shcrCap wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_roQuery_len_le_wireMax pqEMF_opX_bv256ToPbytes32 pqEMF_opX_bytesEq_le
  pqEMF_opX_bytesLtOp_le pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le
  pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le
  pqEMF_opX_pu32OfNat toQ_hkdfDerive96_encode_len_le toQ_isCanonical_encode_len_le
  toQ_kemDecaps_encode_len_le toQ_kemEncaps_encode_len_le toQ_kemKeyGen_encode_len_le
  toQ_pow8_encode_len_le toQ_sigPkGen_encode_len_le toQ_sigSign_encode_len_le
  toQ_sigVerify_encode_len_le toQ_x25519Base_encode_len_le toQ_x25519_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_bits keyIndRSer_time_le pbSer)

/-! ## 0. Phase Unfoldings & `clampPhase3` Guarded-Support Bridge -/

theorem queriesIn_cast_heq {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {t₁ t₂ : Ty pqAtomicSig}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂)
    {c₁ : Comp pqAtomicOps pqAuthPrimIface Γ₁ t₁}
    {c₂ : Comp pqAtomicOps pqAuthPrimIface Γ₂ t₂} (hc : HEq c₁ c₂)
    (h : QueriesIn (AuthPTagInRange tightWidths) c₁) :
    QueriesIn (AuthPTagInRange tightWidths) c₂ := by
  subst hΓ; subst ht; cases hc; exact h

theorem shcrKH_res_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC (shcr1KeyKindResumeCH S b)) :=
  queriesIn_cast_heq
    (by dsimp only [pqPrimToAuthR2, shcrKeyInd1KeyKindAtomicProgH])
    (by dsimp only [pqPrimToAuthR2, shcrKeyInd1KeyKindAtomicProgH])
    (by dsimp only [pqPrimToAuthR2, shcrKeyInd1KeyKindAtomicProgH]; exact HEq.rfl)
    (shcrKH_toAuth_inRange S b).resume

theorem gsupp_canonKiPrim_clampPhase3_heq {w : ℕ} (hw0 : 0 < w) (cap : ℕ)
    {t₀' t₁' rIn2' out' t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (ht₀ : t₀' = t₀) (ht₁ : t₁' = t₁) (hr2 : rIn2' = rIn2) (hout : out' = out)
    (lhs : Comp pqAtomicOps (kiPrJ w hw0) [t₀', t₁', rIn2'] out')
    (rhs : Comp pqAtomicOps pqPrimIface [t₀, t₁, rIn2] out)
    (heq : HEq lhs (reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 rhs)))))
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC rhs))
    (v₀' : t₀'.denote) (v₀ : t₀.denote) (hv₀ : HEq v₀' v₀)
    (v₁' : t₁'.denote) (v₁ : t₁.denote) (hv₁ : HEq v₁' v₁)
    (y' : rIn2'.denote) (y : rIn2.denote) (hy : HEq y' y)
    (P' : out'.denote → Prop) (P : out.denote → Prop) (hPP : HEq P' P)
    (hP : ∀ o ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA cap))
      (wireEval rhs (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))), P o) :
    ∀ o ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA cap)
      (wireEval lhs (.cons v₀' (.cons v₁' (.cons y' .nil)))), P' o := by
  subst ht₀; subst ht₁; subst hr2; subst hout
  cases heq; cases hv₀; cases hv₁; cases hy; cases hPP
  have hIn : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC (clampPhase3 rhs)) := by
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.pqPrimToAuthC_clampPhase3]
    exact (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.queriesIn_clampPhase3 _ _).mpr hR
  intro o ho
  have ho0 := gsupp_canonKiPrim_subset hw0 cap (clampPhase3 rhs) hIn
    (.cons v₀' (.cons v₁' (.cons y' .nil))) ho
  rw [wireEval_clampPhase3] at ho0
  exact hP o ho0

theorem canonKiShcrHR2_init_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).init =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase1 (shcr1KeyKindInitC S b)))) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

theorem canonKiShcrHR2_pre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePre =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePreCH S b))) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

theorem canonKiShcrHR2_cd_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).chDone =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC shcrKindChDoneC)) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

theorem canonKiShcrHR2_res_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).resume =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b)))) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

theorem canonKiShcrHR2_post_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePost =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePostCH S b))) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

theorem canonKiShcrHR2_fin_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).finish =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths
          (pqPrimToAuthC (clampPhase3 (shcrKindFinishC (keyIndCoreFuels S b).M_on)))) := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2,
    shcrKeyInd1KeyKindAtomicProgH]; rfl

/-! ## 1. `ShcrRespFit` & Native Output Serializer Step Bounds (`pbSer` and `keyIndRSer`) -/

section SerializerBounds

theorem kiShcr_pbSer_time_le (w : ℕ) {c : Bytes} (hc : c.length ≤ 116508) :
    30 + (pbSer w 1568 [true]).time c ≤ 26000000 ∧
    5 + (pbSer w 1568 []).time c + 5 ≤ 26000000 := by
  have h1 := pbSer_time_le_any w 1568 (π := [true]) (by decide) c
  have h0 := pbSer_time_le_any w 1568 (π := []) (by decide) c
  exact ⟨by omega, by omega⟩

/-- Extra step-local byte-length refinement on the two multi-blob `KeyIndResponse` constructors
(`rBundle` and `rInitUnfresh`) keeping `keyIndRSer` strictly below `110_000_000 < F.shcrTSP`. -/
@[expose] def RespExtraOK {S : Setup} (r : ((pqKeyIndCodec S).R).denote) : Prop :=
  match r with
  | .inr (.inr (.inr (.inr (.inl bnd)))) =>
    bnd.2.2.1.length ≤ 14563 ∧ bnd.2.2.2.1.length ≤ 14563 ∧
    bnd.2.2.2.2.1 = none ∧ bnd.2.2.2.2.2.2.2.length ≤ 14563
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (_, hdr))))))) =>
    hdr.2.1.length ≤ 14563 ∧ hdr.2.2.2.2.2.length ≤ 14563
  | _ => True

/-- Combined response invariant for `KeyInd.shcr` `handlePre`, `resume`, and `handlePost`. -/
@[expose] def ShcrRespFit {S : Setup} (r : ((pqKeyIndCodec S).R).denote) : Prop :=
  NoDhSecretsKeyInd r ∧ LeafAll ShcrCap ((pqKeyIndCodec S).R) r ∧ RespExtraOK r

theorem uint32_enc_len (u : UInt32) : (BitCodec.encode u).length = 32 :=
  Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_pqxdh_len u

theorem nat_idx_enc_le_10 {idx : ℕ} (h : idx ≤ 10) :
    (BitCodec.encode idx).length ≤ 10 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le idx
  have h2 : Nat.log 2 (idx + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega : idx + 1 < 2 ^ 4)
  omega

theorem keyIndRdec_encode_len_le_of_shcrRespFit {S : Setup} (t : KeyIndQuery S)
    {r : ((pqKeyIndCodec S).R).denote} (h : ShcrRespFit r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ 4460000 := by
  obtain ⟨hno, hSc, hEx⟩ := h
  have dkLen : ∀ dk : (drKeyT (ℓ := 0) (Pt := Empty)).denote,
      LeafAll ShcrCap (drKeyT (ℓ := 0) (Pt := Empty)) dk →
      (BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤
        3145726 := by
    intro ⟨rk, ck, pk⟩ hd
    have h1 : rk.length ≤ 116508 := hd.1
    have h2 : ck.length ≤ 116508 := hd.2.1
    have h3 : pk.length ≤ 116508 := hd.2.2
    have e1 := bytes_encode_length rk
    have e2 := bytes_encode_length ck
    have e3 := bytes_encode_length pk
    dsimp only [_root_.ReductionDsl.drKeyOfV]
    change (BitCodec.encode (α := Bytes) rk ++ BitCodec.encode (α := Bytes) ck ++
        BitCodec.encode (α := Bytes) pk).length ≤ 3145726
    simp only [List.length_append]; omega
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | hdr | ⟨dk, hdr⟩ | u7 | dk | dh | sk
  · cases u0
    have hi := nat_idx_enc_le_10 (idx := 0) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    rw [show BitCodec.encode _root_.SignalPqxdh.KeyIndResponse.noneResp =
        BitCodec.encode (0 : ℕ) from rfl]
    omega
  · have ha : a.length ≤ 116508 := hSc.1
    have hb : b.length ≤ 116508 := hSc.2
    have ea := bytes_encode_length a; have eb := bytes_encode_length b
    have hi := nat_idx_enc_le_10 (idx := 1) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (α := Bytes) a ++
        BitCodec.encode (α := Bytes) b).length ≤ 4460000
    simp only [List.length_append]; omega
  · have hp : pk.length ≤ 116508 := hSc
    have ep := bytes_encode_length pk
    have hi := nat_idx_enc_le_10 (idx := 2) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode (α := Bytes) pk).length ≤ 4460000
    simp only [List.length_append]; omega
  · have ha : a.length ≤ 116508 := hSc.1
    have hb : b.length ≤ 116508 := hSc.2
    have ea := bytes_encode_length a; have eb := bytes_encode_length b
    have hi := nat_idx_enc_le_10 (idx := 3) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode (α := Bytes) a ++
        BitCodec.encode (α := Bytes) b).length ≤ 4460000
    simp only [List.length_append]; omega
  · rcases bnd with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    obtain ⟨hsB, hsSig, hopN, hpSig⟩ :
        spkB.length ≤ 14563 ∧ spkSig.length ≤ 14563 ∧ opkB? = none ∧ pqspkSig.length ≤ 14563 := hEx
    subst hopN
    have hik : ikB.length ≤ 116508 := hSc.1
    have hpq : pqspkB.length ≤ 116508 := hSc.2.2.2.2.2.2.1
    have e1 := bytes_encode_length ikB
    have e2 := bytes_encode_length spkB
    have e3 := bytes_encode_length spkSig
    have e5 := bytes_encode_length pqspkB
    have e6 := bytes_encode_length pqspkSig
    have u1 := uint32_enc_len spkId
    have u2 := uint32_enc_len pqspkId
    have eop : (BitCodec.encode (none : Option (UInt32 × Bytes))).length = 1 :=
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len
    have hi := nat_idx_enc_le_10 (idx := 4) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec,
      _root_.ReductionDsl.bundleOfV]
    change (BitCodec.encode (4 : ℕ) ++
        (BitCodec.encode (α := Bytes) ikB ++ BitCodec.encode (α := UInt32) spkId ++
         BitCodec.encode (α := Bytes) spkB ++ BitCodec.encode (α := Bytes) spkSig ++
         BitCodec.encode (α := Option (UInt32 × Bytes)) none ++
         BitCodec.encode (α := UInt32) pqspkId ++
         BitCodec.encode (α := Bytes) pqspkB ++ BitCodec.encode (α := Bytes) pqspkSig)).length ≤
      4460000
    simp only [List.length_append]; omega
  · rcases hdr with ⟨ik, ek, spkId, opk?, kId, kCt⟩
    have hik : ik.length ≤ 116508 := hSc.1
    have hek : ek.length ≤ 116508 := hSc.2.1
    have hct : kCt.length ≤ 116508 := hSc.2.2.2.2.2
    have e1 := bytes_encode_length ik
    have e2 := bytes_encode_length ek
    have e3 := bytes_encode_length kCt
    have u1 := uint32_enc_len spkId
    have u2 := uint32_enc_len kId
    have hop : (BitCodec.encode (α := Option UInt32) opk?).length ≤ 33 := by
      cases opk? with
      | none =>
        rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]; decide
      | some o =>
        rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_some_len,
          uint32_enc_len]
    have hi := nat_idx_enc_le_10 (idx := 5) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec,
      _root_.ReductionDsl.hdrOfV]
    change (BitCodec.encode (5 : ℕ) ++
        (BitCodec.encode (α := Bytes) ik ++ BitCodec.encode (α := Bytes) ek ++
         BitCodec.encode (α := UInt32) spkId ++ BitCodec.encode (α := Option UInt32) opk? ++
         BitCodec.encode (α := UInt32) kId ++ BitCodec.encode (α := Bytes) kCt)).length ≤ 4460000
    simp only [List.length_append]; omega
  · rcases hdr with ⟨ik, ek, spkId, opk?, kId, kCt⟩
    obtain ⟨hek, hct⟩ : ek.length ≤ 14563 ∧ kCt.length ≤ 14563 := hEx
    have hik : ik.length ≤ 116508 := hSc.2.1
    have hdk := dkLen dk hSc.1
    have e1 := bytes_encode_length ik
    have e2 := bytes_encode_length ek
    have e3 := bytes_encode_length kCt
    have u1 := uint32_enc_len spkId
    have u2 := uint32_enc_len kId
    have hop : (BitCodec.encode (α := Option UInt32) opk?).length ≤ 33 := by
      cases opk? with
      | none =>
        rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]; decide
      | some o =>
        rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_some_len,
          uint32_enc_len]
    have hi := nat_idx_enc_le_10 (idx := 6) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec,
      _root_.ReductionDsl.hdrOfV]
    change (BitCodec.encode (6 : ℕ) ++
        BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk) ++
        (BitCodec.encode (α := Bytes) ik ++ BitCodec.encode (α := Bytes) ek ++
         BitCodec.encode (α := UInt32) spkId ++ BitCodec.encode (α := Option UInt32) opk? ++
         BitCodec.encode (α := UInt32) kId ++ BitCodec.encode (α := Bytes) kCt)).length ≤ 4460000
    simp only [List.length_append]; omega
  · cases u7
    have hi := nat_idx_enc_le_10 (idx := 7) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    rw [show BitCodec.encode _root_.SignalPqxdh.KeyIndResponse.acceptFreshResp =
        BitCodec.encode (7 : ℕ) from rfl]
    omega
  · have hdk := dkLen dk hSc
    have hi := nat_idx_enc_le_10 (idx := 8) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (8 : ℕ) ++
        BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤ 4460000
    simp only [List.length_append]; omega
  · exact False.elim hno
  · have hs : sk.length ≤ 116508 := hSc
    have es := bytes_encode_length sk
    have hi := nat_idx_enc_le_10 (idx := 10) (by decide)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode (α := Bytes) sk).length ≤ 4460000
    simp only [List.length_append]; omega

theorem kiShcr_rSer_time_le {S : Setup} (w : ℕ) (t : KeyIndQuery S)
    {r : ((pqKeyIndCodec S).R).denote} (h : ShcrRespFit r) :
    30 + (keyIndRSer w [true]).time r ≤ 110000000 ∧
    5 + (keyIndRSer w []).time r + 5 ≤ 110000000 := by
  have hb := keyIndRdec_encode_len_le_of_shcrRespFit t h
  have ht1 := keyIndRSer_time_le (S := S) w (π := [true]) (by decide) t h.1
  have ht0 := keyIndRSer_time_le (S := S) w (π := []) (by decide) t h.1
  exact ⟨by omega, by omega⟩

/-! ### `AtomicWP` Weakest-Precondition Engine & `compSafeB` for `RespExtraOK` -/

abbrev kiPrimA0 : AnsPred pqPrimIface :=
  primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)

/-- Over-approximating weakest precondition on `Comp pqAtomicOps pqPrimIface` avoiding `wireEval` / `gsupp` `whnf` blowup. -/
@[expose] def AtomicWP :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqPrimIface Γ t → Env Γ → (t.denote → Prop) → Prop
  | _, _, .ret e, ρ, P => P (e.eval ρ)
  | _, _, .sample _ _, _, P => ∀ x, P x
  | _, _, .query pt _, _, P => ∀ y, LeafAll (ByteCap 14563) (pqPrimIface.cod pt) y → P y
  | _, _, .bind c k, ρ, P => AtomicWP c ρ (fun x => AtomicWP k (.cons x ρ) P)
  | _, _, .ite b c d, ρ, P =>
      (b.eval ρ = true → AtomicWP c ρ P) ∧ (b.eval ρ ≠ true → AtomicWP d ρ P)
  | _, _, .caseOpt e n s, ρ, P =>
      (e.eval ρ = none → AtomicWP n ρ P) ∧ (∀ x, e.eval ρ = some x → AtomicWP s (.cons x ρ) P)
  | _, _, .caseSum e l r, ρ, P =>
      (∀ x, e.eval ρ = .inl x → AtomicWP l (.cons x ρ) P) ∧
      (∀ x, e.eval ρ = .inr x → AtomicWP r (.cons x ρ) P)
  | _, _, .iter _ _ _, _, P => ∀ v, P v
  | _, _, .findM _ _ _, _, P => ∀ o, P o
  | _, _, .anyM _ _ _, _, P => ∀ b, P b
  | _, _, .mapM _ _ _, _, P => ∀ xs, P xs
  | _, _, .consumeFirstM _ _ _ _, _, P => ∀ v, P v
  | _, _, .foldM _ _ _ _, _, P => ∀ acc, P acc

theorem atomicWP_sound :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) (P : t.denote → Prop),
      AtomicWP c ρ P →
      ∀ v ∈ gsupp pqPrimIface kiPrimA0 (wireEval c ρ), P v := by
  intro Γ t c
  induction c with
  | ret e => intro ρ P h v hv; rw [mem_gsupp_pure hv]; exact h
  | sample _ _ => intro _ P h v _; exact h v
  | query pt e =>
    intro ρ P h v hv
    exact h v (ansLeaf_byteCap_prim pt (e.eval ρ) v
      (gsupp_query_inr_subset kiPrimA0 pt (e.eval ρ) hv))
  | bind c k ihc ihk =>
    intro ρ P h v hv
    obtain ⟨x, hx, hvk⟩ := mem_gsupp_bind hv
    exact ihk (.cons x ρ) P (ihc ρ _ h x hx) v hvk
  | ite b c d ihc ihd =>
    intro ρ P ⟨h1, h2⟩ v hv
    dsimp only [wireEval] at hv
    split_ifs at hv with hb
    · exact ihc ρ P (h1 hb) v hv
    · exact ihd ρ P (h2 hb) v hv
  | caseOpt e n s ihn ihs =>
    intro ρ P ⟨h1, h2⟩ v hv
    dsimp only [wireEval] at hv
    cases he : e.eval ρ <;> simp only [he] at hv
    · exact ihn ρ P (h1 he) v hv
    · exact ihs (.cons _ ρ) P (h2 _ he) v hv
  | caseSum e l r ihl ihr =>
    intro ρ P ⟨h1, h2⟩ v hv
    dsimp only [wireEval] at hv
    cases he : e.eval ρ <;> simp only [he] at hv
    · exact ihl (.cons _ ρ) P (h1 _ he) v hv
    · exact ihr (.cons _ ρ) P (h2 _ he) v hv
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro _ P h v _; exact h v

theorem atomicWP_mono :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) {P Q : t.denote → Prop},
      (∀ v, P v → Q v) → AtomicWP c ρ P → AtomicWP c ρ Q := by
  intro Γ t c
  induction c with
  | ret _ => intro _ _ _ hPQ h; exact hPQ _ h
  | sample _ _ => intro _ _ _ hPQ h x; exact hPQ x (h x)
  | query _ _ => intro _ _ _ hPQ h y hy; exact hPQ y (h y hy)
  | bind c k ihc ihk =>
    intro ρ _ _ hPQ h
    exact ihc ρ (fun x hx => ihk (.cons x ρ) hPQ hx) h
  | ite _ _ _ ihc ihd =>
    intro ρ _ _ hPQ ⟨h1, h2⟩
    exact ⟨fun hb => ihc ρ hPQ (h1 hb), fun hb => ihd ρ hPQ (h2 hb)⟩
  | caseOpt _ _ _ ihn ihs =>
    intro ρ _ _ hPQ ⟨h1, h2⟩
    exact ⟨fun he => ihn ρ hPQ (h1 he), fun x he => ihs (.cons x ρ) hPQ (h2 x he)⟩
  | caseSum _ _ _ ihl ihr =>
    intro ρ _ _ hPQ ⟨h1, h2⟩
    exact ⟨fun x he => ihl (.cons x ρ) hPQ (h1 x he), fun x he => ihr (.cons x ρ) hPQ (h2 x he)⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro _ _ _ hPQ h v; exact hPQ v (h v)

theorem atomicWP_of_forall :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) {P : t.denote → Prop},
      (∀ v, P v) → AtomicWP c ρ P := by
  intro Γ t c
  induction c with
  | ret e => intro ρ _ h; exact h (e.eval ρ)
  | sample _ _ => intro _ _ h x; exact h x
  | query _ _ => intro _ _ h y _; exact h y
  | bind c k ihc ihk =>
    intro ρ _ h; exact ihc ρ fun x => ihk (.cons x ρ) h
  | ite _ _ _ ihc ihd =>
    intro ρ _ h; exact ⟨fun _ => ihc ρ h, fun _ => ihd ρ h⟩
  | caseOpt _ _ _ ihn ihs =>
    intro ρ _ h; exact ⟨fun _ => ihn ρ h, fun x _ => ihs (.cons x ρ) h⟩
  | caseSum _ _ _ ihl ihr =>
    intro ρ _ h; exact ⟨fun x _ => ihl (.cons x ρ) h, fun x _ => ihr (.cons x ρ) h⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro _ _ h v; exact h v

theorem atomicWP_bind {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u)
    (ρ : Env Γ) {Q : t.denote → Prop} {P : u.denote → Prop}
    (hc : AtomicWP c ρ Q) (hk : ∀ x, Q x → AtomicWP k (.cons x ρ) P) :
    AtomicWP (.bind c k) ρ P :=
  atomicWP_mono c ρ hk hc

theorem atomicWP_let {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u)
    (ρ : Env Γ) {P : u.denote → Prop}
    (hk : AtomicWP k (.cons (e.eval ρ) ρ) P) :
    AtomicWP (.bind (.ret e) k) ρ P :=
  atomicWP_bind (.ret e) k ρ (Q := fun y => y = e.eval ρ) rfl (fun _ hx => hx ▸ hk)

theorem atomicWP_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t)
      (ρ : Env Γ) (ρ' : Env Δ) (_hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v)
      {P : t.denote → Prop},
      AtomicWP c ρ P → AtomicWP (compRename ξ c) ρ' P := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e =>
    intro ρ ρ' hρ P h; dsimp only [compRename, AtomicWP]
    rw [exprRename_eval e ξ ρ ρ' hρ]; exact h
  | sample _ _ => intro _ _ _ _ h; exact h
  | query _ _ => intro _ _ _ _ h; exact h
  | bind c k ihc ihk =>
    intro ρ ρ' hρ P h; dsimp only [compRename, AtomicWP]
    exact atomicWP_mono (compRename ξ c) ρ'
      (fun x hx => ihk (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun | .zero => rfl | .succ v => hρ v) hx)
      (ihc ξ ρ ρ' hρ h)
  | ite b c d ihc ihd =>
    intro ρ ρ' hρ P ⟨h1, h2⟩; dsimp only [compRename, AtomicWP]
    rw [exprRename_eval b ξ ρ ρ' hρ]
    exact ⟨fun hb => ihc ξ ρ ρ' hρ (h1 hb), fun hb => ihd ξ ρ ρ' hρ (h2 hb)⟩
  | caseOpt e n s ihn ihs =>
    intro ρ ρ' hρ P ⟨h1, h2⟩; dsimp only [compRename, AtomicWP]
    rw [exprRename_eval e ξ ρ ρ' hρ]
    exact ⟨fun he => ihn ξ ρ ρ' hρ (h1 he),
      fun x he => ihs (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun | .zero => rfl | .succ v => hρ v) (h2 x he)⟩
  | caseSum e l r ihl ihr =>
    intro ρ ρ' hρ P ⟨h1, h2⟩; dsimp only [compRename, AtomicWP]
    rw [exprRename_eval e ξ ρ ρ' hρ]
    exact ⟨fun x he => ihl (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun | .zero => rfl | .succ v => hρ v) (h1 x he),
      fun x he => ihr (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun | .zero => rfl | .succ v => hρ v) (h2 x he)⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro _ _ _ _ h; exact h

theorem atomicWP_runAt2 {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqPrimIface [A, B] R) (ρ : Env Γ) {P : R.denote → Prop}
    (hc : AtomicWP c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) P) :
    AtomicWP (runAt2 aE bE c) ρ P := by
  dsimp only [runAt2, AtomicWP]
  rw [exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)]
  exact atomicWP_rename ren2 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) ρ)) (fun | .zero => rfl | .succ .zero => rfl) hc

theorem atomicWP_runAt3 {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C] R) (ρ : Env Γ) {P : R.denote → Prop}
    (hc : AtomicWP c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) P) :
    AtomicWP (runAt3 aE bE cE c) ρ P := by
  dsimp only [runAt3, AtomicWP]
  rw [exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ u)) ρ (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ))
      (fun _ => rfl)]
  exact atomicWP_rename ren3 c
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil)))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl) hc

theorem atomicWP_runAt4 {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D] R) (ρ : Env Γ) {P : R.denote → Prop}
    (hc : AtomicWP c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) P) :
    AtomicWP (runAt4 aE bE cE dE c) ρ P := by
  dsimp only [runAt4, AtomicWP]
  rw [exprRename_eval cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ u)) ρ (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))
      (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl)]
  exact atomicWP_rename ren4 c
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil))))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl) hc

theorem atomicWP_runAt5 {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E] R) (ρ : Env Γ) {P : R.denote → Prop}
    (hc : AtomicWP c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))) P) :
    AtomicWP (runAt5 aE bE cE dE eE c) ρ P := by
  dsimp only [runAt5, AtomicWP]
  rw [exprRename_eval dE .succ ρ (.cons (eE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval cE (fun u => .succ (.succ u)) ρ (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ))
      (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ))) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))) (fun _ => rfl)]
  exact atomicWP_rename ren5 c
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil)))))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl
         | .succ (.succ (.succ (.succ .zero))) => rfl) hc

theorem atomicWP_runAt6 {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E, F] R) (ρ : Env Γ) {P : R.denote → Prop}
    (hc : AtomicWP c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) .nil)))))) P) :
    AtomicWP (runAt6 aE bE cE dE eE fE c) ρ P := by
  dsimp only [runAt6, AtomicWP]
  rw [exprRename_eval eE .succ ρ (.cons (fE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval dE (fun u => .succ (.succ u)) ρ (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))
      (fun _ => rfl),
    exprRename_eval cE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))) (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ (.succ (.succ u))))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))))
      (fun _ => rfl)]
  exact atomicWP_rename ren6 c
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) .nil))))))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))))))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl
         | .succ (.succ (.succ (.succ .zero))) => rfl
         | .succ (.succ (.succ (.succ (.succ .zero)))) => rfl) hc

/-- Flat (1-constructor-deep) sum-tag checker ensuring `e` avoids `rBundle` (`d=4`) and `rInitUnfresh` (`d=6`). -/
@[expose] def exprSafeAt : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
    Expr pqAtomicOps Γ t → ℕ → Bool
  | _, _, .ite _ a b, d => exprSafeAt a d && exprSafeAt b d
  | _, _, .caseOpt _ a b, d => exprSafeAt a d && exprSafeAt b d
  | _, _, .caseSum _ a b, d => exprSafeAt a d && exprSafeAt b d
  | _, _, .letE _ b, d => exprSafeAt b d
  | _, _, .inl _, d => decide (d < 10 ∧ d ≠ 4 ∧ d ≠ 6)
  | _, _, .inr a, d => if d = 9 then true else exprSafeAt a (d + 1)
  | _, _, _, _ => false

@[expose] def RespTailOK : ℕ → ∀ {t : Ty pqAtomicSig}, t.denote → Prop
  | 0, .sum _ _, .inl _ => True
  | 0, .sum _ _, .inr x => RespTailOK 1 x
  | 1, .sum _ _, .inl _ => True
  | 1, .sum _ _, .inr x => RespTailOK 2 x
  | 2, .sum _ _, .inl _ => True
  | 2, .sum _ _, .inr x => RespTailOK 3 x
  | 3, .sum _ _, .inl _ => True
  | 3, .sum _ _, .inr x => RespTailOK 4 x
  | 4, .sum _ _, .inr x => RespTailOK 5 x
  | 5, .sum _ _, .inl _ => True
  | 5, .sum _ _, .inr x => RespTailOK 6 x
  | 6, .sum _ _, .inr x => RespTailOK 7 x
  | 7, .sum _ _, .inl _ => True
  | 7, .sum _ _, .inr x => RespTailOK 8 x
  | 8, .sum _ _, .inl _ => True
  | 8, .sum _ _, .inr x => RespTailOK 9 x
  | 9, .sum _ _, .inl _ => True
  | 9, .sum _ _, .inr _ => True
  | _, _, _ => False

theorem exprSafeAt_le9 :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) (d : ℕ),
      exprSafeAt e d = true → d ≤ 9 := by
  intro Γ t e
  induction e with
  | inl _ => intro d h; simp only [exprSafeAt, decide_eq_true_eq] at h; omega
  | inr a ih =>
    intro d h; dsimp only [exprSafeAt] at h
    split_ifs at h with hd
    · omega
    · have := ih (d + 1) h; omega
  | ite _ a _ _ iha _ | caseOpt _ a _ _ iha _ | caseSum _ a _ _ iha _ =>
    intro d h; exact iha d (Bool.and_eq_true_iff.1 h).1
  | letE _ b _ ihb => intro d h; exact ihb d h
  | _ => intro _ h; exact Bool.noConfusion h

theorem exprSafeAt_sound :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (d : ℕ), exprSafeAt e d = true → ∀ (ρ : Env Γ), RespTailOK d (e.eval ρ) := by
  intro Γ t e
  induction e with
  | inl _ =>
    intro d h _
    simp only [exprSafeAt, decide_eq_true_eq] at h
    rcases h with ⟨hlt, h4, h6⟩
    match d with
    | 0 | 1 | 2 | 3 | 5 | 7 | 8 | 9 => trivial
    | 4 => exact absurd rfl h4
    | 6 => exact absurd rfl h6
    | _ + 10 => omega
  | inr a ih =>
    intro d h ρ
    have hd9 := exprSafeAt_le9 (.inr a) d h
    dsimp only [exprSafeAt] at h
    split_ifs at h with hd
    · subst hd; trivial
    · have hrec := ih (d + 1) h ρ
      match d with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact hrec
      | _ + 9 => omega
  | ite _ a b _ iha ihb =>
    intro d h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    dsimp only [Expr.eval]; split_ifs <;> [exact iha d h1 ρ; exact ihb d h2 ρ]
  | caseOpt c a b _ iha ihb =>
    intro d h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    dsimp only [Expr.eval]; cases c.eval ρ <;> [exact iha d h1 ρ; exact ihb d h2 _]
  | caseSum c a b _ iha ihb =>
    intro d h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    dsimp only [Expr.eval]; cases c.eval ρ <;> [exact iha d h1 _; exact ihb d h2 _]
  | letE _ b _ ihb =>
    intro d h ρ; exact ihb d h _
  | _ => intro _ h; exact Bool.noConfusion h

theorem respExtraOK_of_tail0 {S : Setup} (r : ((pqKeyIndCodec S).R).denote)
    (h : RespTailOK 0 r) : RespExtraOK (S := S) r := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · trivial
  · trivial
  · trivial
  · trivial
  · exact False.elim h
  · trivial
  · exact False.elim h
  · trivial
  · trivial
  · trivial
  · trivial

@[expose] def PairRespOK : ∀ {t : Ty pqAtomicSig}, t.denote → Prop
  | .prod _ _, v => RespTailOK 0 v.1
  | _, _ => False

@[expose] def isVarZero : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
    Expr pqAtomicOps Γ t → Bool
  | _ :: _, _, .var .zero => true
  | _, _, _ => false

theorem isVarZero_sound :
    ∀ {u : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e1 : Expr pqAtomicOps (u :: Γ) t),
      isVarZero e1 = true →
      ∀ (x : u.denote) (ρ : Env Γ), PairRespOK x → PairRespOK (e1.eval (.cons x ρ)) := by
  intro u Γ t e1 h x ρ hx
  cases e1 with
  | var v =>
    cases v with
    | zero => exact hx
    | succ _ => exact Bool.noConfusion h
  | _ => exact Bool.noConfusion h

@[expose] def isFstV0 : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
    Expr pqAtomicOps Γ t → Bool
  | _, _, .fst e1 => isVarZero e1
  | _, _, _ => false

theorem isFstV0_sound :
    ∀ {u : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
      (e : Expr pqAtomicOps (u :: Γ) r),
      isFstV0 e = true →
      ∀ (x : u.denote) (ρ : Env Γ), PairRespOK x → RespTailOK 0 (e.eval (.cons x ρ)) := by
  intro u Γ r e h x ρ hx
  cases e with
  | fst e1 => exact isVarZero_sound e1 h x ρ hx
  | _ => exact Bool.noConfusion h

@[expose] def isExprPairFstV0 : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
    Expr pqAtomicOps Γ t → Bool
  | _, _, .pair r _ => isFstV0 r
  | _, _, _ => false

@[expose] def isPassPair : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
    Comp pqAtomicOps pqPrimIface Γ t → Bool
  | _, _, .ret e => isExprPairFstV0 e
  | _, _, _ => false

@[expose] def compSafeB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqPrimIface Γ t → Bool
  | _, _, .ret e =>
      match e with
      | .pair r _ => exprSafeAt r 0
      | _ => false
  | _, _, .bind c k => compSafeB k || (isPassPair k && compSafeB c)
  | _, _, .ite _ c d => compSafeB c && compSafeB d
  | _, _, .caseOpt _ n s => compSafeB n && compSafeB s
  | _, _, .caseSum _ l r => compSafeB l && compSafeB r
  | _, _, _ => false

theorem compSafeB_wp :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t),
      compSafeB c = true → ∀ (ρ : Env Γ), AtomicWP c ρ PairRespOK := by
  intro Γ t c
  induction c with
  | ret e =>
    intro h ρ
    cases e with
    | pair r _ => exact exprSafeAt_sound r 0 h ρ
    | _ => exact Bool.noConfusion h
  | bind c k ihc ihk =>
    intro h ρ
    rcases Bool.or_eq_true_iff.1 h with hk | hpass
    · exact atomicWP_of_forall c ρ fun x => ihk hk (.cons x ρ)
    · obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.1 hpass
      refine atomicWP_bind c k ρ (ihc hc ρ) fun x hx => ?_
      cases k with
      | ret e =>
        cases e with
        | pair r _ => exact isFstV0_sound r hp x ρ hx
        | _ => exact Bool.noConfusion hp
      | _ => exact Bool.noConfusion hp
  | ite _ c d ihc ihd =>
    intro h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨fun _ => ihc h1 ρ, fun _ => ihd h2 ρ⟩
  | caseOpt _ n s ihn ihs =>
    intro h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨fun _ => ihn h1 ρ, fun x _ => ihs h2 (.cons x ρ)⟩
  | caseSum _ l r ihl ihr =>
    intro h ρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨fun x _ => ihl h1 (.cons x ρ), fun x _ => ihr h2 (.cons x ρ)⟩
  | _ => intro h; exact Bool.noConfusion h

theorem safeB_leg_initPrin1 (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_corrupt (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrCorruptLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_genOpk (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrGenOpkLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_test (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrTestLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_revDh (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrRevDhLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_revSess (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrRevSessLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_regKey :
    compSafeB (mapComp tlPrimKeyInd shcrRegKeyLeg) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_revSpk (K : ℕ) :
    compSafeB (mapComp tlPrimKeyInd (shcrRevSpkLeg K)) = true := by as_aux_lemma => kernel_rfl
theorem safeB_leg_setRo :
    compSafeB (mapComp tlPrimKeyInd shcrSetRoRespC) = true := by as_aux_lemma => kernel_rfl

theorem gsupp_rename_eq {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (ρ : Env Γ) (ρ' : Env Δ) (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ :=
  Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c ξ ρ ρ' hρ

theorem gsupp_runAt2_sub {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqPrimIface [A, B] R) (ρ : Env Γ) {v : R.denote}
    (hv : v ∈ gsupp pqPrimIface kiPrimA0 (wireEval (runAt2 aE bE c) ρ)) :
    v ∈ gsupp pqPrimIface kiPrimA0 (wireEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))) := by
  unfold runAt2 at hv
  obtain ⟨b, hb, hv1⟩ := mem_gsupp_bind hv; rw [mem_gsupp_pure hb] at hv1
  obtain ⟨a, ha, hv2⟩ := mem_gsupp_bind hv1
  rw [mem_gsupp_pure ha, exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)] at hv2
  rwa [gsupp_rename_eq ren2 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) ρ))
    (fun | .zero => rfl | .succ .zero => rfl)] at hv2

theorem gsupp_runAt3_sub {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C] R) (ρ : Env Γ) {v : R.denote}
    (hv : v ∈ gsupp pqPrimIface kiPrimA0 (wireEval (runAt3 aE bE cE c) ρ)) :
    v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil)))) := by
  unfold runAt3 at hv
  obtain ⟨cv, hc, hv1⟩ := mem_gsupp_bind hv; rw [mem_gsupp_pure hc] at hv1
  obtain ⟨bv, hb, hv2⟩ := mem_gsupp_bind hv1
  rw [mem_gsupp_pure hb, exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl)] at hv2
  obtain ⟨av, ha, hv3⟩ := mem_gsupp_bind hv2
  rw [mem_gsupp_pure ha,
    exprRename_eval aE (fun u => .succ (.succ u)) ρ (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ))
      (fun _ => rfl)] at hv3
  rwa [gsupp_rename_eq ren3 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil)))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)] at hv3

theorem liftLeg_wp {S : Setup} {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hsafe : compSafeB (mapComp tlPrimKeyInd leg) = true)
    (ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]) :
    AtomicWP (shcrLiftLegArmK S payE leg) ρ
      (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1) := by
  unfold shcrLiftLegArmK
  exact atomicWP_bind _ _ ρ
    (atomicWP_runAt2 _ _ _ ρ (compSafeB_wp (mapComp tlPrimKeyInd leg) hsafe _))
    fun u hu => respExtraOK_of_tail0 u.1 hu

set_option linter.unusedSimpArgs false in
theorem buildSecretsE_eval_len_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (dh1 dh2 dh3 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (dh4? : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (ss : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Δ))
    (h1 : ((mapExpr dh1).eval ρ).length ≤ 14563)
    (h2 : ((mapExpr dh2).eval ρ).length ≤ 14563)
    (h3 : ((mapExpr dh3).eval ρ).length ≤ 14563)
    (h4 : match (mapExpr dh4?).eval ρ with | none => True | some d => d.length ≤ 14563) :
    ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE dh1 dh2 dh3 dh4? ss)).eval ρ).length ≤
      58284 + ((mapExpr ss).eval ρ).length := by
  have hF0 : _root_.SignalPqxdh.F_X25519.length = 32 := rfl
  have hap : ∀ (a b : List UInt8), (a ++ b).length = a.length + b.length :=
    fun a b => List.length_append
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.widenB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk,
    mapExpr, mapOpExpr, embedVar, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
    Expr.eval,
    _root_.ReductionDsl.pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.eval]
  cases hopt : (mapExpr dh4?).eval ρ with
  | none => simp only [Env.get, hap, List.length_take]; omega
  | some d4 => rw [hopt] at h4; simp only [Env.get, hap, List.length_take]; omega

theorem initFinishPreRoC_wp
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (bu : Var Γ₁ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₂ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (ekSk : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sc : Var Γ₄ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                        (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    [h1 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [h2 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [h3 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [h4 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    (ρ : Env (embedCtx Δ)) :
    AtomicWP (mapComp tlPrimKeyInd (initFinishPreRoC bu uE ekSk sc)) ρ
      (fun sp => sp.1.length ≤ 58284 + (ρ.get (embedVar (h4.wk sc))).1.length ∧ sp.2.length ≤ 14563) := by
  unfold initFinishPreRoC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp, AtomicWP]
  intro ekPk lek dh1 l1 dh2 l2 dh3 l3 dh4r l4
  have lek' : ekPk.length ≤ 14563 := lek
  have l1' : dh1.length ≤ 14563 := l1
  have l2' : dh2.length ≤ 14563 := l2
  have l3' : dh3.length ≤ 14563 := l3
  have l4' : dh4r.length ≤ 14563 := l4
  refine ⟨?_, lek'⟩
  let ρ5 : Env (embedCtx (_root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ)) :=
    .cons dh4r (.cons dh3 (.cons dh2 (.cons dh1 (.cons ekPk ρ))))
  have hb := buildSecretsE_eval_len_le
    (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 ::
      _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ)
    (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))
    (.var (.succ .zero))
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buOpkB
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v bu))
      .none fun _ => .some (.var (.succ .zero)))
    (.fst (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v sc))
    ρ5 l1' l2' l3'
    (by
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buOpkB,
        mapExpr, embedVar, Expr.eval, Env.get]
      cases ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v bu)).eval ρ5).2.2.2.2.1 <;>
        [trivial; exact l4'])
  exact hb

theorem genSpkB_wp {S : Setup} (K : ℕ)
    {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (x : Var Γ₂ (.prod .nat .nat))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) :
    AtomicWP (mapComp tlPrimKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genSpkB K st x)) ρ
      (fun (v : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.RS).denote) =>
        RespExtraOK (S := S) v.1) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genSpkB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  refine ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun uE _ => ?_⟩⟩
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun spkSk _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun spkPk (lpk : spkPk.length ≤ 14563) => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun r1 _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun sig1 (ls1 : sig1.length ≤ 14563) => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun seed _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun kp _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun r2 _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun sig2 (ls2 : sig2.length ≤ 14563) => ?_
  exact ⟨lpk, ls1, rfl, ls2⟩

theorem shcrActiveGenSpkLeg_wp (S : Setup) (K : ℕ)
    (ρ : Env (embedCtx [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, .prod .nat .nat])) :
    AtomicWP (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S K)) ρ
      (fun (v : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
        RespExtraOK (S := S) v.1) := by
  have honBase : ∀ {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
      (sV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)
      (xV : Var Γ₂ (.prod .nat .nat))
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy :: Δ)]
      (env : Env (embedCtx Δ)),
      AtomicWP (mapComp tlPrimKeyInd
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase sV fun g =>
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genSpkB K g xV)) env
        (fun (v : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
          RespExtraOK (S := S) v.1) := by
    intro Γ₁ Γ₂ Δ sV xV _ _ env
    unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV, mapComp]
    exact atomicWP_bind _ _ _ (atomicWP_let _ _ _ (genSpkB_wp K _ _ _)) fun r hr => hr
  unfold shcrActiveGenSpkLeg
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  refine ⟨fun _ => honBase _ _ ρ,
    fun spkOrd _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
  refine ⟨fun _ => trivial, fun uE _ =>
    ⟨fun _ => honBase _ _ _, fun _ => ?_⟩⟩
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun spkSk _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun spkPk (lpk : spkPk.length ≤ 14563) => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun r1 _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun sig1 (ls1 : sig1.length ≤ 14563) => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun r2 _ => ?_
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun sig2 (ls2 : sig2.length ≤ 14563) => ?_
  exact ⟨lpk, ls1, rfl, ls2⟩

theorem initFinishPostRoCH_wp (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT)
    (bu : Var Γ₃ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₄ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (ekSk : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sc : Var Γ₆ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                        (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    (ekPk : Var Γ₇ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (dk : Var Γ₈ _root_.SignalPqxdh.LegacyCosted.drKeyT)
    (roNew : Var Γ₉ _)
    [h1 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [h2 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [h3 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [h4 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    [h5 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₅ Δ]
    [h6 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₆ Δ]
    [h7 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₇ Δ]
    [h8 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₈ Δ]
    [h9 : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₉ Δ]
    (ρ : Env (embedCtx Δ))
    (hek : (ρ.get (embedVar (h7.wk ekPk))).length ≤ 14563)
    (hsc2 : (ρ.get (embedVar (h6.wk sc))).2.length ≤ 14563) :
    AtomicWP (mapComp tlPrimKeyInd
      (initFinishPostRoCH S K st sid bu uE ekSk sc ekPk dk roNew)) ρ
      (fun (r : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.RS).denote) =>
        RespExtraOK (S := S) r.1) := by
  unfold initFinishPostRoCH
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV, mapComp]
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun bp8 _ => ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_bind _ _ _
    (Q := fun (h : (hdrT (ℓ := 0) (Pt := Empty)).denote) =>
      h.2.1.length ≤ 14563 ∧ h.2.2.2.2.2.length ≤ 14563)
    ⟨hek, hsc2⟩ fun hdr hhdr => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun hp _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun prov _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun se _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun found _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun drr _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun fh _ => ?_
  cases fh <;> [exact hhdr; trivial]

theorem shcrInitiatePreRoCH_wp (S : Setup) (K : ℕ) (opk : Bool)
    (ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) :
    AtomicWP (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S K opk)) ρ
      (fun (v : (embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy)).denote) =>
        match v with
        | .inl u => RespExtraOK (S := S) u.1
        | .inr mid =>
          mid.1.length ≤ 72847 ∧
          mid.2.2.2.2.2.1.2.length ≤ 14563 ∧
          mid.2.2.2.2.2.2.length ≤ 14563) := by
  unfold shcrInitiatePreRoCH
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV, mapComp]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun bp8 _ => ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun pc _ => ?_
  refine ⟨fun _ => trivial, fun uE _ => ?_⟩
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun ekSk _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun coins _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun ok _ => ?_
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine atomicWP_bind _ _ _ (fun y hy => hy) fun enc lenc => ?_
  refine ⟨fun _ => trivial, fun sc henc => ?_⟩
  subst henc
  have lsc1 : sc.1.length ≤ 14563 := lenc.1
  have lsc2 : sc.2.length ≤ 14563 := lenc.2
  refine atomicWP_bind _ _ _
    (initFinishPreRoC_wp _ _ _ _ _)
    fun sp hsp => ?_
  obtain ⟨lsp1, lsp2⟩ := hsp
  have lsp1' : sp.1.length ≤ 58284 + sc.1.length := lsp1
  show sp.1.length ≤ 72847 ∧ sc.2.length ≤ 14563 ∧ sp.2.length ≤ 14563
  exact ⟨by omega, lsc2, lsp2⟩

theorem shcrInitiatePreRoCH_gsupp_bounds (S : Setup) (K : ℕ) (opk : Bool)
    (ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
    {v} (hv : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S K opk)) ρ)) :
    match v with
    | .inl u => RespExtraOK (S := S) u.1
    | .inr mid =>
      mid.1.length ≤ 72847 ∧
      mid.2.2.2.2.2.1.2.length ≤ 14563 ∧
      mid.2.2.2.2.2.2.length ≤ 14563 := by
  have h := atomicWP_sound _ ρ _ (shcrInitiatePreRoCH_wp S K opk ρ) v hv
  rcases v with u | mid <;> exact h

theorem shcrInitiatePostRoCH_wp (S : Setup) (K : ℕ)
    (ρ : Env [drKeyT (ℓ := 0) (Pt := Empty), _,
              embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy])
    (lsc2 : (ρ.get (.succ (.succ .zero))).2.2.2.2.2.1.2.length ≤ 14563)
    (lek : (ρ.get (.succ (.succ .zero))).2.2.2.2.2.2.length ≤ 14563) :
    AtomicWP (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K)) ρ
      (fun (v : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
        RespExtraOK (S := S) v.1) := by
  unfold shcrInitiatePostRoCH
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  iterate 7 (refine atomicWP_let _ _ _ ?_)
  exact atomicWP_bind _ _ _
    (initFinishPostRoCH_wp S K _ _ _ _ _ _ _ _ _ _ lek lsc2)
    fun r hr => hr

theorem shcrInitArmPostKH_wp (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (ρ : Env (S := pqAtomicSig)
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q]) :
    AtomicWP (shcrInitArmPostKH S K_on capRo N_s opk) ρ
      (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1) := by
  unfold shcrInitArmPostKH
  refine atomicWP_bind _ _ ρ
    (atomicWP_runAt2 _ _ _ ρ (shcrInitiatePreRoCH_wp S K_on opk _)) fun preOut hpre => ?_
  refine ⟨fun u hu => by subst hu; exact hpre, fun mid hmid => ?_⟩
  subst hmid
  obtain ⟨_, lsc2, lek⟩ := hpre
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun roOut _ => ?_
  exact atomicWP_bind _ _ _
    (atomicWP_runAt4 _ _ _ _ _ _ (shcrInitiatePostRoCH_wp S K_on _ lsc2 lek))
    fun postOut hpost => hpost

theorem shcrAcceptPostRoCH_wp (S : Setup) (K : ℕ) (opk : Bool)
    (ρ : Env [drKeyT (ℓ := 0) (Pt := Empty), _, _, _, _]) :
    AtomicWP (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S K opk)) ρ
      (fun (v : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
        RespExtraOK (S := S) v.1) := by
  unfold shcrAcceptPostRoCH
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV, mapComp]
  refine atomicWP_bind _ _ _ rfl fun stOrig _ => ?_
  refine atomicWP_bind _ _ _ rfl fun st1 _ => ?_
  refine atomicWP_bind _ _ _ rfl fun kE _ => ?_
  refine atomicWP_bind _ _ _ rfl fun bE _ => ?_
  refine atomicWP_bind _ _ _ rfl fun opkPk? _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun hIkP8 _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun sh _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun st2 _ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun sh2 _ => ?_
  refine atomicWP_bind _ _ _
    (Q := fun (r : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
      RespExtraOK (S := S) r.1)
    (by cases sh2 <;> trivial) fun r hr => ?_
  refine ⟨fun _ => hr, fun _ => ⟨fun _ => hr, fun bE2 _ => ?_⟩⟩
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun ss? _ => ?_
  exact ⟨fun _ => hr, fun _ _ => hr⟩

theorem shcrAccArmPostKH_wp (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool)
    (ρ : Env (S := pqAtomicSig)
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
       shcrKindStTy, (pqKeyIndCodec S).Q]) :
    AtomicWP (shcrAccArmPostKH S K_on capRo N_o opk) ρ
      (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1) := by
  unfold shcrAccArmPostKH
  refine atomicWP_bind _ _ ρ (atomicWP_of_forall _ _ fun _ => trivial) fun preOut _ => ?_
  refine ⟨fun _ => trivial, fun mid _ => ?_⟩
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun roOut _ => ?_
  exact atomicWP_bind _ _ _
    (atomicWP_runAt5 _ _ _ _ _ _ _ (shcrAcceptPostRoCH_wp S K_on opk _))
    fun postOut hpost => hpost

theorem shcrRoArmK_wp (S : Setup) (capRo : ℕ)
    (ρ : Env (S := pqAtomicSig) [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q]) :
    AtomicWP (shcrRoArmK S capRo) ρ
      (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1) := by
  unfold shcrRoArmK
  refine atomicWP_bind _ _ ρ (atomicWP_of_forall _ _ fun _ => trivial) fun roOut _ => ?_
  exact atomicWP_bind _ _ _
    (atomicWP_runAt3 _ _ _ _ _ (compSafeB_wp (mapComp tlPrimKeyInd shcrSetRoRespC) safeB_leg_setRo _))
    fun u hu => respExtraOK_of_tail0 u.1 hu

/-- Polymorphic `wireEval` reducer for `dispatchKeyIndQ` keeping all 14 arms abstract! -/
theorem wireEval_dispatchKeyIndQ_gsupp {S : Setup} {R : Ty pqAtomicSig}
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) (P : R.denote → Prop)
    (a1 a2 : Comp pqAtomicOps pqPrimIface (.base (.fin S.N_id) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a3 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a4 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a5 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a6 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a7 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a8 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a9 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a10 : Comp pqAtomicOps pqPrimIface (PB 192 :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a11 : Comp pqAtomicOps pqPrimIface (.unit :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a12 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a13 : Comp pqAtomicOps pqPrimIface (PB 32 :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a14 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (h1 : ∀ u, (t = .initPrin u) → AtomicWP a1 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h2 : ∀ u, (t = .corruptIK u) → AtomicWP a2 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h3 : ∀ u j, (t = .genSPK u j) → AtomicWP a3 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h4 : ∀ u j o, (t = .genOPK u j o) → AtomicWP a4 (.cons (u, (j, o)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu, (t = .initiateOPK u i bu) → AtomicWP a5 (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h6 : ∀ u i bu, (t = .initiateNoOPK u i bu) → AtomicWP a6 (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h7 : ∀ k j o hd, (t = .acceptOPK k j o hd) → AtomicWP a7 (.cons (k, (j, (o, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h8 : ∀ k j l hd, (t = .acceptNoOPK k j l hd) → AtomicWP a8 (.cons (k, (j, (l, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h9 : ∀ sid, (t = .testSession sid) → AtomicWP a9 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h10 : ∀ sec, (t = .roQuery sec) → AtomicWP a10 (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h11 : (t = .revealDhSecrets) → AtomicWP a11 (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h12 : ∀ sid, (t = .revealSessionKey sid) → AtomicWP a12 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h13 : ∀ sk, (t = .registerKey sk) → AtomicWP a13 (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P)
    (h14 : ∀ u j, (t = .revealSpkSk u j) → AtomicWP a14 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) P) :
    ∀ v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))), P v := by
  let wk1_eq {Γ' : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface (A :: Γ') R) (a : A.denote) (b0 : B.denote) (ρ' : Env Γ') :
      wireEval (compRename wkRen1 c) (.cons a (.cons b0 ρ')) = wireEval c (.cons a ρ') :=
    gsupp_rename_eq wkRen1 c (.cons a ρ') (.cons a (.cons b0 ρ')) (fun w => by cases w <;> rfl)
  intro v hv
  dsimp only [dispatchKeyIndQ] at hv
  cases t with
  | initPrin u =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    exact atomicWP_sound a1 _ P (h1 u rfl) v hv
  | corruptIK u =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a2 _ P (h2 u rfl) v hv
  | genSPK u j =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a3 _ P (h3 u j rfl) v hv
  | genOPK u j o =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a4 _ P (h4 u j o rfl) v hv
  | initiateOPK u i bu =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a5 _ P (h5 u i bu rfl) v hv
  | initiateNoOPK u i bu =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a6 _ P (h6 u i bu rfl) v hv
  | acceptOPK k j o hd =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a7 _ P (h7 k j o hd rfl) v hv
  | acceptNoOPK k j l hd =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a8 _ P (h8 k j l hd rfl) v hv
  | testSession sid =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a9 _ P (h9 sid rfl) v hv
  | roQuery sec =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a10 _ P (h10 sec rfl) v hv
  | revealDhSecrets =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a11 _ P (h11 rfl) v hv
  | revealSessionKey sid =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a12 _ P (h12 sid rfl) v hv
  | registerKey sk =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a13 _ P (h13 sk rfl) v hv
  | revealSpkSk u j =>
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
      wireEval, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
    simp only [wk1_eq] at hv; exact atomicWP_sound a14 _ P (h14 u j rfl) v hv

theorem raw_respExtraOK_handlePost (S : Setup) (b : QueryBudget)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) {v}
    (hv : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (shcr1KeyKindHandlePostCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    RespExtraOK (S := S) v.1 := by
  let f := keyIndCoreFuels S b
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH at hv
  simp only [↓reduceIte] at hv
  exact wireEval_dispatchKeyIndQ_gsupp s t
    (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ => liftLeg_wp _ _ (safeB_leg_initPrin1 f.M_on) _)
    (fun _ _ => liftLeg_wp _ _ (safeB_leg_corrupt f.M_on) _)
    (fun _ _ _ => by
      unfold shcrLiftLegArmK
      exact atomicWP_bind _ _ _ (atomicWP_runAt2 _ _ _ _ (shcrActiveGenSpkLeg_wp S f.M_on _))
        fun w0 hw0 => hw0)
    (fun _ _ _ _ => liftLeg_wp _ _ (safeB_leg_genOpk f.M_on) _)
    (fun _ _ _ _ => shcrInitArmPostKH_wp S _ _ _ true _)
    (fun _ _ _ _ => shcrInitArmPostKH_wp S _ _ _ false _)
    (fun _ _ _ _ _ => shcrAccArmPostKH_wp S _ _ _ true _)
    (fun _ _ _ _ _ => shcrAccArmPostKH_wp S _ _ _ false _)
    (fun _ _ => liftLeg_wp _ _ (safeB_leg_test f.M_on) _)
    (fun _ _ => shcrRoArmK_wp S _ _)
    (fun _ => liftLeg_wp _ _ (safeB_leg_revDh f.M_on) _)
    (fun _ _ => liftLeg_wp _ _ (safeB_leg_revSess f.M_on) _)
    (fun _ _ => liftLeg_wp _ _ safeB_leg_regKey _)
    (fun _ _ _ => liftLeg_wp _ _ (safeB_leg_revSpk f.M_on) _)
    v hv

abbrev PreOutTy (S : Setup) : Ty pqAtomicSig :=
  .sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
       (.prod (PB 1568)
         (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))

theorem raw_respExtraOK_and_pauseKind_handlePre (S : Setup) (b : QueryBudget)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) {v}
    (hv : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (shcr1KeyKindHandlePreCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    match v with
    | .inl (r, _) => RespExtraOK (S := S) r
    | .inr _ => (keyIndGame S).kind t = 0 := by
  let f := keyIndCoreFuels S b
  let Post (o : (PreOutTy S).denote) : Prop :=
    match o with | .inl (r, _) => RespExtraOK (S := S) r | .inr _ => (keyIndGame S).kind t = 0
  let wrapInl {Γ' : List (Ty pqAtomicSig)}
      (c : Comp pqAtomicOps pqPrimIface Γ' (.prod ((pqKeyIndCodec S).R) shcrKindStTy))
      (ρ' : Env Γ')
      (hc : AtomicWP c ρ'
        (fun (u : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) u.1)) :
      AtomicWP (.bind c (.ret (.inl .v0))) ρ' Post :=
    atomicWP_bind c (.ret (.inl .v0)) ρ' hc fun _ hu => hu
  have hInitPre : ∀ (N_s : ℕ) (opk : Bool)
      (pay : (Ty.prod (.base (.fin S.N_id))
        (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))) : Ty pqAtomicSig).denote)
      (hkind0 : (keyIndGame S).kind t = 0),
      AtomicWP (shcrInitArmPreKH S f.M_on f.roCap N_s opk)
        (.cons pay (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) Post := by
    intro N_s opk pay hkind0
    let PayCtx : List (Ty pqAtomicSig) :=
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q]
    let ρ0 : Env PayCtx :=
      .cons pay (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
    unfold shcrInitArmPreKH
    refine atomicWP_bind _ _ ρ0 (atomicWP_of_forall _ _ fun _ => trivial) fun po _ => ?_
    refine ⟨fun _ => ?_, fun _ _ => hkind0⟩
    let ρ1 : Env (.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) :: PayCtx) :=
      .cons po ρ0
    have hren : AtomicWP (compRename wkTop3 (shcrInitArmPostKH S f.M_on f.roCap N_s opk)) ρ1
        (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1) :=
      atomicWP_rename (Γ := PayCtx)
        (Δ := .opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) :: PayCtx)
        wkTop3 (shcrInitArmPostKH S f.M_on f.roCap N_s opk) ρ0 ρ1
        (fun v => by
          dsimp only [PayCtx] at v
          cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => nomatch v)
        (shcrInitArmPostKH_wp S f.M_on f.roCap N_s opk ρ0)
    exact atomicWP_bind (compRename wkTop3 (shcrInitArmPostKH S f.M_on f.roCap N_s opk))
      (.ret (.inl .v0)) ρ1 hren (fun _ hu => hu)
  unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH at hv
  simp only [↓reduceIte] at hv
  have hdisp := wireEval_dispatchKeyIndQ_gsupp s t Post
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)) (.ret (.inl .v0)))
    (shcrInitArmPreKH S f.M_on f.roCap S.N_send_opk true)
    (shcrInitArmPreKH S f.M_on f.roCap S.N_send_no_opk false)
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (.ret (.inl .v0)))
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrRoArmK S f.roCap) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)) (.ret (.inl .v0)))
    (fun _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_initPrin1 f.M_on) _))
    (fun _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_corrupt f.M_on) _))
    (fun _ _ _ => wrapInl _ _ (by
      unfold shcrLiftLegArmK
      exact atomicWP_bind _ _ _ (atomicWP_runAt2 _ _ _ _ (shcrActiveGenSpkLeg_wp S f.M_on _))
        fun w0 hw0 => hw0))
    (fun _ _ _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_genOpk f.M_on) _))
    (fun _ _ _ ht0 => hInitPre S.N_send_opk true _ (by subst ht0; rfl))
    (fun _ _ _ ht0 => hInitPre S.N_send_no_opk false _ (by subst ht0; rfl))
    (fun _ _ _ _ _ => wrapInl _ _ (shcrAccArmPostKH_wp S _ _ _ true _))
    (fun _ _ _ _ _ => wrapInl _ _ (shcrAccArmPostKH_wp S _ _ _ false _))
    (fun _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_test f.M_on) _))
    (fun _ _ => wrapInl _ _ (shcrRoArmK_wp S _ _))
    (fun _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_revDh f.M_on) _))
    (fun _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_revSess f.M_on) _))
    (fun _ _ => wrapInl _ _ (liftLeg_wp _ _ safeB_leg_regKey _))
    (fun _ _ _ => wrapInl _ _ (liftLeg_wp _ _ (safeB_leg_revSpk f.M_on) _))
    v hv
  rcases v with ⟨r, _⟩ | _ <;> exact hdisp

theorem shcrResumePreRoC_wp
    (ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
              .prod (PB 32) (PB 1568)]) :
    AtomicWP (mapComp tlPrimKeyInd shcrResumePreRoC) ρ
      (fun (preOut : Bytes × Bytes × Bytes) =>
        preOut.1.length ≤ 58284 + (ρ.get (.succ (.succ .zero))).1.length ∧
        preOut.2.2.length ≤ 14563) := by
  unfold shcrResumePreRoC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_let _ _ _ ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun ekSk _ => ?_
  exact atomicWP_bind _ _ _
    (initFinishPreRoC_wp _ _ _ _ _)
    fun sp hsp => ⟨hsp.1, hsp.2⟩

theorem shcrResumePreRoC_gsupp_bounds
    (ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
              .prod (PB 32) (PB 1568)])
    {preOut : Bytes × Bytes × Bytes}
    (hpre : preOut ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (mapComp tlPrimKeyInd shcrResumePreRoC) ρ)) :
    preOut.1.length ≤ 58284 + (ρ.get (.succ (.succ .zero))).1.length ∧
    preOut.2.2.length ≤ 14563 :=
  atomicWP_sound _ ρ _ (shcrResumePreRoC_wp ρ) preOut hpre

theorem shcrResumePostRoCH_wp (S : Setup) (K : ℕ)
    (ρ : Env [drKeyT (ℓ := 0) (Pt := Empty), _,
              .prod (PB 32) (PB 32),
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
              .prod (PB 32) (PB 1568)])
    (lek : (ρ.get (.succ (.succ .zero))).2.length ≤ 14563)
    (hy2 : (ρ.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.length ≤ 14563) :
    AtomicWP (mapComp tlPrimKeyInd (shcrResumePostRoCH S K)) ρ
      (fun (out : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS).denote) =>
        RespExtraOK (S := S) out.1) := by
  unfold shcrResumePostRoCH
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  iterate 6 (refine atomicWP_let _ _ _ ?_)
  refine atomicWP_bind _ _ _
    (initFinishPostRoCH_wp S K _ _ _ _ _ _ _ _ _ _ lek hy2)
    fun r hr => ?_
  refine atomicWP_let _ _ _ ?_
  exact hr

theorem raw_respExtraOK_resume (S : Setup) (b : QueryBudget)
    (s : shcrKindStTy.denote)
    (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote)
    (y : Bytes × Bytes) {v}
    (hv : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (shcr1KeyKindResumeCH S b)
        (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))))) :
    RespExtraOK (S := S) v.1 := by
  have hy2 : (clampFixedVal (.prod (PB 32) (PB 1568)) y).2.length ≤ 14563 :=
    le_trans (List.length_take_le 1568 y.2) (by decide)
  refine atomicWP_sound (shcr1KeyKindResumeCH S b) _
    (fun (v : ((pqKeyIndCodec S).R.prod shcrKindStTy).denote) => RespExtraOK (S := S) v.1)
    ?_ v hv
  unfold shcr1KeyKindResumeCH shcrKindResumeCH
  dsimp only
  refine atomicWP_bind _ _ _ (atomicWP_runAt3 _ _ _ _ _ (shcrResumePreRoC_wp _))
    fun preOut ⟨_, lek⟩ => ?_
  refine atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun roOut _ => ?_
  exact atomicWP_bind _ _ _
    (atomicWP_runAt6 _ _ _ _ _ _ _ _
      (shcrResumePostRoCH_wp S (keyIndCoreFuels S b).M_on _ lek hy2))
    fun postOut hpost => hpost

theorem compOps_of_scB {p : AtomicPureOp → Bool} {Q : AtomicPureOp → Prop}
    (hQ : ∀ o, p o = true → Q o) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      compOpsB p c = true → Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps Q c := by
  have he : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprOpsB p e = true → Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps Q e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
    | op o a ih =>
      intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; exact ⟨hQ o h1, ih h2⟩
    | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
    | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => exact ih
    | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
    | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
    | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
    | mapB _ a b iha ihb =>
      intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; exact ⟨iha h1, ihb h2⟩
    | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
    | tset c a b ihc iha ihb | foldrB _ c a b ihc iha ihb =>
      intro h
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      exact ⟨ihc h1, iha h2, ihb h3⟩
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e => exact he e
  | bind c k ihc ihk =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; exact ⟨ihc h1, ihk h2⟩
  | ite e c d ihc ihd | caseOpt e c d ihc ihd | caseSum e c d ihc ihd =>
    intro h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨he e h1, ihc h2, ihd h3⟩
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; exact ⟨he e h1, ihb h2⟩
  | consumeFirstM _ l b mk ihb =>
    intro h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨he l h1, ihb h2, he mk h3⟩
  | foldM _ l z b ihb =>
    intro h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨he l h1, he z h2, ihb h3⟩

/-- **Exported `handlePre` output properties (`ShcrRespFit` on `.inl`, `c.length ≤ 116508 ∧ kind = 0` on `.inr`).** -/
theorem kiShcr_respFit_pre {S : Setup} {b : QueryBudget} {w nQ : ℕ} (hw0 : 0 < w)
    (hnQ : nQ ≤ ramWireMax) {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      match v with
      | .inl (r, _) => ShcrRespFit r
      | .inr (c, _, _) => c.length ≤ 116508 ∧ (keyIndGame S).kind t = 0 := by
  intro v hv
  have hqSc := shcrCap_keyIndQ hnQ ht
  have hv0 : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (shcr1KeyKindHandlePreCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
    rw [canonKiShcrHR2_pre_eq] at hv
    exact gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcr1KeyKindHandlePreCH S b)
      (shcrKH_toAuth_inRange S b).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hv
  have hsc := (compLeaf (P := ShcrCap) kiPrimA0 smpLeaf_shcrCap ansLeaf_shcrCap
    (shcr1KeyKindHandlePreCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
    (compOps_of_scB opLeaf_shcrCap (shcr1KeyKindHandlePreCH S b) (shcrKH_sc_handlePre S b))
    ⟨hsSc, hqSc, trivial⟩).2 v hv0
  have hex := raw_respExtraOK_and_pauseKind_handlePre S b s t hv0
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · exact ⟨kiShcr_noDh_pre S b hw0 s ((pqKeyIndCodec S).qenc t) hv, hsc.1, hex⟩
  · exact ⟨hsc.1, hex⟩

theorem forall_mem_and {α : Type} {S0 : Set α} {P Q : α → Prop}
    (hP : ∀ x ∈ S0, P x) (hQ : ∀ x ∈ S0, Q x) :
    ∀ x ∈ S0, P x ∧ Q x :=
  fun x hx => ⟨hP x hx, hQ x hx⟩

theorem raw_shcrCap_and_extra_res (S : Setup) (b : QueryBudget)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hpSc : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv)
    (y : Bytes × Bytes) :
    ∀ v ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
      (wireEval (shcr1KeyKindResumeCH S b)
        (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))),
      LeafAll ShcrCap ((pqKeyIndCodec S).R) v.1 ∧ RespExtraOK (S := S) v.1 := by
  have hySc := shcrCap_clampIn2 y
  have hsc := (compLeaf (P := ShcrCap)
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) smpLeaf_shcrCap ansLeaf_shcrCap
    (shcr1KeyKindResumeCH S b)
    (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
    (compOps_of_scB opLeaf_shcrCap (shcr1KeyKindResumeCH S b) (shcrKH_sc_resume S b))
    ⟨hsSc, hpSc, hySc, trivial⟩).2
  exact fun v hv => ⟨(hsc v hv).1, raw_respExtraOK_resume S b s pv y hv⟩

/-- **Exported `resume` output property (`ShcrRespFit` on `v.1`).** -/
theorem kiShcr_respFit_res {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hpSc : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv)
    (y : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      ShcrRespFit v.1 :=
  forall_mem_and (kiShcr_noDh_res S b hw0 y)
    (gsupp_canonKiPrim_clampPhase3_heq hw0 keyIndAnsCap
      (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
            clampIn2, shcrKeyInd1KeyKindAtomicProgH])
      (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
            clampIn2, shcrKeyInd1KeyKindAtomicProgH])
      rfl
      (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
            clampIn2, shcrKeyInd1KeyKindAtomicProgH])
      (canonKiShcrHR2 S b w hw0).resume (shcr1KeyKindResumeCH S b)
      (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
            clampIn2, shcrKeyInd1KeyKindAtomicProgH]; exact HEq.rfl)
      (shcrKH_res_inRange S b)
      s s (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
                clampIn2, shcrKeyInd1KeyKindAtomicProgH]; exact HEq.rfl)
      pv pv (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
                  clampIn2, shcrKeyInd1KeyKindAtomicProgH]; exact HEq.rfl)
      y y HEq.rfl
      (fun v => LeafAll ShcrCap ((pqKeyIndCodec S).R) v.1 ∧ RespExtraOK (S := S) v.1)
      (fun v => LeafAll ShcrCap ((pqKeyIndCodec S).R) v.1 ∧ RespExtraOK (S := S) v.1)
      (by dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
            clampIn2, shcrKeyInd1KeyKindAtomicProgH]; exact HEq.rfl)
      (raw_shcrCap_and_extra_res S b hsSc hpSc y))

/-- **Exported `handlePost` output property (`ShcrRespFit` on `v.1`).** -/
theorem kiShcr_respFit_post {S : Setup} {b : QueryBudget} {w nQ : ℕ} (hw0 : 0 < w)
    (hnQ : nQ ≤ ramWireMax) {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      ShcrRespFit v.1 := by
  intro v hv
  have hqSc := shcrCap_keyIndQ hnQ ht
  have hv0 : v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (shcr1KeyKindHandlePostCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
    rw [canonKiShcrHR2_post_eq] at hv
    exact gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcr1KeyKindHandlePostCH S b)
      (shcrKH_toAuth_inRange S b).handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hv
  have hsc := (compLeaf (P := ShcrCap) kiPrimA0 smpLeaf_shcrCap ansLeaf_shcrCap
    (shcr1KeyKindHandlePostCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
    (compOps_of_scB opLeaf_shcrCap (shcr1KeyKindHandlePostCH S b) (shcrKH_sc_handlePost S b))
    ⟨hsSc, hqSc, trivial⟩).2 v hv0
  exact ⟨kiShcr_noDh_post S b hw0 s ((pqKeyIndCodec S).qenc t) hv, hsc.1,
    raw_respExtraOK_handlePost S b s t hv0⟩

end SerializerBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
