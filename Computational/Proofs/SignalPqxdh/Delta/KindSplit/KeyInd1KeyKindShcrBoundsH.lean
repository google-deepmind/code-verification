/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts

/-!
# Step-Cost Bound for the Hoisted `shcrKeyInd1KeyKindAtomicProgH` (E8 lane A1)

`shcrKeyInd1KeyKindAtomicProgH S b` meets the same `stepCostBudget S b` as the unhoisted
`shcrKeyInd1KeyKindAtomicProg`. The hoisted session legs (`KeyIndCoreKHCost`) cost slightly more
than their unhoisted counterparts (one extra `qPow8` per accept, larger `tryPause`/initiate
constants), so the online arms use the enlarged per-arm budget `shcrOnlineArmBudgetH`. The resume
and challenge-done stages are charged once against the unhoisted `shcrOnlineArmBudget`, which keeps
the `q_total = 0` case inside `stepCostBudget`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH

public section

open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ioHonest_keyInd_prim)

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget BoundedAdv KeyIndAdversary KeyIndQuery keyIndSpec isPrimQuery₀ activeSpkCount activeSendCount)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded keyIndQueryKind keyIndKindCounts primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface TwoStageCostedReduction Mid pqAtomicSig pqAtomicOps pqAtomicSamplers pqPrimIface pqKeyIndCodec B PB drKeyT bits reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mul_le)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (TagLift tlPrimKeyInd tlPrimKeyInd_primW tlPrimKeyInd_sizeLe embedTy finSidToNatExpr exprRename compRename mapExpr mapComp exprRename_cost compRename_cost exprRename_size compRename_size pqxdhOps_opSize compLitSize exprLitSize pqOpLitSize mapComp_cost_eleven_mul_le mapComp_queries_le mapComp_size_le one_le_pqAtomicSamplers_sCost one_le_pqPrimIface_qCost gred2BlockBounded_atomic_of_totalCost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlTy avlEmptyE avlHeightCap avlSearchResTy avlSearchB192C avlInsertAtPathC sampleDrKey96AtomicC samplePbytes32C dfltB192E dfltDrKeyE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (samplePbytes32C_size_eq avlSearchB192C_size_le avlInsertAtPathC_size_le)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT accQTy initQTy shcrStTy pauseTy keyIndStateTy SCS letV bindV caseOptV caseSumV findMV anyMV v eLet eLet2 eCaseOpt eCaseSum eFind eAny eMap stSecb stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stMk stUpd peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted peMk peUpd sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed sbMk sbUpd oeOpkSk oeOpkPk oeConsumed oeMk oeUpd seSid seHonestPeer sePeerIk sePeerSpk sePeerOpk sePeerPqspk seSpkHon seOpkHon sePqspkHon seEkASk seFresh seDrReal seDrRand seHdr seTested seRevealed seMk seUpd reSid reRespIk reSpk reOpk rePqspk reHdr reSenderHonest reDrReal reDrRand reTested reRevealed reMk reUpd buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig buMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt hdMk rNone rInitPrin rPk rCorr rBundle rHdr rInitUnfresh rAccFresh rDrKey rSpkSk rs scBase scTB scTPk scTSk scCnt scIR scRR scSIdx scChosen scMk scUpd emptyStE initGuardE initSidE shcrFinE isNoneRespE isSomeE getDBytes optFst optSnd orE natEq nat2Eq nat3Eq optBytesEq optU32Eq sidEq kyberEq kyberCheckE buildSecretsE guardE nonZero32 qK qJ qO qHdr qKJO aiIkSk aiSpkSk aiOpkSk aiPqSk aiReplay aiHdr litB catB consB widenB lenB eqB u32OfNat eqU32 encEC encKEM sBool sBytes32 sRandom64 sDrKey96 sIndex qX25519 qX25519Base qIsCanonical qPow8 qSigPkGen qSigSign qSigVerify qKemKeyGen qKemEncaps qKemDecaps qHkdfDerive96 findHonestC isAdvRegC isGameSpkC isGameOpkC koskBundleOkC koskSenderOkC resolveSigPkC honestPeerC checkProvC partnerC recordRespC acceptKeysC preCheckC checkSigsC tryPauseC shcrExtractC onBase initPrin1KeyB initPrinB corruptB genSpkB shcrGenSpkB genOpkB testB revealB revealDhB registerB revealSpkB primW primWS bits_0 bits_1 bits_32 bits_le_add_one bits_eq_log2_succ cost_v cost_sBool cost_sIndex onBase_cost initPrin1KeyB_cost_le initPrinB_cost corruptB_cost genSpkB_cost shcrGenSpkB_cost genOpkB_cost testB_cost revealB_cost revealDhB_true_cost registerB_cost revealSpkB_cost tryPauseC_true_cost tryPauseC_false_cost queries_sBool queries_sBytes32 queries_sRandom64 queries_sDrKey96 queries_sIndex queries_qX25519 queries_qX25519Base queries_qPow8 queries_qSigSign queries_qSigVerify queries_qKemEncaps queries_qKemDecaps findHonestC_queries koskSenderOkC_queries honestPeerC_queries checkProvC_queries partnerC_queries recordRespC_queries acceptKeysC_queries preCheckC_queries checkSigsC_queries onBase_queries initPrinB_queries corruptB_queries genSpkB_queries genOpkB_queries testB_queries revealB_queries revealDhB_queries registerB_queries revealSpkB_queries shcrExtractC_queries)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (KeyIndCoreFuels keyIndCoreFuels keyIndSentinel keyIndSentinel_le roAvlTy roListAtomicTy shcrKindStTy emptyRoAvlE roShadowQueryC shcrGetRoE shcrSetRoRespC initFinishPreRoC initFinishPostRoC shcrInitMidTy shcrAccMidTy shcrInitiatePreRoC shcrInitiatePostRoC coreAcceptPreRoC shcrAcceptPreRoC shcrAcceptPostRoC shcrResumePreRoC shcrResumePostRoC shcrInitPrin1KeyLeg shcrInitPrin2KeyLeg shcrCorruptLeg shcrGenSpkLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg shcrChDoneLeg shcrExtractLeg atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE wkRen1 dispatchKeyIndQ ren1 ren2 ren3 ren4 ren5 ren6 wkTop3 runAt2 runAt3 runAt4 runAt5 runAt6 shcrRoListAtomicE shcrLiftLegArmK shcrRoArmK shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK shcrKindHandlePreC shcrKindHandlePostC shcrKindChDoneC shcrKindResumeC shcrKindFinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (roShadowQueryC_queries_zero roShadowQueryC_cost_le shcrInitiatePreRoC_cost_le shcrInitiatePostRoC_cost_le shcrAcceptPreRoC_cost_le shcrAcceptPostRoC_cost_le shcrActiveGenSpkLeg_cost_le shcrRoArmK_cost_le shcrKindHandlePreC_costAt_ro_le shcrKindHandlePostC_costAt_ro_le shcrOnlineArmBudget shcrKindHandlePreC_costAt_online_le shcrKindHandlePostC_costAt_online_le shcrKindChDoneC_cost_le shcrResumePreRoC_cost_le shcrKindFinishC_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit shcr1KeyKindInitC shcr1KeyKindHandlePreC shcr1KeyKindResumeC shcr1KeyKindHandlePostC shcrKeyInd1KeyKindAtomicProg pqxdhKeyInd1KeyKindCostedSims)

open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH shcrResumePostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH shcrKindHandlePostCH shcrKindResumeCH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost (tryPauseHC_cost_le shcrInitiatePreRoCH_cost_le shcrInitiatePostRoCH_cost_le shcrAcceptPreRoCH_cost_le shcrAcceptPostRoCH_cost_le shcrResumePostRoCH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKeyInd1KeyKindAtomicProgH)

private theorem bits_le_log2_add_one (n : ℕ) : bits n ≤ Nat.log 2 n + 1 := by rw [bits_eq_log2_succ]

private theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b; bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 := by
  intro f
  have hSent : keyIndSentinel S b ≤ S.N_dh + f.M_on + 1 := Nat.min_le_right _ _
  have hProd : S.N_dh + f.M_on + 1 ≤ max 1 S.N_dh * (f.M_on + 2) := by
    have h1 : 1 ≤ max 1 S.N_dh := Nat.le_max_left _ _; have h2 : S.N_dh ≤ max 1 S.N_dh := Nat.le_max_right _ _; nlinarith
  have hMono := _root_.ReductionDsl.bits_mono (Nat.le_trans hSent hProd)
  have hMul := bits_mul_le (max 1 S.N_dh) (f.M_on + 2)
  have hMaxBits : bits (max 1 S.N_dh) ≤ Nat.log 2 S.N_dh + 1 := by
    by_cases h0 : S.N_dh = 0
    · rw [h0]; decide
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero h0), bits_eq_log2_succ]
  have hMonBits : bits (f.M_on + 2) ≤ f.M_on + 3 := bits_le_add_one (f.M_on + 2); omega

private theorem bits_keyIndSentinel_le_total (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ b.q_total + 2 := by
  have h := _root_.ReductionDsl.bits_mono (keyIndSentinel_le S b)
  have hb := bits_le_add_one (b.q_total + 1); omega

private theorem bits_activeSpkCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSpkCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (_root_.ReductionDsl.bits_mono (by unfold activeSpkCount Setup.N_dh; omega)) (bits_le_log2_add_one S.N_dh)

private theorem bits_activeSendCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSendCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (_root_.ReductionDsl.bits_mono (by unfold activeSendCount Setup.N_dh; omega)) (bits_le_log2_add_one S.N_dh)

private theorem emptyRoAvlE_cost_le {Γ : List (Ty pqAtomicSig)} : (emptyRoAvlE (Γ := Γ)).cost ≤ 320 := by
  simp [emptyRoAvlE, avlEmptyE, _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    dfltB192E, dfltDrKeyE, aop, Expr.cost, bits_0,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]

private theorem shcr1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b; (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on := by
  intro f
  have hSent : bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 := bits_keyIndSentinel_le_split S b
  have hSpk := bits_activeSpkCount_le S b.q_on; have hSend := bits_activeSendCount_le S b.q_on
  dsimp only [shcr1KeyKindBaseInit]; split
  · simp only [bindV, emptyStE, stMk, scMk, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega
  · simp only [bindV, emptyStE, stMk, scMk, cost_sIndex, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega

private theorem shcr1KeyKindBaseInit_cost_le_total (S : Setup) (b : QueryBudget) :
    (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + b.q_total := by
  have hSent := bits_keyIndSentinel_le_total S b
  have hSpk := bits_activeSpkCount_le S b.q_on; have hSend := bits_activeSendCount_le S b.q_on
  dsimp only [shcr1KeyKindBaseInit]; split
  · simp only [bindV, emptyStE, stMk, scMk, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega
  · simp only [bindV, emptyStE, stMk, scMk, cost_sIndex, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega

private theorem shcr1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b; (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on := by
  intro f
  have hBase : (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on := shcr1KeyKindBaseInit_cost_le_split S b
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl := emptyRoAvlE_cost_le (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢; omega

private theorem shcr1KeyKindInitC_cost_le_total (S : Setup) (b : QueryBudget) :
    (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * b.q_total := by
  have hBase := shcr1KeyKindBaseInit_cost_le_total S b
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl := emptyRoAvlE_cost_le (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢; omega

private theorem caseSum_cost_step {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (c1 : Comp pqAtomicOps I (A :: Γ) R) (c2 : Comp pqAtomicOps I (B :: Γ) R)
    {ce M K : ℕ} (he : e.cost ≤ ce) (h1 : c1.cost ≤ M) (h2 : c2.cost ≤ M) (hK : M + ce + 1 ≤ K) :
    (Comp.caseSum e c1 c2).cost ≤ K := by
  simp only [Comp.cost]; have hm : max c1.cost c2.cost ≤ M := Nat.max_le.mpr ⟨h1, h2⟩; omega

private theorem dispatchKeyIndQ_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig} (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (M : ℕ)
    (a1 a2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps I (PB 192 :: Γ) R) (a11 : Comp pqAtomicOps I (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps I (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (hq : qE.cost ≤ 2) (h1 : a1.cost ≤ M) (h2 : a2.cost ≤ M) (h3 : a3.cost ≤ M) (h4 : a4.cost ≤ M)
    (h5 : a5.cost ≤ M) (h6 : a6.cost ≤ M) (h7 : a7.cost ≤ M) (h8 : a8.cost ≤ M)
    (h9 : a9.cost ≤ M) (h10 : a10.cost ≤ M) (h11 : a11.cost ≤ M) (h12 : a12.cost ≤ M)
    (h13 : a13.cost ≤ M) (h14 : a14.cost ≤ M) :
    (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).cost ≤ M + 28 := by
  dsimp only [dispatchKeyIndQ]
  refine caseSum_cost_step _ _ _ hq (M := M + 24) (by omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 22) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 20) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 18) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 16) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 14) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 12) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 10) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 8)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 6)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 4)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine caseSum_cost_step _ _ _ (ce := 1) (M := M + 2)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  exact caseSum_cost_step _ _ _ (ce := 1) (M := M) (by simp [Expr.v0, Expr.cost])
    (by simp only [compRename_cost]; omega) (by simp only [compRename_cost]; omega) (by omega)

private theorem runAt2_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).cost = c.cost + aE.cost + bE.cost + 4 := by
  simp only [runAt2, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt4_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + 8 := by
  simp only [runAt4, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt5_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + 10 := by
  simp only [runAt5, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem wrapInl_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ A) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]

private theorem shcrRoListAtomicE_cost_le {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) :
    (shcrRoListAtomicE sE).cost ≤ sE.cost + 20 := by
  simp only [shcrRoListAtomicE, shcrGetRoE, stRo, scBase, exprRename_cost, mapExpr, Expr.cost]; omega

private theorem shcrLiftLegArmK_cost_le_of (S : Setup) (K_on : ℕ) {A : Ty pqAtomicSig} {P : Ty pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
    (hPay : payE.cost ≤ 40) (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem finSidToNatExpr_v0_cost_le (S : Setup) {Γ : List (Ty pqAtomicSig)} :
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: Γ) _)).cost ≤ 40 := by
  simp only [finSidToNatExpr, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost]; norm_num [Nat.max_def]

private theorem shcrInitArmPostKH_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).cost ≤
      37500 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoCH S K_on opk)
  have hPost := shcrInitiatePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoCH S K_on)
  let G0 := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0) (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le (Γ := G0) (.fst .v3)
  simp only [shcrInitArmPostKH, initPayToNatE, aop, runAt2_cost, runAt4_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, Expr.v4, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost] at hRo hRoList ⊢; omega

private theorem shcrInitArmPreKH_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).cost ≤
      46300 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 9200 * K_on + (4420 * bits capRo + 1400) := by
  let tp := tryPauseHC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3902 + 556 * min K_on S.N_dh + 321 * K_on := tryPauseHC_cost_le S K_on opk
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostKH_cost_le S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreKH, initPayToNatE, aop, runAt2_cost, compRename_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]; omega

private theorem shcrAccArmPostKH_cost_le (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).cost ≤
      56100 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoCH S K_on opk)
  have hPost := shcrAcceptPostRoCH_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoCH S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0) (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le (Γ := G0) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, runAt2_cost, runAt5_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost] at hRo hRoList ⊢; omega

private theorem nonSessionLegs_1Key_cost_le (S : Setup) (K : ℕ) :
    (shcrInitPrin1KeyLeg K).cost ≤ 8900 + 350 * K ∧ (shcrCorruptLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrActiveGenSpkLeg S K).cost ≤ 8900 + 350 * K ∧ (shcrGenOpkLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrTestLeg K).cost ≤ 8900 + 350 * K ∧ (shcrRevDhLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrRevSessLeg K).cost ≤ 8900 + 350 * K ∧ shcrRegKeyLeg.cost ≤ 8900 + 350 * K ∧
    (shcrRevSpkLeg K).cost ≤ 8900 + 350 * K := by
  have h1k := initPrin1KeyB_cost_le K (Γ₁ := [keyIndStateTy, shcrStTy, .nat])
    (Γ₂ := [keyIndStateTy, shcrStTy, .nat]) (Δ := [keyIndStateTy, shcrStTy, .nat]) .zero (.succ (.succ .zero))
  have hGenAct := shcrActiveGenSpkLeg_cost_le S K
  exact ⟨by simp only [shcrInitPrin1KeyLeg, onBase_cost, initPrinB_cost] at h1k ⊢; omega,
    by simp only [shcrCorruptLeg, onBase_cost, corruptB_cost]; omega, by omega,
    by simp only [shcrGenOpkLeg, onBase_cost, genOpkB_cost]; omega,
    by simp only [shcrTestLeg, onBase_cost, testB_cost]; omega,
    by simp only [shcrRevDhLeg, onBase_cost, revealDhB_true_cost]; omega,
    by simp only [shcrRevSessLeg, onBase_cost, revealB_cost]; omega,
    by simp only [shcrRegKeyLeg, onBase_cost, registerB_cost]; omega,
    by simp only [shcrRevSpkLeg, onBase_cost, revealSpkB_cost]; omega⟩

private theorem shcrNonSessionArmsK_cost_le (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  rcases nonSessionLegs_1Key_cost_le S K with ⟨hL1, hL2, hL3, hL4, hL9, hL11, hL12, hL13, hL14⟩
  have hSid := finSidToNatExpr_v0_cost_le S (Γ := [shcrKindStTy, (pqKeyIndCodec S).Q])
  have hPayFin1 : (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayPair : (finPairToNatE S.N_id S.N_recv (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finPairToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayTriple : (finTripleToNatE S.N_id S.N_recv S.N_opk (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finTripleToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayUnit : (.unit : Expr pqAtomicOps [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] .unit).cost ≤ 40 := by simp [Expr.cost]
  have hPayV0 : (.v0 : Expr pqAtomicOps [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 40 := by simp [Expr.cost, Expr.v0]
  exact ⟨shcrLiftLegArmK_cost_le_of S K _ _ hPayFin1 hL1, shcrLiftLegArmK_cost_le_of S K _ _ hPayFin1 hL2,
    shcrLiftLegArmK_cost_le_of S K _ _ hPayPair hL3, shcrLiftLegArmK_cost_le_of S K _ _ hPayTriple hL4,
    shcrLiftLegArmK_cost_le_of S K _ _ hSid hL9, shcrLiftLegArmK_cost_le_of S K _ _ hPayUnit hL11,
    shcrLiftLegArmK_cost_le_of S K _ _ hSid hL12, shcrLiftLegArmK_cost_le_of S K _ _ hPayV0 hL13,
    shcrLiftLegArmK_cost_le_of S K _ _ hPayPair hL14⟩

/-- Per-arm online budget for the hoisted handlers (the unhoisted `shcrOnlineArmBudget` plus
    `16000 + 2000 * M_on` for the extra hoisted-leg work). -/
@[expose] def shcrOnlineArmBudgetH (f : KeyIndCoreFuels) : ℕ :=
  58000 + 10000 * f.M_on + 16700 * f.M_dh + 15400 * f.M_sess + (4420 * bits f.roCap + 1850)

private theorem shcr1KeyKindHandlePreCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePreCH S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl; have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  rcases shcrNonSessionArmsK_cost_le S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPreKH_cost_le S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPreKH_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8; rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q)).cost ≤ 2 := by simp [Expr.v1, Expr.cost]
  have hD := dispatchKeyIndQ_cost_le S .v1 M
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)) (.ret (.inl .v0)))
    (shcrInitArmPreKH S f.M_on f.roCap S.N_send_opk true) (shcrInitArmPreKH S f.M_on f.roCap S.N_send_no_opk false)
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (.ret (.inl .v0)))
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrRoArmK S f.roCap) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)) (.ret (.inl .v0)))
    hq (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega) (by simp only [wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
  rw [hCodec]; dsimp only [shcr1KeyKindHandlePreCH, shcrKindHandlePreCH]; dsimp only [f] at hD
  simp only [↓reduceIte, M, shcrOnlineArmBudgetH] at hD ⊢; omega

private theorem shcr1KeyKindHandlePostCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePostCH S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl; have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  rcases shcrNonSessionArmsK_cost_le S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPostKH_cost_le S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPostKH_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8; rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q)).cost ≤ 2 := by simp [Expr.v1, Expr.cost]
  have hD := dispatchKeyIndQ_cost_le S .v1 M
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on))
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on))
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on))
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on))
    (shcrInitArmPostKH S f.M_on f.roCap S.N_send_opk true) (shcrInitArmPostKH S f.M_on f.roCap S.N_send_no_opk false)
    (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false)
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on))
    (shcrRoArmK S f.roCap) (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg f.M_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg)
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on))
    hq (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
  rw [hCodec]; dsimp only [shcr1KeyKindHandlePostCH, shcrKindHandlePostCH]; dsimp only [f] at hD
  simp only [↓reduceIte, M, shcrOnlineArmBudgetH] at hD ⊢; omega

private theorem runAt3_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).cost = m.cost + aE.cost + bE.cost + cE.cost + 6 := by
  simp only [runAt3, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt6_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + fE.cost + 12 := by
  simp only [runAt6, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcrKindResumeCH_cost_le_of (S : Setup) (K_on capRo : ℕ) :
    (shcrKindResumeCH S K_on capRo).cost ≤
      17000 + 2200 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 6700 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrResumePostRoCH S K_on)
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo
    (Γ := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
             (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                    (_root_.SignalPqxdh.LegacyCosted.B 32))),
           shcrKindStTy,
           embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
           .prod (PB 32) (PB 1568)])
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le
    (Γ := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
             (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                    (_root_.SignalPqxdh.LegacyCosted.B 32))),
           shcrKindStTy,
           embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
           .prod (PB 32) (PB 1568)])
    (.fst .v1)
  simp only [shcrKindResumeCH, runAt3_cost, runAt6_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRoList ⊢
  omega

private theorem shcr1KeyKindResumeCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindResumeCH S b).cost ≤ shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  refine Nat.le_trans (shcrKindResumeCH_cost_le_of S f.M_on f.roCap) ?_
  rw [hMdh, hMsess]
  clear_value f
  clear hMdh hMsess
  simp only [shcrOnlineArmBudget]
  omega

private theorem totalCost_join_le {cInit cPre cPost cCod uC cDone cRes cFin Q BInit BArm BRes BFin : ℕ}
    (hU : uC ≤ BArm) (hi : cInit ≤ BInit) (hPre : cPre + cCod ≤ BArm) (hPost : cPost + cCod ≤ BArm)
    (hDone : cDone ≤ BRes) (hRes : cRes ≤ BRes) (hFin : cFin ≤ BFin) :
    cInit + Q * max uC (max cPre cPost + cCod) + max cDone cRes + cFin ≤
      BInit + Q * BArm + BRes + BFin := by
  have hm1 : max cPre cPost + cCod ≤ BArm := by omega
  have hmH : max uC (max cPre cPost + cCod) ≤ BArm := Nat.max_le.mpr ⟨hU, hm1⟩
  have hmCR : max cDone cRes ≤ BRes := Nat.max_le.mpr ⟨hDone, hRes⟩
  have hMul := Nat.mul_le_mul_left Q hmH; omega

/-- Total step-cost bound for the hoisted `shcrKeyInd1KeyKindAtomicProgH`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndCoreFuels S b
  have hU : pqPrimIface.uCost ≤ shcrOnlineArmBudgetH f := by
    change 1 ≤ shcrOnlineArmBudgetH f; simp only [shcrOnlineArmBudgetH]; omega
  have hDone : shcrKindChDoneC.cost ≤ shcrOnlineArmBudget f := by
    have := shcrKindChDoneC_cost_le; simp only [shcrOnlineArmBudget]; omega
  refine Nat.le_trans (totalCost_join_le hU (shcr1KeyKindInitC_cost_le_total S b)
    (shcr1KeyKindHandlePreCH_cost_le S b) (shcr1KeyKindHandlePostCH_cost_le S b)
    hDone (shcr1KeyKindResumeCH_cost_le S b) (shcrKindFinishC_cost_le f.M_on)) ?_
  have hMonLe : f.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoffLe : f.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hMdhLe : f.M_dh ≤ min b.q_total S.N_dh := by dsimp [f, keyIndCoreFuels] at hMonLe ⊢; omega
  have hMsessLe : f.M_sess ≤ min b.q_total S.N_sess_tot := by dsimp [f, keyIndCoreFuels] at hMonLe ⊢; omega
  have hBitsCap : bits f.roCap ≤ 3 * b.q_total + 2 := by
    have hCap : f.roCap ≤ 3 * b.q_total + 1 := by dsimp [f, keyIndCoreFuels] at hMonLe hMoffLe ⊢; omega
    have hb := bits_le_add_one f.roCap; omega
  have hArmLe : shcrOnlineArmBudgetH f ≤
      68690 + 23260 * b.q_total + 16700 * min b.q_total S.N_dh + 15400 * min b.q_total S.N_sess_tot := by
    simp only [shcrOnlineArmBudgetH]; nlinarith
  have hResLe : shcrOnlineArmBudget f ≤
      52690 + 21260 * b.q_total + 16700 * min b.q_total S.N_dh + 15400 * min b.q_total S.N_sess_tot := by
    simp only [shcrOnlineArmBudget]; nlinarith
  have hMul := Nat.mul_le_mul_left b.q_total hArmLe
  refine Nat.le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b)
  generalize min b.q_total S.N_dh = md at hMdhLe hArmLe hResLe hMul ⊢
  generalize min b.q_total S.N_sess_tot = ms at hMsessLe hArmLe hResLe hMul ⊢
  nlinarith

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
