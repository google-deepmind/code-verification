/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.CostUB
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase

/-!
# Cost Bounds for the Hoisted `KemShCr` Session Legs (E8 lane A1)

`Comp.cost` bounds for the hoisted (`…H`) legacy legs of `KeyIndCoreKH`, proved through
`Comp.cost_le_costUB` and the closed-form `costUB` equalities of `KeyIndHoistCost`. Each bound has
the same shape as its unhoisted counterpart in `KeyIndCoreKCost`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open SignalPqxdh (
  Setup
)
open _root_.ReductionDsl (
  Comp.costUB Comp.cost_le_costUB Expr Ops.sum Ty Var
)
open SignalPqxdh.LegacyCosted (
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqBytesOps pqPrimIface pqSig
  pqSigAndDdhIface pqxdhOps sampleIndex sidT sidV
)
open OracleSpec OracleComp

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext F_X25519_length PT accInpTy accQTy acceptKeysC aiHdr aiIkSk aiOpkSk aiPqSk aiReplay
  aiSpkSk buIkB buOpkB buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig catB dhOptNZ
  eCaseOpt eLet eLet2 getDBytes guardE hdEkAPk hdIkAPk hdKemCt hdMk hdOpkId hdPqspkId hdSpkId
  initGuardE initQTy initSidE isNoneRespE isSomeE keyIndStateTy kyberCheckE kyberEq litB nat2Eq
  nat3Eq natEq nonZero32 oeConsumed oeMk oeOpkPk oeOpkSk oeUpd optFst optSnd optU32Eq orE
  peIkAPk peSecIKA0 qHdr qHkdfDerive96 qJ qK qKJO qO rAccFresh rDrKey rHdr rInitUnfresh reDrRand
  reMk rs sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk scBase scChosen scCnt scIR scMk scRR scSIdx scTB
  scTPk scTSk scUpd seDrReal seEkASk seFresh seHdr seHonestPeer seMk seOpkHon sePeerIk sePeerOpk
  sePeerPqspk sePeerSpk sePqspkHon seRevealed seSid seSpkHon seTested seUpd shcrFinE shcrStTy
  sidEq stAdv stKyb stMk stOpks stPrin stResps stRo stSecb stSess stSpks stUpd stUsedN stUsedO v
  widenB
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_costUB bundleP8C_costUB caseOptV_costUB checkProvHC_costUB eAny_costUB eCaseOpt_costUB
  eCaseSum_costUB eFind_costUB eMap_costUB encEC_costUB encKEM_costUB eqB_costUB eqU32_costUB
  findHonestHC_costUB findMV_costUB honestPeerHC_costUB isGameOpkHC_costUB isGameSpkHC_costUB
  lenB_costUB letV_costUB litB_costUB partnerHC_costUB qIsCanonical_costUB qKemDecaps_costUB
  qKemEncaps_costUB qPow8_costUB qSigVerify_costUB qX25519Base_costUB qX25519_costUB
  rNone_costUB recordRespHC_costUB resolveSigPkHC_costUB sBytes32_costUB sDrKey96_costUB
  u32OfNat_costUB v_costUB
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  initFinishPreRoC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  checkSigsHC coreAcceptPreRoCH initFinishPostRoCH koskBundleOkHC koskSenderOkHC preCheckHC
  shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitiatePostRoCH shcrInitiatePreRoCH
  shcrResumePostRoCH tryPauseHC
)

private theorem qHkdfDerive96_costUB (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) :
    (qHkdfDerive96 w e).costUB = e.costUB + (1 + w.val + 96) := rfl

private theorem kiBuildSecretsE_costUB {Γ : List PT} (dh1 dh2 dh3 : Expr pqxdhOps Γ (B 32))
    (dh4? : Expr pqxdhOps Γ (.opt (B 32))) (ss : Expr pqxdhOps Γ (B 32)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE dh1 dh2 dh3 dh4? ss).costUB =
      dh1.costUB + dh2.costUB + dh3.costUB + dh4?.costUB + ss.costUB + 1459 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE, eLet2, eLet, eCaseOpt,
    widenB, catB, litB, v, Expr.costUB]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length]
  omega

theorem shcrInitiatePreRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrInitiatePreRoCH S K opk).cost ≤ 9300 + 556 * min K S.N_dh + 321 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  cases opk <;>
    simp only [shcrInitiatePreRoCH, initFinishPreRoC, initGuardE, initSidE,
      preCheckHC, checkSigsHC, koskBundleOkHC,
      letV_costUB, bindV_costUB, caseOptV_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
      optSnd, getDBytes, isSomeE, orE, natEq, nat2Eq, nat3Eq, sidEq, eLet2, eLet, eCaseSum_costUB, seSid, stSess, stPrin, stAdv,
      buOpkB, buPqspkB, buSpkB, buIkB, buSpkSig, buPqspkSig, peSecIKA0, rNone_costUB,
      scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk,
      bundleP8C_costUB, findHonestHC_costUB, isGameSpkHC_costUB, isGameOpkHC_costUB,
      resolveSigPkHC_costUB, kiBuildSecretsE_costUB, eqB_costUB, encEC_costUB, encKEM_costUB,
      sBytes32_costUB, qKemEncaps_costUB, qX25519Base_costUB, qX25519_costUB, qSigVerify_costUB,
      litB_costUB, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat, List.length_nil,
      Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length, List.length_replicate, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_32]) <;> omega

@[simp] private theorem acceptKeysC_costUB {Δ : List PT} (inp : Expr pqxdhOps Δ accInpTy) :
    (acceptKeysC inp).costUB = inp.costUB + 7738 := by
  simp only [acceptKeysC, letV_costUB, bindV_costUB, eCaseOpt_costUB, getDBytes, guardE, natEq,
    aiIkSk, aiSpkSk, aiOpkSk, aiPqSk, aiReplay, aiHdr, hdIkAPk, hdEkAPk, hdOpkId, hdKemCt,
    kiBuildSecretsE_costUB, nonZero32, dhOptNZ, eLet2, eLet, qHkdfDerive96_costUB, qIsCanonical_costUB,
    qX25519_costUB, qKemDecaps_costUB,
    eqB_costUB, lenB_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat,
    List.length_nil]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat,
    F_X25519_length, List.length_replicate, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_32]

theorem tryPauseHC_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (tryPauseHC S K opk
      (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy]) .zero .zero).cost ≤
      3902 + 556 * min K S.N_dh + 321 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  cases opk <;>
    simp only [tryPauseHC, initGuardE, initSidE,
      preCheckHC, checkSigsHC, koskBundleOkHC,
      letV_costUB, bindV_costUB, caseOptV_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
      optSnd, getDBytes, isSomeE, orE, natEq, nat2Eq, nat3Eq, sidEq, eLet2, eLet, eCaseSum_costUB, seSid, stSess, stPrin, stAdv,
      buOpkB, buPqspkB, buSpkB, buIkB, buSpkSig, buPqspkSig, peSecIKA0,
      scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk,
      bundleP8C_costUB, findHonestHC_costUB, isGameSpkHC_costUB, isGameOpkHC_costUB,
      resolveSigPkHC_costUB, eqB_costUB, encEC_costUB, encKEM_costUB, qSigVerify_costUB,
      litB_costUB, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat, List.length_nil,
      Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length, List.length_replicate, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_32]) <;> omega

theorem shcrInitiatePostRoCH_cost_le (S : Setup) (K : ℕ) :
    (shcrInitiatePostRoCH S K).cost ≤
      5600 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  simp only [shcrInitiatePostRoCH, initFinishPostRoCH, letV_costUB, bindV_costUB, caseOptV_costUB, findMV_costUB,
    honestPeerHC_costUB, checkProvHC_costUB, partnerHC_costUB, findHonestHC_costUB,
    bundleP8C_costUB, peIkAPk, buIkB, buSpkId, buSpkB, buOpkB, buPqspkId, buPqspkB,
    optFst, optSnd, eCaseOpt_costUB, isSomeE, hdMk, seMk, seUpd,
    seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk,
    seSpkHon, seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seHdr, seTested, seRevealed,
    reDrRand, rs, rInitUnfresh, rHdr, stUpd, stMk,
    stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stAdv,
    shcrFinE, scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk,
    sDrKey96_costUB, v_costUB, Comp.costUB, Expr.costUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1]
  omega

theorem shcrResumePostRoCH_cost_le (S : Setup) (K : ℕ) :
    (shcrResumePostRoCH S K).cost ≤
      5800 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  simp only [shcrResumePostRoCH, initFinishPostRoCH, letV_costUB, bindV_costUB, caseOptV_costUB, findMV_costUB,
    honestPeerHC_costUB, checkProvHC_costUB, partnerHC_costUB, findHonestHC_costUB,
    bundleP8C_costUB, peIkAPk, buIkB, buSpkId, buSpkB, buOpkB, buPqspkId, buPqspkB,
    optFst, optSnd, eCaseOpt_costUB, isSomeE, hdMk, seMk, seUpd,
    seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk,
    seSpkHon, seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seHdr, seTested, seRevealed,
    reDrRand, rs, rInitUnfresh, rHdr, stUpd, stMk,
    stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stAdv,
    shcrFinE, scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk,
    sDrKey96_costUB, v_costUB, Comp.costUB, Expr.costUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1]
  omega

private theorem coreAcceptPreRoCH_costUB_le (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ accQTy) :
    (coreAcceptPreRoCH (Δ := Δ) S K opk st x).costUB ≤ 14900 + 206 * min K S.N_dh + 400 * K := by
  cases opk <;>
    simp only [coreAcceptPreRoCH, koskSenderOkHC, letV_costUB, bindV_costUB, caseOptV_costUB,
      eAny_costUB, eFind_costUB, eMap_costUB, eCaseOpt_costUB, orE, isSomeE,
      natEq, nat2Eq, nat3Eq, optU32Eq, kyberCheckE, kyberEq, eLet2, eLet,
      kiBuildSecretsE_costUB, acceptKeysC_costUB,
      qK, qJ, qO, qHdr, qKJO, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      peSecIKA0, sbSpkSk, sbPqspkSk, oeOpkSk, oeOpkPk, oeConsumed, oeUpd, oeMk,
      stUpd, stMk, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
      stUsedO, stUsedN, stKyb, stRo, stAdv,
      findHonestHC_costUB, qPow8_costUB, eqB_costUB, eqU32_costUB, u32OfNat_costUB, lenB_costUB,
      qKemDecaps_costUB, qX25519_costUB,
      v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat,
      Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length, List.length_replicate, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_32]) <;> omega


theorem shcrAcceptPreRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPreRoCH S K opk).cost ≤ 15000 + 206 * min K S.N_dh + 400 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  have hCore := coreAcceptPreRoCH_costUB_le S K opk
    (Γ₁ := [keyIndStateTy, shcrStTy, accQTy])
    (Γ₂ := [shcrStTy, accQTy])
    (Δ := [keyIndStateTy, shcrStTy, accQTy])
    .zero (.succ .zero)
  simp only [shcrAcceptPreRoCH, letV_costUB, scBase, v_costUB, Expr.costUB] at hCore ⊢
  omega

theorem shcrAcceptPostRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPostRoCH S K opk).cost ≤ 5800 + 7774 * min K S.N_dh + 50 * K := by
  refine (Comp.cost_le_costUB _).trans ?_
  cases opk <;>
    simp only [shcrAcceptPostRoCH, letV_costUB, bindV_costUB, caseOptV_costUB, eFind_costUB,
      eCaseOpt_costUB, nat2Eq, natEq, findHonestHC_costUB, recordRespHC_costUB, qPow8_costUB,
      isSomeE, isNoneRespE, eCaseSum_costUB,
      qK, qJ, qO, qKJO, qHdr, hdIkAPk, hdKemCt, peIkAPk, sbSpkPk, sbPqspkPk, sbPqspkSk, reMk,
      rDrKey, rAccFresh, stUpd, stMk,
      stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stAdv,
      scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk,
      qKemDecaps_costUB, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat,
      Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length, List.length_replicate, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_0, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_1, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_32]) <;> omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
