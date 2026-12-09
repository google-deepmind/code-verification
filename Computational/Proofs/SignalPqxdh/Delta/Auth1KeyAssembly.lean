/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Auth1KeyStatements -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthG0G3
import Computational.Proofs.SignalPqxdh.Delta.Auth1KeyHop
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdComb -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyA -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage

/-!
# Conditional assembly of the one-key `Auth` bound (Audit M5 persisted-RO chain)

Assembles the one-key authentication hop chain
`G0 → G3 → G3.5_send → G3.6_send → G3.7_send → G3.8_send → G4_fn → G5`
into `PqxdhAuth1KeyReductionBoundδ`, parameterized by the signature hop, the `G3 → G3.5_send`
Case-C (`DH3`) Gap-DH hop, and the ten shallow-to-costed simulator advantage transfers.
-/

public section

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security Proofs.SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-- One-key `Auth` reduction bound from the signature hop `hSig`, abstract `G3 → G3.5_send` hop
`hH3`, and simulator advantage transfers for the ten Audit M5 reduction arms. -/
theorem pqxdh_auth1Key_bound_of_hops (S : Setup) (R : Auth1KeyReductionFamily S)
    (hSig : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.1].boolBias).toReal -
         (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1].boolBias).toReal|
          ≤ (S.N_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (R.sig b A))
    (hH3 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (δ : ℝ), KemDeltaCorrectReal P δ →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        |authFixedAdvG3_1Key S P A.1 - authFixedAdvG3_5_1Key S P A.1| ≤
          2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) *
            GapDhWithSignReal P P.isValidDhTriple P.pow8 (R.gdhSend b A) +
          2 * (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250 +
          kemDecapsFailureTermReal S δ)
    (hGdhRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A))
    (hShCr : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      KemShCr P (shcrReductionAuth1Key S b A) ≤ KemShCr P (R.shcr b A))
    (hCkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤ PrfChainKey P (R.ckSend b A))
    (hCkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤ PrfChainKey P (R.ckRecv b A))
    (hMkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.mkSend b A))
    (hMkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.mkRecv b A))
    (hCpa : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤ AeadIndCpa P (R.cpa b A))
    (hInt : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfHmac P (prfHmacReductionAuthM5 S b A) ≤ PrfHmac P (R.int b A)) :
    PqxdhAuth1KeyReductionBoundδ S R := by
  intro P hP δ hδ b A
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have h03 := auth1Key_hop_G0_G3_le S P hP b A _ (hSig P hP b A)
  have h335 := hH3 P hP (min δ 1).toReal hδ.min_one_real b A
  rw [← authM5Adv_g3_5_send_eq S P A.1] at h335
  have h3536 := authM5_hop_G3_5_G3_6_le S P hP b A
  have h3637 := authM5_hop_G3_6_G3_7_le S P b A
  have h3738 := authM5_hop_G3_7_G3_8_le S P hP.toWellFormedPrimitivesδ b A
  have h384 := authM5_hop_G3_8_G4_fn_le S b P hP A
  have h45 := authM5_hop_G4_G5_le S P hP b A
  have hG5 := authM5Adv_g5_eq_zero S P hP A.1
  have hNonneg : 0 ≤ Auth1KeyAdvantageReal S P A.1 := ENNReal.toReal_nonneg
  have htri1 := abs_sub_le (Auth1KeyAdvantageReal S P A.1) (authFixedAdvG3_1Key S P A.1)
    (authM5Adv .g5 S P A.1)
  have htri2 := abs_sub_le (authFixedAdvG3_1Key S P A.1) (authM5Adv .g3_5_send S P A.1)
    (authM5Adv .g5 S P A.1)
  have htri3 := abs_sub_le (authM5Adv .g3_5_send S P A.1) (authM5Adv .g3_6_send S P A.1)
    (authM5Adv .g5 S P A.1)
  have htri4 := abs_sub_le (authM5Adv .g3_6_send S P A.1) (authM5Adv .g3_7_send S P A.1)
    (authM5Adv .g5 S P A.1)
  have htri5 := abs_sub_le (authM5Adv .g3_7_send S P A.1) (authM5Adv .g3_8_send S P A.1)
    (authM5Adv .g5 S P A.1)
  have htri6 := abs_sub_le (authM5Adv .g3_8_send S P A.1) (authM5Adv .g4_fn S P A.1)
    (authM5Adv .g5 S P A.1)
  have hAbs0 : |Auth1KeyAdvantageReal S P A.1 - authM5Adv .g5 S P A.1| =
      Auth1KeyAdvantageReal S P A.1 := by
    rw [hG5, sub_zero, abs_of_nonneg hNonneg]
  have hGdhSendNT := GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 (R.gdhSend b A)
  have hGdhRecvNT := GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 (R.gdhRecv b A)
  have hCkSendNT := PrfChainKey_ne_top P (R.ckSend b A)
  have hCkRecvNT := PrfChainKey_ne_top P (R.ckRecv b A)
  have hMkSendNT := PrfMsgKeys_ne_top P (R.mkSend b A)
  have hMkRecvNT := PrfMsgKeys_ne_top P (R.mkRecv b A)
  have hGdhMaxNT : max (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSend b A))
      (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A)) ≠ ⊤ := by
    simp [hGdhSendNT, hGdhRecvNT]
  have hCkMaxNT : max (PrfChainKey P (R.ckSend b A)) (PrfChainKey P (R.ckRecv b A)) ≠ ⊤ := by
    simp [hCkSendNT, hCkRecvNT]
  have hMkMaxNT : max (PrfMsgKeys P (R.mkSend b A)) (PrfMsgKeys P (R.mkRecv b A)) ≠ ⊤ := by
    simp [hMkSendNT, hMkRecvNT]
  set epsGdhMax : ℝ :=
    (max (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSend b A))
         (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A))).toReal
  set epsCkMax : ℝ :=
    (max (PrfChainKey P (R.ckSend b A)) (PrfChainKey P (R.ckRecv b A))).toReal
  set epsMkMax : ℝ :=
    (max (PrfMsgKeys P (R.mkSend b A)) (PrfMsgKeys P (R.mkRecv b A))).toReal
  have hGdhSendLe : GapDhWithSignReal P P.isValidDhTriple P.pow8 (R.gdhSend b A) ≤ epsGdhMax :=
    ENNReal.toReal_mono hGdhMaxNT (le_max_left _ _)
  have hGdhRecvLe : GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
      epsGdhMax :=
    ENNReal.toReal_mono hGdhMaxNT ((hGdhRecv P b A).trans (le_max_right _ _))
  have hGdhMaxNN : 0 ≤ epsGdhMax := ENNReal.toReal_nonneg
  have tGdhSend : 2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (R.gdhSend b A) ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) * epsGdhMax :=
    mul_le_mul_of_nonneg_left hGdhSendLe (by positivity)
  have tGdhRecv : 2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) * epsGdhMax) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGdhRecvLe (by positivity)) (by norm_num)
  have tGdhSlack : 0 ≤ 2 * ((S.N_id : ℝ) * (S.N_send_tot : ℝ) +
      (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax := by positivity
  have tShCr : (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (R.shcr b A) :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (KemShCr_ne_top _ _) (hShCr P b A))
      (by positivity)
  have tCkSend : 2 * (S.N_send_tot : ℝ) * (PrfChainKey P (prfCkSendReductionAuth1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * epsCkMax :=
    mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hCkMaxNT ((hCkSend P b A).trans (le_max_left _ _))) (by positivity)
  have tCkRecv : 2 * ((S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal) ≤
      2 * ((S.N_recv_tot : ℝ) * epsCkMax) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hCkMaxNT ((hCkRecv P b A).trans (le_max_right _ _)))
        (by positivity)) (by norm_num)
  have tMkSend : 2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * epsMkMax :=
    mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hMkMaxNT ((hMkSend P b A).trans (le_max_left _ _))) (by positivity)
  have tMkRecv : 2 * ((S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal) ≤
      2 * ((S.N_recv_tot : ℝ) * epsMkMax) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hMkMaxNT ((hMkRecv P b A).trans (le_max_right _ _)))
        (by positivity)) (by norm_num)
  have tCpa : 2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (R.cpa b A)).toReal :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (AeadIndCpa_ne_top _ _) (hCpa P b A))
      (by positivity)
  have tInt : 2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal) ≤
      2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (R.int b A)).toReal) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (PrfHmac_ne_top _ _) (hInt P b A))
        (by positivity)) (by norm_num)
  have hSendColl : (0 : ℝ) ≤ ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 := by
    positivity
  have hCollSplit : ((S.N_dh * (S.N_dh - 1) + S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) /
      (2 : ℝ) ^ 251 = ((S.N_dh * (S.N_dh - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 := by
    push_cast; ring
  have hSessReal : (S.N_sess_tot : ℝ) = (S.N_send_tot : ℝ) + (S.N_recv_tot : ℝ) := by
    change ((S.N_send_tot + S.N_recv_tot : ℕ) : ℝ) = _; push_cast; rfl
  have hRootRoMerge :
      2 * (S.N_send_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) =
      rootKdfRoTermReal S b.q_roRoot := by
    unfold rootKdfRoTermReal; rw [hSessReal]; ring
  have hReal : (Auth1KeyAdvantage S P A.1).toReal ≤
      pqxdhAuthAdvantageBoundδReal S b.q_roRoot (min δ 1).toReal
        (GapSigEufCma P P.isValidDhTriple (R.sig b A)).toReal
        (KemShCr P (R.shcr b A)).toReal
        epsGdhMax
        epsCkMax
        epsMkMax
        (AeadIndCpa P (R.cpa b A)).toReal
        (PrfHmac P (R.int b A)).toReal := by
    clear hSig hH3 hGdhRecv hShCr hCkSend hCkRecv hMkSend hMkRecv hCpa hInt
    simp only [Auth1KeyAdvantageReal, GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal] at *
    unfold pqxdhAuthAdvantageBoundδReal pqxdhAuthBoundReal pqxdhKeyIndBoundReal
    rw [hCollSplit, ← hRootRoMerge]
    have hCkMerge : 2 * (S.N_sess_tot : ℝ) * epsCkMax =
        2 * (S.N_send_tot : ℝ) * epsCkMax + 2 * ((S.N_recv_tot : ℝ) * epsCkMax) := by
      rw [hSessReal]; ring
    have hMkMerge : 2 * (S.N_sess_tot : ℝ) * epsMkMax =
        2 * (S.N_send_tot : ℝ) * epsMkMax + 2 * ((S.N_recv_tot : ℝ) * epsMkMax) := by
      rw [hSessReal]; ring
    have hGdhMerge :
        2 * ((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
          (S.N_id : ℝ) * (S.N_send_tot : ℝ) +
          (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax =
        2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) * epsGdhMax +
        2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) * epsGdhMax) +
        2 * ((S.N_id : ℝ) * (S.N_send_tot : ℝ) +
          (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax := by ring
    rw [hCkMerge, hMkMerge, hGdhMerge]
    set_option exponentiation.threshold 512 in
    linarith
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (Auth1KeyAdvantage_ne_top S P A.1),
    ofReal_pqxdhAuthAdvantageBoundδReal S b.q_roRoot hd
      (GapSigEufCma_ne_top P P.isValidDhTriple (R.sig b A))
      (KemShCr_ne_top P (R.shcr b A))
      hGdhMaxNT hCkMaxNT hMkMaxNT
      (AeadIndCpa_ne_top P (R.cpa b A))
      (PrfHmac_ne_top P (R.int b A))] at hOfReal
  exact hOfReal.trans (pqxdhAuthAdvantageBoundδ_mono_δ (min_le_left δ 1))

/-- One-key `Auth` reduction bound conditional on the signature hop `hSig` and the Case-C (`DH3`)
Gap-DH bad-event bound `hAny`. -/
theorem pqxdh_auth1Key_bound_of_sig_h3 (S : Setup) (R : Auth1KeyReductionFamily S)
    (hSig : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.1].boolBias).toReal -
         (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1].boolBias).toReal|
          ≤ (S.N_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (R.sig b A))
    (hAny : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤
        (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) *
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A))
    (hGdhSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSend b A))
    (hGdhRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A))
    (hShCr : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      KemShCr P (shcrReductionAuth1Key S b A) ≤ KemShCr P (R.shcr b A))
    (hCkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤ PrfChainKey P (R.ckSend b A))
    (hCkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤ PrfChainKey P (R.ckRecv b A))
    (hMkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.mkSend b A))
    (hMkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.mkRecv b A))
    (hCpa : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤ AeadIndCpa P (R.cpa b A))
    (hInt : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfHmac P (prfHmacReductionAuthM5 S b A) ≤ PrfHmac P (R.int b A)) :
    PqxdhAuth1KeyReductionBoundδ S R := by
  refine pqxdh_auth1Key_bound_of_hops S R hSig ?_ hGdhRecv hShCr hCkSend hCkRecv hMkSend hMkRecv hCpa hInt
  intro P hP δ hδ b A
  have h := auth_hop_G3_G3_5_leδ1Key_of_bound S P hP δ hδ b A _ (hAny P hP b A)
  have hc : (0 : ℝ) ≤ 2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) := by positivity
  have hG : GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (R.gdhSend b A) :=
    ENNReal.toReal_mono (GapDhWithSign_ne_top _ _ _ _) (hGdhSend P b A)
  have := mul_le_mul_of_nonneg_left hG hc
  linarith

/-- One-key `Auth` reduction bound for an evaluated costed family `R.eval`. -/
theorem pqxdh_auth1Key_bound_of_sig_h3_costed (S : Setup) (R : Auth1KeyCostedReductionFamily S)
    (hSig : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.1].boolBias).toReal -
         (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1].boolBias).toReal|
          ≤ (S.N_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (R.eval.sig b A))
    (hAny : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
        (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤
        (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) *
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A))
    (hGdhSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 (R.eval.gdhSend b A))
    (hGdhRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 (R.eval.gdhRecv b A))
    (hShCr : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      KemShCr P (shcrReductionAuth1Key S b A) ≤ KemShCr P (R.eval.shcr b A))
    (hCkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤ PrfChainKey P (R.eval.ckSend b A))
    (hCkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤ PrfChainKey P (R.eval.ckRecv b A))
    (hMkSend : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.eval.mkSend b A))
    (hMkRecv : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.eval.mkRecv b A))
    (hCpa : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤ AeadIndCpa P (R.eval.cpa b A))
    (hInt : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      PrfHmac P (prfHmacReductionAuthM5 S b A) ≤ PrfHmac P (R.eval.int b A)) :
    PqxdhAuth1KeyReductionBoundδ S R.eval :=
  pqxdh_auth1Key_bound_of_sig_h3 S R.eval hSig hAny hGdhSend hGdhRecv hShCr
    hCkSend hCkRecv hMkSend hMkRecv hCpa hInt

end Proofs.SignalPqxdh.Security.PqxdhDelta
