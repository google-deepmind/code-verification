/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness

/-!
# Tightened Unconditional PQXDH Lemma 1 Standalone Headlines (`D_ki = 2 ^ 27`, `D_auth = 2 ^ 30`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Does **not** modify any specification or theorem file under `Computational/Specifications/` or
`Computational/Theorems/`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightHeadline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec)
open _root_.SignalPqxdh (QueryBudget Setup primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδAt PqxdhAuth1KeyAbstractδAt
  PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδAt pqxdhKeyIndInSecBoundδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1 TightCert2 auth_ck_link_tight
  auth_cpa_link_tight auth_int_link_tight auth_mk_link_tight gdh_link_tight mkAuthCtx mkKeyIndCtx
  shcr_link_tight sig_link_tight)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (auth_ck_rawStats auth_cpa_rawStats
  auth_gdh_rawStats auth_int_rawStats auth_msgk_rawStats auth_shcr_rawStats auth_sig_rawStats)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_gdh_rawStats
  keyInd_shcr_rawStats keyInd_sig_rawStats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (allGameQueriesFit_of_extGameAdvRAM
  le_inSecAeadCpa le_inSecGapDh le_inSecGapSig le_inSecKemShCr le_inSecPrfCk le_inSecPrfHmac
  le_inSecPrfMsgKeys pqxdhAuthAdvantageBoundδ_mono pqxdhKeyIndAdvantageBoundActiveδ_mono
  spqrOutBoundedLinear_of_abstract unboundedAuthSide_of_abstract unboundedSide_of_abstract)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind (auth1KeyKind_boundδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (authAdvLinkSpqr_of_canonKernelSimT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (authCanonExecHypsT_of_leaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
  (keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndCanonExecHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (clampBoundedAdvKeyIndT
  clampKeyIndFamilyT clampKeyIndFamilyT_securityδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le
  natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (clampBudget clampBudget_idem
  gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget
  keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqxdhRAMTimeSplit_clampBudget_ki
  res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_authNIO
  two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed (AuCpaKernelSimClosed
  authChainHonestHypsT_of_cpaCH authQueryCapHypsT_of_cpaKernel authSimHoleHypsT_of_cpaKernel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip (authCpaCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose (auCpa_kernel_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (KeyIndAdvLinkSpqr
  Res1ForAbstract Res2ForAbstract)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (link2ExecSound)

private theorem res1_unclamp_ki {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool} {caps : Fin numClasses → ℕ}
    {wire : TransducerWireSpec G W T In Unit Bool Out} {R : OracleRAMTransducer}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res1ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) ansW honestIn honestW ps caps wire R (advOK (clampBudget b))) :
    Res1ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ansW honestIn honestW ps caps
      wire R (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR,
    fun x hHx hx oa hB hOK => hQC x hHx hx oa hB (hAdv oa hOK)⟩

private theorem res2_unclamp_ki {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res2ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) honestIn₁ honestIn₂ q_prim wire R chOK (advOK (clampBudget b))) :
    Res2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) honestIn₁ honestIn₂ q_prim wire R
      chOK (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => hQC x₁ x₂ hx₁ hx₂ oa hB (hAdv oa hOK)⟩

/-- **Tightened unconditional Lemma 1a (`PqxdhKeyIndAbstractδAt (2 ^ 27) S`, 16 MiB — 256× below
`keyIndAdviceBudget = 2 ^ 35`, zero open hypotheses).** -/
theorem pqxdhKeyIndAbstractδAt_27_closed (S : Setup) :
    PqxdhKeyIndAbstractδAt (2 ^ 27) S := by
  let H := (keyIndCanonExecHypsT_closed S).toPhaseHyps
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA
  have hUnb := unboundedSide_of_abstract hS hw hn hnMax hOK
  have hUnb' := unboundedSide_clampBudget hUnb
  have hb := keyIndBudgetClamped_clampBudget b
  have hFit := allGameQueriesFit_of_extGameAdvRAM hA
  have ctx := mkKeyIndCtx hP hSpqr hw hn hnMax hOK hDA A hA
  have hRawSig := keyInd_sig_rawStats hUnb' (H.fuels (clampBudget b) w n)
  have hRawGdh := keyInd_gdh_rawStats hUnb' (H.fuels (clampBudget b) w n)
  have hRawShcr := keyInd_shcr_rawStats hUnb' (H.fuels (clampBudget b) w n)
  have hSigOK := (res1_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.sig_phase (clampBudget b) w n hUnb' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawSig.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok_sig _
  have hGdhOK := (res1_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.gdh_phase (clampBudget b) w n hUnb' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawGdh.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok_gdh _
  have hShcrOK := (res2_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.shcr_phase (clampBudget b) w n hUnb' hb; rw [clampBudget_idem b] at hArm
    exact res2ForAbstract_of_canonArm2 le_rfl (by rw [hRawShcr.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok
  obtain ⟨_, hSigB, hSigR, hSigLe⟩ := sig_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc := 21) hRawSig natFieldBits_two_pow_20_le) hSigOK
  obtain ⟨_, hGdhB, hGdhR, hGdhLe⟩ := gdh_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc := 21) hRawGdh natFieldBits_two_pow_20_le) hGdhOK
  obtain ⟨_, hShcrB, hShcrR, hShcrLe⟩ := shcr_link_tight (link2ExecSound S) ctx
    (TightCert2.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc1 := 20) (K_pc2 := 20) hRawShcr natFieldBits_two_pow_20_le) hShcrOK
  have hL := keyIndAdvLinkSpqr_of_canonKernelSimHT hUnb'.1
    (H.kernel_sim (clampBudget b) w n hUnb' hb (clampBoundedAdvKeyIndT A) hFit)
    P hP (spqrOutBoundedLinear_of_abstract hSpqr)
  dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hL
  rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  have hBound := clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S) P hP δ hδ b A
  dsimp only [clampKeyIndFamilyT] at hBound; rw [← hL1, ← hL2, ← hL3] at hBound
  refine hBound.trans ?_; unfold pqxdhKeyIndInSecBoundδ
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (hGdhLe.trans (le_inSecGapDh hGdhB hGdhR))

/-- **Tightened unconditional Lemma 1b (`PqxdhAuth1KeyAbstractδAt (2 ^ 30) S`, 128 MiB — 256× below
`authAdviceBudget = 2 ^ 38`, zero open hypotheses).** -/
theorem pqxdhAuth1KeyAbstractδAt_30_closed (S : Setup) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 30) S := by
  let hCpaKern : AuCpaKernelSimClosed S := fun b _ _ hs A hFit => auCpa_kernel_closed S b hs A hFit
  let H := (authCanonExecHypsT_of_leaves (authChainHonestHypsT_of_cpaCH S (authCpaCH S))
    (authQueryCapHypsT_of_cpaKernel S hCpaKern)
    (authSimHoleHypsT_of_cpaKernel S hCpaKern)).toPhaseHyps
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA _T_H _D_H
  have hUnb := unboundedAuthSide_of_abstract hS hw hn hnMax hOK
  have hFit := allGameQueriesFit_of_extGameAdvRAM hA
  have ctx := mkAuthCtx hP hSpqr hw hn hnMax hOK hDA A hA
  have hRawSig := auth_sig_rawStats hUnb (H.fuels b w n)
  have hRawGdh := auth_gdh_rawStats hUnb (H.fuels b w n)
  have hRawCk := auth_ck_rawStats hUnb (H.fuels b w n)
  have hRawMk := auth_msgk_rawStats hUnb (H.fuels b w n)
  have hRawInt := auth_int_rawStats hUnb (H.fuels b w n)
  have hRawShcr := auth_shcr_rawStats hUnb (H.fuels b w n)
  have hRawCpa := auth_cpa_rawStats hUnb (H.fuels b w n)
  obtain ⟨_, hSigB, hSigR, hSigLe⟩ := sig_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23) hRawSig natFieldBits_two_pow_22_le)
    ((res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawSig.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.sig_phase b w n hUnb)).ok_sig _)
  obtain ⟨_, hGdhB, hGdhR, hGdhLe⟩ := gdh_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23) hRawGdh natFieldBits_two_pow_22_le)
    ((res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawGdh.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.gdh_phase b w n hUnb)).ok_gdh _)
  obtain ⟨_, hCkB, hCkR, hCkLe⟩ := auth_ck_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23) hRawCk natFieldBits_two_pow_22_le)
    ((res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawCk.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.ck_phase b w n hUnb)).ok_ck _)
  obtain ⟨_, hMkB, hMkR, hMkLe⟩ := auth_mk_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23) hRawMk natFieldBits_two_pow_22_le)
    ((res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawMk.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.mk_phase b w n hUnb)).ok_mk _)
  obtain ⟨_, hHmB, hHmR, hHmLe⟩ := auth_int_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23) hRawInt natFieldBits_two_pow_22_le)
    ((res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawInt.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.int_phase b w n hUnb)).ok_int _)
  obtain ⟨_, hShcrB, hShcrR, hShcrLe⟩ := shcr_link_tight (link2ExecSound S) ctx
    (TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23) hRawShcr natFieldBits_two_pow_22_le)
    (res2ForAbstract_of_canonArm2 le_rfl (by rw [hRawShcr.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.shcr_phase b w n hUnb)).ok
  obtain ⟨_, hCpaB, hCpaR, hCpaLe⟩ := auth_cpa_link_tight (link2ExecSound S) hn ctx
    (TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23) hRawCpa natFieldBits_two_pow_22_le)
    (res2ForAbstract_of_canonArm2 le_rfl (by rw [hRawCpa.r_eq]; decide) (two_pow_18_le_authNIO n) le_rfl le_rfl (H.cpa_phase b w n hUnb)).ok
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ :=
    authAdvLinkSpqr_of_canonKernelSimT hUnb.1 hFit (H.kernel_sim b w n hUnb A hFit)
      P hP (spqrOutBoundedLinear_of_abstract hSpqr)
  have hBound := (auth1KeyKind_boundδ S P hP δ hδ b A).trans_eq
    (by rw [← hL1, ← hL2, ← hL3, ← hL4, ← hL5, ← hL6, ← hL7])
  refine hBound.trans ?_
  exact pqxdhAuthAdvantageBoundδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR)) (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (hGdhLe.trans (le_inSecGapDh hGdhB hGdhR)) (hCkLe.trans (le_inSecPrfCk hCkB hCkR))
    (hMkLe.trans (le_inSecPrfMsgKeys hMkB hMkR)) (hCpaLe.trans (le_inSecAeadCpa hCpaB hCpaR))
    (hHmLe.trans (le_inSecPrfHmac hHmB hHmR))

/-- **Tightened unconditional combined Lemma 1 (`PqxdhAbstractδAt (2 ^ 27) (2 ^ 30) S`,
16 MiB `KeyInd` + 128 MiB `Auth`, zero open hypotheses).** -/
theorem pqxdhAbstractδAt_27_30_closed (S : Setup) :
    PqxdhAbstractδAt (2 ^ 27) (2 ^ 30) S :=
  ⟨pqxdhKeyIndAbstractδAt_27_closed S, pqxdhAuth1KeyAbstractδAt_30_closed S⟩

/-- **Tightened unconditional top-level PQXDH correctness + Word-RAM security Lemma 1
(`PqxdhCorrectAndSecureAbstractδAt (2 ^ 27) (2 ^ 30)`, 16 MiB `KeyInd` + 128 MiB `Auth`,
zero open hypotheses).** -/
theorem pqxdhCorrectAndSecureAbstractδAt_27_30_closed :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 27) (2 ^ 30) :=
  fun P S => ⟨wellFormedδ_pqxdhCorrect P, pqxdhAbstractδAt_27_30_closed S⟩

end Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
