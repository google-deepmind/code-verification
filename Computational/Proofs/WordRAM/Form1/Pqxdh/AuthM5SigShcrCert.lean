/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# Closed Audit-M5 Word-RAM Certificates for `Auth.sig` and `Auth.shcr` (`AuthM5SigShcrCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Both `a1s2KindProg` (`sig`) and `shcrAuth1KeyKindProg` (`shcr`) are bit-for-bit unchanged under
Audit Finding M5 (`Auth1KeyKindProgs.lean`). This module closes **2 / 10** Audit-M5 Word-RAM
arms immediately in Stage 3A:
- `authM5SigCert_closed (S : Setup) : AuthM5SigCert S`
- `authM5ShcrCert_closed (S : Setup) : AuthM5ShcrCert S`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1 TightCert2)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (auth_shcr_rawStats auth_sig_rawStats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5ShcrCert AuthM5SigCert
  authM5_res1_of_raw authM5_res2_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close (au_tsig_dom au_tsig_kernel
  authSigCHT_proved authSigQCT_proved)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (au_sig_fuels_okT
  authSigAdv_eq_of_canonKernelSimT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (canonAuthHeadlineRedsT
  canonAuthHeadlineRedsT_of_ge64 canonAuthHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (auBg1 authAns_shcr_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves (close_authShcrCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
  (auShcr_shcr_kernel_closed_of_eq close_authShcrQC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrStrongPhasesQ
  AuShcrWidthHyps auShcrInvD auShcrInvP auShcrInv₁ auShcrInv₂ auShcrReachD auShcrReachP
  auShcrReach₁ auShcrReach₂ auShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes (auShcr_cd
  auShcr_done auShcr_init auShcr_reachCD auShcr_reachInit auShcr_tCD auShcr_tDone auShcr_tInit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost (auShcr_post
  auShcr_pre_closed auShcr_reachPost auShcr_reachPre auShcr_tPost auShcr_tPre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin (auShcr_postFin
  auShcr_reachRes auShcr_res auShcr_tPostFin auShcr_tRes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (au_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthShcrCH AuthShcrQC
  canonAuthHeadlineFuels canonAuthHeadlineReds_of_ge64 canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (auBg1_le_auPTagCapG authAnsCap
  spqrOutBounded2_2pow17_of_linear)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

private def auShcrStrongPhasesQ_at {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) :
    AuShcrStrongPhasesQ S b h.hw64 n nQ where
  Inv₁ := auShcrInv₁ S b (auShcr_hw0 h.hw64) n
  Reach₁ := auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ
  InvD := auShcrInvD S b (auShcr_hw0 h.hw64) n
  ReachD := auShcrReachD S b (auShcr_hw0 h.hw64) n nQ
  InvP := auShcrInvP S b (auShcr_hw0 h.hw64) n
  ReachP := auShcrReachP S b (auShcr_hw0 h.hw64) n nQ
  Inv₂ := auShcrInv₂ S b (auShcr_hw0 h.hw64) n
  Reach₂ := auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ
  init := auShcr_init h hnQ hnQ_n
  reachInit := auShcr_reachInit h hnQ hnQ_n
  cd := auShcr_cd h hnQ hnQ_n
  reachCD := auShcr_reachCD h hnQ hnQ_n
  done := auShcr_done h hnQ hnQ_n
  pre := auShcr_pre_closed h hnQ hnQ_n
  reachPre := fun k rem s t kk hk hr hq hR v hv => by
    have hv' := auShcr_reachPre h hnQ hnQ_n k rem s t kk hk hr hq hR v hv
    rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩ <;> exact hv'
  res := auShcr_res h hnQ hnQ_n
  reachRes := auShcr_reachRes h hnQ hnQ_n
  postFin := auShcr_postFin h hnQ hnQ_n
  post := auShcr_post h hnQ hnQ_n
  reachPost := auShcr_reachPost h hnQ hnQ_n

private theorem authShcrCH_local (S : Setup) : AuthShcrCH S :=
  close_authShcrCH fun {_ _ _} h {_} hnQ hnQ_n =>
    ⟨auShcrStrongPhasesQ_at h hnQ hnQ_n,
      ⟨auShcr_tInit h hnQ hnQ_n, auShcr_tCD h hnQ hnQ_n, auShcr_tDone h hnQ hnQ_n,
       auShcr_tPre h hnQ hnQ_n, auShcr_tRes h hnQ hnQ_n, auShcr_tPostFin h hnQ hnQ_n,
       auShcr_tPost h hnQ hnQ_n⟩⟩

private theorem authShcrQC_local (S : Setup) : AuthShcrQC S :=
  close_authShcrQC (fun {_ _ _ _} h {_} hnQ hnQ_n => auShcrStrongPhasesQ_at h hnQ hnQ_n) S

/-- **Closed Audit-M5 Arm 1 (`sig`)**: `a1s2KindProg` Word-RAM certificate (`0` open hypotheses). -/
def authM5SigCert_closed (S : Setup) : AuthM5SigCert S where
  red b w n := (canonAuthHeadlineRedsT S b w n).sig
  tight b w n hs := by
    rw [canonAuthHeadlineRedsT_of_ge64 S b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_sig_fuels_okT S b hs (canonAuthSplitNums S b) (canonAuthSplitOK S b).sig
    have hCH := (authSigCHT_proved S).ok b w n hs
    have hQC := (authSigQCT_proved S).ok b w n hs
    rw [canonAuthHeadlineRedsT_of_ge64 S b hs.1.1 n] at hCH hQC ⊢
    exact authM5_res1_of_raw (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
  adv_eq b w n hs A hFit P hP hSpqr :=
    authSigAdv_eq_of_canonKernelSimT hs.1 (au_tsig_kernel S b hs A hFit)
      (au_tsig_dom S b hs A hFit) hP hSpqr

/-- **Closed Audit-M5 Arm 2 (`shcr`)**: `shcrAuth1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5ShcrCert_closed (S : Setup) : AuthM5ShcrCert S where
  red b w n := (canonAuthHeadlineRedsT S b w n).shcr
  tight b w n hs := by
    rw [canonAuthHeadlineRedsT_of_ge64 S b hs.1.1 n]
    exact TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23)
      (auth_shcr_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_shcr_fuels_ok S b hs (canonAuthSplitNums S b)
      (canonAuthSplitOK S b).shcr
    have hCH := (authShcrCH_local S).ok b w n hs
    have hQC := (authShcrQC_local S).ok b w n hs
    rw [canonAuthHeadlineRedsT_shcr_eq S b hs.1.1 n, canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at hCH hQC
    exact authM5_res2_of_raw (auth_shcr_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, h4, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have hw0 : 0 < w := by have := hs.1.1; omega
    have hPrim : ∀ g x y,
        (@BitCodec.encode _ ((_root_.SignalPqxdh.Costed.pqAuthPrimIface.cod g).wordCodec 1) y).length ≤
          auBg1 authAnsCap g →
        nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) g x y :=
      fun g _ y hy => le_trans
        (pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (auBg1_le_auPTagCapG authAnsCap g)
    exact authAns_shcr_adv_eq hw0 (by decide) (by decide) (by decide) (by decide) hPrim hP
      (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
      (fun pk sk hkp => auShcr_shcr_kernel_closed_of_eq
        (fun {_ _ _ _} h {_} hnQ hnQ_n => auShcrStrongPhasesQ_at h hnQ hnQ_n)
        hs hw0 A hFit (canonAuthHeadlineRedsT_shcr_eq S b hs.1.1 n) pk sk hkp P hP)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert
