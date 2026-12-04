/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigSimRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthTQueryCaps

/-!
# Closed Canonical `Auth` Word-RAM Headline Assembly (`CanonAuHeadlineClosed`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Combines all closed PQXDH `Auth` arm producers on the scoped T-arm headline family
`canonAuthHeadlineRedsT`:
1. **`Auth.sig` (`#4`, `#14`):** `AuthSigSimRes` (`au_tsig_kernel`, `au_tsig_dom`,
   `authSigCHT_proved`, `authSigQCT_proved`);
2. **`Auth.gdh` (`#5`, `#16`):** `AuthGdhClosed` + `AuthGdhXStepNK1Asm` (`auTGdh_kernel_closed`,
   `auTGdh_dom_sigDdhDomShort_closed`, `authGdhCHT_closed`, `authGdhQCT_closed`);
3. **`Auth.shcr` (`#6`, `#15`):** `PqCanonAuthShcrSim` + `PqCanonAuthShcrLeaves` +
   `PqCanonAuthShcrStrong{InitCdRes,PrePost,ResPostFin}` (`auShcr_shcr_kernel_closed_of_eq`,
   `close_authShcrCH`, `close_authShcrQC`);
4. **`Auth.ck` (`#7`, `#17`):** `AuthCkRes` + `AuthCkSim` (`auCk_kernel`, `auCk_dom`,
   `au_ck_chainHonest`, `au_ck_queryCap`);
5. **`Auth.msgk` (`#8`, `#18`):** `PqCanonAuthMkSim` (`auMk_kernel`, `auMk_dom`, `authMkCH`,
   `authMkQC`);
6. **`Auth.int` (`#10`, `#20`):** `PqCanonAuthIntClosed` (`auInt_kernel_closed`,
   `auInt_dom_hmDomShort_closed`, `authIntCH_closed`, `authIntQC_closed`);
7. **`Auth.{sig, gdh, cpa}` `queryCaps` (`#4`, `#5`, `#9`):** `PqCanonAuthTQueryCaps`
   (`authQueryCapHypsT_of_simHoles`, discharging `AuthCpaQC S` directly from `AuthSimHoleHypsT S`
   with zero extra hypotheses).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed

open _root_.MainSecurity (AllGameQueriesFit RAMWidthOK ramWireMax)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire intWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt authAdviceBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfHmac1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkRes (au_ck_chainHonest au_ck_queryCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim (auCk_dom auCk_kernel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm
  (auTGdh_dom_sigDdhDomShort_closed auTGdh_kernel_closed authGdhCHT_closed authGdhQCT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigSimRes (au_tsig_dom au_tsig_kernel
  authSigCHT_proved authSigQCT_proved)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthChainHonestHypsT AuthGdhCHT
  AuthGdhQCT AuthQueryCapHypsT AuthSigCHT AuthSigQCT AuthSimHoleHypsT canonAuthHeadlineRedsT
  canonAuthHeadlineRedsT_ck_eq canonAuthHeadlineRedsT_int_eq canonAuthHeadlineRedsT_msgk_eq
  canonAuthHeadlineRedsT_shcr_eq form1Auth1KeyForAbstract_38_of_leavesT
  form1Auth1KeyForAbstract_of_leavesT pqxdhAbstractδAt_35_38_of_leavesTT
  pqxdhAbstractδ_of_leavesTT pqxdhAuth1KeyAbstractδAt_38_of_leavesT
  pqxdhAuth1KeyAbstractδ_of_leavesT pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesTT
  pqxdhCorrectAndSecureAbstractδ_of_leavesTT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 canonPrfHmacR
  pqAuthPrimWireSecW pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndChainHonestHypsT_closed
  keyIndQueryCapHypsT_closed keyIndSimHoleHypsT_closed pqxdhKeyIndAbstractδAt_35_closed
  pqxdhKeyIndAbstractδ_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  KeyIndQueryCapHypsT KeyIndSimHoleHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed (auInt_dom_hmDomShort_closed
  auInt_kernel_closed authIntCH_closed authIntQC_closed
  pqCanonAuthInt_closed_witness_regimeA_w64_n20 pqCanonAuthInt_closed_witness_regimeB_w192_n130
  realQueryAuthAdv realQueryAuthAdv_bounded realQueryAuthAdv_fit_witness)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (pqCanonWitnessBudgetA_q24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthMkSim (auMk_dom auMk_kernel authMkCH
  authMkQC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrStrongPhasesQ
  AuShcrWidthHyps auShcr_hw0 auShcrInv₁ auShcrReach₁ auShcrInvD auShcrReachD auShcrInvP
  auShcrReachP auShcrInv₂ auShcrReach₂)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves (AuShcrTouchedQ close_authShcrCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim (auShcr_shcr_kernel_closed_of_eq
  close_authShcrQC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes (auShcr_init
  auShcr_reachInit auShcr_cd auShcr_reachCD auShcr_done auShcr_tInit auShcr_tCD auShcr_tDone)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongResPostFin (auShcr_res
  auShcr_reachRes auShcr_postFin auShcr_tRes auShcr_tPostFin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost (auShcr_post
  auShcr_pre_closed auShcr_reachPost auShcr_reachPre auShcr_tPost auShcr_tPre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthTQueryCaps (authQueryCapHypsT_of_simHoles)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthCkCH AuthCkQC AuthCpaCH
  AuthIntCH AuthIntQC AuthMkCH AuthMkQC AuthShcrCH AuthShcrQC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonWitnessBudgetB
  pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1Auth1KeyForAbstract
  UnboundedAuthSide authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfHmacAnsBridge)

/-! ## §1. Closed Per-Arm `CH` & `QC` Re-Exports Across All 6 Non-CPA `Auth` Arms -/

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

private theorem authShcrCH_closed (S : Setup) : AuthShcrCH S :=
  close_authShcrCH fun {_ _ _} h {_} hnQ hnQ_n =>
    ⟨auShcrStrongPhasesQ_at h hnQ hnQ_n,
      ⟨auShcr_tInit h hnQ hnQ_n, auShcr_tCD h hnQ hnQ_n, auShcr_tDone h hnQ hnQ_n,
       auShcr_tPre h hnQ hnQ_n, auShcr_tRes h hnQ hnQ_n, auShcr_tPostFin h hnQ hnQ_n,
       auShcr_tPost h hnQ hnQ_n⟩⟩

private theorem authShcrQC_closed (S : Setup) : AuthShcrQC S :=
  close_authShcrQC (fun {_ _ _ _} h {_} hnQ hnQ_n => auShcrStrongPhasesQ_at h hnQ hnQ_n) S

theorem authSigCHT_closed (S : Setup) : AuthSigCHT S := authSigCHT_proved S
theorem authSigQCT_closed (S : Setup) : AuthSigQCT S := authSigQCT_proved S
theorem authGdhCHT_closed' (S : Setup) : AuthGdhCHT S := authGdhCHT_closed S
theorem authGdhQCT_closed' (S : Setup) : AuthGdhQCT S := authGdhQCT_closed S
theorem authShcrCH_closed' (S : Setup) : AuthShcrCH S := authShcrCH_closed S
theorem authShcrQC_closed' (S : Setup) : AuthShcrQC S := authShcrQC_closed S
theorem authCkCH_closed (S : Setup) : AuthCkCH S := au_ck_chainHonest S
theorem authCkQC_closed (S : Setup) : AuthCkQC S := au_ck_queryCap S
theorem authMkCH_closed (S : Setup) : AuthMkCH S := authMkCH S
theorem authMkQC_closed (S : Setup) : AuthMkQC S := authMkQC S
theorem authIntCH_closed' (S : Setup) : AuthIntCH S := authIntCH_closed S
theorem authIntQC_closed' (S : Setup) : AuthIntQC S := authIntQC_closed S

/-- **Closes 6 / 7 `AuthChainHonestHypsT S` arms unconditionally**, leaving only `#9`
`AuthCpaCH S`. -/
theorem authChainHonestHypsT_of_cpaCH (S : Setup) (hCpa : AuthCpaCH S) :
    AuthChainHonestHypsT S where
  sig := authSigCHT_proved S
  gdh := authGdhCHT_closed S
  shcr := authShcrCH_closed S
  ck := au_ck_chainHonest S
  msgk := authMkCH S
  cpa := hCpa
  int := authIntCH_closed S

/-! ## §2. `AuthSimHoleHypsT` & `AuthQueryCapHypsT` Closers (6 / 7 Sim Arms Closed + `AuthCpaQC` Free) -/

/-- Exact `#19` `AuthCanonKernelSimGT.cpa_kernel` obligation at `canonAuthHeadlineRedsT`
(matching `PqCanonAuthCpaSimClose.auCpa_kernel_closed` verbatim). -/
@[expose] def AuCpaKernelSimClosed (S : Setup) : Prop :=
  ∀ (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (canonAuthHeadlineRedsT S b w n).cpa w b.q_total A.1.run ()

/-- **`AuthSimHoleHypsT S` from `#19` `AuCpaKernelSimClosed S` alone**: all 6 other simulation arms
(`sig`, `shcr`, `gdh`, `ck`, `msgk`, `int`) and all `CanonDom1` fields are closed unconditionally. -/
theorem authSimHoleHypsT_of_cpaKernel (S : Setup) (hCpaSim : AuCpaKernelSimClosed S) :
    AuthSimHoleHypsT S where
  kernel_sim b w n hs A hFit :=
    { sig_kernel := fun pk hpk => au_tsig_kernel S b hs A hFit pk hpk
      sig_dom := fun pk hpk => au_tsig_dom S b hs A hFit pk hpk
      shcr_kernel := auShcr_shcr_kernel_closed_of_eq
        (fun {_ _ _ _} h {_} hnQ hnQ_n => auShcrStrongPhasesQ_at h hnQ hnQ_n)
        hs (by have := hs.1.1; omega) A hFit (canonAuthHeadlineRedsT_shcr_eq S b hs.1.1 n)
      gdh_kernel := fun U V hUV => auTGdh_kernel_closed S b hs A hFit U V hUV
      gdh_dom := fun U V hUV => auTGdh_dom_sigDdhDomShort_closed S b hs A hFit U V hUV
      ck_kernel := fun a c hac => by
        rw [canonAuthHeadlineRedsT_ck_eq S b hs.1.1 n]
        exact auCk_kernel S b hs A hFit a c hac
      ck_dom := fun a c hac => auCk_dom S b hs A hFit a c hac
      mk_kernel := by
        rw [canonAuthHeadlineRedsT_msgk_eq S b hs.1.1 n]
        exact auMk_kernel S b hs A hFit
      mk_dom := auMk_dom S b hs A hFit
      cpa_kernel := hCpaSim b hs A hFit
      int_kernel := by
        rw [canonAuthHeadlineRedsT_int_eq S b hs.1.1 n]
        exact auInt_kernel_closed S b hs A hFit
      int_dom := auInt_dom_hmDomShort_closed S b hs A hFit }

/-- **`AuthQueryCapHypsT S` from `#19` `AuCpaKernelSimClosed S` alone**: `{sig, gdh, cpa}` query
caps (including `AuthCpaQC S`) follow for free via `PqCanonAuthTQueryCaps.authQueryCapHypsT_of_simHoles`,
and `{shcr, ck, msgk, int}` are closed unconditionally. -/
theorem authQueryCapHypsT_of_cpaKernel (S : Setup) (hCpaSim : AuCpaKernelSimClosed S) :
    AuthQueryCapHypsT S :=
  authQueryCapHypsT_of_simHoles S (authSimHoleHypsT_of_cpaKernel S hCpaSim)
    (authShcrQC_closed S) (au_ck_queryCap S) (authMkQC S) (authIntQC_closed S)

/-! ## §3. Lemma 1b (`Auth`) & Full Lemma 1 (`PqxdhCorrectAndSecureAbstractδ`) Closers -/

theorem form1Auth1KeyForAbstract_38_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_38_of_leavesT
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem form1Auth1KeyForAbstract_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_of_leavesT
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem pqxdhAuth1KeyAbstractδAt_38_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_38_of_leavesT
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem pqxdhAuth1KeyAbstractδ_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_leavesT
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem pqxdhAbstractδAt_35_38_of_ki_cpa {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S)
    (hSimKi : KeyIndSimHoleHypsT S)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_leavesTT hCHKi hQCKi hSimKi
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem pqxdhAbstractδ_of_ki_cpa {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S)
    (hSimKi : KeyIndSimHoleHypsT S)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_leavesTT hCHKi hQCKi hSimKi
    (authChainHonestHypsT_of_cpaCH S hCpa)
    (authQueryCapHypsT_of_cpaKernel S hCpaSim)
    (authSimHoleHypsT_of_cpaKernel S hCpaSim)

theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_ki_cpa
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCpa : ∀ S : Setup, AuthCpaCH S)
    (hCpaSim : ∀ S : Setup, AuCpaKernelSimClosed S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesTT hCHKi hQCKi hSimKi
    (fun S => authChainHonestHypsT_of_cpaCH S (hCpa S))
    (fun S => authQueryCapHypsT_of_cpaKernel S (hCpaSim S))
    (fun S => authSimHoleHypsT_of_cpaKernel S (hCpaSim S))

theorem pqxdhCorrectAndSecureAbstractδ_of_ki_cpa
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCpa : ∀ S : Setup, AuthCpaCH S)
    (hCpaSim : ∀ S : Setup, AuCpaKernelSimClosed S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_leavesTT hCHKi hQCKi hSimKi
    (fun S => authChainHonestHypsT_of_cpaCH S (hCpa S))
    (fun S => authQueryCapHypsT_of_cpaKernel S (hCpaSim S))
    (fun S => authSimHoleHypsT_of_cpaKernel S (hCpaSim S))

/-- **Full Lemma 1 (`KeyInd` + `Auth`) at `(2 ^ 35, 2 ^ 38)` with `KeyInd` closed** via
`CanonKiHeadlineClosed`, leaving only `AuthCpaCH` (`#9`) and `AuCpaKernelSimClosed` (`#19`). -/
theorem pqxdhAbstractδAt_35_38_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_ki_cpa
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)
    hCpa hCpaSim

theorem pqxdhAbstractδ_of_cpa (S : Setup)
    (hCpa : AuthCpaCH S) (hCpaSim : AuCpaKernelSimClosed S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_ki_cpa
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)
    hCpa hCpaSim

theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_cpa
    (hCpa : ∀ S : Setup, AuthCpaCH S)
    (hCpaSim : ∀ S : Setup, AuCpaKernelSimClosed S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_ki_cpa
    keyIndChainHonestHypsT_closed
    keyIndQueryCapHypsT_closed
    keyIndSimHoleHypsT_closed
    hCpa hCpaSim

theorem pqxdhCorrectAndSecureAbstractδ_of_cpa
    (hCpa : ∀ S : Setup, AuthCpaCH S)
    (hCpaSim : ∀ S : Setup, AuCpaKernelSimClosed S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_ki_cpa
    keyIndChainHonestHypsT_closed
    keyIndQueryCapHypsT_closed
    keyIndSimHoleHypsT_closed
    hCpa hCpaSim

/-! ## §4. Closed Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Closed Regime A (`w = 64, n = 2 ^ 20`) joint non-vacuity witness** across `KeyInd` (`Lemma 1a`)
and all 6 closed `Auth` arms (`sig`, `gdh`, `shcr`, `ck`, `msgk`, `int`) on a real-query adversary. -/
theorem canonAuHeadlineClosed_witness_regimeA_w64_n20 :
    ∃ (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      SetupFits32 S ∧
      UnboundedAuthSide S b 64 (2 ^ 20) ∧
      b.q_total = 2 ^ 24 ∧
      AllGameQueriesFit (2 ^ 20) A.1.run ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      AuthSigCHT S ∧ AuthSigQCT S ∧
      AuthGdhCHT S ∧ AuthGdhQCT S ∧
      AuthShcrCH S ∧ AuthShcrQC S ∧
      AuthCkCH S ∧ AuthCkQC S ∧
      AuthMkCH S ∧ AuthMkQC S ∧
      AuthIntCH S ∧ AuthIntQC S ∧
      KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn 64 (by decide))
        (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
        (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
        (intWire (authGame S)) (canonAuthHeadlineRedsT S b 64 (2 ^ 20)).int 64 b.q_total
        A.1.run () := by
  let S := pqCanonWitnessSetup
  let b := pqCanonWitnessBudgetA_q24
  let A : BoundedAdv (AuthAdversary S) b :=
    ⟨realQueryAuthAdv S (by decide),
      realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
  have hW := pqCanonAuthInt_closed_witness_regimeA_w64_n20
  have hAU : UnboundedAuthSide S b 64 (2 ^ 20) := hW.1
  have hFit : AllGameQueriesFit (2 ^ 20) A.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  refine ⟨S, b, A, hAU.2.2.2.1, hAU, rfl, hFit,
    pqxdhKeyIndAbstractδAt_35_closed S, pqxdhKeyIndAbstractδ_closed S,
    authSigCHT_proved S, authSigQCT_proved S,
    authGdhCHT_closed S, authGdhQCT_closed S,
    authShcrCH_closed S, authShcrQC_closed S,
    au_ck_chainHonest S, au_ck_queryCap S,
    authMkCH S, authMkQC S,
    authIntCH_closed S, authIntQC_closed S, ?_⟩
  rw [canonAuthHeadlineRedsT_int_eq S b (by decide) (2 ^ 20)]
  exact auInt_kernel_closed S b hAU A hFit

/-- **Closed `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130`, `ramWireMax < 2 ^ 130`)**
real-query `KernelSim1` & `RAMWidthOK` witness on `canonAuthHeadlineRedsT` (`0` `UnboundedAuthSide`
or `n ≤ ramWireMax` hypotheses). -/
theorem canonAuHeadlineClosed_witness_regimeB_w192_n130 :
    ∃ (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      ramWireMax < 2 ^ 130 ∧
      SetupFits32 S ∧
      RAMWidthOK 192 (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO (2 ^ 130)))
        (authNIO (2 ^ 130)) ∧
      b.q_total = 2 ^ 30 ∧
      AllGameQueriesFit (2 ^ 20) A.1.run ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn 192 (by decide))
        (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
        (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
        (intWire (authGame S)) (canonAuthHeadlineRedsT S b 192 (2 ^ 130)).int 192 b.q_total
        A.1.run () := by
  let S := pqCanonWitnessSetup
  let b := pqCanonWitnessBudgetB
  let A : BoundedAdv (AuthAdversary S) b :=
    ⟨realQueryAuthAdv S (by decide),
      realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
  have hB := pqCanonAuthInt_closed_witness_regimeB_w192_n130
  have hFit : AllGameQueriesFit (2 ^ 20) A.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  refine ⟨S, b, A, by unfold ramWireMax; decide, hB.1.2.2.1, hB.1.2.2.2, rfl, hFit,
    pqxdhKeyIndAbstractδAt_35_closed S, pqxdhKeyIndAbstractδ_closed S, ?_⟩
  rw [canonAuthHeadlineRedsT_int_eq S b (by decide) (2 ^ 130)]
  exact hB.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed
