/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) `AuTGdhPhaseFacts`, `Arm1QFit`, & Short-Domain Bridges (`AuthGdhSimMidQFit`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMSnapshot ShortAnsAt)
open _root_.ReductionDsl (CostedReduction PB pqAtomicOps)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthSigAndDdhIface
  sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigDdhAnsHonest UnboundedAuthSide
  authNIO pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  sigDdhAnsHonest_shortAnsAt unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pbPqLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhNatRCG canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuTGdhPhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ (Arm1QFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (authChalDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuSigDdhShortDom AuTGdhDynReach
  AuTGdhDynReachG auTGdhDelta0 auTGdhDelta1 auTGdhDeltaInit auTGdhHm
  authSigDdhDomShort_eq_authChalDomShort authSigDdhDomShort_of_not_var
  canonAuTGdhR_finish_compQFit_of canonAuTGdhR_handle_kind1_compQFit_of
  canonAuTGdhR_init_compQFit_of compQFit_mono_ans_dom phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (auTGdh_init_core_unbounded
  auTGdh_reachInit_any)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin (auTGdh_fin_core
  auTGdh_step_core)

/-! ### `AuTGdhPhaseFacts`, `Arm1PhaseLeaves`, `Arm1HonestLeaves`, & `AuthGdhCHT` (`#5`) -/

@[expose] def auTGdhInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuTGdhR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auTGdhDeltaInit S b w hw0 n)
    (auTGdhDelta0 S b n) (auTGdhDelta1 S b n)
    (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) (auTGdhHm S b n)
    (canonAuTGdhR S b w hw0).σ snap s

@[expose] def auTGdhReach {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hSide : AuthGdhSideNoWireMax S b w n) (D : AuTGdhDynReachG S b Q_bare Q_short q_cap hSide)
    (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  D.Reach2 (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s

theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧
    rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hu0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self 0 _ rem
    have hu1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 :=
      Function.update_of_ne h01.symm _ rem
    rw [hu0, hu1]
    have hkind0 : (authGame S).kind t = 0 := hkind
    simp only [hkind0, ↓reduceIte]
    refine ⟨by omega, fun _ => by omega, fun hne => absurd rfl hne, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hu1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self 1 _ rem
    have hu0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 :=
      Function.update_of_ne h10.symm _ rem
    rw [hu0, hu1]
    have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind
      omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega,
      by omega, by omega⟩

set_option linter.style.haveILetI false in
private def arm1PhaseFacts_cast_hw {S : Setup} {b : QueryBudget} {w n : ℕ}
    (EC_fn : ∀ h : 0 < w, ExtCodeC pqAtomicOps (kiSdJ w h))
    (R_fn : ∀ h : 0 < w, CostedReduction pqAtomicOps (kiSdJ w h)
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (A_fn : ∀ h : 0 < w, AnsPred (kiSdJ w h))
    (rc : RedCode) (ks : List ℕ) (h₁ h₂ : 0 < w)
    (P : letI := (kiSdWS w h₁).domCodec
         letI := (kiSdWS w h₁).pairCodec
         Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (gdhWire (authGame S))
           (wireBridgeT (kiSdJ w h₁)) 35 sEnc (A_fn h₁) (pqAuthEMF w)
           (EC_fn h₁) (R_fn h₁) rc ks) :
    letI := (kiSdWS w h₂).domCodec
    letI := (kiSdWS w h₂).pairCodec
    Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (gdhWire (authGame S))
      (wireBridgeT (kiSdJ w h₂)) 35 sEnc (A_fn h₂) (pqAuthEMF w)
      (EC_fn h₂) (R_fn h₂) rc ks := by
  cases Subsingleton.elim h₁ h₂
  exact P

set_option linter.style.haveILetI false in
private theorem arm1QFit_cast_hw {S : Setup} {b : QueryBudget} {w n : ℕ}
    (EC_fn : ∀ h : 0 < w, ExtCodeC pqAtomicOps (kiSdJ w h))
    (R_fn : ∀ h : 0 < w, CostedReduction pqAtomicOps (kiSdJ w h)
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (A_fn : ∀ h : 0 < w, AnsPred (kiSdJ w h))
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (rc : RedCode) (ks : List ℕ) (h₁ h₂ : 0 < w)
    (P : letI := (kiSdWS w h₁).domCodec
         letI := (kiSdWS w h₁).pairCodec
         Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (gdhWire (authGame S))
           (wireBridgeT (kiSdJ w h₁)) 35 sEnc (A_fn h₁) (pqAuthEMF w)
           (EC_fn h₁) (R_fn h₁) rc ks)
    (QF : letI := (kiSdWS w h₁).domCodec
          letI := (kiSdWS w h₁).pairCodec
          Arm1QFit P Q) :
    letI := (kiSdWS w h₂).domCodec
    letI := (kiSdWS w h₂).pairCodec
    Arm1QFit (arm1PhaseFacts_cast_hw EC_fn R_fn A_fn rc ks h₁ h₂ P) Q := by
  cases Subsingleton.elim h₁ h₂
  exact QF

set_option linter.style.haveILetI false in
private noncomputable def auTGdhPhaseFactsAtHw0 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuTGdhDynReach S b hs) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (gdhWire (authGame S))
      (wireBridgeT (kiSdJ w hw0)) 35 sEnc (auTGdhAns w hw0) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (canonAuTGdhR S b w hw0) (canonAuTGdhNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
      (canonAuthHeadlineFuels S b n).gdhKs :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  { Inv := auTGdhInv hw0
    Reach := auTGdhReach hSide D
    init := fun x hx => by
      have hI := (auTGdh_init_core_unbounded hs D x hx).1
      exact phaseOKG_mono_rel (Rel₂ := fun p q =>
          ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
            auTGdhInv hw0 b.q_total (authKindCounts b) p.2 q.2)
        hI fun _ _ ⟨hd, hinv⟩ =>
          ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩
    reachInit := fun x _ v hv =>
      ⟨le_rfl, le_rfl, by simp,
        by simpa only [Nat.sub_self] using auTGdh_reachInit_any hSide D x v hv⟩
    step := fun k rem snap s t kk hk hrem hlen hInv hRc => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      have hS := (auTGdh_step_core hSide le_rfl D snap s t (Nat.sub_le _ _) (Nat.sub_le _ _)
        hlt hk0 hk1 hlen hN hR2).1
      exact phaseOKG_mono_rel (Rel₂ := fun p v =>
          (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
            auTGdhInv hw0 k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        hS fun _ _ ⟨hd, hN'⟩ =>
          ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩
    reachStep := fun k rem s t kk hk hrem hlen hRc v hv => by
      obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      refine ⟨hr0', hr1', hsum', ?_⟩
      rw [he0, he1]
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2 v hv
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep1 (Nat.sub_le _ _) (hk1 h0) hlt h0 hlen hR2 v hv
    fin := fun k rem snap s c₀ _ hInv hRc => by
      obtain ⟨_, _, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      exact (auTGdh_fin_core hSide D snap s c₀ (Nat.sub_le _ _) (Nat.sub_le _ _)
        (by omega) hN hR2).1 }

/-- **Headline `AuTGdhPhaseFacts` for canonical `Auth.gdh` (`canonAuTGdhR`)** from
`D : AuTGdhDynReach S b hs`. -/
noncomputable def auTGdhPhaseFacts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuTGdhDynReach S b hs) :
    AuTGdhPhaseFacts S b hs.1.1 n sEnc (auTGdhAns w (by have := hs.1.1; omega)) :=
  arm1PhaseFacts_cast_hw
    (fun h => pqECNatAuthSigDdhCapG w h authAnsCap)
    (fun h => canonAuTGdhR S b w h)
    (fun h => auTGdhAns w h)
    (canonAuTGdhNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).gdhKs
    (hw0_of_side (unboundedAuthSide_toNoWireMax hs))
    (by have := hs.1.1; omega)
    (auTGdhPhaseFactsAtHw0 S b hs D)

set_option linter.style.haveILetI false in
private theorem auTGdh_qfitAtHw0 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuTGdhDynReach S b hs) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    Arm1QFit (auTGdhPhaseFactsAtHw0 S b hs D)
      (authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17)) := by
  dsimp only
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  refine ⟨fun x _ => ?_, fun k rem _ s t kk hk hrem hlen _ hRc => ?_, fun _ _ _ s c₀ _ _ _ => ?_⟩
  · exact compQFit_mono_ans_dom (I := kiSdJ w hw0)
      (Q₁ := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun _ _ _ h => h)
      (fun g x h => (authSigDdhDomShort_eq_authChalDomShort _ _ _ g x).mp h) _ _
      (canonAuTGdhR_init_compQFit_of S b w hw0 (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var (.cons x .nil))
  · obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
    obtain ⟨hlt, hk0, _, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
    have hShort : compQFit (auTGdhAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
      by_cases h0 : (authGame S).kind t = 0
      · exact D.qShortStepOn (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2
      · exact canonAuTGdhR_handle_kind1_compQFit_of S b w hw0 _
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var s t h0
    exact compQFit_mono_ans_dom (I := kiSdJ w hw0)
      (Q₁ := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun _ _ _ h => h)
      (fun g x h => (authSigDdhDomShort_eq_authChalDomShort _ _ _ g x).mp h) _ _ hShort
  · exact compQFit_mono_ans_dom (I := kiSdJ w hw0)
      (Q₁ := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun _ _ _ h => h)
      (fun g x h => (authSigDdhDomShort_eq_authChalDomShort _ _ _ g x).mp h) _ _
      (canonAuTGdhR_finish_compQFit_of S b w hw0 (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var
        (.cons s (.cons c₀ .nil)))

set_option linter.style.haveILetI false in
/-- **Bundled `Arm1QFit` for `authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17)`**
(matching `CanonAuHeadlineT.authTGdhPhaseLeaves` / `authTGdhHonestLeaves`). -/
theorem auTGdh_qfit (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuTGdhDynReach S b hs) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    Arm1QFit (auTGdhPhaseFacts S b hs D)
      (authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17)) :=
  arm1QFit_cast_hw
    (fun h => pqECNatAuthSigDdhCapG w h authAnsCap)
    (fun h => canonAuTGdhR S b w h)
    (fun h => auTGdhAns w h)
    (authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuTGdhNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).gdhKs
    (hw0_of_side (unboundedAuthSide_toNoWireMax hs))
    (by have := hs.1.1; omega)
    (auTGdhPhaseFactsAtHw0 S b hs D)
    (auTGdh_qfitAtHw0 S b hs D)

/-- Every query satisfying `AuSigDdhShortDom` has `pqChalAnsBudget ≤ authAnsCap = 2 ^ 23`. -/
theorem auSigDdhShortDom_ansBudget_le_cap (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (hx : AuSigDdhShortDom g x) :
    pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x) ≤ authAnsCap := by
  have h14 : (BitCodec.encode (14 : ℕ)).length ≤ 10 := by
    have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 14
    have h2 : Nat.log 2 (14 + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
    omega
  have h15 : (BitCodec.encode (15 : ℕ)).length ≤ 12 := by
    have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 15
    have h2 : Nat.log 2 (15 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
    omega
  have h17 : (BitCodec.encode (17 : ℕ)).length ≤ 12 := by
    have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 17
    have h2 : Nat.log 2 (17 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
    omega
  have h18 : (BitCodec.encode (18 : ℕ)).length ≤ 12 := by
    have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 18
    have h2 : Nat.log 2 (18 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
    omega
  unfold authAnsCap
  rcases g with (pt | fm) | _
  · cases pt <;>
      (dsimp only [pqChalAnsBudget, pqAuthSigDdhAnsBridge,
        Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhToQ,
        AuthPTag.enc, _root_.ReductionDsl.PTag.enc, pqPrimAnsBudget]; decide)
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        dsimp only [pqChalAnsBudget, pqAuthSigDdhAnsBridge,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhToQ,
          AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget]
        decide
    | spqrInitSend _ _ =>
        rcases x with ⟨k, r⟩
        obtain ⟨hk, hr⟩ := hx
        have hl1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k
        have hl2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len r
        change 2 * (BitCodec.encode (14 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode r).length +
          2 ^ 18 ≤ 2 ^ 23
        simp only [List.length_append]
        omega
    | spqrInitRecv _ _ =>
        rcases x with ⟨k, m⟩
        obtain ⟨hk, hm⟩ := hx
        have hl1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k
        have hl2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len m
        change 2 * (BitCodec.encode (15 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode m).length +
          2 ^ 18 ≤ 2 ^ 23
        simp only [List.length_append]
        omega
    | aeadEnc _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
        obtain ⟨⟨hck, hmk, hiv⟩, had, hpt⟩ := hx
        have hl1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ck
        have hl2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len mk
        have hl3 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len iv
        have hl4 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ad
        have hl5 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len pt
        dsimp only at hck hmk hiv
        change 2 * (BitCodec.encode (17 : ℕ) ++
          (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++
          BitCodec.encode ad ++ BitCodec.encode pt).length + 2 ^ 18 ≤ 2 ^ 23
        simp only [List.length_append]
        omega
    | aeadDec _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩
        obtain ⟨⟨hck, hmk, hiv⟩, had, hct⟩ := hx
        have hl1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ck
        have hl2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len mk
        have hl3 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len iv
        have hl4 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ad
        have hl5 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ct
        dsimp only at hck hmk hiv
        change 2 * (BitCodec.encode (18 : ℕ) ++
          (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++
          BitCodec.encode ad ++ BitCodec.encode ct).length + 2 ^ 18 ≤ 2 ^ 23
        simp only [List.length_append]
        omega
  · dsimp only [pqChalAnsBudget, pqAuthSigDdhAnsBridge,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhToQ]
    decide

/-- `ShortAnsAt` + `AuSigDdhShortDom` implies `nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap)`. -/
theorem auSigDdh_hAns_shortDom (g : pqAuthSigAndDdhIface.Tag)
    (x' : (pqAuthSigAndDdhIface.dom g).denote)
    (a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x'))
    (hq : AuSigDdhShortDom g x')
    (ha : ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a) :
    nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x'
      ((pqAuthSigDdhWireSecW tightWidths).ansBack g x' a) := by
  rcases g with t0 | (m | ⟨⟩)
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inl t0) x' _ ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inl t0) x' hq)
    change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      ((pqAuthSigDdhWireSecW tightWidths).toQ (.inl t0) x')
      ((pqAuthSigDdhWireSecW tightWidths).ansFwd (.inl t0) x'
        ((pqAuthSigDdhWireSecW tightWidths).ansBack (.inl t0) x' a))
    rw [(pqAuthSigDdhWireSecW tightWidths).fwd_back (.inl t0) x' a]
    exact ha
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inl m)) x' _ ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inr (.inl m)) x' hq)
    exact ha
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inr ())) x' _ ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inr (.inr ())) x' hq)
    exact ha

set_option linter.style.haveILetI false in
/-- Wire-level `hPA` (`AuSigDdhShortDom` + `ShortAnsAt (wireSpec ...)` → `auTGdhAns`). -/
theorem auTGdh_hPA_shortDom {w : ℕ} (hw0 : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hq : AuSigDdhShortDom g x)
    (hShort :
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      ShortAnsAt (wireSpec (kiSdJ w hw0))
        (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y) :
    auTGdhAns w hw0 g x y := by
  change nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x y
  rcases g with t0 | (m | ⟨⟩)
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inl t0) x y ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inl t0) x hq)
    exact hShort
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inl m)) x y ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inr (.inl m)) x hq)
    exact hShort
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inr ())) x y ?_
      (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inr (.inr ())) x hq)
    exact hShort

/-- Honest `SigDdhAnsHonest` answers under `authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17)`
satisfy `auTGdhAns w hw0`. -/
theorem auTGdh_hHA_honest {w : ℕ} (hw0 : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (a' : (primSpec + sigAndDdhSpec).Range ((kiSdWS w hw0).toQ g x))
    (hq : authChalDomShort sigAndDdhOracle (2 ^ 17) (2 ^ 17) (2 ^ 17) g x)
    (ha : SigDdhAnsHonest ((kiSdWS w hw0).toQ g x) a') :
    auTGdhAns w hw0 g x ((kiSdWS w hw0).ansBack g x a') := by
  dsimp only [kiSdWS, WireSec.reSamp] at a' ha ⊢
  have hShort := sigDdhAnsHonest_shortAnsAt _ a' ha
  change nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x
    ((pqAuthSigDdhWireSecW tightWidths).ansBack g x a')
  rcases g with (pt | fm) | (m | ⟨⟩)
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inl (.inl pt)) x _ ?_ (fun hv => by cases pt <;> cases hv)
    change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      ((pqAuthSigDdhWireSecW tightWidths).toQ (.inl (.inl pt)) x)
      ((pqAuthSigDdhWireSecW tightWidths).ansFwd (.inl (.inl pt)) x
        ((pqAuthSigDdhWireSecW tightWidths).ansBack (.inl (.inl pt)) x a'))
    rw [(pqAuthSigDdhWireSecW tightWidths).fwd_back (.inl (.inl pt)) x a']
    exact hShort
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        refine auAuthSigDdhCapG_of_shortAnsAt _ x _ ?_ (fun hv => by cases hv)
        change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
          ((pqAuthSigDdhWireSecW tightWidths).toQ _ x)
          ((pqAuthSigDdhWireSecW tightWidths).ansFwd _ x
            ((pqAuthSigDdhWireSecW tightWidths).ansBack _ x a'))
        rw [(pqAuthSigDdhWireSecW tightWidths).fwd_back _ x a']
        exact hShort
    | spqrInitSend p c =>
        refine auAuthSigDdhCapG_of_shortAnsAt _ x _ ?_
          (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inl (.inr (.spqrInitSend p c))) x hq)
        change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
          ((pqAuthSigDdhWireSecW tightWidths).toQ _ x)
          ((pqAuthSigDdhWireSecW tightWidths).ansFwd _ x
            ((pqAuthSigDdhWireSecW tightWidths).ansBack _ x a'))
        rw [(pqAuthSigDdhWireSecW tightWidths).fwd_back _ x a']
        exact hShort
    | spqrInitRecv p c =>
        refine auAuthSigDdhCapG_of_shortAnsAt _ x _ ?_
          (fun _ => auSigDdhShortDom_ansBudget_le_cap (.inl (.inr (.spqrInitRecv p c))) x hq)
        change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
          ((pqAuthSigDdhWireSecW tightWidths).toQ _ x)
          ((pqAuthSigDdhWireSecW tightWidths).ansFwd _ x
            ((pqAuthSigDdhWireSecW tightWidths).ansBack _ x a'))
        rw [(pqAuthSigDdhWireSecW tightWidths).fwd_back _ x a']
        exact hShort
    | aeadEnc adW ptW ctW =>
        obtain ⟨P, hP, _, rfl⟩ := ha
        have hlen := Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.aeadEnc_length_le hP
          (_root_.SignalPqxdh.Costed.msgKeysOfV x.1) x.2.1 x.2.2
        have hpt : x.2.2.length ≤ 2 ^ 17 := hq
        change (layEnc sEnc (pbPqLay ctW) (P.aeadEnc _ x.2.1 x.2.2)).length ≤ authAnsCap
        rw [Computational.Proofs.WordRAM.Native.PqPhaseLaySer.pbPq_layEnc,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
        unfold authAnsCap; omega
    | aeadDec adW ctW ptW =>
        obtain ⟨P, hP, _, rfl⟩ := ha
        change (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqPhaseLaySer.optPbLay ptW)
          (P.aeadDec _ x.2.1 x.2.2)).length ≤ authAnsCap
        rw [Computational.Proofs.WordRAM.Native.PqPhaseLaySer.optPb_layEnc]
        cases hdec : P.aeadDec (_root_.SignalPqxdh.Costed.msgKeysOfV x.1) x.2.1 x.2.2 with
        | none => unfold authAnsCap; decide
        | some pt =>
            have hlen := Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.aeadDec_length_le hP _ _ _ pt hdec
            have hct : x.2.2.length ≤ 2 ^ 17 := hq
            change (true :: BitCodec.encode pt).length ≤ authAnsCap
            rw [List.length_cons,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
            unfold authAnsCap; omega
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inl m)) x _ ?_ (fun hv => by cases hv)
    exact hShort
  · refine auAuthSigDdhCapG_of_shortAnsAt (.inr (.inr ())) x _ ?_ (fun hv => by cases hv)
    exact hShort

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit
