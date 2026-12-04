/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort  -- proof-setup: allow-public-import

/-!
# Full `compQFit (AuthDomShort …)` & `RoBothAvlInv` / `DrKeyLe32` `ReachOK2QY` for `Auth.cpa` (`AuthCpaDomShort`)

Untrusted, proof-side only (`std3` axioms only). Builds `CpaRoBothInv`, `CpaPayloadRoOk`,
per-arm `LegWP` / `CompOK` preservation, `ReachOK2QY`, and all six `compQFit (AuthDomShort …)`
phase obligations on `canonAuCpaR2` on top of `AutoPqAuthDomShort`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort

open _root_.ReductionDsl (Comp Env Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes F_X25519 QueryBudget Setup authMaxAdLen authMaxMsgLen
  authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaDefaultChC cpaFinishC cpaInitC
  cpaPayloadTy cpaResumeHC cpaStTy finishCpaHC spkHonIdealFromPeerHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF authHybridStateFixedTy authStateTy
  buildSecretsE checkBundleProvenanceExactHC corruptFixedB findHonestC findHonestHC findMV
  genOpkFixedB genSpkFixedB idealAuthSessionTy idealShadowTy initPrin1KeyFixedB koskBundleOkHC
  koskSenderOkC matchIdealHC recvQTy registerFixedB sendQTy v)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim compRename embedEnv
  embedTy embedVal_projVal mapComp projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  corruptFixedKB fixedRoCacheE fixedRootRoCacheE fixedSetRoCacheE fixedSetRootRoCacheE
  genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roBothAvlTy roFixedShadowArmC
  roListAtomicTy roRootFixedShadowArmC roRootListAtomicTy syncFixedShadowRespC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaBaseArmC cpaKindChDoneC cpaKindFinishC cpaKindHandlePostC
  cpaKindHandlePreC cpaKindInitC cpaKindResumeC cpaRecvArmC cpaRecvKC cpaRebuildE cpaSendSlotKB
  liftAuthPrim1 shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (compQFit_canonAuCpaR2_chDone
  compQFit_canonAuCpaR2_finish compQFit_canonAuCpaR2_handlePost compQFit_canonAuCpaR2_handlePre
  compQFit_canonAuCpaR2_init compQFit_canonAuCpaR2_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (compQFit_rename compQFit_shadowFstC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP legWP_prf_hkdfRoC
  legWP_prf_rootRoC legWP_sound legWP_triv_of_noVarLen pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort (AuthQueryShort CompOK
  authQueryShort_of_encQ avlHStep avlHStep_mono compQFit_dropShadow1_noVarLen dispatchAuthQ_ok
  f_x25519_length legWP_bind legWP_caseOptC legWP_caseOpt_eq legWP_caseSumC legWP_caseSum_eq
  legWP_findM legWP_iteC legWP_letC liftAuthPrim1_of_legWP liftExpr1_eval liftExpr2_eval
  mem_of_head_eq_some optBytesLen pullAns_kemDecaps_le pullAns_kemEncaps_le pullAns_x25519_le
  roRootShadowStepC_compOK roShadowStepC_compOK syncRoBothC_compOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPTag tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (authPrimAnsAG
  reachOK2QY_canonAuCpaR2_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv roBothAvlInv_empty)

/-! ## 1. Exact RO/Root-RO, Ideal-Shadow `DrKeyBytes32`, and `CpaRoBothInv` Predicates -/

abbrev prfRoList (st : authStateTy.denote) : List (Bytes × (Bytes × Bytes × Bytes)) :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev prfRootList (st : authStateTy.denote) : List ((Bytes × Bytes) × (Bytes × Bytes)) :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev iasDrKeyVal (s : idealAuthSessionTy.denote) : Bytes × Bytes × Bytes :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev payloadDrKey (p : cpaPayloadTy.denote) : Bytes × Bytes × Bytes := p.2.2.2.2.2.2.1

abbrev payloadRoList (p : cpaPayloadTy.denote) : List (Bytes × (Bytes × Bytes × Bytes)) :=
  p.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev payloadRootList (p : cpaPayloadTy.denote) : List ((Bytes × Bytes) × (Bytes × Bytes)) :=
  p.2.2.2.2.2.2.2.2.2.2.2.2.2

@[expose] def PrfRoInv (L_key : ℕ) (st : authStateTy.denote) : Prop :=
  (∀ e ∈ prfRoList st, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2) ∧
  (∀ e ∈ prfRootList st, e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)

structure PrfRoBox (L_key : ℕ) (st : authStateTy.denote) : Prop where
  val : PrfRoInv L_key st

@[expose] def IdealShadowDrOk (sh : idealShadowTy.denote) : Prop :=
  ∀ e ∈ sh, DrKeyBytes32 (iasDrKeyVal e.1)

structure IdealShadowDrBox (sh : idealShadowTy.denote) : Prop where
  val : IdealShadowDrOk sh

structure CpaPayloadRoOk (L_key : ℕ) (p : (embedTy cpaPayloadTy).denote) : Prop where
  val :
    let pl := projVal cpaPayloadTy p
    DrKeyBytes32 (payloadDrKey pl) ∧
    (∀ e ∈ payloadRoList pl, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2) ∧
    (∀ e ∈ payloadRootList pl, e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)

structure CpaRoBothInv (L_key m hBnd : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) : Prop where
  ro_box : PrfRoBox L_key (projVal cpaStTy s.1.1).2.2.1.1
  avl_ok : RoBothAvlInv L_key m hBnd s.1.2
  sh_box : IdealShadowDrBox (projVal idealShadowTy s.2)

theorem CpaRoBothInv.baseInv {L_key m hBnd : ℕ}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaRoBothInv L_key m hBnd s) : PrfRoInv L_key (projVal cpaStTy s.1.1).2.2.1.1 :=
  hs.ro_box.val

theorem CpaRoBothInv.ro_ok {L_key m hBnd : ℕ}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaRoBothInv L_key m hBnd s) :
    ∀ e ∈ prfRoList (projVal cpaStTy s.1.1).2.2.1.1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2 :=
  hs.ro_box.val.1

theorem CpaRoBothInv.root_ok {L_key m hBnd : ℕ}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaRoBothInv L_key m hBnd s) :
    ∀ e ∈ prfRootList (projVal cpaStTy s.1.1).2.2.1.1,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2 :=
  hs.ro_box.val.2

theorem CpaRoBothInv.sh_ok {L_key m hBnd : ℕ}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaRoBothInv L_key m hBnd s) : IdealShadowDrOk (projVal idealShadowTy s.2) :=
  hs.sh_box.val

theorem CpaRoBothInv.of_parts {L_key m hBnd : ℕ}
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hro : ∀ e ∈ prfRoList (projVal cpaStTy s.1.1).2.2.1.1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (hrt : ∀ e ∈ prfRootList (projVal cpaStTy s.1.1).2.2.1.1,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (havl : RoBothAvlInv L_key m hBnd s.1.2) (hsh : IdealShadowDrOk (projVal idealShadowTy s.2)) :
    CpaRoBothInv L_key m hBnd s := ⟨⟨⟨hro, hrt⟩⟩, havl, ⟨hsh⟩⟩

theorem CpaRoBothInv.mono {L₁ L₂ m₁ m₂ h₁ h₂ : ℕ} (hL : L₁ ≤ L₂) (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote}
    (hs : CpaRoBothInv L₁ m₁ h₁ s) : CpaRoBothInv L₂ m₂ h₂ s :=
  CpaRoBothInv.of_parts
    (fun e he => ⟨(hs.ro_ok e he).1.trans hL, (hs.ro_ok e he).2⟩)
    (fun e he => ⟨(hs.root_ok e he).1.trans hL, (hs.root_ok e he).2.1.trans hL, (hs.root_ok e he).2.2⟩)
    (hs.avl_ok.mono hL hm hh) hs.sh_ok

abbrev cpaAvlHStep (cap : ℕ) : ℕ → ℕ := avlHStep cap

theorem cpaAvlHStep_mono (cap : ℕ) {a b : ℕ} (h : a ≤ b) :
    cpaAvlHStep cap a ≤ cpaAvlHStep cap b := avlHStep_mono cap h

abbrev CpaQueryShort (B_spqr B_pt B_ct L_ro : ℕ) {S : Setup} : AuthQuery S → Prop :=
  AuthQueryShort B_spqr B_pt B_ct L_ro

theorem cpaQueryShort_of_encQ {S : Setup} {n : ℕ} (q : AuthQuery S)
    (hn : ((authGame S).encQ q).length ≤ n) :
    CpaQueryShort (n / 9) (n / 9) (n / 9) (n / 9) q := authQueryShort_of_encQ q hn

theorem prfRoList_projVal (s : (embedTy authStateTy).denote) :
    (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : List (Bytes × (Bytes × Bytes × Bytes))) =
      prfRoList (projVal authStateTy s) := by
  change _ = (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).map _; exact (List.map_id _).symm

theorem prfRootList_projVal (s : (embedTy authStateTy).denote) :
    (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : List ((Bytes × Bytes) × (Bytes × Bytes))) =
      prfRootList (projVal authStateTy s) := by
  change _ = (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).map _; exact (List.map_id _).symm

theorem projVal_cpaSt_fhst (s : (embedTy cpaStTy).denote) :
    (projVal cpaStTy s).2.2 = projVal authHybridStateFixedTy s.2.2 := rfl

theorem projVal_fhst_base (f : authFixedAtomicTy.denote) :
    (projVal authHybridStateFixedTy f).1.1 = projVal authStateTy f.1.1 := rfl

private theorem prf_buildSecretsE_eval_len {Δ : List (Ty pqSig)}
    (dh1 dh2 dh3 : Expr pqxdhOps Δ (B 32))
    (dh4? : Expr pqxdhOps Δ (.opt (B 32))) (ss : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ) :
    ((buildSecretsE dh1 dh2 dh3 dh4? ss).eval ρ).length ≤
      32 + (dh1.eval ρ).length + (dh2.eval ρ).length + (dh3.eval ρ).length +
        optBytesLen (dh4?.eval ρ) + (ss.eval ρ).length := by
  unfold buildSecretsE
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB v
  dsimp only [Expr.eval, Env.get, Ext.step, Ext.refl]
  cases dh4?.eval ρ with
  | none =>
      dsimp only [optBytesLen]
      change ((F_X25519 : List UInt8) ++ dh1.eval ρ ++ dh2.eval ρ ++ dh3.eval ρ ++ ss.eval ρ).length ≤ _
      rw [List.length_append, List.length_append, List.length_append, List.length_append, f_x25519_length]
      omega
  | some d =>
      dsimp only [optBytesLen]
      change ((F_X25519 : List UInt8) ++ dh1.eval ρ ++ dh2.eval ρ ++ dh3.eval ρ ++ d ++ ss.eval ρ).length ≤ _
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_append, f_x25519_length]

/-! ## 2. `LegWP` Proofs for Fixed Offline Arms, `finishCpaHC`, `cpaSendSlotKB`, `cpaRecvKC` -/

section LegWPLemmas

variable (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop) (B_spqr B_pt B_ct : ℕ)

private theorem initPrin1KeyFixedB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (initPrin1KeyFixedB K fhst u) ρ
      (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
        prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1) := by
  unfold initPrin1KeyFixedB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  exact fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem corruptFixedB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (corruptFixedB K fhst u) ρ
      (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
        prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1) := by
  unfold corruptFixedB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_caseOptC; · exact ⟨rfl, rfl⟩
  intro _; exact ⟨rfl, rfl⟩

private theorem genSpkFixedB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (genSpkFixedB K fhst x) ρ
      (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
        prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1) := by
  unfold genSpkFixedB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_caseOptC; · exact ⟨rfl, rfl⟩
  intro _
  exact fun _ _ => ⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ =>
    ⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩⟩⟩

private theorem genOpkFixedB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (genOpkFixedB K fhst x) ρ
      (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
        prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1) := by
  unfold genOpkFixedB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  exact fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem registerFixedB_legWP {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (registerFixedB fhst sk) ρ
      (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
        prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1) := by
  unfold registerFixedB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  apply legWP_iteC; · exact ⟨rfl, rfl⟩
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩

private theorem finishCpaHC_legWP {L_key : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hPlDr : DrKeyBytes32 (payloadDrKey (p.eval ρ)))
    (hPlRo : ∀ e ∈ payloadRoList (p.eval ρ), e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (hPlRt : ∀ e ∈ payloadRootList (p.eval ρ),
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (hSh : IdealShadowDrOk ((v sh).eval ρ)) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (finishCpaHC fhst sh fresh isIdeal p aeadCt) ρ
      (fun res => PrfRoInv L_key res.1.2.1.1 ∧ IdealShadowDrOk res.2) := by
  unfold finishCpaHC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine legWP_letC fun _ ha => ?_; subst ha
  apply legWP_letC; intro _ _
  refine legWP_letC fun _ hi => ?_; subst hi
  refine legWP_letC fun _ hp => ?_; subst hp
  iterate 9 (apply legWP_letC; intro _ _)
  refine legWP_letC fun _ hdk => ?_; subst hdk
  iterate 5 (apply legWP_letC; intro _ _)
  refine legWP_letC fun _ hro => ?_; subst hro
  refine legWP_letC fun _ hrt => ?_; subst hrt
  repeat' (apply legWP_letC; intro _ _)
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine legWP_bind (R := fun _ => True)
    (legWP_caseOptC trivial (fun _ => ⟨trivial, fun _ _ => trivial⟩)) fun _ _ => ?_
  apply legWP_letC; intro _ _
  refine legWP_letC fun _ hsh' => ?_; subst hsh'
  refine legWP_letC fun _ hhst' => ?_; subst hhst'
  apply legWP_letC; intro _ _
  refine ⟨⟨hPlRo, hPlRt⟩, fun e he => ?_⟩
  cases hId : isIdeal.eval ρ
  · change e ∈ (if isIdeal.eval ρ = true then _ else (v sh).eval ρ) at he
    simp only [hId, Bool.false_eq_true, ↓reduceIte] at he; exact hSh e he
  · change e ∈ (if isIdeal.eval ρ = true then _ else (v sh).eval ρ) at he
    simp only [hId, ↓reduceIte] at he
    rcases List.mem_cons.mp he with rfl | hm
    · exact hPlDr
    · exact hSh e hm

set_option maxHeartbeats 600000 in
private theorem cpaSendSlotKB_legWP {L_key B_dh B_kemE : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemE : ∀ q sc, gAns .kemEncaps q (some sc) → sc.1.length ≤ B_kemE)
    (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hBase : PrfRoInv L_key ((v fhst).eval ρ).1.1) (hSh : IdealShadowDrOk ((v sh).eval ρ))
    (hLro : 32 + 4 * B_dh + B_kemE ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hm0 : ((v x).eval ρ).2.2.2.1.length ≤ B_pt) (hm1 : ((v x).eval ρ).2.2.2.2.length ≤ B_pt) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh) ρ
      (fun rs => IdealShadowDrOk rs.2 ∧
        match rs.1 with
        | .inl d => PrfRoInv L_key d.2.2.1.1
        | .inr p =>
            DrKeyBytes32 (payloadDrKey p.2.1) ∧
            (∀ e ∈ payloadRoList p.2.1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2) ∧
            (∀ e ∈ payloadRootList p.2.1,
              e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2) ∧
            PrfRoInv L_key p.2.2.2.1.1) := by
  have hNone : IdealShadowDrOk ((v sh).eval ρ) ∧ PrfRoInv L_key ((v fhst).eval ρ).1.1 := ⟨hSh, hBase⟩
  unfold cpaSendSlotKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaSendSlotKB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine legWP_letC fun _ hnd => ?_; subst hnd
  apply legWP_iteC; · exact hNone
  iterate 5 (refine legWP_letC fun _ h => ?_; subst h)
  apply legWP_letC; intro _ _
  apply legWP_iteC; · exact hNone
  apply legWP_iteC; · exact hNone
  apply legWP_caseOptC; · exact hNone
  intro _; apply legWP_letC; intro _ _
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (findHonestHC S K_on _ _) _ rfl)
    fun _ _ => ?_
  apply legWP_letC; intro _ _; apply legWP_iteC; · exact hNone
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (koskBundleOkHC S K_on _ _) _ rfl)
    fun _ _ => ?_
  apply legWP_iteC; · exact hNone
  intro _ _ _ _ _ _ _ hsc
  have hcoins : _ ≤ 32 := Nat.le_of_eq hsc
  apply legWP_letC; intro _ _
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  apply legWP_iteC; · exact hNone
  refine ⟨trivial, fun enc? henc? => ?_⟩
  apply legWP_caseOpt_eq; · intro _; exact hNone
  intro sc hscEq
  have hscEq' : enc? = some sc := hscEq; subst hscEq'
  have hssLen : sc.1.length ≤ B_kemE := hKemE _ sc henc?
  refine legWP_letC fun _ hssEq => ?_; subst hssEq
  apply legWP_letC; intro _ _
  refine ⟨trivial, fun _ _ => ?_⟩
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct
    (checkBundleProvenanceExactHC S K_on _ _) _ rfl) fun _ _ => ?_
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct
    (spkHonIdealFromPeerHC S K_on _ _ _) _ rfl) fun _ _ => ?_
  apply legWP_letC; intro _ _
  refine ⟨trivial, fun dh1 hdh1 => ⟨trivial, fun dh2 hdh2 => ⟨trivial, fun dh3 hdh3 =>
    ⟨trivial, fun dh4Raw hdh4 => ?_⟩⟩⟩⟩
  have l1 := hDh _ dh1 hdh1; have l2 := hDh _ dh2 hdh2
  have l3 := hDh _ dh3 hdh3; have l4 := hDh _ dh4Raw hdh4
  refine legWP_letC fun dh4? hdh4? => ?_
  have l4Opt : optBytesLen dh4? ≤ B_dh := by
    rw [hdh4?]; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, Expr.eval]
    cases (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB? _).eval _ with
    | none => exact Nat.zero_le _
    | some _ => exact l4
  refine legWP_letC fun secrets hsecEq => ?_
  have hsecLen : secrets.length ≤ L_key := by
    rw [hsecEq]
    refine (prf_buildSecretsE_eval_len _ _ _ _ _ _).trans ?_
    change 32 + dh1.length + dh2.length + dh3.length + optBytesLen dh4? + sc.1.length ≤ L_key; omega
  refine ⟨trivial, fun _ _ => ⟨trivial, fun dhR hdhR => ?_⟩⟩
  have lR := hDh _ dhR hdhR
  refine legWP_bind
    (R := fun (drOut : (Bytes × Bytes × Bytes) × List (Bytes × (Bytes × Bytes × Bytes))) =>
      DrKeyBytes32 drOut.1 ∧ ∀ e ∈ drOut.2, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (by
      apply legWP_iteC; · exact fun dk hdk => ⟨hdk.toLe32, hBase.1⟩
      refine legWP_prf_hkdfRoC gAns B_spqr B_pt B_ct K_ro _ _ _
        (fun e he => ⟨(hBase.1 e he).2, hBase.1⟩) fun dk hdk => ⟨hdk.toLe32, fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | hm
      · exact ⟨hsecLen, hdk.toLe32⟩
      · exact hBase.1 e' hm)
    fun drOut ⟨hdk, hro'⟩ => ?_
  iterate 2 (refine legWP_letC fun _ h => ?_; subst h)
  refine legWP_bind
    (R := fun (rkOut : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) =>
      ∀ e ∈ rkOut.2, e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (by
      apply legWP_iteC; · exact fun _ _ _ _ => hBase.2
      refine legWP_prf_rootRoC gAns B_spqr B_pt B_ct K_ro _ _ _ _ (fun _ _ => hBase.2)
        fun rk1 ck1 hrk1 hck1 er' her' => ?_
      rcases List.mem_cons.mp her' with rfl | hm
      · exact ⟨hdk.1.trans hLrt.1, lR.trans hLrt.2, Nat.le_of_eq hrk1, Nat.le_of_eq hck1⟩
      · exact hBase.2 er' hm)
    fun _ hrt' => ?_
  iterate 2 (apply legWP_letC; intro _ _)
  refine legWP_letC fun _ hrtEq => ?_; subst hrtEq
  refine legWP_bind (R := fun _ => True)
    (legWP_iteC (fun _ _ _ _ => trivial) ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)
    fun _ _ => ?_
  iterate 2 (apply legWP_letC; intro _ _)
  refine ⟨⟨hdk.2.2, hcoins⟩, fun _ _ => ?_⟩
  apply legWP_caseOptC; · exact hNone
  intro _
  iterate 3 (apply legWP_letC; intro _ _)
  refine legWP_letC fun pl hpl => ?_
  have hPlDr : DrKeyBytes32 (payloadDrKey pl) := by rw [hpl]; exact hdk
  have hPlRo : ∀ e ∈ payloadRoList pl, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2 := by rw [hpl]; exact hro'
  have hPlRt : ∀ e ∈ payloadRootList pl,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2 := by rw [hpl]; exact hrt'
  apply legWP_iteC
  · refine legWP_letC fun msgPlain hmp => ?_
    have hPlain : msgPlain.length ≤ B_pt := by
      rw [hmp]; dsimp only [Expr.eval]; split_ifs <;> [exact hm0; exact hm1]
    cases allowPause with
    | false =>
        refine fun _ _ => ⟨hPlain, fun _ _ => legWP_bind
          (finishCpaHC_legWP gAns B_spqr B_pt B_ct fhst sh _ _ _ _ _ hPlDr hPlRo hPlRt hSh)
          fun _ hr' => ⟨hr'.2, hr'.1⟩⟩
    | true =>
        apply legWP_iteC
        · exact ⟨hSh, hPlDr, hPlRo, hPlRt, hBase⟩
        · refine fun _ _ => ⟨hPlain, fun _ _ => legWP_bind
            (finishCpaHC_legWP gAns B_spqr B_pt B_ct fhst sh _ _ _ _ _ hPlDr hPlRo hPlRt hSh)
            fun _ hr' => ⟨hr'.2, hr'.1⟩⟩
  · refine legWP_bind (R := fun _ => True)
      (legWP_iteC (fun _ _ => trivial) ⟨trivial, fun _ _ => trivial⟩) fun _ _ => ?_
    exact ⟨hm0, fun _ _ => legWP_bind
      (finishCpaHC_legWP gAns B_spqr B_pt B_ct fhst sh _ _ _ _ _ hPlDr hPlRo hPlRt hSh)
      fun _ hr' => ⟨hr'.2, hr'.1⟩⟩

private theorem cpaResumeHC_legWP {L_key : ℕ}
    (cs : cpaStTy.denote) (sh : idealShadowTy.denote) (pl : cpaPayloadTy.denote) (ct? : Option Bytes)
    (hPlDr : DrKeyBytes32 (payloadDrKey pl))
    (hPlRo : ∀ e ∈ payloadRoList pl, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (hPlRt : ∀ e ∈ payloadRootList pl,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (hSh : IdealShadowDrOk sh) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) cpaResumeHC
      (.cons (cs, sh) (.cons pl (.cons ct? .nil)))
      (fun r => PrfRoInv L_key r.2.1.2.2.1.1 ∧ IdealShadowDrOk r.2.2) := by
  unfold cpaResumeHC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  iterate 4 (refine legWP_letC fun _ h => ?_; subst h)
  exact legWP_bind (finishCpaHC_legWP gAns B_spqr B_pt B_ct _ _ _ _ _ _ _ hPlDr hPlRo hPlRt hSh)
    fun _ hres => hres

set_option maxHeartbeats 600000 in
private theorem cpaRecvKC_legWP {L_key B_dh B_kemD : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemD : ∀ q ss, gAns .kemDecaps q (some ss) → ss.length ≤ B_kemD)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hBase : PrfRoInv L_key ((v fhst).eval ρ).1.1) (hSh : IdealShadowDrOk ((v sh).eval ρ))
    (hLro : 32 + 4 * B_dh + B_kemD ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpq : ((v x).eval ρ).2.2.2.2.2.1.length ≤ B_spqr)
    (hct : ((v x).eval ρ).2.2.2.2.2.2.length ≤ B_ct) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (cpaRecvKC S K_on K_ro opk fhst x sh) ρ
      (fun r => PrfRoInv L_key r.2.1.1) := by
  unfold cpaRecvKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaRecvKC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, findMV]
  iterate 2 (refine legWP_letC fun _ h => ?_; subst h)
  apply legWP_letC; intro _ _
  iterate 2 (refine legWP_letC fun _ h => ?_; subst h)
  iterate 2 (apply legWP_letC; intro _ _)
  apply legWP_iteC; · exact hBase
  apply legWP_iteC; · exact hBase
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (koskSenderOkC S K_on _ _) _ rfl)
    fun _ _ => ?_
  apply legWP_iteC; · exact hBase
  apply legWP_caseOptC; · exact hBase
  intro _; apply legWP_caseOptC; · exact hBase
  intro _
  iterate 2 (apply legWP_letC; intro _ _)
  refine legWP_bind (R := fun _ => True) (by
    cases opk with
    | false => trivial
    | true => exact legWP_caseOptC trivial fun _ => legWP_iteC trivial trivial) fun _ _ => ?_
  apply legWP_caseSumC; · intro _; exact hBase
  intro _; apply legWP_letC; intro _ _
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  apply legWP_iteC; · exact hBase
  refine ⟨trivial, fun ss? hss? => ?_⟩
  apply legWP_caseOpt_eq; · intro _; exact hBase
  intro ss hssEq
  have hssEq' : ss? = some ss := hssEq; subst hssEq'
  have hssLen : ss.length ≤ B_kemD := hKemD _ ss hss?
  apply legWP_letC; intro _ _
  refine legWP_letC fun _ h => ?_; subst h
  refine ⟨trivial, fun dh1 hdh1 => ⟨trivial, fun dh2 hdh2 => ⟨trivial, fun dh3 hdh3 => ?_⟩⟩⟩
  have l1 := hDh _ dh1 hdh1; have l2 := hDh _ dh2 hdh2; have l3 := hDh _ dh3 hdh3
  refine legWP_bind (R := fun (dh4? : Option Bytes) => optBytesLen dh4? ≤ B_dh)
    (by
      apply legWP_caseOptC; · exact Nat.zero_le _
      intro _; exact ⟨trivial, fun dh4 hdh4 => hDh _ dh4 hdh4⟩)
    fun dh4? l4Opt => ?_
  refine legWP_letC fun secrets hsecEq => ?_
  have hsecLen : secrets.length ≤ L_key := by
    rw [hsecEq]
    refine (prf_buildSecretsE_eval_len _ _ _ _ _ _).trans ?_
    change 32 + dh1.length + dh2.length + dh3.length + optBytesLen dh4? + ss.length ≤ L_key; omega
  iterate 3 (apply legWP_letC; intro _ _)
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (findHonestC S K_on _ _) _ rfl)
    fun _ _ => ?_
  iterate 4 (apply legWP_letC; intro _ _)
  refine legWP_bind (legWP_findM fun _ _ =>
    legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (matchIdealHC _ _ _ _ _ _) _ rfl) fun m2 hm2 => ?_
  refine legWP_letC fun matched? hmEq => ?_
  have hMatchOk : ∀ s0, matched? = some s0 → DrKeyBytes32 (iasDrKeyVal s0) := by
    intro s0 hs0; rw [hmEq] at hs0
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, Expr.eval] at hs0
    cases hm2Eq : m2 with
    | none => rw [hm2Eq] at hs0; cases hs0
    | some p => rw [hm2Eq] at hs0; cases hs0; exact hSh p (hm2 p hm2Eq)
  refine legWP_bind
    (R := fun (drOut : (Bytes × Bytes × Bytes) × List (Bytes × (Bytes × Bytes × Bytes))) =>
      DrKeyBytes32 drOut.1 ∧ ∀ e ∈ drOut.2, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (by
      apply legWP_caseOpt_eq
      · intro _
        apply legWP_iteC; · exact fun dk hdk => ⟨hdk.toLe32, hBase.1⟩
        refine legWP_prf_hkdfRoC gAns B_spqr B_pt B_ct K_ro _ _ _
          (fun e he => ⟨(hBase.1 e he).2, hBase.1⟩) fun dk hdk => ⟨hdk.toLe32, fun e' he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | hm
        · exact ⟨hsecLen, hdk.toLe32⟩
        · exact hBase.1 e' hm
      · intro s0 hmOpt; exact ⟨hMatchOk s0 hmOpt, hBase.1⟩)
    fun _ ⟨hdk, hro'⟩ => ?_
  iterate 2 (refine legWP_letC fun _ h => ?_; subst h)
  refine ⟨trivial, fun dhR hdhR => ?_⟩
  have lR := hDh _ dhR hdhR
  refine legWP_bind (R := fun _ => True)
    (legWP_caseOptC trivial fun _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩) fun _ _ => ?_
  refine legWP_bind
    (R := fun (rkOut : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) =>
      ∀ e ∈ rkOut.2, e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (by
      apply legWP_caseOptC
      · apply legWP_iteC; · exact fun _ _ _ _ => hBase.2
        refine legWP_prf_rootRoC gAns B_spqr B_pt B_ct K_ro _ _ _ _ (fun _ _ => hBase.2)
          fun rk1 ck1 hrk1 hck1 er' her' => ?_
        rcases List.mem_cons.mp her' with rfl | hm
        · exact ⟨hdk.1.trans hLrt.1, lR.trans hLrt.2, Nat.le_of_eq hrk1, Nat.le_of_eq hck1⟩
        · exact hBase.2 er' hm
      · intro _; exact legWP_iteC hBase.2 (fun _ _ _ _ => hBase.2))
    fun _ hrt' => ?_
  iterate 2 (apply legWP_letC; intro _ _)
  refine legWP_letC fun _ hrtEq => ?_; subst hrtEq
  refine legWP_bind (R := fun _ => True)
    (legWP_caseOptC
      (legWP_iteC (fun _ _ _ _ => trivial) ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)
      (fun _ => legWP_iteC trivial (fun _ _ _ _ => trivial))) fun _ _ => ?_
  iterate 2 (apply legWP_letC; intro _ _)
  refine ⟨⟨hdk.2.2, hpq⟩, fun _ _ => ?_⟩
  refine legWP_letC fun _ h => ?_; subst h
  apply legWP_caseOptC; · exact hBase
  intro _
  iterate 2 (apply legWP_letC; intro _ _)
  refine legWP_bind (R := fun _ => True)
    (legWP_caseOptC
      (legWP_iteC (fun _ _ => trivial) ⟨trivial, fun _ _ => trivial⟩)
      (fun _ => legWP_iteC trivial (legWP_iteC
        (legWP_letC fun _ _ => legWP_caseOptC (fun _ _ => trivial) fun _ => trivial)
        (fun _ _ => trivial)))) fun _ _ => ?_
  iterate 3 (apply legWP_letC; intro _ _)
  refine legWP_letC fun _ h => ?_; subst h
  refine legWP_bind (R := fun _ => True)
    (legWP_iteC trivial (legWP_iteC trivial ⟨hct, fun _ _ => trivial⟩)) fun _ _ => ?_
  apply legWP_caseOptC; · exact hBase
  intro _
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (findHonestC S K_on _ _) _ rfl)
    fun _ _ => ?_
  apply legWP_letC; intro _ _
  iterate 2 (refine legWP_letC fun _ h => ?_; subst h)
  cases opk <;> exact ⟨hro', hrt'⟩

end LegWPLemmas

/-! ## 3. Atomic Fixed-Cache Evaluators, `syncFixedShadowRespC`, & Per-Arm `CompOK` Lemmas -/

private theorem fixedRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = prfRoList (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  rw [fixedRoCacheE, liftExpr1_eval, projVal_fhst_base, ← prfRoList_projVal]; rfl

private theorem fixedRootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = prfRootList (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  rw [fixedRootRoCacheE, liftExpr1_eval, projVal_fhst_base, ← prfRootList_projVal]; rfl

private theorem fixedSetRoCacheE_ro {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    prfRoList (projVal authHybridStateFixedTy ((fixedSetRoCacheE fhstE roE).eval ρ)).1.1 = roE.eval ρ := by
  rw [fixedSetRoCacheE, liftExpr2_eval, projVal_fhst_base, ← prfRoList_projVal]; rfl

private theorem fixedSetRoCacheE_root {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    prfRootList (projVal authHybridStateFixedTy ((fixedSetRoCacheE fhstE roE).eval ρ)).1.1 =
      prfRootList (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  rw [fixedSetRoCacheE, liftExpr2_eval, projVal_fhst_base, projVal_fhst_base,
    ← prfRootList_projVal, ← prfRootList_projVal]; rfl

private theorem fixedSetRootRoCacheE_ro {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    prfRoList (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE fhstE rtE).eval ρ)).1.1 =
      prfRoList (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  rw [fixedSetRootRoCacheE, liftExpr2_eval, projVal_fhst_base, projVal_fhst_base,
    ← prfRoList_projVal, ← prfRoList_projVal]; rfl

private theorem fixedSetRootRoCacheE_root {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    prfRootList (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE fhstE rtE).eval ρ)).1.1 = rtE.eval ρ := by
  rw [fixedSetRootRoCacheE, liftExpr2_eval, projVal_fhst_base, ← prfRootList_projVal]; rfl

private theorem syncFixedShadowRespC_compOK (A : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authFixedAtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRo : PrfRoInv L_key (projVal authHybridStateFixedTy (rsfE.eval ρ).2).1.1)
    (hAvl : RoBothAvlInv L_key m hBnd (roBothE.eval ρ)) :
    CompOK pqAuthPrimIface A (AuthDomShort B_spqr B_pt B_ct)
      (syncFixedShadowRespC cap rsfE roBothE) ρ
      (fun out => PrfRoBox L_key (projVal authHybridStateFixedTy out.2.1).1.1 ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2) := by
  unfold syncFixedShadowRespC
  apply CompOK.letC
  refine CompOK.bind (syncRoBothC_compOK A _ cap _ _ _ _ hAvl
    (fun kv hkv => by rw [fixedRoCacheE_eval] at hkv; exact hRo.1 kv (mem_of_head_eq_some hkv))
    (fun kv hkv => by
      rw [fixedRootRoCacheE_eval] at hkv; have h := hRo.2 kv (mem_of_head_eq_some hkv)
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩))
    fun _ hboth' => CompOK.ret ⟨⟨hRo⟩, hboth'⟩

private theorem roFixedShadowArmC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface)
    (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (ReductionDsl.PB 192)) (ρ : Env Γ)
    (hRo : PrfRoInv L_key (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.1)
    (hAvl : RoBothAvlInv L_key m hBnd (fsE.eval ρ).2) (hsec : (secE.eval ρ).length ≤ L_key) :
    CompOK Ai.toIface A Q (roFixedShadowArmC Ai cap fsE secE) ρ
      (fun v0 => PrfRoBox L_key (projVal authHybridStateFixedTy v0.2.1).1.1 ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roFixedShadowArmC
  apply CompOK.letC
  refine CompOK.ite (fun _ => CompOK.ret ⟨⟨hRo⟩, hAvl.mono le_rfl (Nat.le_succ m) (by omega)⟩)
    fun _ => CompOK.bind (roShadowStepC_compOK Ai A Q cap
      (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
      (.cons (fsE.eval ρ, secE.eval ρ) ρ) hAvl.1 hsec) fun step hro => CompOK.ret ?_
  have hroMem := hro.2.2; rw [fixedRoCacheE_eval] at hroMem
  refine ⟨⟨⟨fun kv hkv => ?_, fun kv hkv => ?_⟩⟩, hro.2.1, hAvl.2.mono le_rfl (Nat.le_succ m) (by omega)⟩
  · change kv ∈ prfRoList (projVal authHybridStateFixedTy ((fixedSetRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)).1.1 at hkv
    rw [fixedSetRoCacheE_ro] at hkv
    rcases hroMem kv hkv with hm | ⟨heq, hdk⟩
    · exact hRo.1 kv hm
    · rw [heq]; exact ⟨hsec, hdk⟩
  · change kv ∈ prfRootList (projVal authHybridStateFixedTy ((fixedSetRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)).1.1 at hkv
    rw [fixedSetRoCacheE_root] at hkv; exact hRo.2 kv hkv

private theorem roRootFixedShadowArmC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface)
    (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32))) (ρ : Env Γ)
    (hRo : PrfRoInv L_key (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.1)
    (hAvl : RoBothAvlInv L_key m hBnd (fsE.eval ρ).2)
    (hrk : (inpE.eval ρ).1.length ≤ L_key) (hdh : (inpE.eval ρ).2.length ≤ L_key) :
    CompOK Ai.toIface A Q (roRootFixedShadowArmC Ai cap fsE inpE) ρ
      (fun v0 => PrfRoBox L_key (projVal authHybridStateFixedTy v0.2.1).1.1 ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roRootFixedShadowArmC
  apply CompOK.letC
  refine CompOK.ite (fun _ => CompOK.ret ⟨⟨hRo⟩, hAvl.mono le_rfl (Nat.le_succ m) (by omega)⟩)
    fun _ => CompOK.bind (roRootShadowStepC_compOK Ai A Q cap
      (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
      (.cons (fsE.eval ρ, inpE.eval ρ) ρ) hAvl.2 ⟨hrk, hdh⟩) fun step hrt => CompOK.ret ?_
  have hrtMem := hrt.2.2; rw [fixedRootRoCacheE_eval] at hrtMem
  refine ⟨⟨⟨fun kv hkv => ?_, fun kv hkv => ?_⟩⟩, hAvl.1.mono le_rfl (Nat.le_succ m) (by omega), hrt.2.1⟩
  · change kv ∈ prfRoList (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)).1.1 at hkv
    rw [fixedSetRootRoCacheE_ro] at hkv; exact hRo.1 kv hkv
  · change kv ∈ prfRootList (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)).1.1 at hkv
    rw [fixedSetRootRoCacheE_root] at hkv
    rcases hrtMem kv hkv with hm | ⟨heq, hdk⟩
    · exact hRo.2 kv hm
    · rw [heq]; exact ⟨hrk, hdh, hdk⟩

private theorem cpaBaseShadowArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct cap : ℕ)
    (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hstep : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ arg) (ρ : Env Δ),
      LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) (step fhst x) ρ
        (fun r => prfRoList r.2.1.1 = prfRoList ((v fhst).eval ρ).1.1 ∧
          prfRootList r.2.1.1 = prfRootList ((v fhst).eval ρ).1.1))
    {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (xv : (embedTy arg).denote) (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (ρ : Env Γ) (hs : CpaRoBothInv L_key m hBnd s) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shadowArmC (sh := shA) (cpaBaseArmC S step)) (.cons xv (.cons s ρ)) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A
        (wireEval (shadowArmC (sh := shA) (cpaBaseArmC S step)) (.cons xv (.cons s ρ))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2 := by
  refine CompOK.out (CompOK.shadowArmC
    (R := fun (p : (authCodec S).R.denote × ((embedTy cpaStTy).denote × roBothAvlTy.denote)) =>
      PrfRoBox L_key (projVal cpaStTy p.2.1).2.2.1.1 ∧ RoBothAvlInv L_key m hBnd p.2.2)
    ?_ fun _ hp => ⟨hp.1, hp.2.mono le_rfl (Nat.le_succ m) (by omega), hs.sh_box⟩)
  unfold cpaBaseArmC
  let stepC : Comp pqxdhOps pqPrimIface [.prod authHybridStateFixedTy arg] RSF :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
    step fhst x
  refine CompOK.bind
    (liftAuthPrim1_of_legWP A B_spqr B_pt B_ct stepC (.pair (.snd (.snd (.fst .v1))) .v0)
      (.cons xv (.cons s.1 ρ)) (hstep _ _ _))
    fun r hpr => CompOK.ret ⟨⟨⟨
      (fun e he => by change e ∈ prfRoList (projVal RSF r).2.1.1 at he; rw [hpr.1] at he; exact hs.baseInv.1 e he),
      (fun e he => by change e ∈ prfRootList (projVal RSF r).2.1.1 at he; rw [hpr.2] at he; exact hs.baseInv.2 e he)⟩⟩,
      hs.avl_ok⟩

private theorem cpaRoShadowArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (sec : Bytes)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s) (hsec : sec.length ≤ L_key) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [ReductionDsl.PB 192, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
      shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
    compQFit A (AuthDomShort B_spqr B_pt B_ct) arm (.cons sec (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval arm (.cons sec (.cons s (.cons qV .nil)))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 :=
  CompOK.out (CompOK.shadowArmC
    (R := fun (p : (authCodec S).R.denote × ((embedTy cpaStTy).denote × roBothAvlTy.denote)) =>
      PrfRoBox L_key (projVal cpaStTy p.2.1).2.2.1.1 ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) p.2.2)
    (CompOK.bind
      (roFixedShadowArmC_compOK aiAuthPrim A (AuthDomShort B_spqr B_pt B_ct) F.K_cap
        (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0 (.cons sec (.cons s.1 (.cons qV .nil)))
        hs.baseInv hs.avl_ok hsec)
      fun _ hv0 => CompOK.ret ⟨hv0.1, hv0.2⟩)
    fun _ hp => ⟨hp.1, hp.2, hs.sh_box⟩)

private theorem cpaRoRootShadowArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (rk dh : Bytes)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s)
    (hrk : rk.length ≤ L_key) (hdh : dh.length ≤ L_key) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA,
          (authCodec S).Q]
        (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
      shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
    compQFit A (AuthDomShort B_spqr B_pt B_ct) arm (.cons (rk, dh) (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval arm (.cons (rk, dh) (.cons s (.cons qV .nil)))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 :=
  CompOK.out (CompOK.shadowArmC
    (R := fun (p : (authCodec S).R.denote × ((embedTy cpaStTy).denote × roBothAvlTy.denote)) =>
      PrfRoBox L_key (projVal cpaStTy p.2.1).2.2.1.1 ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) p.2.2)
    (CompOK.bind
      (roRootFixedShadowArmC_compOK aiAuthPrim A (AuthDomShort B_spqr B_pt B_ct) F.K_cap
        (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0 (.cons (rk, dh) (.cons s.1 (.cons qV .nil)))
        hs.baseInv hs.avl_ok hrk hdh)
      fun _ hv0 => CompOK.ret ⟨hv0.1, hv0.2⟩)
    fun _ hp => ⟨hp.1, hp.2, hs.sh_box⟩)

private theorem cpaRecvArmC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authRecvQAtomicTy.denote) (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s)
    (hpq : xv.2.2.2.2.2.1.length ≤ B_spqr) (hct : xv.2.2.2.2.2.2.length ≤ B_ct) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (cpaRecvArmC S F opk (Γ := [(authCodec S).Q])) (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
        (wireEval (cpaRecvArmC S F opk (Γ := [(authCodec S).Q])) (.cons xv (.cons s (.cons qV .nil)))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  unfold cpaRecvArmC
  let ρPre : Env [authRecvQAtomicTy, .prod (embedTy cpaStTy) roBothAvlTy, shA, (authCodec S).Q] :=
    .cons xv (.cons s.1 (.cons s.2 (.cons qV .nil)))
  let preC : Comp pqxdhOps pqPrimIface
      [.prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] (.prod RSF idealShadowTy) :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun fhst =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (cpaRecvKC S F.K_on F.K_ro opk fhst x sh) fun r =>
    .ret (.pair (v r) (v sh))
  have hLeg : LegWP (pullAns (authPrimAnsAG capG)) (LegDomShort B_spqr B_pt B_ct) preC
      (.cons (projVal (.prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy)
        ((.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2 : Expr pqAtomicOps _ _).eval ρPre)) .nil)
      (fun p => PrfRoInv L_key p.1.2.1.1 ∧ IdealShadowDrBox p.2) := by
    dsimp only [preC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
    iterate 3 (refine legWP_letC fun _ h => ?_; subst h)
    exact legWP_bind (cpaRecvKC_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
      (pullAns_x25519_le capG) (pullAns_kemDecaps_le capG)
      S F.K_on F.K_ro opk _ _ _ _ hs.baseInv hs.sh_ok hLd hLrt hpq hct) fun _ hr => ⟨hr, hs.sh_box⟩
  exact CompOK.out (CompOK.shadowBind2C
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct preC
      (.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2) ρPre hLeg)
    (fun out hout => syncFixedShadowRespC_compOK (authPrimAnsAG capG) B_spqr B_pt B_ct F.K_cap
      .v0 (.snd .v2) (.cons out.1 (.cons xv (.cons s.1 (.cons qV .nil)))) hout.1 hs.avl_ok)
    (fun _ hout _ hrv => CompOK.ret ⟨hrv.1, hrv.2, hout.2⟩))

private theorem cpaSendPostArm_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authSendQAtomicTy.denote) (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s)
    (hm0 : xv.2.2.2.1.length ≤ B_pt) (hm1 : xv.2.2.2.2.length ≤ B_pt) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [authSendQAtomicTy, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
      shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy cpaStTy))
        (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s0 =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v s0)) fun idx =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (v s0))) fun ns =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (v s0))) fun fhst =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
             (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v rs)) fun r =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (v r)
             (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
             (fun _ => .ret (.pair (.pair _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aNone
               (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
            (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG) (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  intro arm
  let ρPre : Env [authSendQAtomicTy, .prod (embedTy cpaStTy) roBothAvlTy, shA, (authCodec S).Q] :=
    .cons xv (.cons s.1 (.cons s.2 (.cons qV .nil)))
  let preC : Comp pqxdhOps pqPrimIface [.prod (.prod cpaStTy sendQTy) idealShadowTy]
      (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy cpaStTy) idealShadowTy) :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s0 =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v s0)) fun idx =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (v s0))) fun ns =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (v s0))) fun fhst =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
      (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v rs)) fun r =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (v r)
      (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
      (fun _ => .ret (.pair (.pair _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aNone
        (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs))))
  have hLeg : LegWP (pullAns (authPrimAnsAG capG)) (LegDomShort B_spqr B_pt B_ct) preC
      (.cons (projVal (.prod (.prod cpaStTy sendQTy) idealShadowTy)
        ((.pair (.pair (.fst .v1) .v0) .v2 : Expr pqAtomicOps _ _).eval ρPre)) .nil)
      (fun p => PrfRoInv L_key p.1.2.2.2.1.1 ∧ IdealShadowDrBox p.2) := by
    dsimp only [preC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
    iterate 6 (refine legWP_letC fun _ h => ?_; subst h)
    refine legWP_bind (cpaSendSlotKB_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
      (pullAns_x25519_le capG) (pullAns_kemEncaps_le capG)
      S F.K_on F.K_ro opk false _ _ _ _ _ _ hs.baseInv hs.sh_ok hLe hLrt hm0 hm1) fun rs hrs => ?_
    refine legWP_letC fun _ hrEq => ?_; subst hrEq
    exact legWP_caseSum_eq
      (fun d h1 => by have h1' : rs.1 = .inl d := h1; have h2 := hrs.2; rw [h1'] at h2; exact ⟨h2, ⟨hrs.1⟩⟩)
      (fun _ _ => ⟨hs.baseInv, ⟨hrs.1⟩⟩)
  exact CompOK.out (CompOK.shadowBindC
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct preC
      (.pair (.pair (.fst .v1) .v0) .v2) ρPre hLeg)
    fun out hout => CompOK.bind (syncRoBothC_compOK (authPrimAnsAG capG) _ F.K_cap
      (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
      (.snd .v2) (.cons out.1 (.cons xv (.cons s.1 (.cons qV .nil)))) hs.avl_ok
      (fun kv hkv => by rw [fixedRoCacheE_eval] at hkv; exact hout.1.1 kv (mem_of_head_eq_some hkv))
      (fun kv hkv => by
        rw [fixedRootRoCacheE_eval] at hkv; have h := hout.1.2 kv (mem_of_head_eq_some hkv)
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩))
      fun _ hboth' => CompOK.ret ⟨⟨hout.1⟩, hboth', hout.2⟩)

private theorem cpaSendPreArm_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authSendQAtomicTy.denote) (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s)
    (hm0 : xv.2.2.2.1.length ≤ B_pt) (hm1 : xv.2.2.2.2.length ≤ B_pt) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [authSendQAtomicTy, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
        (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
          (.prod (.prod (ReductionDsl.PB authMaxAdLen)
              (.prod (ReductionDsl.PB authMaxMsgLen) (ReductionDsl.PB authMaxMsgLen)))
            (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))) :=
      .bind (.ret (.fst .v1))
        (.bind (.ret (.snd .v2))
          (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s0 =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v s0)) fun idx =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (v s0))) fun ns =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (v s0))) fun fhst =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
                 (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v rs)) fun r =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (v r)
                 (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))) (.snd (v rs))))
                 (fun p => .ret (.pair (.inr (.pair (.fst (v p))
                   (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p))))))) (.snd (v rs)))))
              (.pair (.pair (.fst .v1) .v2) .v0))
            (.caseSum (.fst .v0)
              (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
                  (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
                (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
              (.ret (.inr (.pair (.fst .v0)
                (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1)))))))))
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ v ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG) (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      Sum.elim
        (fun u => CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
        (fun u => CpaPayloadRoOk L_key u.2.1 ∧ CpaRoBothInv L_key m hBnd u.2.2) v := by
  intro arm
  let sumTy : Ty pqSig :=
    .sum (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy cpaStTy)
      (.prod (.prod (B authMaxAdLen) (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
        (.prod cpaPayloadTy cpaStTy))
  let preC : Comp pqxdhOps pqPrimIface [.prod (.prod cpaStTy sendQTy) idealShadowTy] (.prod sumTy idealShadowTy) :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s0 =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v s0)) fun idx =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (v s0))) fun ns =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (v s0))) fun fhst =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
      (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (v rs)) fun r =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (v r)
      (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))) (.snd (v rs))))
      (fun p => .ret (.pair (.inr (.pair (.fst (v p))
        (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p))))))) (.snd (v rs))))
  let ρLift : Env [shA, .prod (embedTy cpaStTy) roBothAvlTy, authSendQAtomicTy,
      .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] :=
    .cons s.2 (.cons s.1 (.cons xv (.cons s (.cons qV .nil))))
  have hLeg : LegWP (pullAns (authPrimAnsAG capG)) (LegDomShort B_spqr B_pt B_ct) preC
      (.cons (projVal (.prod (.prod cpaStTy sendQTy) idealShadowTy)
        ((.pair (.pair (.fst .v1) .v2) .v0 : Expr pqAtomicOps _ _).eval ρLift)) .nil)
      (fun out => IdealShadowDrBox out.2 ∧
        match out.1 with
        | .inl d => PrfRoInv L_key d.2.2.2.1.1
        | .inr p =>
            DrKeyBytes32 (payloadDrKey p.2.1) ∧
            (∀ e ∈ payloadRoList p.2.1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2) ∧
            (∀ e ∈ payloadRootList p.2.1,
              e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2) ∧
            PrfRoBox L_key p.2.2.2.2.1.1) := by
    dsimp only [preC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
    iterate 6 (refine legWP_letC fun _ h => ?_; subst h)
    refine legWP_bind (cpaSendSlotKB_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
      (pullAns_x25519_le capG) (pullAns_kemEncaps_le capG)
      S F.K_on F.K_ro opk true _ _ _ _ _ _ hs.baseInv hs.sh_ok hLe hLrt hm0 hm1) fun rs hrs => ?_
    refine legWP_letC fun _ hrEq => ?_; subst hrEq
    exact legWP_caseSum_eq
      (fun d h1 => by have h1' : rs.1 = .inl d := h1; have h2 := hrs.2; rw [h1'] at h2; exact ⟨⟨hrs.1⟩, h2⟩)
      (fun p h1 => by have h1' : rs.1 = .inr p := h1; have h2 := hrs.2; rw [h1'] at h2; exact ⟨⟨hrs.1⟩, h2.1, h2.2.1, h2.2.2.1, ⟨h2.2.2.2⟩⟩)
  refine CompOK.out (CompOK.letC (CompOK.letC (CompOK.bind
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct preC
      (.pair (.pair (.fst .v1) .v2) .v0) ρLift hLeg)
    fun r hr => CompOK.caseSum (fun d hd => ?_) (fun p hp => ?_))))
  · have hd' : r.1 = .inl d := hd
    have hdP : (projVal (.prod sumTy idealShadowTy) r).1 =
        .inl (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy cpaStTy) d) := by
      change projVal sumTy r.1 = _; rw [hd']; rfl
    have hRoD : PrfRoInv L_key (projVal cpaStTy d.2).2.2.1.1 := by have h2 := hr.2; rw [hdP] at h2; exact h2
    exact CompOK.bind (syncRoBothC_compOK (authPrimAnsAG capG) _ F.K_cap
      (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
      (.snd .v3) (.cons d (.cons r ρLift)) hs.avl_ok
      (fun kv hkv => by rw [fixedRoCacheE_eval] at hkv; exact hRoD.1 kv (mem_of_head_eq_some hkv))
      (fun kv hkv => by
        rw [fixedRootRoCacheE_eval] at hkv; have h := hRoD.2 kv (mem_of_head_eq_some hkv)
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩))
      fun _ hboth' => CompOK.ret ⟨⟨hRoD⟩, hboth', hr.1⟩
  · have hp' : r.1 = .inr p := hp
    have hpP : (projVal (.prod sumTy idealShadowTy) r).1 =
        .inr (projVal (.prod (.prod (B authMaxAdLen) (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
          (.prod cpaPayloadTy cpaStTy)) p) := by
      change projVal sumTy r.1 = _; rw [hp']; rfl
    have h2 := hr.2; rw [hpP] at h2
    exact CompOK.ret ⟨⟨⟨h2.1, h2.2.1, h2.2.2.1⟩⟩, ⟨h2.2.2.2, hs.avl_ok, hr.1⟩⟩

/-! ## 4. Six Phases on `aeadCpa1KeyKindProgH` & Canonical `canonAuCpaR2` -/

theorem cpaKindInitC_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key : ℕ)
    (S : Setup) (b : QueryBudget) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shadowInitC (sh := shA) (cpaKindInitC S b) .nil) (.cons () .nil) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A
        (wireEval (shadowInitC (sh := shA) (cpaKindInitC S b) .nil) (.cons () .nil)),
      CpaRoBothInv L_key 0 0 out.2 := by
  have hInit : LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) (cpaInitC S b.q_total)
      (.cons () .nil) (fun u => prfRoList u.2.2.2.1.1 = [] ∧ prfRootList u.2.2.2.1.1 = []) := by
    unfold cpaInitC
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim, LegWP]
    exact fun _ _ => ⟨rfl, rfl⟩
  unfold cpaKindInitC
  refine CompOK.out (CompOK.shadowInitC
    (R := fun (p : Unit × ((embedTy cpaStTy).denote × roBothAvlTy.denote)) =>
      PrfRoBox L_key (projVal cpaStTy p.2.1).2.2.1.1 ∧ RoBothAvlInv L_key 0 0 p.2.2)
    (CompOK.bind (CompOK.of_pair (legWP_sound A B_spqr B_pt B_ct (cpaInitC S b.q_total) (.cons () .nil) hInit))
      fun v0 hEmpty =>
        let ρ1 : Env [.prod .unit (embedTy cpaStTy), .unit] := .cons v0 (.cons () .nil)
        CompOK.ret ⟨⟨⟨
          (fun e he => by change e ∈ prfRoList (projVal (.prod .unit cpaStTy) v0).2.2.2.1.1 at he; rw [hEmpty.1] at he; cases he),
          (fun e he => by change e ∈ prfRootList (projVal (.prod .unit cpaStTy) v0).2.2.2.1.1 at he; rw [hEmpty.2] at he; cases he)⟩⟩,
          roBothAvlInv_empty L_key ρ1⟩)
    fun _ hp => ⟨hp.1, hp.2, ⟨fun _ he => nomatch he⟩⟩)

theorem cpaKindChDoneC_compQFit (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (bOut : Bool) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shadowFstC cpaKindChDoneC) (.cons s (.cons bOut .nil)) :=
  compQFit_shadowFstC A (AuthDomShort B_spqr B_pt B_ct)
    (compQFit_dropShadow1_noVarLen A B_spqr B_pt B_ct cpaDefaultChC rfl s.1 (.cons bOut .nil))

theorem cpaKindFinishC_compQFit (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (bOut : Bool) (y : Option Bytes) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shadowFstC (cpaKindFinishC S F)) (.cons s (.cons bOut (.cons y .nil))) :=
  compQFit_shadowFstC A (AuthDomShort B_spqr B_pt B_ct)
    (compQFit_dropShadow1_noVarLen A B_spqr B_pt B_ct (cpaFinishC S F.K_on) rfl s.1 (.cons bOut (.cons y .nil)))

theorem cpaKindResumeC_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (pl : (embedTy cpaPayloadTy).denote) (y : (Ty.opt (ReductionDsl.PB authMaxWireLen)).denote)
    (hs : CpaRoBothInv L_key m hBnd s) (hpl : CpaPayloadRoOk L_key pl) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct) (cpaKindResumeC S) (.cons s (.cons pl (.cons y .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval (cpaKindResumeC S) (.cons s (.cons pl (.cons y .nil)))),
      CpaRoBothInv L_key m hBnd out.2 := by
  let ρL : Env [.prod cpaStTy idealShadowTy, cpaPayloadTy, .opt (B authMaxWireLen)] :=
    .cons (projVal (.prod cpaStTy idealShadowTy) (s.1.1, s.2))
      (.cons (projVal cpaPayloadTy pl) (.cons (projVal (.opt (B authMaxWireLen)) y) .nil))
  have hRes := legWP_sound A B_spqr B_pt B_ct cpaResumeHC ρL
    (cpaResumeHC_legWP (pullAns A) B_spqr B_pt B_ct (projVal cpaStTy s.1.1) (projVal idealShadowTy s.2)
      (projVal cpaPayloadTy pl) (projVal (.opt (B authMaxWireLen)) y)
      hpl.val.1 hpl.val.2.1 hpl.val.2.2 hs.sh_ok)
  have hEnv : embedEnv ρL = .cons (s.1.1, s.2) (.cons pl (.cons y .nil)) := by
    dsimp only [ρL, embedEnv]; rw [embedVal_projVal, embedVal_projVal, embedVal_projVal]
  rw [hEnv] at hRes
  have hRenOf : ∀ (c0 : Comp pqAtomicOps pqAuthPrimIface
        [.prod (embedTy cpaStTy) shA, embedTy cpaPayloadTy, .opt (ReductionDsl.PB authMaxWireLen)]
        (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy)
          (.prod (embedTy cpaStTy) shA))),
      (compQFit A (AuthDomShort B_spqr B_pt B_ct) c0 (.cons (s.1.1, s.2) (.cons pl (.cons y .nil))) ∧
        ∀ r ∈ gsupp pqAuthPrimIface A (wireEval c0 (.cons (s.1.1, s.2) (.cons pl (.cons y .nil)))),
          PrfRoInv L_key (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
              (.prod cpaStTy idealShadowTy)) r).2.1.2.2.1.1 ∧
            IdealShadowDrOk (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
              (.prod cpaStTy idealShadowTy)) r).2.2) →
      CompOK pqAuthPrimIface A (AuthDomShort B_spqr B_pt B_ct)
        (compRename (skipShadowRen (σH := .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) c0)
        (.cons (s.1.1, s.2) (.cons s (.cons pl (.cons y .nil))))
        (fun r => PrfRoBox L_key (projVal cpaStTy r.2.1).2.2.1.1 ∧
          IdealShadowDrBox (projVal idealShadowTy r.2.2)) := by
    intro c0 h0
    have hvar : ∀ {z} (w : Var [.prod (embedTy cpaStTy) shA, embedTy cpaPayloadTy,
        .opt (ReductionDsl.PB authMaxWireLen)] z),
        (Env.cons (s.1.1, s.2) (.cons s (.cons pl (.cons y .nil)))).get
            (skipShadowRen (σH := .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA) w) =
          (Env.cons (s.1.1, s.2) (.cons pl (.cons y .nil))).get w := by
      intro z w; cases w with | zero => rfl | succ w' => cases w' with
        | zero => rfl | succ w'' => cases w'' with | zero => rfl | succ w''' => nomatch w'''
    refine CompOK.of_pair ⟨(compQFit_rename A (AuthDomShort B_spqr B_pt B_ct) _ _ _ _ hvar).mpr h0.1, fun r hr => ?_⟩
    rw [wireEval_rename (I := pqAuthPrimIface) _ _ _ _ hvar] at hr
    have hPr := h0.2 r hr; exact ⟨⟨hPr.1⟩, ⟨hPr.2⟩⟩
  unfold cpaKindResumeC
  exact CompOK.out (CompOK.bind (CompOK.letC (hRenOf _ hRes)) fun _ hr => CompOK.ret ⟨hr.1, hs.avl_ok, hr.2⟩)

private theorem cpaRevealShadowArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd cap : ℕ)
    (S : Setup) (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (qV : (authCodec S).Q.denote) (hs : CpaRoBothInv L_key m hBnd s) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shadowArmC (sh := shA) (Comp.ret (I := pqAuthPrimIface)
        (Γ := [.unit, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q])
        (.pair _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE .v1)))
      (.cons () (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A
        (wireEval (shadowArmC (sh := shA) (Comp.ret (I := pqAuthPrimIface)
          (Γ := [.unit, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q])
          (.pair _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE .v1)))
          (.cons () (.cons s (.cons qV .nil)))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2 :=
  CompOK.out (CompOK.shadowArmC
    (CompOK.ret (P := fun (out : (authCodec S).R.denote × ((embedTy cpaStTy).denote × roBothAvlTy.denote)) =>
      out.2 = s.1) rfl)
    fun _ hout => by
      rw [hout]
      exact ⟨hs.ro_box, hs.avl_ok.mono le_rfl (Nat.le_succ m)
        (le_trans (Nat.le_max_right 1 hBnd) (Nat.le_add_right _ _)), hs.sh_box⟩)

set_option maxHeartbeats 600000 in
/-- `CpaRoBothInv` + `compQFit (AuthDomShort B_spqr B_pt B_ct)` step for `cpaKindHandlePostC`. -/
theorem cpaKindHandlePostC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (q : AuthQuery S)
    (hs : CpaRoBothInv L_key m hBnd s) (hq : CpaQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
        (wireEval (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  unfold cpaKindHandlePostC
  let ρ0 : Env [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] :=
    .cons s (.cons ((authCodec S).qenc q) .nil)
  refine dispatchAuthQ_ok (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
    (Γ := [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q])
    (out := .prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
    (.var (.succ .zero)) ρ0 q rfl
    (P := fun out => CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2)
    _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f u' => initPrin1KeyFixedKB F f u')
      (fun f u' ρ => initPrin1KeyFixedB_legWP _ B_spqr B_pt B_ct F.K_on f u' ρ) u.val s _ hs
  · rintro u rfl
    exact cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f u' => corruptFixedKB F f u')
      (fun f u' ρ => corruptFixedB_legWP _ B_spqr B_pt B_ct F.K_on f u' ρ) u.val s _ hs
  · rintro u j rfl
    exact cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f x' => genSpkFixedKB F f x')
      (fun f x' ρ => genSpkFixedB_legWP _ B_spqr B_pt B_ct F.K_on f x' ρ) (u.val, j.val) s _ hs
  · rintro u j o rfl
    exact cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f x' => genOpkFixedKB F f x')
      (fun f x' ρ => genOpkFixedB_legWP _ B_spqr B_pt B_ct F.K_on f x' ρ) (u.val, (j.val, o.val)) s _ hs
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact cpaSendPostArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact cpaSendPostArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact cpaRecvArmC_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact cpaRecvArmC_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)
  · rintro sec rfl; exact cpaRoShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F sec s _ hs hq
  · rintro rk dh rfl; exact cpaRoRootShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F rk dh s _ hs hq.1 hq.2
  · rintro rfl; exact cpaRevealShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd F.K_cap S s _ hs
  · rintro sk rfl
    exact cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f sk' => registerFixedKB f sk')
      (fun f sk' ρ => registerFixedB_legWP _ B_spqr B_pt B_ct f sk' ρ) sk s _ hs

set_option maxHeartbeats 600000 in
/-- `CpaRoBothInv` + `CpaPayloadRoOk` + `compQFit (AuthDomShort B_spqr B_pt B_ct)` step for
`cpaKindHandlePreC`. -/
theorem cpaKindHandlePreC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (q : AuthQuery S)
    (hs : CpaRoBothInv L_key m hBnd s) (hq : CpaQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (cpaKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ v ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
        (wireEval (cpaKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      Sum.elim
        (fun u => CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
        (fun u => CpaPayloadRoOk L_key u.2.1 ∧ CpaRoBothInv L_key m hBnd u.2.2) v := by
  unfold cpaKindHandlePreC
  let ρ0 : Env [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] :=
    .cons s (.cons ((authCodec S).qenc q) .nil)
  refine dispatchAuthQ_ok (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
    (Γ := [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q])
    (out := .sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
      (.prod (.prod (ReductionDsl.PB authMaxAdLen)
          (.prod (ReductionDsl.PB authMaxMsgLen) (ReductionDsl.PB authMaxMsgLen)))
        (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))))
    (.var (.succ .zero)) ρ0 q rfl
    (P := Sum.elim
      (fun u => CpaRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
      (fun u => CpaPayloadRoOk L_key u.2.1 ∧ CpaRoBothInv L_key m hBnd u.2.2))
    _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact CompOK.inl_bind (cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f u' => initPrin1KeyFixedKB F f u')
      (fun f u' ρ => initPrin1KeyFixedB_legWP _ B_spqr B_pt B_ct F.K_on f u' ρ) u.val s _ hs) (fun _ h => h)
  · rintro u rfl
    exact CompOK.inl_bind (cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f u' => corruptFixedKB F f u')
      (fun f u' ρ => corruptFixedB_legWP _ B_spqr B_pt B_ct F.K_on f u' ρ) u.val s _ hs) (fun _ h => h)
  · rintro u j rfl
    exact CompOK.inl_bind (cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f x' => genSpkFixedKB F f x')
      (fun f x' ρ => genSpkFixedB_legWP _ B_spqr B_pt B_ct F.K_on f x' ρ) (u.val, j.val) s _ hs) (fun _ h => h)
  · rintro u j o rfl
    exact CompOK.inl_bind (cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f x' => genOpkFixedKB F f x')
      (fun f x' ρ => genOpkFixedB_legWP _ B_spqr B_pt B_ct F.K_on f x' ρ) (u.val, (j.val, o.val)) s _ hs) (fun _ h => h)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact cpaSendPreArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact cpaSendPreArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact CompOK.inl_bind (cpaRecvArmC_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)) (fun _ h => h)
  · rintro _ _ _ _ xv rfl hpq hct
    exact CompOK.inl_bind (cpaRecvArmC_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)) (fun _ h => h)
  · rintro sec rfl
    exact CompOK.inl_bind (cpaRoShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F sec s _ hs hq) (fun _ h => h)
  · rintro rk dh rfl
    exact CompOK.inl_bind (cpaRoRootShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F rk dh s _ hs hq.1 hq.2) (fun _ h => h)
  · rintro rfl
    exact CompOK.inl_bind (cpaRevealShadowArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd F.K_cap S s _ hs) (fun _ h => h)
  · rintro sk rfl
    exact CompOK.inl_bind (cpaBaseShadowArm_ok _ B_spqr B_pt B_ct F.K_cap S (fun f sk' => registerFixedKB f sk')
      (fun f sk' ρ => registerFixedB_legWP _ B_spqr B_pt B_ct f sk' ρ) sk s _ hs) (fun _ h => h)

/-! ## 5. Full `ReachOK2QY` & All 6 `compQFit (AuthDomShort …)` Phases on `canonAuCpaR2` -/

@[expose] def cpaReach1 (L_key cap q₁ : ℕ) (n : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) : Prop :=
  CpaRoBothInv L_key (q₁ - n) (cpaAvlHStep cap (q₁ - n)) s

@[expose] def cpaReachP (L_key cap q₁ : ℕ) (pv : (embedTy cpaPayloadTy).denote)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) : Prop :=
  CpaPayloadRoOk L_key pv ∧ CpaRoBothInv L_key q₁ (cpaAvlHStep cap q₁) s

@[expose] def cpaReach2 (L_key cap q₁ q₂ : ℕ) (n : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) : Prop :=
  CpaRoBothInv L_key (q₁ + (q₂ - n)) (cpaAvlHStep cap (q₁ + (q₂ - n))) s

set_option maxHeartbeats 600000 in
theorem aeadCpa1KeyKindProgH_reachOK2QY (S : Setup) (b : QueryBudget)
    (capGa : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key q₁ q₂ : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key) :
    let F := AuthKindFuels.ofBudget S b
    ReachOK2QY (aeadCpa1KeyKindProgH S b) (authPrimAnsAG capGa)
      (CpaQueryShort B_spqr B_pt B_ct L_key) (fun _ : Option Bytes => True)
      (cpaReach1 L_key F.K_cap q₁) (cpaReach2 L_key F.K_cap q₁ q₂)
      (cpaReachP L_key F.K_cap q₁) q₁ q₂ () := by
  intro F
  refine ReachOK2QY.mk ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have h := (cpaKindInitC_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct L_key S b).2 v hv
    change CpaRoBothInv L_key (q₁ - q₁) (cpaAvlHStep F.K_cap (q₁ - q₁)) v.2
    rw [Nat.sub_self]; exact h
  · intro n s hn hr t ht v hv
    have hstep := (cpaKindHandlePreC_ok capGa B_spqr B_pt B_ct L_key
      (q₁ - (n + 1)) (cpaAvlHStep F.K_cap (q₁ - (n + 1))) S F hLe hLd hLrt s t hr ht).2 v hv
    have hsub : q₁ - (n + 1) + 1 = q₁ - n := by omega
    cases v with
    | inl u => change CpaRoBothInv L_key (q₁ - n) (cpaAvlHStep F.K_cap (q₁ - n)) u.2; rw [← hsub]; exact hstep
    | inr u => exact ⟨hstep.1, hstep.2.mono le_rfl (by omega) (cpaAvlHStep_mono F.K_cap (by omega))⟩
  · intro _ _ _ hr; exact hr.mono le_rfl (by omega) (cpaAvlHStep_mono F.K_cap (by omega))
  · intro pv s hr y _ v hv
    have hstep := (cpaKindResumeC_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct L_key
      q₁ (cpaAvlHStep F.K_cap q₁) S s pv y hr.2 hr.1).2 v hv
    change CpaRoBothInv L_key (q₁ + (q₂ - q₂)) (cpaAvlHStep F.K_cap (q₁ + (q₂ - q₂))) v.2
    rw [Nat.sub_self, Nat.add_zero]; exact hstep
  · intro n s hn hr t ht v hv
    have hstep := (cpaKindHandlePostC_ok capGa B_spqr B_pt B_ct L_key
      (q₁ + (q₂ - (n + 1))) (cpaAvlHStep F.K_cap (q₁ + (q₂ - (n + 1)))) S F hLe hLd hLrt s t hr ht).2 v hv
    have hsub : q₁ + (q₂ - (n + 1)) + 1 = q₁ + (q₂ - n) := by omega
    change CpaRoBothInv L_key (q₁ + (q₂ - n)) (cpaAvlHStep F.K_cap (q₁ + (q₂ - n))) v.2
    rw [← hsub]; exact hstep

theorem canonAuCpaR2_reachOK2QY (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key q₁ q₂ : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key) :
    let F := AuthKindFuels.ofBudget S b
    ReachOK2QY (canonAuCpaR2 S b w hw) (authPrimAnsAG capGc)
      (CpaQueryShort B_spqr B_pt B_ct L_key) (fun _ : Option Bytes => True)
      (cpaReach1 L_key F.K_cap q₁) (cpaReach2 L_key F.K_cap q₁ q₂)
      (cpaReachP L_key F.K_cap q₁) q₁ q₂ () :=
  reachOK2QY_canonAuCpaR2_G S b hw capGc capGa hcap
    (aeadCpa1KeyKindProgH_reachOK2QY S b capGa B_spqr B_pt B_ct L_key q₁ q₂ hLe hLd hLrt)

theorem canonAuCpaR2_compQFit_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).init (.cons () .nil) :=
  compQFit_canonAuCpaR2_init S b hw capGc capGa hcap B_spqr B_pt B_ct (.cons () .nil)
    (cpaKindInitC_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct 0 S b).1

theorem canonAuCpaR2_compQFit_handlePre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (q : AuthQuery S)
    (hs : CpaRoBothInv L_key m hBnd s) (hq : CpaQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).handlePre
      (.cons s (.cons ((authCodec S).qenc q) .nil)) :=
  compQFit_canonAuCpaR2_handlePre S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (cpaKindHandlePreC_ok capGa B_spqr B_pt B_ct L_key m hBnd S (AuthKindFuels.ofBudget S b)
      hLe hLd hLrt s q hs hq).1

theorem canonAuCpaR2_compQFit_chDone (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (bOut : Bool) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).chDone
      (.cons s (.cons bOut .nil)) :=
  compQFit_canonAuCpaR2_chDone S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (cpaKindChDoneC_compQFit (authPrimAnsAG capGa) B_spqr B_pt B_ct s bOut)

theorem canonAuCpaR2_compQFit_resume (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
    (pl : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hs : CpaRoBothInv L_key m hBnd s) (hpl : CpaPayloadRoOk L_key pl) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).resume
      (.cons s (.cons pl (.cons y .nil))) :=
  compQFit_canonAuCpaR2_resume S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (cpaKindResumeC_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct L_key m hBnd S s pl y hs hpl).1

theorem canonAuCpaR2_compQFit_handlePost (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (q : AuthQuery S)
    (hs : CpaRoBothInv L_key m hBnd s) (hq : CpaQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).handlePost
      (.cons s (.cons ((authCodec S).qenc q) .nil)) :=
  compQFit_canonAuCpaR2_handlePost S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (cpaKindHandlePostC_ok capGa B_spqr B_pt B_ct L_key m hBnd S (AuthKindFuels.ofBudget S b)
      hLe hLd hLrt s q hs hq).1

theorem canonAuCpaR2_compQFit_finish (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote) (bOut : Bool) (y : Option Bytes) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).finish
      (.cons s (.cons bOut (.cons y .nil))) :=
  compQFit_canonAuCpaR2_finish S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (cpaKindFinishC_compQFit (authPrimAnsAG capGa) B_spqr B_pt B_ct S
      (AuthKindFuels.ofBudget S b) s bOut y)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort
