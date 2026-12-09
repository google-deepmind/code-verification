/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-!
# Full `compQFit (AuthDomShort …)` & `RoBothAvlInv` / `DrKeyLe32` `ReachOK2QY` for `Auth.shcr` (`AuthShcrDomShort`)

Untrusted, proof-side only (`std3` axioms only). Builds `ShcrRoBothInv`, `ShcrPausePtOk`,
per-arm `LegWP` / `CompOK` preservation, `ReachOK2QY`, and all six `compQFit (AuthDomShort …)`
phase obligations on `canonAuShcrR2` on top of `AutoPqAuthDomShort`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort

open _root_.ReductionDsl (Comp Env Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy preKeyBundleTy principalEntryTy
  spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext buildSecretsE checkSigsC checkSigsHC
  corruptB findHonestC genOpkB genSpkB koskSenderOkC onBase pauseTy preCheckC preCheckHC recvQTy
  registerB sendQTy shcrFinC shcrGenSpkB shcrInit1KeyC shcrReductionAuthProg shcrStTy tryPauseC v)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedTy mapComp projVal
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authBaseAtomicTy authBaseShadowStTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  baseRoCacheE baseRootRoCacheE baseSetRoCacheE baseSetRootRoCacheE corruptKB genOpkKB
  initPrin1KeyFuelB initPrin1KeyKB registerKB roBaseShadowArmC roBothAvlTy roListAtomicTy
  roRootBaseShadowArmC roRootListAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (liftAuthPrim1
  shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrFinishSendKC shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC shcrResumeKC shcrSendKC
  syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs (recvKB
  recvTailKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (compQFit_canonAuShcrR2_chDone
  compQFit_canonAuShcrR2_finish compQFit_canonAuShcrR2_handlePost compQFit_canonAuShcrR2_handlePre
  compQFit_canonAuShcrR2_init compQFit_canonAuShcrR2_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (NoVarLenPrimB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP legWP_hs_hkdfOrRoC_true
  legWP_hs_rootRoC legWP_sound legWP_triv_of_noVarLen pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort (AuthQueryShort CompOK
  authQueryShort_of_encQ avlHStep avlHStep_mono compQFit_dropShadow1_noVarLen
  compQFit_gsupp_let_ren1 compQFit_gsupp_let_ren3 dispatchAuthQ_ok f_x25519_length ite_bytes_len_le
  legWP_bind legWP_caseOptC legWP_ite legWP_iteC liftAuthPrim1_of_legWP liftExpr1_eval liftExpr2_eval
  mem_gsupp_comp_ret mem_of_head_eq_some pullAns_kemDecaps_le pullAns_kemEncaps_le
  pullAns_x25519_le roRootShadowStepC_compOK roShadowStepC_compOK syncRoBothC_compOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPTag tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (authPrimAnsAG
  reachOK2QY_canonAuShcrR2_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv roBothAvlInv_empty)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort (AuthQueryShort
  authQueryShort_of_encQ avlHStep avlHStep_mono)

/-! ## 1. Exact RO/Root-RO list & `ShcrRoBothInv` predicates -/

/-- Exact `roCache` / `rootRoCache` projection on `authStateTy`. -/
abbrev baseRoList (st : authStateTy.denote) : List (Bytes × (Bytes × Bytes × Bytes)) :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev baseRootList (st : authStateTy.denote) : List ((Bytes × Bytes) × (Bytes × Bytes)) :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `roCache` entries have `key.length ≤ L_key` & `DrKeyBytes32`; `rootRoCache` entries have
`rk.length ≤ L_key ∧ dh.length ≤ L_key` & `Pair32Bytes32`. -/
@[expose] def BaseRoInv (L_key : ℕ) (st : authStateTy.denote) : Prop :=
  (∀ e ∈ baseRoList st, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2) ∧
  (∀ e ∈ baseRootList st, e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)

/-- Opaque structure wrapper around `BaseRoInv` so kernel `whnf` never unfolds `projVal shcrStTy`. -/
structure BaseRoBox (L_key : ℕ) (st : authStateTy.denote) : Prop where
  val : BaseRoInv L_key st

/-- Full coupled `roCache` / `rootRoCache` / `RoBothAvlInv` reachability invariant on
`shcrAuth1KeyKindProgH.σ = (embedTy shcrStTy) × roBothAvlTy`. -/
structure ShcrRoBothInv (L_key m hBnd : ℕ)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop where
  base_box : BaseRoBox L_key (projVal shcrStTy s.1).1
  avl_ok : RoBothAvlInv L_key m hBnd s.2

theorem ShcrRoBothInv.baseInv {L_key m hBnd : ℕ}
    {s : (embedTy shcrStTy).denote × roBothAvlTy.denote} (hs : ShcrRoBothInv L_key m hBnd s) :
    BaseRoInv L_key (projVal shcrStTy s.1).1 := hs.base_box.val

theorem ShcrRoBothInv.ro_ok {L_key m hBnd : ℕ}
    {s : (embedTy shcrStTy).denote × roBothAvlTy.denote} (hs : ShcrRoBothInv L_key m hBnd s) :
    ∀ e ∈ baseRoList (projVal shcrStTy s.1).1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2 :=
  hs.base_box.val.1

theorem ShcrRoBothInv.root_ok {L_key m hBnd : ℕ}
    {s : (embedTy shcrStTy).denote × roBothAvlTy.denote} (hs : ShcrRoBothInv L_key m hBnd s) :
    ∀ e ∈ baseRootList (projVal shcrStTy s.1).1,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2 :=
  hs.base_box.val.2

theorem ShcrRoBothInv.of_parts {L_key m hBnd : ℕ}
    {s : (embedTy shcrStTy).denote × roBothAvlTy.denote}
    (hro : ∀ e ∈ baseRoList (projVal shcrStTy s.1).1, e.1.length ≤ L_key ∧ DrKeyBytes32 e.2)
    (hrt : ∀ e ∈ baseRootList (projVal shcrStTy s.1).1,
      e.1.1.length ≤ L_key ∧ e.1.2.length ≤ L_key ∧ Pair32Bytes32 e.2)
    (havl : RoBothAvlInv L_key m hBnd s.2) :
    ShcrRoBothInv L_key m hBnd s := ⟨⟨⟨hro, hrt⟩⟩, havl⟩

theorem ShcrRoBothInv.mono {L₁ L₂ m₁ m₂ h₁ h₂ : ℕ}
    (hL : L₁ ≤ L₂) (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {s : (embedTy shcrStTy).denote × roBothAvlTy.denote} (hs : ShcrRoBothInv L₁ m₁ h₁ s) :
    ShcrRoBothInv L₂ m₂ h₂ s :=
  ShcrRoBothInv.of_parts
    (fun e he => ⟨(hs.ro_ok e he).1.trans hL, (hs.ro_ok e he).2⟩)
    (fun e he => ⟨(hs.root_ok e he).1.trans hL, (hs.root_ok e he).2.1.trans hL, (hs.root_ok e he).2.2⟩)
    (hs.avl_ok.mono hL hm hh)

/-- Pause-payload plaintext-length bound (`pt = m0` or `m1`). -/
@[expose] def ShcrPausePtOk (B_pt : ℕ) (d : (embedTy pauseTy).denote) : Prop :=
  (projVal pauseTy d).2.2.2.2.2.length ≤ B_pt

theorem baseRoList_projVal (s : (embedTy authStateTy).denote) :
    (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : List (Bytes × (Bytes × Bytes × Bytes))) =
      baseRoList (projVal authStateTy s) := by
  change _ = (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).map _; exact (List.map_id _).symm

theorem baseRootList_projVal (s : (embedTy authStateTy).denote) :
    (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : List ((Bytes × Bytes) × (Bytes × Bytes))) =
      baseRootList (projVal authStateTy s) := by
  change _ = (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).map _; exact (List.map_id _).symm

private theorem buildSecretsE_eval_len {Δ : List (Ty pqSig)}
    (dh1 dh2 dh3 : Expr pqxdhOps Δ (B 32))
    (dh4? : Expr pqxdhOps Δ (.opt (B 32))) (ss : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ) :
    ((buildSecretsE dh1 dh2 dh3 dh4? ss).eval ρ).length ≤
      32 + (dh1.eval ρ).length + (dh2.eval ρ).length + (dh3.eval ρ).length +
        (match dh4?.eval ρ with | none => 0 | some d => d.length) + (ss.eval ρ).length := by
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buildSecretsE_eval]
  unfold _root_.SignalPqxdh.buildSecrets
  cases dh4?.eval ρ <;> simp only [List.length_append, f_x25519_length] <;> omega

private theorem buildSecretsE_len_bound {L_key B_dh B_ss : ℕ} {Δ : List (Ty pqSig)} (ρ : Env Δ)
    (dh1e dh2e dh3e sse : Expr pqxdhOps Δ (B 32)) (dh4e : Expr pqxdhOps Δ (.opt (B 32)))
    (hL : 32 + 4 * B_dh + B_ss ≤ L_key)
    (h1 : (dh1e.eval ρ).length ≤ B_dh) (h2 : (dh2e.eval ρ).length ≤ B_dh)
    (h3 : (dh3e.eval ρ).length ≤ B_dh) (hs : (sse.eval ρ).length ≤ B_ss)
    (h4 : match dh4e.eval ρ with | none => True | some d => d.length ≤ B_dh) :
    ((buildSecretsE dh1e dh2e dh3e dh4e sse).eval ρ).length ≤ L_key := by
  have hb := buildSecretsE_eval_len dh1e dh2e dh3e dh4e sse ρ
  cases hd : dh4e.eval ρ with
  | none => rw [hd] at hb; simp only at hb; omega
  | some d => rw [hd] at hb h4; simp only at hb h4; omega

/-! ## 2. `LegWP` Proofs for Offline & Online `Auth.shcr` Arms -/

section LegWPLemmas

variable (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop) (B_spqr B_pt B_ct : ℕ)

private theorem preCheckC_legWP (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (preCheckC S K opk st x) ρ
      (fun pc => ∀ d, pc = some d →
        d.2.2.2.2.2.length ≤
          max ((v x).eval ρ).2.2.2.1.length ((v x).eval ρ).2.2.2.2.length) := by
  unfold preCheckC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC]
  apply legWP_iteC; · intro _ h; cases h
  apply legWP_iteC; · intro _ h; cases h
  apply legWP_caseOptC; · intro _ h; cases h
  intro _
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (findHonestC S K st _) _ rfl)
    fun _ _ => ?_
  apply legWP_iteC; · intro _ h; cases h
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkC S K st _) _ rfl) fun _ _ => ?_
  apply legWP_iteC; · intro _ h; cases h
  rintro _ ⟨⟩; exact ite_bytes_len_le _ _ _ _

private theorem preCheckHC_legWP (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (preCheckHC S K opk st x) ρ
      (fun pc => ∀ d, pc = some d →
        d.2.2.2.2.2.length ≤
          max ((v x).eval ρ).2.2.2.1.length ((v x).eval ρ).2.2.2.2.length) := by
  unfold preCheckHC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC]
  apply legWP_iteC; · intro _ h; cases h
  apply legWP_iteC; · intro _ h; cases h
  apply legWP_caseOptC; · intro _ h; cases h
  intro _
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC S K st _) _ rfl) fun _ _ => ?_
  apply legWP_iteC; · intro _ h; cases h
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkHC S K st _) _ rfl) fun _ _ => ?_
  apply legWP_iteC; · intro _ h; cases h
  rintro _ ⟨⟩; exact ite_bytes_len_le _ _ _ _

private theorem tryPauseC_legWP (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (tryPauseC S K opk s x) ρ
      (fun p => ∀ d, p = some d →
        d.2.2.2.2.2.length ≤
          max ((v x).eval ρ).2.2.2.1.length ((v x).eval ρ).2.2.2.2.length) := by
  unfold tryPauseC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC, LegWP]
  refine legWP_ite (by intro _ h; cases h) ?_
  refine LegWP.mono _ (fun pc hpc => ?_) (preCheckC_legWP gAns B_spqr B_pt B_ct S K opk _ x _)
  cases pc with
  | none => intro _ h; cases h
  | some d =>
      refine LegWP.mono _ (fun ok _ => ?_)
        (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (checkSigsC S K _ _) _ rfl)
      intro d' hd'
      cases ok with
      | false => cases hd'
      | true => change (if _ then some d else none) = some d' at hd'; split_ifs at hd'; cases hd'; exact hpc d rfl

private theorem initPrin1KeyFuelB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (initPrin1KeyFuelB K st u) ρ
      (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
        baseRootList r.2 = baseRootList ((v st).eval ρ)) := by
  unfold initPrin1KeyFuelB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.iteC,
    Comp.sampleBytes32, Comp.queryPrim, LegWP]
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem corruptB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (corruptB K st u) ρ
      (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
        baseRootList r.2 = baseRootList ((v st).eval ρ)) := by
  unfold corruptB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV, Comp.caseOptC, LegWP]
  split <;> exact ⟨rfl, rfl⟩

private theorem genSpkB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (genSpkB K st x) ρ
      (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
        baseRootList r.2 = baseRootList ((v st).eval ρ)) := by
  unfold genSpkB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV, Comp.iteC, Comp.caseOptC,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.queryPrim, LegWP]
  split_ifs; · exact ⟨rfl, rfl⟩
  split; · exact ⟨rfl, rfl⟩
  exact fun _ _ => ⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ =>
    ⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩⟩⟩

private theorem shcrGenSpkB_legWP (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrGenSpkB S K s x) ρ
      (fun r => baseRoList r.2.1 = baseRoList ((v s).eval ρ).1 ∧
        baseRootList r.2.1 = baseRootList ((v s).eval ρ).1) := by
  unfold shcrGenSpkB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.caseOptC, Comp.iteC,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.queryPrim, LegWP]
  split
  · unfold onBase; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, Comp.letC, LegWP]
    exact LegWP.mono _ (fun _ h => h) (genSpkB_legWP gAns B_spqr B_pt B_ct K _ x _)
  split
  · unfold onBase; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, Comp.letC, LegWP]
    exact LegWP.mono _ (fun _ h => h) (genSpkB_legWP gAns B_spqr B_pt B_ct K _ x _)
  split; · exact ⟨rfl, rfl⟩
  split; · exact ⟨rfl, rfl⟩
  exact fun _ _ => ⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ =>
    ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩⟩

private theorem genOpkB_legWP (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (genOpkB K st x) ρ
      (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
        baseRootList r.2 = baseRootList ((v st).eval ρ)) := by
  unfold genOpkB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.iteC,
    Comp.sampleBytes32, Comp.queryPrim, LegWP]
  split_ifs; · exact ⟨rfl, rfl⟩
  exact fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem registerB_legWP {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (registerB st sk) ρ
      (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
        baseRootList r.2 = baseRootList ((v st).eval ρ)) := by
  unfold registerB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.iteC,
    Comp.queryPrim, LegWP]
  split_ifs; · exact ⟨rfl, rfl⟩
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩

-- Deep 23-bind `shcrFinishSendKC` `LegWP` chain across 4 DH + HKDF + rootRO + SPQR + AEAD.
set_option maxHeartbeats 800000 in
private theorem shcrFinishSendKC_legWP {L_key B_dh : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v st).eval ρ))
    (hLro : 32 + 4 * B_dh + ((v sc).eval ρ).1.length ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpt : ((v d).eval ρ).2.2.2.2.2.length ≤ B_pt)
    (hcoins : ((v ks).eval ρ).2.2.length ≤ 32) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrFinishSendKC K_on K_ro st d ks sc) ρ
      (fun out => ∀ st', out.2 = some st' → BaseRoInv L_key st') := by
  unfold shcrFinishSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrFinishSendKC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.caseOptC, Comp.queryPrim, LegWP]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun dh1 hdh1 => ⟨trivial, fun dh2 hdh2 =>
    ⟨trivial, fun dh3 hdh3 => ⟨trivial, fun dh4 hdh4 => ?_⟩⟩⟩⟩⟩
  have l1 := hDh _ dh1 hdh1; have l2 := hDh _ dh2 hdh2
  have l3 := hDh _ dh3 hdh3; have l4 := hDh _ dh4 hdh4
  have hOpt4 : ∀ {Δ' : List (Ty pqSig)} {a : Ty pqSig} (ρ' : Env Δ')
      (optE : Expr pqxdhOps Δ' (.opt a)) (f : Var (a :: Δ') a → Expr pqxdhOps (a :: Δ') (B 32)),
      (∀ x, ((f .zero).eval (.cons x ρ')).length ≤ B_dh) →
      (match (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt optE .noneE
          (fun z => .someE (f z))).eval ρ' with
       | none => True | some d0 => d0.length ≤ B_dh) := by
    intro Δ' a ρ' optE f hf
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt, Expr.eval]
    cases optE.eval ρ' with | none => trivial | some x => exact hf x
  have hRootTail : ∀ {drKey : Bytes × Bytes × Bytes} (hdr : DrKeyBytes32 drKey) {dhR : Bytes}
      (lR : dhR.length ≤ B_dh) {ro' : List (Bytes × (Bytes × Bytes × Bytes))}
      (hro' : ∀ e' ∈ ro', e'.1.length ≤ L_key ∧ DrKeyBytes32 e'.2)
      {rk1 ck1 : Bytes} (hrk1 : rk1.length = 32) (hck1 : ck1.length = 32),
      ∀ er' ∈ ((drKey.1, dhR), (rk1, ck1)) :: baseRootList ((v st).eval ρ),
        er'.1.1.length ≤ L_key ∧ er'.1.2.length ≤ L_key ∧ Pair32Bytes32 er'.2 := by
    intro drKey hdr dhR lR _ _ rk1 ck1 hrk1 hck1 er' her'
    rcases List.mem_cons.mp her' with rfl | hm
    · exact ⟨hdr.1.trans hLrt.1, lR.trans hLrt.2, Nat.le_of_eq hrk1, Nat.le_of_eq hck1⟩
    · exact hBase.2 er' hm
  refine legWP_hs_hkdfOrRoC_true gAns B_spqr B_pt B_ct K_ro st _ _ ?_ ?_
  · intro e he
    have hdr := (hBase.1 e he).2
    refine ⟨trivial, fun _ _ => ⟨trivial, fun dhR hdhR => ?_⟩⟩
    have lR := hDh _ dhR hdhR
    refine legWP_hs_rootRoC gAns B_spqr B_pt B_ct K_ro st _ _ _
      (fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hdr.2.2, hcoins⟩, fun sp? _ => by
        cases sp? with
        | none => intro _ h; cases h
        | some _ => exact ⟨trivial, fun _ _ => ⟨hpt, fun _ _ => by rintro _ ⟨⟩; exact hBase⟩⟩⟩⟩⟩)
      (fun rk1 ck1 hrk1 hck1 => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hdr.2.2, hcoins⟩, fun sp? _ => by
        cases sp? with
        | none => intro _ h; cases h
        | some _ => exact ⟨trivial, fun _ _ => ⟨hpt, fun _ _ => by
            rintro _ ⟨⟩; exact ⟨hBase.1, hRootTail hdr lR hBase.1 hrk1 hck1⟩⟩⟩⟩⟩⟩)
  · intro dk hdk
    have hdr := hdk.toLe32
    have hro' : ∀ s0 : Bytes, s0.length ≤ L_key →
        ∀ e' ∈ (s0, dk) :: baseRoList ((v st).eval ρ), e'.1.length ≤ L_key ∧ DrKeyBytes32 e'.2 := by
      intro s0 hs0 e' he'
      rcases List.mem_cons.mp he' with rfl | hm
      · exact ⟨hs0, hdr⟩
      · exact hBase.1 e' hm
    refine ⟨trivial, fun _ _ => ⟨trivial, fun dhR hdhR => ?_⟩⟩
    have lR := hDh _ dhR hdhR
    refine legWP_hs_rootRoC gAns B_spqr B_pt B_ct K_ro st _ _ _
      (fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hdr.2.2, hcoins⟩, fun sp? _ => by
        cases sp? with
        | none => intro _ h; cases h
        | some _ => exact ⟨trivial, fun _ _ => ⟨hpt, fun _ _ => by
            rintro _ ⟨⟩
            exact ⟨hro' _ (buildSecretsE_len_bound _ _ _ _ _ _ hLro l1 l2 l3 le_rfl (hOpt4 _ _ _ fun _ => l4)),
              hBase.2⟩⟩⟩⟩⟩⟩)
      (fun rk1 ck1 hrk1 hck1 => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hdr.2.2, hcoins⟩, fun sp? _ => by
        cases sp? with
        | none => intro _ h; cases h
        | some _ => exact ⟨trivial, fun _ _ => ⟨hpt, fun _ _ => by
            rintro _ ⟨⟩
            exact ⟨hro' _ (buildSecretsE_len_bound _ _ _ _ _ _ hLro l1 l2 l3 le_rfl (hOpt4 _ _ _ fun _ => l4)),
              hRootTail hdr lR hBase.1 hrk1 hck1⟩⟩⟩⟩⟩⟩)

private theorem shcrFinC_legWP {L_key : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.sessionIdTy)
    (pqspkPk : Expr pqxdhOps Δ (B 1568)) (sc : Var Γ₂ (.prod (B 32) (B 1568)))
    (out : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.FinTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v s).eval ρ).1)
    (hout : ∀ st', ((v out).eval ρ).2 = some st' → BaseRoInv L_key st') :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrFinC s sid pqspkPk sc out) ρ
      (fun r => BaseRoInv L_key r.2.1) := by
  unfold shcrFinC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.caseOptC, LegWP]
  match h2 : ((v out).eval ρ).2 with
  | none =>
      have : ((v out).snd.eval (.cons ((sid.pair pqspkPk).eval ρ) ρ)) = none := h2
      rw [this]; exact hBase
  | some st' =>
      have : ((v out).snd.eval (.cons ((sid.pair pqspkPk).eval ρ) ρ)) = some st' := h2
      rw [this]; exact hout st' h2

private theorem shcrSendKC_legWP {L_key B_dh B_kemE : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemE : ∀ q sc, gAns .kemEncaps q (some sc) → sc.1.length ≤ B_kemE)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v s).eval ρ).1)
    (hLro : 32 + 4 * B_dh + B_kemE ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hm0 : ((v x).eval ρ).2.2.2.1.length ≤ B_pt) (hm1 : ((v x).eval ρ).2.2.2.2.length ≤ B_pt) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrSendKC S K_on K_ro opk s x) ρ
      (fun r => BaseRoInv L_key r.2.1) := by
  unfold shcrSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC, Comp.sampleBytes32, Comp.queryPrim, LegWP]
  split_ifs; · exact hBase
  refine LegWP.mono _ (fun pc hpc => ?_) (preCheckHC_legWP gAns B_spqr B_pt B_ct S K_on opk _ x _)
  cases pc with
  | none => exact hBase
  | some d =>
      have hpt : d.2.2.2.2.2.length ≤ B_pt := (hpc d rfl).trans (max_le hm0 hm1)
      intro _ _ _ _ _ _ spqrCoins hsc
      refine LegWP.mono _ (fun _ _ => ?_)
        (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (checkSigsHC S K_on _ _) _ rfl)
      refine legWP_ite hBase ⟨trivial, fun enc henc => ?_⟩
      cases enc with
      | none => exact hBase
      | some sc =>
          have hscLen : sc.1.length ≤ B_kemE := hKemE _ sc henc
          refine LegWP.mono _ (fun out hout => ?_)
            (shcrFinishSendKC_legWP gAns B_spqr B_pt B_ct hDh K_on K_ro _ _ _ _ _
              hBase (by change 32 + 4 * B_dh + sc.1.length ≤ L_key; omega) hLrt hpt (Nat.le_of_eq hsc))
          exact shcrFinC_legWP gAns B_spqr B_pt B_ct s _ _ _ _ _ hBase hout

private theorem shcrResumeKC_legWP {L_key B_dh L_y : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v s).eval ρ).1) (hY : ((v sc).eval ρ).1.length ≤ L_y)
    (hLro : 32 + 4 * B_dh + L_y ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpt : ((v d).eval ρ).2.2.2.2.2.length ≤ B_pt) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrResumeKC K_on1 K_ro sc d s) ρ
      (fun r => BaseRoInv L_key r.2.1) := by
  unfold shcrResumeKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrResumeKC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.letC, Comp.sampleBytes32, LegWP]
  intro _ _ _ _ _ hsc
  refine LegWP.mono _ (fun out hout => ?_)
    (shcrFinishSendKC_legWP gAns B_spqr B_pt B_ct hDh K_on1 K_ro _ d _ sc _
      hBase (by change 32 + 4 * B_dh + ((v sc).eval ρ).1.length ≤ L_key; omega) hLrt hpt (Nat.le_of_eq hsc))
  exact shcrFinC_legWP gAns B_spqr B_pt B_ct s _ _ sc _ _ hBase hout

theorem findHonestC_noVarLen (S : Setup) (K : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    NoVarLenPrimB (findHonestC S K st pk) = true := rfl

theorem koskSenderOkC_noVarLen (S : Setup) (K : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    NoVarLenPrimB (koskSenderOkC S K st pk) = true := rfl

-- Deep `recvTailKC` `LegWP` chain across KEM decaps + 3/4 DH + HKDF + rootRO + SPQR + AEAD.
set_option maxHeartbeats 600000 in
private theorem recvTailKC_legWP {L_key B_dh B_kemD : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemD : ∀ q ss, gAns .kemDecaps q (some ss) → ss.length ≤ B_kemD)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy)
    (oSk? : Expr pqxdhOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v st).eval ρ))
    (hLro : 32 + 4 * B_dh + B_kemD ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpq : ((v x).eval ρ).2.2.2.2.2.1.length ≤ B_spqr)
    (hct : ((v x).eval ρ).2.2.2.2.2.2.length ≤ B_ct) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (recvTailKC S K_on K_ro opk st x kE bE oSk?) ρ
      (fun r => BaseRoInv L_key r.2) := by
  have hRoCons : ∀ (s0 : Bytes) (dk : Bytes × Bytes × Bytes),
      s0.length ≤ L_key → DrKeyBytes32 dk →
      ∀ e' ∈ (s0, dk) :: baseRoList ((v st).eval ρ), e'.1.length ≤ L_key ∧ DrKeyBytes32 e'.2 := by
    intro s0 dk hs0 hdr e' he'
    rcases List.mem_cons.mp he' with rfl | hm
    · exact ⟨hs0, hdr⟩
    · exact hBase.1 e' hm
  have hRtCons : ∀ (rk0 dhR rk1 ck1 : Bytes), rk0.length ≤ 32 → dhR.length ≤ B_dh →
      rk1.length = 32 → ck1.length = 32 →
      ∀ er' ∈ ((rk0, dhR), (rk1, ck1)) :: baseRootList ((v st).eval ρ),
        er'.1.1.length ≤ L_key ∧ er'.1.2.length ≤ L_key ∧ Pair32Bytes32 er'.2 := by
    intro rk0 dhR rk1 ck1 hr0 lR hrk1 hck1 er' her'
    rcases List.mem_cons.mp her' with rfl | hm
    · exact ⟨hr0.trans hLrt.1, lR.trans hLrt.2, Nat.le_of_eq hrk1, Nat.le_of_eq hck1⟩
    · exact hBase.2 er' hm
  unfold recvTailKC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC, Comp.queryPrim, LegWP]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => legWP_ite hBase ⟨trivial, fun ss? hss? => ?_⟩⟩⟩
  cases ss? with
  | none => exact hBase
  | some ss =>
      have hssLen : ss.length ≤ B_kemD := hKemD _ ss hss?
      refine ⟨trivial, fun dh1 hdh1 => ⟨trivial, fun dh2 hdh2 => ⟨trivial, fun dh3 hdh3 => ?_⟩⟩⟩
      have l1 := hDh _ dh1 hdh1; have l2 := hDh _ dh2 hdh2; have l3 := hDh _ dh3 hdh3
      refine LegWP.mono (t := .opt (B 32))
        (P := fun (dh4? : Option Bytes) => match dh4? with | none => True | some d => d.length ≤ B_dh)
        _ (fun dh4? hSec4 => ?_) (by
          cases opk <;> simp only [Bool.false_eq_true, ↓reduceIte, LegWP]
          · trivial
          · exact ⟨trivial, fun dh4 hdh4 => hDh _ dh4 hdh4⟩)
      refine LegWP.mono (P := fun (dr : (Bytes × Bytes × Bytes) × List (Bytes × Bytes × Bytes × Bytes)) =>
          DrKeyBytes32 dr.1 ∧ ∀ e' ∈ dr.2, e'.1.length ≤ L_key ∧ DrKeyBytes32 e'.2) _ ?_ ?_
      · rintro dr ⟨hdr, hRoPost⟩
        refine ⟨trivial, fun dhR hdhR => ?_⟩
        refine LegWP.mono (P := fun (rkOut : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes)) =>
            ∀ er' ∈ rkOut.2, er'.1.1.length ≤ L_key ∧ er'.1.2.length ≤ L_key ∧ Pair32Bytes32 er'.2) _ ?_ ?_
        · intro _ hRtPost
          refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hdr.2.2, hpq⟩, fun sp? _ => ?_⟩⟩⟩
          cases sp? with
          | none => exact ⟨hRoPost, hRtPost⟩
          | some _ =>
              refine ⟨trivial, fun _ _ => ⟨hct, fun pt? _ => ?_⟩⟩
              cases pt? with
              | none => exact ⟨hRoPost, hRtPost⟩
              | some _ =>
                  refine LegWP.mono _ (fun _ _ => ?_)
                    (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (findHonestC S K_on st _) _ (findHonestC_noVarLen S K_on st _))
                  cases opk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨hRoPost, hRtPost⟩
        · exact legWP_hs_rootRoC gAns B_spqr B_pt B_ct K_ro st _ _ _
            (fun _ _ => hBase.2) (fun _ _ hrk1 hck1 => hRtCons _ _ _ _ hdr.1 (hDh _ dhR hdhR) hrk1 hck1)
      · refine legWP_hs_hkdfOrRoC_true gAns B_spqr B_pt B_ct K_ro st _ _ ?_ ?_
        · intro e he; exact ⟨(hBase.1 e he).2, hBase.1⟩
        · intro dk hdk; exact ⟨hdk.toLe32, hRoCons _ _ (buildSecretsE_len_bound _ _ _ _ _ _ hLro l1 l2 l3 hssLen hSec4) hdk.toLe32⟩

private theorem recvKB_legWP {L_key B_dh B_kemD : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemD : ∀ q ss, gAns .kemDecaps q (some ss) → ss.length ≤ B_kemD)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v st).eval ρ))
    (hLro : 32 + 4 * B_dh + B_kemD ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpq : ((v x).eval ρ).2.2.2.2.2.1.length ≤ B_spqr)
    (hct : ((v x).eval ρ).2.2.2.2.2.2.length ≤ B_ct) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (recvKB S K_on K_ro opk st x) ρ
      (fun r => BaseRoInv L_key r.2) := by
  unfold recvKB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.iteC, Comp.caseOptC]
  apply legWP_iteC; · exact hBase
  apply legWP_iteC; · exact hBase
  refine legWP_bind (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct (koskSenderOkC S K_on st _) _ rfl)
    fun _ _ => ?_
  apply legWP_iteC; · exact hBase
  apply legWP_caseOptC; · exact hBase
  intro _
  apply legWP_caseOptC; · exact hBase
  intro _
  cases opk with
  | false => exact recvTailKC_legWP gAns B_spqr B_pt B_ct hDh hKemD S K_on K_ro false st x _ _ _ _ hBase hLro hLrt hpq hct
  | true =>
      apply legWP_caseOptC; · exact hBase
      intro _; apply legWP_iteC; · exact hBase
      exact recvTailKC_legWP gAns B_spqr B_pt B_ct hDh hKemD S K_on K_ro true st x _ _ _ _ hBase hLro hLrt hpq hct

private theorem shcrAcceptKB_legWP {L_key B_dh B_kemD : ℕ}
    (hDh : ∀ q y, gAns .x25519 q y → y.length ≤ B_dh)
    (hKemD : ∀ q ss, gAns .kemDecaps q (some ss) → ss.length ≤ B_kemD)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hBase : BaseRoInv L_key ((v s).eval ρ).1)
    (hLro : 32 + 4 * B_dh + B_kemD ≤ L_key) (hLrt : 32 ≤ L_key ∧ B_dh ≤ L_key)
    (hpq : ((v x).eval ρ).2.2.2.2.2.1.length ≤ B_spqr)
    (hct : ((v x).eval ρ).2.2.2.2.2.2.length ≤ B_ct) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct) (shcrAcceptKB S K_on K_ro opk s x) ρ
      (fun r => BaseRoInv L_key r.2.1) := by
  unfold shcrAcceptKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrAcceptKB
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.caseOptC, Comp.queryPrim, LegWP]
  have hon : LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (onBase s fun g => recvKB S K_on K_ro opk g x) ρ (fun r => BaseRoInv L_key r.2.1) := by
    unfold onBase
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, Comp.letC, LegWP]
    exact recvKB_legWP gAns B_spqr B_pt B_ct hDh hKemD S K_on K_ro opk _ x _ hBase hLro hLrt hpq hct
  refine LegWP.mono _ (fun r hr => ?_) hon
  split; · exact hr
  refine ⟨trivial, fun ss? _ => ?_⟩
  cases ss? <;> exact hr

end LegWPLemmas

/-! ## 3. Atomic Base-Cache Evaluators, `syncShcrShadowRespC`, & Per-Arm `CompOK` Lemmas -/

private theorem baseRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRoCacheE stE).eval ρ = baseRoList (projVal authStateTy (stE.eval ρ)) := by
  rw [baseRoCacheE, liftExpr1_eval, ← baseRoList_projVal]; rfl

private theorem baseRootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRootRoCacheE stE).eval ρ = baseRootList (projVal authStateTy (stE.eval ρ)) := by
  rw [baseRootRoCacheE, liftExpr1_eval, ← baseRootList_projVal]; rfl

private theorem baseSetRoCacheE_ro {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    baseRoList (projVal authStateTy ((baseSetRoCacheE stE roE).eval ρ)) = roE.eval ρ := by
  rw [baseSetRoCacheE, liftExpr2_eval, ← baseRoList_projVal]; rfl

private theorem baseSetRoCacheE_root {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    baseRootList (projVal authStateTy ((baseSetRoCacheE stE roE).eval ρ)) =
      baseRootList (projVal authStateTy (stE.eval ρ)) := by
  rw [baseSetRoCacheE, liftExpr2_eval, ← baseRootList_projVal, ← baseRootList_projVal]; rfl

private theorem baseSetRootRoCacheE_ro {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    baseRoList (projVal authStateTy ((baseSetRootRoCacheE stE rtE).eval ρ)) =
      baseRoList (projVal authStateTy (stE.eval ρ)) := by
  rw [baseSetRootRoCacheE, liftExpr2_eval, ← baseRoList_projVal, ← baseRoList_projVal]; rfl

private theorem baseSetRootRoCacheE_root {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    baseRootList (projVal authStateTy ((baseSetRootRoCacheE stE rtE).eval ρ)) = rtE.eval ρ := by
  rw [baseSetRootRoCacheE, liftExpr2_eval, ← baseRootList_projVal]; rfl

private theorem syncShcrShadowRespC_compOK (A : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hBase : BaseRoInv L_key (projVal shcrStTy (scsE.eval ρ).2).1)
    (hAvl : RoBothAvlInv L_key m hBnd (roBothE.eval ρ)) :
    CompOK pqAuthPrimIface A (AuthDomShort B_spqr B_pt B_ct)
      (syncShcrShadowRespC cap scsE roBothE) ρ
      (fun out => ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2) := by
  unfold syncShcrShadowRespC
  apply CompOK.letC
  refine CompOK.bind (syncRoBothC_compOK A _ cap _ _ _ _ hAvl
    (fun kv hkv => by rw [baseRoCacheE_eval] at hkv; exact hBase.1 kv (mem_of_head_eq_some hkv))
    (fun kv hkv => by
      rw [baseRootRoCacheE_eval] at hkv; have h := hBase.2 kv (mem_of_head_eq_some hkv)
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩))
    fun _ hboth' => CompOK.ret ⟨⟨hBase⟩, hboth'⟩

private theorem shcrBaseArmC_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS)
    (hstep : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ authStateTy) (x : Var Γ₂ arg) (ρ : Env Δ),
      LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) (step st x) ρ
        (fun r => baseRoList r.2 = baseRoList ((v st).eval ρ) ∧
          baseRootList r.2 = baseRootList ((v st).eval ρ)))
    {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (xv : (embedTy arg).denote) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (ρ : Env Γ)
    (hs : ShcrRoBothInv L_key m hBnd s) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shcrBaseArmC (S := S) step) (.cons xv (.cons s ρ)) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A
      (wireEval (shcrBaseArmC (S := S) step) (.cons xv (.cons s ρ))),
      ShcrRoBothInv L_key m hBnd out.2 := by
  unfold shcrBaseArmC
  let stepC : Comp pqxdhOps pqPrimIface [.prod authStateTy arg]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun st =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    step st x
  refine CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP A B_spqr B_pt B_ct stepC (.pair (.fst (.fst .v1)) .v0)
      (.cons xv (.cons s ρ)) (hstep _ _ _))
    fun r hpr => CompOK.ret (ShcrRoBothInv.of_parts
      (fun e he => by change e ∈ baseRoList (projVal _ r).2 at he; rw [hpr.1] at he; exact hs.ro_ok e he)
      (fun e he => by change e ∈ baseRootList (projVal _ r).2 at he; rw [hpr.2] at he; exact hs.root_ok e he)
      hs.avl_ok))

private theorem roBaseShadowArmC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    (A : AnsPred Ai.toIface) (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy)
    (secE : Expr pqAtomicOps Γ (ReductionDsl.PB 192)) (ρ : Env Γ)
    (hBase : BaseRoInv L_key (projVal authStateTy (sE.eval ρ).1))
    (hAvl : RoBothAvlInv L_key m hBnd (sE.eval ρ).2) (hsec : (secE.eval ρ).length ≤ L_key) :
    CompOK Ai.toIface A Q (roBaseShadowArmC Ai cap sE secE) ρ
      (fun v0 => BaseRoBox L_key (projVal authStateTy v0.2.1) ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roBaseShadowArmC
  apply CompOK.letC
  refine CompOK.bind (roShadowStepC_compOK Ai A Q cap
    (baseRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
    (.cons (sE.eval ρ, secE.eval ρ) ρ) hAvl.1 hsec) fun step hro => CompOK.ret ?_
  have hroMem := hro.2.2; rw [baseRoCacheE_eval] at hroMem
  refine ⟨⟨⟨fun kv hkv => ?_, fun kv hkv => ?_⟩⟩, hro.2.1, hAvl.2.mono le_rfl (Nat.le_succ m) (by omega)⟩
  · change kv ∈ baseRoList (projVal authStateTy ((baseSetRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)) at hkv
    rw [baseSetRoCacheE_ro] at hkv
    rcases hroMem kv hkv with hm | ⟨heq, hdk⟩
    · exact hBase.1 kv hm
    · rw [heq]; exact ⟨hsec, hdk⟩
  · change kv ∈ baseRootList (projVal authStateTy ((baseSetRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)) at hkv
    rw [baseSetRoCacheE_root] at hkv; exact hBase.2 kv hkv

private theorem roRootBaseShadowArmC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    (A : AnsPred Ai.toIface) (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32))) (ρ : Env Γ)
    (hBase : BaseRoInv L_key (projVal authStateTy (sE.eval ρ).1))
    (hAvl : RoBothAvlInv L_key m hBnd (sE.eval ρ).2)
    (hrk : (inpE.eval ρ).1.length ≤ L_key) (hdh : (inpE.eval ρ).2.length ≤ L_key) :
    CompOK Ai.toIface A Q (roRootBaseShadowArmC Ai cap sE inpE) ρ
      (fun v0 => BaseRoBox L_key (projVal authStateTy v0.2.1) ∧
        RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roRootBaseShadowArmC
  apply CompOK.letC
  refine CompOK.bind (roRootShadowStepC_compOK Ai A Q cap
    (baseRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
    (.cons (sE.eval ρ, inpE.eval ρ) ρ) hAvl.2 ⟨hrk, hdh⟩) fun step hrt => CompOK.ret ?_
  have hrtMem := hrt.2.2; rw [baseRootRoCacheE_eval] at hrtMem
  refine ⟨⟨⟨fun kv hkv => ?_, fun kv hkv => ?_⟩⟩, hAvl.1.mono le_rfl (Nat.le_succ m) (by omega), hrt.2.1⟩
  · change kv ∈ baseRoList (projVal authStateTy ((baseSetRootRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)) at hkv
    rw [baseSetRootRoCacheE_ro] at hkv; exact hBase.1 kv hkv
  · change kv ∈ baseRootList (projVal authStateTy ((baseSetRootRoCacheE Expr.v1.fst.fst Expr.v0.snd.fst).eval _)) at hkv
    rw [baseSetRootRoCacheE_root] at hkv
    rcases hrtMem kv hkv with hm | ⟨heq, hdk⟩
    · exact hBase.2 kv hm
    · rw [heq]; exact ⟨hrk, hdh, hdk⟩

private theorem shcrGenSpkArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) (F : AuthKindFuels) {L_key m hBnd : ℕ}
    (xv : ℕ × ℕ) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (qV : (authCodec S).Q.denote) (hs : ShcrRoBothInv L_key m hBnd s) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [.prod .nat .nat, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
      .bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrGenSpkB S F.K_on s' x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))
    compQFit A (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      ShcrRoBothInv L_key m hBnd out.2 := by
  intro arm
  let stepC : Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    shcrGenSpkB S F.K_on s' x
  refine CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP A B_spqr B_pt B_ct stepC (.pair (.fst .v1) .v0)
      (.cons xv (.cons s (.cons qV .nil))) (shcrGenSpkB_legWP (pullAns A) B_spqr B_pt B_ct S F.K_on _ _ _))
    fun r hpr => CompOK.ret (ShcrRoBothInv.of_parts
      (fun e he => by change e ∈ baseRoList (projVal _ r).2.1 at he; rw [hpr.1] at he; exact hs.ro_ok e he)
      (fun e he => by change e ∈ baseRootList (projVal _ r).2.1 at he; rw [hpr.2] at he; exact hs.root_ok e he)
      hs.avl_ok))

private theorem shcrSendArm_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authSendQAtomicTy.denote) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (qV : (authCodec S).Q.denote) (hs : ShcrRoBothInv L_key m hBnd s)
    (hm0 : xv.2.2.2.1.length ≤ B_pt) (hm1 : xv.2.2.2.2.length ≤ B_pt) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
      .bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrSendKC S F.K_on F.K_ro opk s' x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG) (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  intro arm
  let ρ' : Env [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] :=
    .cons xv (.cons s (.cons qV .nil))
  let stepC : Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    shcrSendKC S F.K_on F.K_ro opk s' x
  exact CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct stepC (.pair (.fst .v1) .v0) ρ'
      (shcrSendKC_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
        (pullAns_x25519_le capG) (pullAns_kemEncaps_le capG)
        S F.K_on F.K_ro opk _ _ _ hs.baseInv hLe hLrt hm0 hm1))
    fun r hr => syncShcrShadowRespC_compOK (authPrimAnsAG capG) B_spqr B_pt B_ct F.K_cap
      .v0 (.snd .v2) (.cons r ρ') hr hs.avl_ok)

private theorem shcrRecvArm_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authRecvQAtomicTy.denote) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (qV : (authCodec S).Q.denote) (hs : ShcrRoBothInv L_key m hBnd s)
    (hpq : xv.2.2.2.2.2.1.length ≤ B_spqr) (hct : xv.2.2.2.2.2.2.length ≤ B_ct) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
      .bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrAcceptKB S F.K_on F.K_ro opk s' x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG) (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  intro arm
  let ρ' : Env [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] :=
    .cons xv (.cons s (.cons qV .nil))
  let stepC : Comp pqxdhOps pqPrimIface [.prod shcrStTy recvQTy]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    shcrAcceptKB S F.K_on F.K_ro opk s' x
  exact CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct stepC (.pair (.fst .v1) .v0) ρ'
      (shcrAcceptKB_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
        (pullAns_x25519_le capG) (pullAns_kemDecaps_le capG)
        S F.K_on F.K_ro opk _ _ _ hs.baseInv hLd hLrt hpq hct))
    fun r hr => syncShcrShadowRespC_compOK (authPrimAnsAG capG) B_spqr B_pt B_ct F.K_cap
      .v0 (.snd .v2) (.cons r ρ') hr hs.avl_ok)

private theorem shcrRoArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (sec : Bytes)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (qV : (authCodec S).Q.denote)
    (hs : ShcrRoBothInv L_key m hBnd s) (hsec : sec.length ≤ L_key) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [ReductionDsl.PB 192, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
      .bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
    compQFit A (AuthDomShort B_spqr B_pt B_ct) arm (.cons sec (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval arm (.cons sec (.cons s (.cons qV .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 :=
  CompOK.out (CompOK.bind
    (roBaseShadowArmC_compOK aiAuthPrim A (AuthDomShort B_spqr B_pt B_ct) F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (.cons sec (.cons s (.cons qV .nil)))
      hs.baseInv hs.avl_ok hsec)
    fun _ hv0 => CompOK.ret ⟨hv0.1, hv0.2⟩)

private theorem shcrRoRootArm_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (rk dh : Bytes)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (qV : (authCodec S).Q.denote)
    (hs : ShcrRoBothInv L_key m hBnd s) (hrk : rk.length ≤ L_key) (hdh : dh.length ≤ L_key) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), .prod (embedTy shcrStTy) roBothAvlTy,
          (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
      .bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
    compQFit A (AuthDomShort B_spqr B_pt B_ct) arm (.cons (rk, dh) (.cons s (.cons qV .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval arm (.cons (rk, dh) (.cons s (.cons qV .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 :=
  CompOK.out (CompOK.bind
    (roRootBaseShadowArmC_compOK aiAuthPrim A (AuthDomShort B_spqr B_pt B_ct) F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (.cons (rk, dh) (.cons s (.cons qV .nil)))
      hs.baseInv hs.avl_ok hrk hdh)
    fun _ hv0 => CompOK.ret ⟨hv0.1, hv0.2⟩)

private theorem shcrSendPreArm_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (xv : authSendQAtomicTy.denote) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (qV : (authCodec S).Q.denote) (hs : ShcrRoBothInv L_key m hBnd s)
    (hm0 : xv.2.2.2.1.length ≤ B_pt) (hm1 : xv.2.2.2.2.length ≤ B_pt) :
    let arm : Comp pqAtomicOps pqAuthPrimIface
        [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
        (.sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
          (.prod (ReductionDsl.PB 1568)
            (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))) :=
      .bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
             (tryPauseC S F.K_on opk s' x) fun p =>
           .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt (v p) .noneE fun d =>
             .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu (v d))) (v d))))
          (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
               shcrSendKC S F.K_on F.K_ro opk s' x) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC F.K_cap .v0 (.snd .v3)))
            (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) arm (.cons xv (.cons s (.cons qV .nil))) ∧
    ∀ v ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG) (wireEval arm (.cons xv (.cons s (.cons qV .nil)))),
      Sum.elim
        (fun u => ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
        (fun u => ShcrPausePtOk B_pt u.2.1 ∧ ShcrRoBothInv L_key m hBnd u.2.2) v := by
  intro arm
  let ρ' : Env [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] :=
    .cons xv (.cons s (.cons qV .nil))
  let tryC : Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy)) :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (tryPauseC S F.K_on opk s' x) fun p =>
    .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt (v p) .noneE fun d =>
      .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu (v d))) (v d)))
  have hTry : LegWP (pullAns (authPrimAnsAG capG)) (LegDomShort B_spqr B_pt B_ct) tryC
      (Env.cons (t := .prod shcrStTy sendQTy) (projVal shcrStTy s.1, projVal sendQTy xv) .nil)
      (fun opt => ∀ pq d, opt = some (pq, d) → d.2.2.2.2.2.length ≤ B_pt) := by
    dsimp only [tryC, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.letC, LegWP]
    refine LegWP.mono (tryPauseC S F.K_on opk _ _) (fun p hp => ?_)
      (tryPauseC_legWP _ B_spqr B_pt B_ct S F.K_on opk _ _ _)
    cases p with
    | none => intro _ _ h; cases h
    | some d0 => rintro _ _ ⟨⟩; exact (hp d0 rfl).trans (max_le hm0 hm1)
  let sendC : Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
    shcrSendKC S F.K_on F.K_ro opk s' x
  refine CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct tryC (.pair (.fst .v1) .v0) ρ' hTry)
    fun opt hopt => CompOK.caseOpt (fun _ => ?_) (fun p hsome => ?_))
  · have hSend := liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct sendC
      (.pair (.fst .v2) .v1) (.cons opt ρ')
      (shcrSendKC_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
        (pullAns_x25519_le capG) (pullAns_kemEncaps_le capG)
        S F.K_on F.K_ro opk _ _ _ hs.baseInv hLe hLrt hm0 hm1)
    exact CompOK.bind (CompOK.bind hSend fun r hr =>
      syncShcrShadowRespC_compOK (authPrimAnsAG capG) B_spqr B_pt B_ct F.K_cap
        .v0 (.snd .v3) (.cons r (.cons opt ρ')) hr hs.avl_ok) fun _ hu => CompOK.ret hu
  · have hopt_eq : opt = some p := hsome; subst hopt_eq
    exact CompOK.ret ⟨hopt p.1 (projVal pauseTy p.2) rfl, hs⟩

/-! ## 4. Six Phases on `shcrAuth1KeyKindProgH` & Canonical `canonAuShcrR2` -/

theorem shcrKindInitC_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key : ℕ)
    (S : Setup) (b : QueryBudget) (x : Bytes × Bytes) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct) (shcrKindInitC S b) (.cons x .nil) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A (wireEval (shcrKindInitC S b) (.cons x .nil)),
      ShcrRoBothInv L_key 0 0 out.2 := by
  have hInit : LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) (shcrInit1KeyC S b.q_total)
      (.cons x .nil) (fun u => baseRoList u.2.1 = [] ∧ baseRootList u.2.1 = []) := by
    dsimp only [shcrInit1KeyC]; split_ifs
    · exact fun _ _ => ⟨rfl, rfl⟩
    · exact fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  unfold shcrKindInitC
  refine CompOK.out (CompOK.bind
    (CompOK.of_pair (legWP_sound A B_spqr B_pt B_ct (shcrInit1KeyC S b.q_total) (.cons x .nil) hInit))
    fun v0 hEmpty => CompOK.ret ?_)
  let ρ1 : Env [.prod .unit (embedTy shcrStTy), .prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] :=
    .cons v0 (.cons x .nil)
  refine ShcrRoBothInv.of_parts ?_ ?_ (roBothAvlInv_empty L_key ρ1)
  · intro e he; change e ∈ baseRoList (projVal (.prod .unit shcrStTy) v0).2.1 at he
    rw [hEmpty.1] at he; cases he
  · intro e he; change e ∈ baseRootList (projVal (.prod .unit shcrStTy) v0).2.1 at he
    rw [hEmpty.2] at he; cases he

theorem shcrKindChDoneC_compQFit (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (bOut : Bool) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct) (shcrKindChDoneC S F) (.cons s (.cons bOut .nil)) :=
  compQFit_dropShadow1_noVarLen A B_spqr B_pt B_ct
    (shcrReductionAuthProg S F.K_on F.K_on).chDone rfl s (.cons bOut .nil)

theorem shcrKindFinishC_compQFit (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (bOut : Bool) (y : Bytes × Bytes) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (shcrKindFinishC S F) (.cons s (.cons bOut (.cons y .nil))) :=
  compQFit_dropShadow1_noVarLen A B_spqr B_pt B_ct
    (shcrReductionAuthProg S F.K_on F.K_on).finish rfl s (.cons bOut (.cons y .nil))

theorem shcrKindResumeC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key L_y m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLro : 32 + 4 * (capG (.inl .x25519) / 9) + L_y ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (d : (embedTy pauseTy).denote) (y : Bytes × Bytes)
    (hs : ShcrRoBothInv L_key m hBnd s) (hd : ShcrPausePtOk B_pt d) (hy : y.1.length ≤ L_y) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (shcrKindResumeC S F) (.cons s (.cons d (.cons y .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
      (wireEval (shcrKindResumeC S F) (.cons s (.cons d (.cons y .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  unfold shcrKindResumeC
  let ρ0 : Env [.prod (embedTy shcrStTy) roBothAvlTy, embedTy pauseTy,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] := .cons s (.cons d (.cons y .nil))
  let stepC : Comp pqxdhOps pqPrimIface
      [.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.snd (.var (.succ .zero)))) fun d' =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc =>
    shcrResumeKC F.K_on1 F.K_ro sc d' s'
  have hLeg : LegWP (pullAns (authPrimAnsAG capG)) (LegDomShort B_spqr B_pt B_ct) stepC
      (.cons (projVal (.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568))))
        ((.pair (.fst .v0) (.pair .v1 .v2) : Expr pqAtomicOps _ _).eval ρ0)) .nil)
      (fun r => BaseRoInv L_key r.2.1) := by
    dsimp only [stepC, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, Comp.letC, LegWP]
    exact shcrResumeKC_legWP (pullAns (authPrimAnsAG capG)) B_spqr B_pt B_ct
      (pullAns_x25519_le capG) F.K_on1 F.K_ro _ _ _ _ hs.baseInv hy hLro hLrt hd
  exact CompOK.out (CompOK.bind
    (liftAuthPrim1_of_legWP (authPrimAnsAG capG) B_spqr B_pt B_ct stepC
      (.pair (.fst .v0) (.pair .v1 .v2)) ρ0 hLeg)
    fun r hr => syncShcrShadowRespC_compOK (authPrimAnsAG capG) B_spqr B_pt B_ct F.K_cap
      .v0 (.snd .v1) (.cons r ρ0) hr hs.avl_ok)

-- 14-constructor `dispatchAuthQ` case split in `shcrKindHandlePostC`.
set_option maxHeartbeats 600000 in
/-- `ShcrRoBothInv` + `compQFit (AuthDomShort B_spqr B_pt B_ct)` step for `shcrKindHandlePostC`. -/
theorem shcrKindHandlePostC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (q : AuthQuery S)
    (hs : ShcrRoBothInv L_key m hBnd s) (hq : AuthQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (shcrKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
      (wireEval (shcrKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  have hmono : ∀ {s' : (embedTy shcrStTy).denote × roBothAvlTy.denote},
      ShcrRoBothInv L_key m hBnd s' →
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) s' :=
    fun h => h.mono le_rfl (Nat.le_succ m) (by omega)
  unfold shcrKindHandlePostC
  let ρt : Env [(authCodec S).Q] := .cons ((authCodec S).qenc q) .nil
  let ρ0 : Env [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] := .cons s ρt
  refine dispatchAuthQ_ok (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
    (Γ := [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q])
    (out := .prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
    (.var (.succ .zero)) ρ0 q rfl
    (P := fun out => ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2)
    _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    have h := shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S (fun st u' => initPrin1KeyKB F st u')
      (fun st u' ρ => initPrin1KeyFuelB_legWP _ B_spqr B_pt B_ct F.K_on st u' ρ) u.val s ρt hs
    exact ⟨h.1, fun _ ho => hmono (h.2 _ ho)⟩
  · rintro u rfl
    have h := shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S (fun st u' => corruptKB F st u')
      (fun st u' ρ => corruptB_legWP _ B_spqr B_pt B_ct F.K_on st u' ρ) u.val s ρt hs
    exact ⟨h.1, fun _ ho => hmono (h.2 _ ho)⟩
  · rintro u j rfl
    have h := shcrGenSpkArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S F (u.val, j.val) s
      ((authCodec S).qenc (.genSPK u j)) hs
    exact ⟨h.1, fun _ ho => hmono (h.2 _ ho)⟩
  · rintro u j o rfl
    have h := shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S (fun st x' => genOpkKB F st x')
      (fun st x' ρ => genOpkB_legWP _ B_spqr B_pt B_ct F.K_on st x' ρ) (u.val, (j.val, o.val)) s ρt hs
    exact ⟨h.1, fun _ ho => hmono (h.2 _ ho)⟩
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact shcrSendArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact shcrSendArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact shcrRecvArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact shcrRecvArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2)
  · rintro sec rfl; exact shcrRoArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F sec s _ hs hq
  · rintro rk dh rfl; exact shcrRoRootArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F rk dh s _ hs hq.1 hq.2
  · rintro rfl; exact ⟨trivial, fun _ ho => by rw [mem_gsupp_comp_ret (I := pqAuthPrimIface) ho]; exact hmono hs⟩
  · rintro sk rfl
    have h := shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S (fun st sk' => registerKB st sk')
      (fun st sk' ρ => registerB_legWP _ B_spqr B_pt B_ct st sk' ρ) sk s ρt hs
    exact ⟨h.1, fun _ ho => hmono (h.2 _ ho)⟩

-- 14-constructor `dispatchAuthQ` + pause-branch case split in `shcrKindHandlePreC`.
set_option maxHeartbeats 600000 in
/-- `ShcrRoBothInv` + `ShcrPausePtOk` + `compQFit (AuthDomShort B_spqr B_pt B_ct)` step for
`shcrKindHandlePreC`. -/
theorem shcrKindHandlePreC_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLe : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (q : AuthQuery S)
    (hs : ShcrRoBothInv L_key m hBnd s) (hq : AuthQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (shcrKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ v ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
      (wireEval (shcrKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      Sum.elim
        (fun u => ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
        (fun u => ShcrPausePtOk B_pt u.2.1 ∧ ShcrRoBothInv L_key m hBnd u.2.2) v := by
  have hmono : ∀ {s' : (embedTy shcrStTy).denote × roBothAvlTy.denote},
      ShcrRoBothInv L_key m hBnd s' →
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) s' :=
    fun h => h.mono le_rfl (Nat.le_succ m) (by omega)
  unfold shcrKindHandlePreC
  let ρ0 : Env [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] :=
    .cons s (.cons ((authCodec S).qenc q) .nil)
  refine dispatchAuthQ_ok (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
    (Γ := [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q])
    (out := .sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
      (.prod (ReductionDsl.PB 1568)
        (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))
    (.var (.succ .zero)) ρ0 q rfl
    (P := Sum.elim
      (fun u => ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) u.2)
      (fun u => ShcrPausePtOk B_pt u.2.1 ∧ ShcrRoBothInv L_key m hBnd u.2.2))
    _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact CompOK.inl_bind (shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S
      (fun st u' => initPrin1KeyKB F st u') (fun st u' ρ => initPrin1KeyFuelB_legWP _ B_spqr B_pt B_ct F.K_on st u' ρ)
      u.val s _ hs) (fun _ => hmono)
  · rintro u rfl
    exact CompOK.inl_bind (shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S
      (fun st u' => corruptKB F st u') (fun st u' ρ => corruptB_legWP _ B_spqr B_pt B_ct F.K_on st u' ρ)
      u.val s _ hs) (fun _ => hmono)
  · rintro u j rfl
    exact CompOK.inl_bind (shcrGenSpkArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S F (u.val, j.val) s _ hs)
      (fun _ => hmono)
  · rintro u j o rfl
    exact CompOK.inl_bind (shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S
      (fun st x' => genOpkKB F st x') (fun st x' ρ => genOpkB_legWP _ B_spqr B_pt B_ct F.K_on st x' ρ)
      (u.val, (j.val, o.val)) s _ hs) (fun _ => hmono)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact shcrSendPreArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ _ xv rfl hm0 hm1
    exact shcrSendPreArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLe hLrt xv s _ hs (hm0 ▸ hq.1) (hm1 ▸ hq.2)
  · rintro _ _ _ _ xv rfl hpq hct
    exact CompOK.inl_bind (shcrRecvArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F true hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2))
      (fun _ h => h)
  · rintro _ _ _ _ xv rfl hpq hct
    exact CompOK.inl_bind (shcrRecvArm_ok capG B_spqr B_pt B_ct L_key m hBnd S F false hLd hLrt xv s _ hs (hpq ▸ hq.1) (hct ▸ hq.2))
      (fun _ h => h)
  · rintro sec rfl
    exact CompOK.inl_bind (shcrRoArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F sec s _ hs hq) (fun _ h => h)
  · rintro rk dh rfl
    exact CompOK.inl_bind (shcrRoRootArm_ok (authPrimAnsAG capG) B_spqr B_pt B_ct L_key m hBnd S F rk dh s _ hs hq.1 hq.2) (fun _ h => h)
  · rintro rfl; exact CompOK.out (CompOK.ret (hmono hs))
  · rintro sk rfl
    exact CompOK.inl_bind (shcrBaseArmC_ok (authPrimAnsAG capG) B_spqr B_pt B_ct S
      (fun st sk' => registerKB st sk') (fun st sk' ρ => registerB_legWP _ B_spqr B_pt B_ct st sk' ρ)
      sk s _ hs) (fun _ => hmono)

/-! ## 5. Complete `ReachOK2QY`, Clamp Adapters, & All 6 `compQFit` Phases on `canonAuShcrR2` -/

@[expose] def shcrReach1 (L_key cap q₁ : ℕ) (n : ℕ)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop :=
  ShcrRoBothInv L_key (q₁ - n) (avlHStep cap (q₁ - n)) s

@[expose] def shcrReachP (B_pt L_key cap q₁ : ℕ)
    (pv : (embedTy pauseTy).denote) (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop :=
  ShcrPausePtOk B_pt pv ∧ ShcrRoBothInv L_key q₁ (avlHStep cap q₁) s

@[expose] def shcrReach2 (L_key cap q₁ q₂ : ℕ) (n : ℕ)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop :=
  ShcrRoBothInv L_key (q₁ + 1 + (q₂ - n)) (avlHStep cap (q₁ + 1 + (q₂ - n))) s

theorem shcrAuth1KeyKindProgH_reachOK2QY (S : Setup) (b : QueryBudget)
    (capGa : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key L_y q₁ q₂ : ℕ) (x : Bytes × Bytes)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLy : 32 + 4 * (capGa (.inl .x25519) / 9) + L_y ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key) :
    let F := AuthKindFuels.ofBudget S b
    ReachOK2QY (shcrAuth1KeyKindProgH S b) (authPrimAnsAG capGa)
      (AuthQueryShort B_spqr B_pt B_ct L_key) (fun y : Bytes × Bytes => y.1.length ≤ L_y)
      (shcrReach1 L_key F.K_cap q₁) (shcrReach2 L_key F.K_cap q₁ q₂)
      (shcrReachP B_pt L_key F.K_cap q₁) q₁ q₂ x := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa [shcrReach1, avlHStep] using (shcrKindInitC_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct L_key S b x).2 v hv
  · intro n s hn hr t ht v hv
    have hstep := (shcrKindHandlePreC_ok capGa B_spqr B_pt B_ct L_key
      (q₁ - (n + 1)) (avlHStep F.K_cap (q₁ - (n + 1))) S F hLe hLd hLrt s t hr ht).2 v hv
    have hsub : q₁ - (n + 1) + 1 = q₁ - n := by omega
    cases v with
    | inl u => change ShcrRoBothInv L_key (q₁ - n) (avlHStep F.K_cap (q₁ - n)) u.2; rw [← hsub]; exact hstep
    | inr u => exact ⟨hstep.1, hstep.2.mono le_rfl (by omega) (avlHStep_mono F.K_cap (by omega))⟩
  · intro _ _ _ hr; exact hr.mono le_rfl (by omega) (avlHStep_mono F.K_cap (by omega))
  · intro pv s hr y hy v hv
    simpa [shcrReach2, avlHStep] using (shcrKindResumeC_ok capGa B_spqr B_pt B_ct L_key L_y q₁
      (avlHStep F.K_cap q₁) S F hLy hLrt s pv y hr.2 hr.1 hy).2 v hv
  · intro n s hn hr t ht v hv
    have hstep := (shcrKindHandlePostC_ok capGa B_spqr B_pt B_ct L_key
      (q₁ + 1 + (q₂ - (n + 1))) (avlHStep F.K_cap (q₁ + 1 + (q₂ - (n + 1)))) S F
      hLe hLd hLrt s t hr ht).2 v hv
    have hsub : q₁ + 1 + (q₂ - (n + 1)) + 1 = q₁ + 1 + (q₂ - n) := by omega
    change ShcrRoBothInv L_key (q₁ + 1 + (q₂ - n)) (avlHStep F.K_cap (q₁ + 1 + (q₂ - n))) v.2
    rw [← hsub]; exact hstep

theorem shcrKindInitC_clamped_ok (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct L_key : ℕ)
    (S : Setup) (b : QueryBudget)
    (e₁ : Expr pqAtomicOps [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)]
      (.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)))
    (ren₁ : ∀ {u : Ty pqAtomicSig},
      Var [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] u →
      Var [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168),
           .prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] u)
    (x : Bytes × Bytes)
    (hren₁ : ren₁ (.zero : Var [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] _) = .zero) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (.bind (.ret e₁) (compRename ren₁ (shcrKindInitC S b))) (.cons x .nil) ∧
    ∀ out ∈ gsupp pqAuthPrimIface A
        (wireEval (.bind (.ret e₁) (compRename ren₁ (shcrKindInitC S b))) (.cons x .nil)),
      ShcrRoBothInv L_key 0 0 out.2 := by
  have h := shcrKindInitC_ok A B_spqr B_pt B_ct L_key S b (e₁.eval (.cons x .nil))
  exact compQFit_gsupp_let_ren1 A (AuthDomShort B_spqr B_pt B_ct) e₁ ren₁ (shcrKindInitC S b) x hren₁ h.1 h.2

theorem shcrKindResumeC_clamped_ok (capG : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key L_y m hBnd : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (hLy : 32 + 4 * (capG (.inl .x25519) / 9) + L_y ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capG (.inl .x25519) / 9 ≤ L_key)
    (e₃ : Expr pqAtomicOps [(embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)]
      (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)))
    (ren₃ : ∀ {u : Ty pqAtomicSig},
      Var [(embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u →
      Var [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568),
        (embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (d : (embedTy pauseTy).denote) (y : Bytes × Bytes)
    (hs : ShcrRoBothInv L_key m hBnd s) (hd : ShcrPausePtOk B_pt d)
    (hy : (e₃.eval (.cons s (.cons d (.cons y .nil)))).1.length ≤ L_y)
    (hren0 : ren₃ .zero = .succ .zero) (hren1 : ren₃ (.succ .zero) = .succ (.succ .zero))
    (hren2 : ren₃ (.succ (.succ .zero)) = .zero) :
    compQFit (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct)
      (.bind (.ret e₃) (compRename ren₃ (shcrKindResumeC S F))) (.cons s (.cons d (.cons y .nil))) ∧
    ∀ out ∈ gsupp pqAuthPrimIface (authPrimAnsAG capG)
        (wireEval (.bind (.ret e₃) (compRename ren₃ (shcrKindResumeC S F)))
          (.cons s (.cons d (.cons y .nil)))),
      ShcrRoBothInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap F.K_cap) out.2 := by
  have h := shcrKindResumeC_ok capG B_spqr B_pt B_ct L_key L_y m hBnd S F hLy hLrt s d
    (e₃.eval (.cons s (.cons d (.cons y .nil)))) hs hd hy
  exact compQFit_gsupp_let_ren3 (authPrimAnsAG capG) (AuthDomShort B_spqr B_pt B_ct) e₃ ren₃
    (shcrKindResumeC S F) s d y hren0 hren1 hren2 h.1 h.2

private theorem shcrKindFinishC_clamped_compQFit (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    (S : Setup) (F : AuthKindFuels)
    (e₃ : Expr pqAtomicOps [(embedTy shcrStTy).prod roBothAvlTy, .bool,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)]
      (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)))
    (ren₃ : ∀ {u : Ty pqAtomicSig},
      Var [(embedTy shcrStTy).prod roBothAvlTy, .bool,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u →
      Var [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568),
        (embedTy shcrStTy).prod roBothAvlTy, .bool,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (bOut : Bool) (y : Bytes × Bytes)
    (hren0 : ren₃ .zero = .succ .zero) (hren1 : ren₃ (.succ .zero) = .succ (.succ .zero))
    (hren2 : ren₃ (.succ (.succ .zero)) = .zero) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (.bind (.ret e₃) (compRename ren₃ (shcrKindFinishC S F)))
      (.cons s (.cons bOut (.cons y .nil))) :=
  (compQFit_gsupp_let_ren3 A (AuthDomShort B_spqr B_pt B_ct) e₃ ren₃ (shcrKindFinishC S F)
    s bOut y hren0 hren1 hren2
    (shcrKindFinishC_compQFit A B_spqr B_pt B_ct S F s bOut (e₃.eval (.cons s (.cons bOut (.cons y .nil)))))
    (fun _ _ => trivial)).1

private theorem shcrAuth1KeyKindProgH_clamped_reachOK2QY (S : Setup) (b : QueryBudget)
    (capGa : AuthPTag → ℕ) (B_spqr B_pt B_ct L_key L_y q₁ q₂ : ℕ) (x : Bytes × Bytes)
    (YOK : Bytes × Bytes → Prop)
    (e₁ : Expr pqAtomicOps [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)]
      (.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)))
    (ren₁ : ∀ {u : Ty pqAtomicSig},
      Var [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] u →
      Var [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168),
           .prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)] u)
    (e₃ : Expr pqAtomicOps [(embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)]
      (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)))
    (ren₃ : ∀ {u : Ty pqAtomicSig},
      Var [(embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u →
      Var [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568),
        (embedTy shcrStTy).prod roBothAvlTy, embedTy pauseTy,
        .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] u)
    (cFin : Comp pqAtomicOps pqAuthPrimIface
      [(embedTy shcrStTy).prod roBothAvlTy, .bool,
       .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)] (ReductionDsl.PB 1568))
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLy : 32 + 4 * (capGa (.inl .x25519) / 9) + L_y ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (hyC : ∀ s d y, YOK y → (e₃.eval (.cons s (.cons d (.cons y .nil)))).1.length ≤ L_y)
    (hren₁ : ren₁ .zero = .zero) (hren₃0 : ren₃ .zero = .succ .zero)
    (hren₃1 : ren₃ (.succ .zero) = .succ (.succ .zero))
    (hren₃2 : ren₃ (.succ (.succ .zero)) = .zero) :
    let F := AuthKindFuels.ofBudget S b
    ReachOK2QY
      { shcrAuth1KeyKindProgH S b with
        init := .bind (.ret e₁) (compRename ren₁ (shcrKindInitC S b))
        resume := .bind (.ret e₃) (compRename ren₃ (shcrKindResumeC S F))
        finish := cFin }
      (authPrimAnsAG capGa) (AuthQueryShort B_spqr B_pt B_ct L_key) YOK
      (shcrReach1 L_key F.K_cap q₁) (shcrReach2 L_key F.K_cap q₁ q₂)
      (shcrReachP B_pt L_key F.K_cap q₁) q₁ q₂ x := by
  intro F
  have hRaw := shcrAuth1KeyKindProgH_reachOK2QY S b capGa B_spqr B_pt B_ct L_key L_y q₁ q₂ x hLe hLd hLy hLrt
  refine ⟨?_, hRaw.rPre, hRaw.rCD, ?_, hRaw.rPost⟩
  · intro v hv
    simpa [shcrReach1, avlHStep] using
      (shcrKindInitC_clamped_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct L_key S b e₁ ren₁ x hren₁).2 v hv
  · intro pv s hr y hy v hv
    simpa [shcrReach2, avlHStep] using
      (shcrKindResumeC_clamped_ok capGa B_spqr B_pt B_ct L_key L_y q₁ (avlHStep F.K_cap q₁) S F
        hLy hLrt e₃ ren₃ s pv y hr.2 hr.1 (hyC s pv y hy) hren₃0 hren₃1 hren₃2).2 v hv

theorem canonAuShcrR2_reachOK2QY_uncond (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key q₁ q₂ : ℕ) (x : Bytes × Bytes)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hL32 : 32 + 4 * (capGa (.inl .x25519) / 9) + 32 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key) :
    let F := AuthKindFuels.ofBudget S b
    ReachOK2QY (canonAuShcrR2 S b w hw) (authPrimAnsAG capGc)
      (AuthQueryShort B_spqr B_pt B_ct L_key) (fun _ : Bytes × Bytes => True)
      (shcrReach1 L_key F.K_cap q₁) (shcrReach2 L_key F.K_cap q₁ q₂)
      (shcrReachP B_pt L_key F.K_cap q₁) q₁ q₂ x :=
  reachOK2QY_canonAuShcrR2_G S b hw capGc capGa hcap
    (shcrAuth1KeyKindProgH_clamped_reachOK2QY S b capGa B_spqr B_pt B_ct L_key 32 q₁ q₂ x (fun _ => True)
      (PqCanonClampIn.clampFixedE (.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)) (.var .zero))
      PqCanonClampIn.renClamp1
      (PqCanonClampIn.clampFixedE (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)) (.var (.succ (.succ .zero))))
      PqCanonClampIn.renClamp3 (PqCanonClampIn.clampIn2 (shcrAuth1KeyKindProgH S b)).finish
      hLe hLd hL32 hLrt
      (fun _ _ y _ => by
        rw [PqCanonClampIn.clampFixedE_eval]
        dsimp only [PqCanonClampIn.clampFixedVal, Expr.eval, Env.get]
        exact List.length_take_le 32 y.1)
      rfl rfl rfl rfl)

theorem canonAuShcrR2_compQFit_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (x : Bytes × Bytes) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).init (.cons x .nil) :=
  compQFit_canonAuShcrR2_init S b hw capGc capGa hcap B_spqr B_pt B_ct (.cons x .nil)
    (shcrKindInitC_clamped_ok (authPrimAnsAG capGa) B_spqr B_pt B_ct 0 S b
      (PqCanonClampIn.clampFixedE (.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)) (.var .zero))
      PqCanonClampIn.renClamp1 x rfl).1

theorem canonAuShcrR2_compQFit_handlePre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (q : AuthQuery S)
    (hs : ShcrRoBothInv L_key m hBnd s) (hq : AuthQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).handlePre
      (.cons s (.cons ((authCodec S).qenc q) .nil)) :=
  compQFit_canonAuShcrR2_handlePre S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (shcrKindHandlePreC_ok capGa B_spqr B_pt B_ct L_key m hBnd S (AuthKindFuels.ofBudget S b)
      hLe hLd hLrt s q hs hq).1

theorem canonAuShcrR2_compQFit_chDone (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (bOut : Bool) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).chDone
      (.cons s (.cons bOut .nil)) :=
  compQFit_canonAuShcrR2_chDone S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (shcrKindChDoneC_compQFit (authPrimAnsAG capGa) B_spqr B_pt B_ct S (AuthKindFuels.ofBudget S b) s bOut)

theorem canonAuShcrR2_compQFit_resume_uncond (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (hL32 : 32 + 4 * (capGa (.inl .x25519) / 9) + 32 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote)
    (d : (embedTy pauseTy).denote) (y : Bytes × Bytes)
    (hs : ShcrRoBothInv L_key m hBnd s) (hd : ShcrPausePtOk B_pt d) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).resume
      (.cons s (.cons d (.cons y .nil))) :=
  compQFit_canonAuShcrR2_resume S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (shcrKindResumeC_clamped_ok capGa B_spqr B_pt B_ct L_key 32 m hBnd S
      (AuthKindFuels.ofBudget S b) hL32 hLrt
      (PqCanonClampIn.clampFixedE (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568))
        (.var (.succ (.succ .zero))))
      PqCanonClampIn.renClamp3 s d y hs hd
      (by
        rw [PqCanonClampIn.clampFixedE_eval]
        dsimp only [PqCanonClampIn.clampFixedVal, Expr.eval, Env.get]
        exact List.length_take_le 32 y.1)
      rfl rfl rfl).1

theorem canonAuShcrR2_compQFit_handlePost (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct L_key m hBnd : ℕ)
    (hLe : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemEncaps) / 9 ≤ L_key)
    (hLd : 32 + 4 * (capGa (.inl .x25519) / 9) + capGa (.inl .kemDecaps) / 9 ≤ L_key)
    (hLrt : 32 ≤ L_key ∧ capGa (.inl .x25519) / 9 ≤ L_key)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (q : AuthQuery S)
    (hs : ShcrRoBothInv L_key m hBnd s) (hq : AuthQueryShort B_spqr B_pt B_ct L_key q) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).handlePost
      (.cons s (.cons ((authCodec S).qenc q) .nil)) :=
  compQFit_canonAuShcrR2_handlePost S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (shcrKindHandlePostC_ok capGa B_spqr B_pt B_ct L_key m hBnd S (AuthKindFuels.ofBudget S b)
      hLe hLd hLrt s q hs hq).1

theorem canonAuShcrR2_compQFit_finish (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (bOut : Bool) (y : Bytes × Bytes) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).finish
      (.cons s (.cons bOut (.cons y .nil))) :=
  compQFit_canonAuShcrR2_finish S b hw capGc capGa hcap B_spqr B_pt B_ct _
    (shcrKindFinishC_clamped_compQFit (authPrimAnsAG capGa) B_spqr B_pt B_ct S
      (AuthKindFuels.ofBudget S b)
      (PqCanonClampIn.clampFixedE (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568))
        (.var (.succ (.succ .zero))))
      PqCanonClampIn.renClamp3 s bOut y rfl rfl rfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort
