/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# Premise-Free Honest-Run State & `≤ n` Response-Length Closer for `canonAuTSigR` (`AuthSigTruncHonResp`)

Untrusted proof module (`std3` axioms only, `0` raises). Establishes:
1. `auTSig_supportWhere_subset_honGsupp`: `compQFit`-guided `supportWhere ⊆ gsupp` into
   `auTGdhHonAns w hw0` on `canonAuTSigR` phases;
2. `auTSig_honInit_gsupp`: `init` establishes `AuTSigHonestSt n` on every `pk : Bytes`;
3. `auTSig_honStep`: `handle` preserves `AuTSigHonestSt n` and emits `≤ n`-bit encoded responses
   on every `t : AuthQuery S` with `((authGame S).encQ t).length ≤ n` across guard-passing queries,
   send plaintext-length rejections (`|m0| ≠ |m1|`), and malformed-KEM recv rejections
   (`|kemCt| ≠ 1568`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonResp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT authRdec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1gParams2Ty a1sRS a1sStTy bindV extractHC
  fgSimTy letV sendQTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedEnv embedTy embedVal embedVal_projVal
  exprRename exprRename_eval mapComp mapExpr_eval projVal tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2ShadowStTy
  a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh
  a1sArm_roQuery a1sDelegateCoreArm a1sWrapNonSendArm fgAuthShadowAuxTy fgCoreArm_recv fgCoreOutTy
  liftCs1 sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindProgH
  a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH fgCoreArm_sendH fgSend2ShadowCH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (a1s2H_noDh_handle)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (pqBaseSampFn_support_subsetG
  valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns (auHonAnsP_of_sigDdhHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (AuSendLenEq auQL1 auQL1_mul18_le auQL2
  auQL2_kem_le auRecvKemLen auTGdh_qencLevHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej (RecvBadKem auHonRejP auKemRejP
  auKemRejP_of_honW auKemRejP_truncVal fgCoreArm_recv_aNone gsupp_liftGdh1
  wireEval_dispatchAuthQ_recvNoOpk wireEval_dispatchAuthQ_recvOpk wireEval_dispatchAuthQ_sendNoOpk
  wireEval_dispatchAuthQ_sendOpk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (auHonAnsP_truncVal auTGdhHonAns
  gsupp_canonKiTruncReSamp_hon gsupp_mono_ans)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit (supportWhere_subset_gsupp_of_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps (authNIO_lt_two_pow_w)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (AuthSigSideNoWireMax auSigCapG30k)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts (AuTSigHonestSt auSigHonRespShpN
  auSigHonStShp auSigT_honHandle_postN auSigT_honInit_postN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach (auSig_shortAnsAt_to_auTSigAns
  auSig_shortAnsAt_to_capG30k)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigShortDom BLen ValLev
  auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1 clampPhase1
  redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (wireEval_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (sigDdhAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigDdhAnsHonest pqChalAnsBudget)

/-! ## 1. `compQFit`-Guided `supportWhere ⊆ gsupp` into `auTGdhHonAns` -/

set_option linter.style.haveILetI false in
/-- Any `kiSdJ w hw0` computation whose `auSigCapG30k`-guarded queries satisfy `AuSigShortDom`
maps honest-wire `supportWhere` outcomes into `gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)`. -/
theorem auTSig_supportWhere_subset_honGsupp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (kiSdJ w hw0) Γ t) (ρ : Env Γ)
    (hc : compQFit
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
      AuSigShortDom c ρ) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let e := (kiSdWS w hw0).wireIso
    supportWhere (fun q y => ∃ a, SigDdhAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
        (wireEval c ρ) ⊆
      gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0) (wireEval c ρ) := by
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let e := (kiSdWS w hw0).wireIso
  let A30 : AnsPred (kiSdJ w hw0) :=
    nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k
  let P : ∀ q : (wireSpec (kiSdJ w hw0)).Domain, (wireSpec (kiSdJ w hw0)).Range q → Prop :=
    fun q y => ∃ a, SigDdhAnsHonest (e.toQ q) a ∧ e.ansBack q a = y
  let A' : AnsPred (kiSdJ w hw0) := fun g x y => auTGdhHonAns w hw0 g x y ∧ A30 g x y
  have hSub := supportWhere_subset_gsupp_of_qfit (I := kiSdJ w hw0) (A := A30) (A' := A')
    (Q := AuSigShortDom) (P := P)
    (fun g x y hq ⟨a, ha, hya⟩ => by
      have hSh : ShortAnsAt _ (pqChalAnsBudget ∘ e.toQ) ⟨g, x⟩ y := by
        rw [← hya]
        exact (shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x⟩ a).mp
          (sigDdhAnsHonest_shortAnsAt (e.toQ ⟨g, x⟩) a ha)
      exact ⟨⟨⟨a, ha, hya⟩, auSig_shortAnsAt_to_auTSigAns w hw0 g x y hq hSh⟩,
        auSig_shortAnsAt_to_capG30k w hw0 g x y hq hSh⟩)
    (fun _ _ _ h => h.2) c ρ hc
  exact hSub.trans (gsupp_mono_ans (fun _ _ _ h => h.1) _)

/-! ## 2. Canonical→Raw Honest `gsupp` Transfer & `NoDhSecretsAuth` on `a1s2KindProgH` -/

private theorem containsDh_a1s2ShadowStTy : containsDhSecretsB a1s2ShadowStTy = false := by
  decide

private theorem containsDh_authQueryAtomicTy : containsDhSecretsB authQueryAtomicTy = false := by
  decide

private theorem containsDh_pqAuthSigDdh_smp :
    ∀ s, containsDhSecretsB (pqAuthSigAndDdhIface.smp.sTy s) = false := by
  intro s; cases s <;> rfl

private theorem containsDh_pqAuthSigDdh_cod :
    ∀ g, containsDhSecretsB (pqAuthSigAndDdhIface.cod g) = false := by
  rintro (t | (_ | ⟨⟩))
  · rcases t with pt | ft
    · cases pt <;> rfl
    · cases ft <;> rfl
  · rfl
  · rfl

/-- Raw `NoDhSecretsAuth` on `(clampIn1 (a1s2KindProgH S b)).handle` under any answer guard `A`. -/
theorem auSig_handle_noDh_raw (S : Setup) (b : QueryBudget) (A : AnsPred pqAuthSigAndDdhIface)
    (s : a1s2ShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (clampIn1 (a1s2KindProgH S b)).handle (.cons s (.cons x .nil))),
      NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons x .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDh_a1s2ShadowStTy s,
     avoidsDhSecrets_of_not_contains _ containsDh_authQueryAtomicTy x, trivial⟩
  intro v hv
  have hav := compNoDhB_sound containsDh_pqAuthSigDdh_smp containsDh_pqAuthSigDdh_cod
    A (a1s2KindProgH S b).handle (.cons s (.cons x .nil)) hEnv (a1s2H_noDh_handle S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hav.2.1

/-- Honest `init` transfer on `canonAuTSigR` into raw `auHonRejP`. -/
theorem auTSig_honInit_gsupp_rawRej (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (pk : Bytes) :
    gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (canonAuTSigR S b w hw0).init (.cons pk .nil)) ⊆
      gsupp pqAuthSigAndDdhIface auHonRejP
        (wireEval (clampIn1 (a1s2KindProgH S b)).init (.cons pk .nil)) :=
  gsupp_canonKiTruncReSamp_hon tightWidths _ (fun g x y => auHonAnsP g x y ∧ auKemRejP g x y)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le)
    (fun g x _ ⟨a, ha, hy⟩ =>
      ⟨hy ▸ auHonAnsP_of_sigDdhHonest tightWidths g x a ha,
        auKemRejP_of_honW tightWidths g x _ ⟨a, ha, hy⟩⟩)
    (fun g x y h => ⟨auHonAnsP_truncVal g x y h.1, auKemRejP_truncVal g x y h.2⟩) _
    (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)).init _

/-- Honest `handle` transfer on `canonAuTSigR` into raw `auHonRejP` (with KEM rejection). -/
theorem auTSig_honHandle_gsupp_rawRej (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (a1s2KindProgH S b).σ.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface auHonRejP
        (wireEval (clampIn1 (a1s2KindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_hon tightWidths _ (fun g x y => auHonAnsP g x y ∧ auKemRejP g x y)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le)
    (fun g x _ ⟨a, ha, hy⟩ =>
      ⟨hy ▸ auHonAnsP_of_sigDdhHonest tightWidths g x a ha,
        auKemRejP_of_honW tightWidths g x _ ⟨a, ha, hy⟩⟩)
    (fun g x y h => ⟨auHonAnsP_truncVal g x y h.1, auKemRejP_truncVal g x y h.2⟩) _
    (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)).handle _

/-- **Honest state at `init`** on `canonAuTSigR` for every `pk : Bytes` and `q_cap : ℕ`. -/
theorem auTSig_honInit_gsupp (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (pk : Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).init (.cons pk .nil)),
      AuTSigHonestSt q_cap v.2 := by
  intro v hv
  have hraw := auTSig_honInit_gsupp_rawRej S b hw0 pk hv
  change v ∈ gsupp pqAuthSigAndDdhIface auHonRejP
    (wireEval (clampPhase1 (a1s2KindProgH S b).init) (.cons pk .nil)) at hraw
  rw [wireEval_clampPhase1 (a1s2KindProgH S b).init pk] at hraw
  have hlen : (clampFixedVal (PB 32) pk).length ≤ 32 := List.length_take_le 32 pk
  have h0 := auSigT_honInit_postN S b auHonRejP (fun _ _ _ h => h.1.1) hlen v hraw
  exact valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le (q_cap / 9)) a1s2ShadowStTy auSigHonStShp h0

/-! ## 3. Send (`|m0| ≠ |m1|`) and Recv (`|kemCt| ≠ 1568`) Rejections on `a1s2KindProgH` -/

/-- Generic wrapper lemma for `a1sDelegateCoreArm`. -/
theorem gsupp_a1sDelegateCoreArm {A : AnsPred pqAuthSigAndDdhIface} (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env Γ)
    {P : authRespAtomicTy.denote → Prop} (hnone : P (Sum.inl ()))
    (hcore : ∀ y ∈ gsupp pqAuthSigAndDdhIface A (wireEval core ρ), P y.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (a1sDelegateCoreArm F stE core) ρ), P v.1 := by
  intro v hv
  unfold a1sDelegateCoreArm at hv
  dsimp only [wireEval] at hv
  split at hv
  · rw [mem_gsupp_pure hv]; exact hnone
  · obtain ⟨x1, hx1, hv⟩ := mem_gsupp_bind hv
    obtain rfl := mem_gsupp_pure hx1
    obtain ⟨x2, hx2, hv⟩ := mem_gsupp_bind hv
    rw [mem_gsupp_pure hv]
    refine hcore x2 (cast (congrArg (fun w => x2 ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hx2)
    exact wireEval_rename core _ ρ _ (fun _ => rfl)

/-- Generic wrapper lemma for `a1sWrapNonSendArm`. -/
theorem gsupp_a1sWrapNonSendArm {A : AnsPred pqAuthSigAndDdhIface} (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env Γ)
    {P : authRespAtomicTy.denote → Prop} (hnone : P (Sum.inl ()))
    (hcore : ∀ y ∈ gsupp pqAuthSigAndDdhIface A (wireEval core ρ), P y.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (a1sWrapNonSendArm F stE core) ρ), P v.1 := by
  intro v hv
  unfold a1sWrapNonSendArm at hv
  dsimp only [wireEval] at hv
  split at hv
  · rw [mem_gsupp_pure hv]; exact hnone
  · exact gsupp_a1sDelegateCoreArm F stE core ρ hnone hcore v hv

private theorem gsupp_liftCs1 {A : AnsPred pqAuthSigAndDdhIface} {a out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)} (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {y : (embedTy out).denote}
    (hy : y ∈ gsupp pqAuthSigAndDdhIface A (wireEval (liftCs1 c argE) ρ)) :
    y ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (mapComp tlAuthSigDdh c) (.cons (argE.eval ρ) .nil)) := by
  obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
  obtain rfl := mem_gsupp_pure hx
  refine cast (congrArg (fun w => y ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hy
  exact wireEval_rename _ _ _ _ (fun v => match v with | .zero => rfl)

/-- Send queries whose two plaintexts differ in length. -/
@[expose] def SendBadLen {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ m0 m1 => m0.length ≠ m1.length
  | .sendNoOPK _ _ _ m0 m1 => m0.length ≠ m1.length
  | _ => False

private theorem rdec_aNone_len (S : Setup) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (Sum.inl ()))).length ≤ 12 := by
  change (BitCodec.encode (0 : Nat)).length ≤ 12
  have h := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 0
  simp at h
  omega

private theorem sendBadLen_of_not {S : Setup} (t : AuthQuery S) (h : ¬ AuSendLenEq t) :
    SendBadLen t := by
  cases t <;> simp_all [AuSendLenEq, SendBadLen]

private theorem recvBadKem_of_not {S : Setup} (t : AuthQuery S)
    (h : ¬ (auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t)) : RecvBadKem t := by
  cases t <;> simp_all [auQL2, auRecvKemLen, RecvBadKem] <;> omega

private theorem wl_letC {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqGapDhIface (t :: Γ) u) (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.letC e k))) (embedEnv ρ) =
      wireEval (mapComp tlAuthSigDdh (liftGdhComp k)) (embedEnv (.cons (e.eval ρ) ρ)) := by
  simp only [Comp.letC, liftGdhComp, mapComp, wireEval, mapExpr_eval, pure_bind, embedEnv]

private theorem wl_ite {Γ : List (Ty pqSig)} {u : Ty pqSig}
    (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqGapDhIface Γ u) (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ite b c d))) (embedEnv ρ) =
      if b.eval ρ then wireEval (mapComp tlAuthSigDdh (liftGdhComp c)) (embedEnv ρ)
      else wireEval (mapComp tlAuthSigDdh (liftGdhComp d)) (embedEnv ρ) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]
  rfl

private theorem wl_ret {Γ : List (Ty pqSig)} {u : Ty pqSig}
    (e : Expr pqxdhOps Γ u) (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ret (I := pqGapDhIface) e)))
        (embedEnv ρ) = pure (embedVal u (e.eval ρ)) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]

private theorem ite_true' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem fgSend2_lenRej (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))).denote)
    (hlen : inp.2.2.2.2.2.2.1.length ≠ inp.2.2.2.2.2.2.2.length) :
    ∃ r, wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk)))
        (embedEnv (.cons inp .nil)) = pure r ∧ r.1 = .inl () := by
  simp only [fgSend2ShadowCH, letV, Comp.iteC]
  rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
  split
  · exact ⟨_, wl_ret _ _, rfl⟩
  · rw [wl_ite]
    split
    · exact ⟨_, wl_ret _ _, rfl⟩
    · rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
      rw [ite_true' ?_]
      · exact ⟨_, wl_ret _ _, rfl⟩
      · cases opk <;>
          (simp [Expr.eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.natEq, Expr.bytesLen]
           exact (decide_eq_false hlen :
             decide (inp.2.2.2.2.2.2.1.length = inp.2.2.2.2.2.2.2.length) = false))

private theorem fgCoreArm_sendH_aNone (A : AnsPred pqAuthSigAndDdhIface) (S : Setup)
    (F : AuthKindFuels) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) (ρ : Env Γ)
    (hlen : (xE.eval ρ).2.2.2.1.length ≠ (xE.eval ρ).2.2.2.2.length) :
    ∀ y ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ), y.1 = .inl () := by
  intro y hy
  unfold fgCoreArm_sendH at hy
  simp only [wireEval] at hy
  obtain ⟨p, hp, hy⟩ := mem_gsupp_bind hy
  obtain rfl := mem_gsupp_pure hp
  obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
  rw [mem_gsupp_pure hy]
  have hz' := gsupp_liftGdh1 _ _ _ hz
  have hx : ∀ {t : Ty pqAtomicSig} (h : t.denote),
      (exprRename (fun {_} v => Var.succ (u := t) v) xE).eval (Env.cons h ρ) = xE.eval ρ :=
    fun {t} h => exprRename_eval xE (fun {_} v => Var.succ (u := t) v) ρ (Env.cons h ρ)
      (fun _ => rfl)
  have hlenA : (projVal (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
      ((Expr.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
          (.snd .v0)) (exprRename Var.succ xE)))).eval (.cons (sigBE.eval ρ, auxE.eval ρ) ρ))).2.2.2.2.2.2.1.length ≠
      (projVal (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
        ((Expr.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
          (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
            (.snd .v0)) (exprRename Var.succ xE)))).eval (.cons (sigBE.eval ρ, auxE.eval ρ) ρ))).2.2.2.2.2.2.2.length := by
    dsimp only [projVal, Expr.eval]
    rw [hx]
    exact hlen
  obtain ⟨r, hr, hr1⟩ := fgSend2_lenRej S F opk _ hlenA
  simp only [embedEnv, embedVal_projVal] at hr
  have hz'' : z ∈ gsupp pqAuthSigAndDdhIface A (pure r) :=
    Eq.mp (congrArg (fun w => z ∈ gsupp pqAuthSigAndDdhIface A w) hr) hz'
  rw [mem_gsupp_pure hz'']
  exact hr1

private def auHonC5 : ℕ := 224000
private def auHonC8 : ℕ := 2100
private def auHonCo : ℕ := 111000

open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le
  encode_uint32_pqxdh_len)
in
private theorem authRdec_encode_le_N {L1 L2 L3 L4 : ℕ} (r : authRT.denote)
    (hno : NoDhSecretsAuth r)
    (hv : ValLev L1 L2 L3 L4 authRespAtomicTy auSigHonRespShpN r) :
    (BitCodec.encode (authRdec r)).length ≤
      max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) := by
  have eB : ∀ {k : ℕ} (x : Bytes),
      x.length ≤ BLen.eval L1 L2 L3 L4 (BLen.const k) →
      (BitCodec.encode x).length ≤ 9 * k + 1 := fun x h => by
    rw [encode_bytes_len]; simp only [BLen.eval, BLen.const] at h; omega
  have eB1 : ∀ {c : ℕ} (x : Bytes),
      x.length ≤ BLen.eval L1 L2 L3 L4 ⟨c, 1, 0, 0, 0⟩ →
      (BitCodec.encode x).length ≤ 9 * c + 9 * L1 + 1 := fun x h => by
    rw [encode_bytes_len]; simp only [BLen.eval] at h; omega
  have eB2 : ∀ {c : ℕ} (x : Bytes),
      x.length ≤ BLen.eval L1 L2 L3 L4 ⟨c, 0, 1, 0, 0⟩ →
      (BitCodec.encode x).length ≤ 9 * c + 9 * L2 + 1 := fun x h => by
    rw [encode_bytes_len]; simp only [BLen.eval] at h; omega
  have eN : ∀ (k : ℕ), k ≤ 11 → (BitCodec.encode k).length ≤ 12 := fun k hk => by
    have h1 := encode_nat_len_le k
    have h2 : Nat.log 2 (k + 1) < 4 :=
      Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 4)
    omega
  have eU : ∀ (u : UInt32), (BitCodec.encode u).length ≤ 32 := fun u => by
    rw [encode_uint32_pqxdh_len]
  have eOU : ∀ (o : Option UInt32), (BitCodec.encode o).length ≤ 33 := fun o => by
    rcases o with _ | u
    · simp [BitCodec.encode]
    · change (true :: BitCodec.encode u).length ≤ 33
      have := eU u; simp only [List.length_cons]; omega
  have hm1 : auHonC5 + 9 * L1 ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_max_left _ _
  have hm2 : auHonC8 + 9 * L2 ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : auHonCo ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [auHonC5, auHonC8, auHonCo] at hm1 hm2 hm3 ⊢
  generalize max (224000 + 9 * L1) (max (2100 + 9 * L2) 111000) = M at hm1 hm2 hm3 ⊢
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | msg | ⟨dk, rk, ck, msg⟩ | u7 |
      ⟨dk, rk, ck, pt⟩ | dk | ⟨rk, ck⟩ | dh
  · cases u0
    change (BitCodec.encode (0 : Nat)).length ≤ _
    have := eN 0 (by decide); omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (k := 2048) a ha
    have e2 := eB (k := 2048) b hb
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (a : Bytes) ++
      BitCodec.encode (b : Bytes)).length ≤ _
    have ht := eN 1 (by decide); simp only [List.length_append]; omega
  · have e1 := eB (k := 2048) pk hv
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (pk : Bytes)).length ≤ _
    have ht := eN 2 (by decide); simp only [List.length_append]; omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (k := 2048) a ha
    have e2 := eB (k := 2048) b hb
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode (a : Bytes) ++
      BitCodec.encode (b : Bytes)).length ≤ _
    have ht := eN 3 (by decide); simp only [List.length_append]; omega
  · obtain ⟨ik, spkId, spk, sig, opk, pqId, pqspk, pqsig⟩ := bnd
    obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hv
    have e1 := eB (k := 2048) ik h1
    have e3 := eB (k := 2048) spk h3
    have e4 := eB (k := 2048) sig h4
    have e7 := eB (k := 2048) pqspk h7
    have e8 := eB (k := 2048) pqsig h8
    have u2 := eU spkId
    have u6 := eU pqId
    have hopkB : (BitCodec.encode (opk : Option (UInt32 × Bytes))).length ≤
        33 + 9 * 2048 + 1 := by
      rcases opk with _ | ⟨uid, o⟩
      · simp [BitCodec.encode]
      · have ho := eB (k := 2048) o h5.2
        have hu := eU uid
        change (true :: (BitCodec.encode (uid : UInt32) ++
          BitCodec.encode (o : Bytes))).length ≤ _
        simp only [List.length_cons, List.length_append]; omega
    change (BitCodec.encode (4 : Nat) ++ (BitCodec.encode (ik : Bytes) ++
      BitCodec.encode (spkId : UInt32) ++ BitCodec.encode (spk : Bytes) ++
      BitCodec.encode (sig : Bytes) ++
      BitCodec.encode (opk : Option (UInt32 × Bytes)) ++
      BitCodec.encode (pqId : UInt32) ++ BitCodec.encode (pqspk : Bytes) ++
      BitCodec.encode (pqsig : Bytes))).length ≤ _
    have ht := eN 4 (by decide); simp only [List.length_append]; omega
  · obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have e1 := eB (k := 2048) ikA h1
    have e2 := eB (k := 2048) ekA h2
    have e6 := eB (k := 2048) kem h6
    have e7 := eB (k := 2048) eph h7
    have e8 := eB (k := 16384) pq h8
    have e9 := eB1 (c := 64) ae h9
    have u3 := eU spkId
    have u5 := eU pqId
    have ho := eOU opkId
    change (BitCodec.encode (5 : Nat) ++ ((BitCodec.encode (ikA : Bytes) ++
      BitCodec.encode (ekA : Bytes) ++ BitCodec.encode (spkId : UInt32) ++
      BitCodec.encode (opkId : Option UInt32) ++ BitCodec.encode (pqId : UInt32) ++
      BitCodec.encode (kem : Bytes)) ++ BitCodec.encode (eph : Bytes) ++
      BitCodec.encode (pq : Bytes) ++ BitCodec.encode (ae : Bytes))).length ≤ _
    have ht := eN 5 (by decide); simp only [List.length_append]; omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    have e1 := eB (k := 2048) ikA h1
    have e2 := eB (k := 2048) ekA h2
    have e6 := eB (k := 2048) kem h6
    have e7 := eB (k := 2048) eph h7
    have e8 := eB (k := 16384) pq h8
    have e9 := eB1 (c := 64) ae h9
    have u3 := eU spkId
    have u5 := eU pqId
    have ho := eOU opkId
    change (BitCodec.encode (6 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes)) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      ((BitCodec.encode (ikA : Bytes) ++ BitCodec.encode (ekA : Bytes) ++
      BitCodec.encode (spkId : UInt32) ++ BitCodec.encode (opkId : Option UInt32) ++
      BitCodec.encode (pqId : UInt32) ++ BitCodec.encode (kem : Bytes)) ++
      BitCodec.encode (eph : Bytes) ++ BitCodec.encode (pq : Bytes) ++
      BitCodec.encode (ae : Bytes))).length ≤ _
    have ht := eN 6 (by decide); simp only [List.length_append]; omega
  · cases u7
    change (BitCodec.encode (7 : Nat)).length ≤ _
    have := eN 7 (by decide); omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    have dp := eB2 (c := 64) pt hpt
    change (BitCodec.encode (8 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes)) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      BitCodec.encode (pt : Bytes)).length ≤ _
    have ht := eN 8 (by decide); simp only [List.length_append]; omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨hd1, hd2, hd3⟩ := hv
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    change (BitCodec.encode (9 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes))).length ≤ _
    have ht := eN 9 (by decide); simp only [List.length_append]; omega
  · obtain ⟨hrk, hck⟩ := hv
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    change (BitCodec.encode (10 : Nat) ++ BitCodec.encode (rk : Bytes) ++
      BitCodec.encode (ck : Bytes)).length ≤ _
    have ht := eN 10 (by decide); simp only [List.length_append]; omega
  · exact hno.elim

private theorem auHon_bound_le_n {S : Setup} {q_cap n : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) (hq : q_cap ≤ n) (hn : 2 ^ 19 ≤ n)
    (heq : AuSendLenEq t) (hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t) :
    max (auHonC5 + 9 * auQL1 t) (max (auHonC8 + 9 * auQL2 t) auHonCo) ≤ n := by
  have h1 := auQL1_mul18_le t ht heq
  have h2 := auQL2_kem_le t ht
  simp only [auHonC5, auHonC8, auHonCo]
  refine max_le (by omega) (max_le ?_ (by omega))
  rcases hkem with h | h <;> omega

section RejBody

attribute [local irreducible] extractHC fgCoreArm_sendH fgCoreArm_recv
  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase

/-- Every `.inl r` outcome of `a1sSendCheckLegCH` has response `aNone` (`r.1 = .inl ()`). -/
theorem a1sSendCheckLegCH_inl_aNone (A : AnsPred pqAuthSigAndDdhIface) (S : Setup)
    (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod a1sStTy sendQTy))) (ρ : Env Γ)
    {r : (embedTy a1sRS).denote}
    (hr : Sum.inl r ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (liftCs1 (a1sSendCheckLegCH S F) argE) ρ)) :
    r.1 = Sum.inl () := by
  have hz := gsupp_liftCs1 (a1sSendCheckLegCH S F) argE ρ hr
  unfold a1sSendCheckLegCH letV bindV Comp.letC Comp.iteC at hz
  dsimp only [mapComp, wireEval] at hz
  obtain ⟨x1, hx1, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx1
  obtain ⟨x2, hx2, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx2
  obtain ⟨x3, hx3, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx3
  obtain ⟨x4, hx4, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx4
  obtain ⟨x5, hx5, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx5
  obtain ⟨x6, hx6, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure hx6
  obtain ⟨fg, -, hz⟩ := mem_gsupp_bind hz
  split at hz
  · have heq := mem_gsupp_pure hz
    cases heq
    rfl
  · have heq := mem_gsupp_pure hz
    cases heq

/-- **Send arm reject (`a1sArm_sendH`).** When `|m0| ≠ |m1|`, every guarded output returns `aNone`. -/
theorem a1sArm_sendH_aNone (A : AnsPred pqAuthSigAndDdhIface) (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (x : authSendQAtomicTy.denote) (s : a1s2ShadowStTy.denote)
    (q : authQueryAtomicTy.denote) (hlen : x.2.2.2.1.length ≠ x.2.2.2.2.length) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1sArm_sendH S F opk) (.cons x (.cons s (.cons q .nil)))),
      v.1 = Sum.inl () := by
  intro v hv
  unfold a1sArm_sendH at hv
  dsimp only [wireEval] at hv
  split at hv
  · rw [mem_gsupp_pure hv]; rfl
  · obtain ⟨pre, hpre, hv⟩ := mem_gsupp_bind hv
    rcases pre with r | u
    · dsimp only [Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
      rw [mem_gsupp_pure hv]
      exact a1sSendCheckLegCH_inl_aNone A S F _ _ hpre
    · dsimp only [Expr.v0, Expr.eval, Env.get, Sum.elim] at hv
      let ρu : Env [.unit, embedTy (.sum a1sRS .unit), authSendQAtomicTy, a1s2ShadowStTy,
          authQueryAtomicTy] := .cons u (.cons (.inr u) (.cons x (.cons s (.cons q .nil))))
      exact gsupp_a1sDelegateCoreArm (P := fun r => r = Sum.inl ()) F .v3 _ ρu rfl
        (fgCoreArm_sendH_aNone A S F opk _ _ _ _ .v2 ρu hlen) v hv

/-- **Recv arm reject (`a1sArm_recv`).** When `|kemCt| ≠ 1568`, every `auKemRejP`-guarded output
returns `aNone`. -/
theorem a1sArm_recv_aNone {A : AnsPred pqAuthSigAndDdhIface} (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (x : authRecvQAtomicTy.denote) (s : a1s2ShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hlen : x.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1sArm_recv S F opk) (.cons x (.cons s (.cons q .nil)))),
      v.1 = Sum.inl () := by
  unfold a1sArm_recv
  exact gsupp_a1sWrapNonSendArm (P := fun r => r = Sum.inl ()) F .v1 _
    (.cons x (.cons s (.cons q .nil))) rfl
    (fgCoreArm_recv_aNone S F opk hA _ _ _ .v0 (.cons x (.cons s (.cons q .nil))) hlen)

attribute [local irreducible] a1sArm_sendH a1sArm_recv

/-- Raw handle send rejection on `a1s2KindProgH` when `|m0| ≠ |m1|`. -/
theorem auTSig_sendRej_aNone_raw (S : Setup) (b : QueryBudget) (A : AnsPred pqAuthSigAndDdhIface)
    (s : (a1s2KindProgH S b).σ.denote) (t : AuthQuery S) (ht : SendBadLen t) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1s2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))), v.1 = Sum.inl () := by
  intro v hv
  let F := AuthKindFuels.ofBudget S b
  change v ∈ gsupp pqAuthSigAndDdhIface A
    (wireEval
      (dispatchAuthQ .v1
        (a1sArm_initPrin F) (a1sArm_corrupt F)
        (a1sArm_genSPKH F) (a1sArm_genOPK F)
        (a1sArm_sendH S F true) (a1sArm_sendH S F false)
        (a1sArm_recv S F true) (a1sArm_recv S F false)
        (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
        (a1sArm_revealDh F) (a1sArm_registerKey F))
      (Env.cons (t := a1s2ShadowStTy) s
        (Env.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))) at hv
  cases t with
  | sendOPK u i bu m0 m1 =>
    let pay : authSendQAtomicTy.denote :=
      (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
    rw [wireEval_dispatchAuthQ_sendOpk (x := pay) rfl] at hv
    exact a1sArm_sendH_aNone A S F true pay s _ ht v hv
  | sendNoOPK u i bu m0 m1 =>
    let pay : authSendQAtomicTy.denote :=
      (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
    rw [wireEval_dispatchAuthQ_sendNoOpk (x := pay) rfl] at hv
    exact a1sArm_sendH_aNone A S F false pay s _ ht v hv
  | _ => exact ht.elim

/-- Raw handle recv rejection on `a1s2KindProgH` when `|kemCt| ≠ 1568`. -/
theorem auTSig_recvRej_aNone_raw (S : Setup) (b : QueryBudget) {A : AnsPred pqAuthSigAndDdhIface}
    (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (s : (a1s2KindProgH S b).σ.denote) (t : AuthQuery S) (ht : RecvBadKem t) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1s2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))), v.1 = Sum.inl () := by
  intro v hv
  let F := AuthKindFuels.ofBudget S b
  change v ∈ gsupp pqAuthSigAndDdhIface A
    (wireEval
      (dispatchAuthQ .v1
        (a1sArm_initPrin F) (a1sArm_corrupt F)
        (a1sArm_genSPKH F) (a1sArm_genOPK F)
        (a1sArm_sendH S F true) (a1sArm_sendH S F false)
        (a1sArm_recv S F true) (a1sArm_recv S F false)
        (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
        (a1sArm_revealDh F) (a1sArm_registerKey F))
      (Env.cons (t := a1s2ShadowStTy) s
        (Env.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))) at hv
  cases t with
  | recvOPK u i sId m =>
    let pay : authRecvQAtomicTy.denote :=
      (u.val, (i.val, (sId.val, _root_.SignalPqxdh.Costed.preKeyMsgV m)))
    rw [wireEval_dispatchAuthQ_recvOpk (x := pay) rfl] at hv
    exact a1sArm_recv_aNone S F true hA pay s _ ht v hv
  | recvNoOPK u i sId m =>
    let pay : authRecvQAtomicTy.denote :=
      (u.val, (i.val, (sId.val, _root_.SignalPqxdh.Costed.preKeyMsgV m)))
    rw [wireEval_dispatchAuthQ_recvNoOpk (x := pay) rfl] at hv
    exact a1sArm_recv_aNone S F false hA pay s _ ht v hv
  | _ => exact ht.elim

end RejBody

/-! ## 4. Unified Honest-Run `handle` Step Closer (`auTSig_honStep`) -/

/-- **Premise-free honest `handle` step on `canonAuTSigR`**: preserves `AuTSigHonestSt n` and
emits `≤ n`-bit encoded responses on every `≤ n`-bit query `t : AuthQuery S`. -/
theorem auTSig_honStep {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthSigSideNoWireMax S b w n)
    {s : (canonAuTSigR S b w (by have := hSide.1.1; omega)).σ.denote}
    {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    (hs : AuTSigHonestSt n s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ AuTSigHonestSt n v.2 := by
  dsimp only
  have hw0 : 0 < w := by have := hSide.1.1; omega
  have hn19 : 2 ^ 19 ≤ n := hSide.2.1
  obtain ⟨hn_io, _, hio_192⟩ := authNIO_lt_two_pow_w hSide
  have hL : n / 9 ≤ 2 ^ 192 := by omega
  intro v hv
  have hraw := auTSig_honHandle_gsupp_rawRej S b hw0 s _ hv
  obtain ⟨hsum, hxV⟩ := auTGdh_qencLevHon S t ht
  have hsum' : auQL1 t + auQL2 t + 0 ≤ n / 9 := by omega
  have hL200 : auQL1 t + auQL2 t + 0 + n / 9 ≤ 2 ^ 194 := by omega
  have H := auSigT_honHandle_postN S b hL200 hsum' auHonRejP (fun _ _ _ h => h.1.1)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hs, hxV, trivial⟩
    v hraw
  refine ⟨?_, H.2⟩
  by_cases heq : AuSendLenEq t
  · by_cases hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t
    · exact le_trans
        (authRdec_encode_le_N v.1 (auSig_handle_noDh_raw S b auHonRejP s _ v hraw) H.1)
        (auHon_bound_le_n t ht le_rfl hn19 heq hkem)
    · rw [auTSig_recvRej_aNone_raw S b (fun _ _ _ h => h.1.2) s t (recvBadKem_of_not t hkem) v hraw]
      have := rdec_aNone_len S t; omega
  · rw [auTSig_sendRej_aNone_raw S b auHonRejP s t (sendBadLen_of_not t heq) v hraw]
    have := rdec_aNone_len S t; omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonResp
