/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Native Serializer & `exactX` Closure for `KeyInd.shcr` (`PqCanonKiShcrExactX`)

Untrusted proof module (`std3` axioms only). Establishes:
1. **`ShcrRespFit` & native serializer step bounds (`§1`):** proves `30 + (pbSer w 1568 π).time c ≤ 26_000_000`
   and `30 + (keyIndRSer w π).time r ≤ 110_000_000` across all 6 phases of `canonKiShcrHR2` using only
   `LeafAll ShcrCap` (from `PqCanonKiShcrResClose`) plus local query-answer caps on `rBundle` and
   `rInitUnfresh`, and proves that any `.inr` pause in `handlePre` occurs on online kind `0`.
2. **`kiPX` (`exactX`) & per-kind `tB` / `stepFuel` bounds (`§2–§3`):** proves closed `exactX` bounds for
   `init`, `chDone`, `resume`, `finish`, `handlePre`, and `handlePost` (and per-kind `35 * costAtS + exactX`
   body bounds matching `canonKeyIndHeadlineFuels S b n`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXCore

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ramWireMax stepFuel)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB PTag Sig Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrim castLegacySamp compRename embedCtx embedTy
  embedVar exprRename exprRename_eval finSidToNatExpr liftRen mapComp mapExpr mapKeyIndPrimTag
  mapOpExpr mapSamp mapSampCast mapSampH tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE dispatchKeyIndQ finPairToNatE finTripleToNatE initFinishPreRoC initPayToNatE
   keyIndCoreFuels ren2 ren3 ren4 ren5 ren6 roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
   shcrActiveGenSpkLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg shcrInitPrin1KeyLeg
   shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg shcrResumePreRoC
   shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE shcrSetRoRespC
   shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (coreAcceptPreRoCH initFinishPostRoCH shcrAccArmPostKH shcrAcceptPostRoCH shcrAcceptPreRoCH
   shcrInitArmPostKH shcrInitArmPreKH shcrInitiatePostRoCH shcrInitiatePreRoCH
   shcrKindHandlePostCH shcrKindHandlePreCH shcrKindResumeCH shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlHeightCap avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlTy sampleDrKey96AtomicC
   samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum
  compOpsB_rename exprOpsB_rename)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (EnvLeaf compLeaf exprLeaf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR2 mapQueryComp mapQueryRed2 tightWidths widenPBE widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (avlRebalanceStepE_noOp
  exprExtra_eq_zero_of_noOp exprExtra_exprRename loopX_le_mul nat_sSup_le_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase1 clampPhase3 needsClamp renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKiShcrHR2_costAtS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_exactX_cd_eq_zero
  kiShcr_exactX_init_le kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (ByteCap KiShcrWidthHyps LNLe
  ShcrCap ansLeaf_byteCap_prim ansLeaf_shcrCap
 
  gsupp_canonKiPrim_subset kiShcrNBase kiShcrNTop
  kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res opLeaf_shcrCap opShcrCapB pbSer_time_le_any primPullA
  shcrCap_clampIn2 shcrCap_keyIndQ shcrKH_sc_handlePost
  shcrKH_sc_handlePre shcrKH_sc_resume shcrWidthCap smpLeaf_shcrCap wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_roQuery_len_le_wireMax pqEMF_opX_bv256ToPbytes32 pqEMF_opX_bytesEq_le
  pqEMF_opX_bytesLtOp_le pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le
  pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le
  pqEMF_opX_pu32OfNat toQ_hkdfDerive96_encode_len_le toQ_isCanonical_encode_len_le
  toQ_kemDecaps_encode_len_le toQ_kemEncaps_encode_len_le toQ_kemKeyGen_encode_len_le
  toQ_pow8_encode_len_le toQ_sigPkGen_encode_len_le toQ_sigSign_encode_len_le
  toQ_sigVerify_encode_len_le toQ_x25519Base_encode_len_le toQ_x25519_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_bits keyIndRSer_time_le pbSer)


/-! ## 2. `kiPX` (`exactX`) Compositional Engine, `shcrCompW`, & `roShadowQueryC` Bounds -/

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (ShcrRespFit compOps_of_scB kiPrimA0)

section ExactXEngine

@[reducible, expose] def kiPComp (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) :
    Comp pqAtomicOps (kiPrJ w hw0) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))

@[reducible, expose] noncomputable def kiPX (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) : ℕ :=
  exactX (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
    (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) (kiPComp w hw0 c) ρ

structure KiPMem (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) (v : t.denote) : Prop where
  mem : v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
    (wireEval (kiPComp w hw0 c) ρ)

theorem kiPSupp_subset {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c))
    (ρ : Env Γ) {v : t.denote} (hv : KiPMem w hw0 c ρ v) :
    v ∈ gsupp pqPrimIface kiPrimA0 (wireEval c ρ) :=
  gsupp_canonKiPrim_subset hw0 keyIndAnsCap c hR ρ hv.mem

@[simp] theorem kiPX_ret {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) :
    kiPX w hw0 (.ret e) ρ = exprExtra (pqEMF w) e ρ := rfl

theorem kiPX_sample_eq {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (s : pqPrimIface.smp.Samp) (e : Expr pqAtomicOps Γ (pqPrimIface.smp.sDom s)) (ρ : Env Γ) :
    kiPX w hw0 (.sample s e) ρ = exprExtra (pqEMF w) e ρ + 6 := by
  change exprExtra (pqEMF w) e ρ + (pqECNatAuthPrim w hw0 keyIndAnsCap).sampX s (e.eval ρ) = _
  unfold pqECNatAuthPrim
  rw [pqECNatReSamp_sampX w hw0 (pqBaseSampFn w hw0) rfl
    (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw0) keyIndAnsCap s (e.eval ρ)]

theorem kiPX_bind_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u) (ρ : Env Γ) {B₁ B₂ : ℕ}
    (hc : kiPX w hw0 c ρ ≤ B₁)
    (hk : ∀ x, KiPMem w hw0 c ρ x → kiPX w hw0 k (.cons x ρ) ≤ B₂) :
    kiPX w hw0 (.bind c k) ρ ≤ B₁ + B₂ := by
  dsimp only [kiPX, kiPComp, pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC, exactX]
  refine Nat.add_le_add hc (nat_sSup_le_const ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hk x ⟨hx⟩

theorem kiPX_bind_ret {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u) (ρ : Env Γ) :
    kiPX w hw0 (.bind (.ret e) k) ρ = exprExtra (pqEMF w) e ρ + kiPX w hw0 k (.cons (e.eval ρ) ρ) :=
  CanonKiTExactXCore.exactX_bind_ret _ _ _ e (kiPComp w hw0 k) ρ

theorem kiPX_ite {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) :
    kiPX w hw0 (.ite b c d) ρ =
      exprExtra (pqEMF w) b ρ + (if b.eval ρ then kiPX w hw0 c ρ else kiPX w hw0 d ρ) := rfl

theorem kiPX_caseOpt {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {α t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt α)) (n : Comp pqAtomicOps pqPrimIface Γ t)
    (s : Comp pqAtomicOps pqPrimIface (α :: Γ) t) (ρ : Env Γ) :
    kiPX w hw0 (.caseOpt e n s) ρ =
      exprExtra (pqEMF w) e ρ +
        Option.elim (e.eval ρ) (kiPX w hw0 n ρ) (fun v => kiPX w hw0 s (.cons v ρ)) := rfl

theorem kiPX_caseSum {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {α β t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum α β)) (l : Comp pqAtomicOps pqPrimIface (α :: Γ) t)
    (r : Comp pqAtomicOps pqPrimIface (β :: Γ) t) (ρ : Env Γ) :
    kiPX w hw0 (.caseSum e l r) ρ =
      exprExtra (pqEMF w) e ρ +
        Sum.elim (fun a => kiPX w hw0 l (.cons a ρ)) (fun b => kiPX w hw0 r (.cons b ρ))
          (e.eval ρ) := rfl

theorem kiPX_iter_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (n : ℕ) (e : Expr pqAtomicOps Γ t) (body : Comp pqAtomicOps pqPrimIface (t :: Γ) t)
    (ρ : Env Γ) {B : ℕ} (hb : ∀ a : t.denote, kiPX w hw0 body (.cons a ρ) ≤ B) :
    kiPX w hw0 (.iter n e body) ρ ≤ exprExtra (pqEMF w) e ρ + n * B :=
  CanonKiTExactXCore.exactX_iter_le _ _ _ n e (kiPComp w hw0 body) ρ fun _ _ a _ => hb a

theorem kiPX_foldM_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α)) (z : Expr pqAtomicOps Γ β)
    (f : Comp pqAtomicOps pqPrimIface (α :: β :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (l.eval ρ).take K, ∀ acc : β.denote, kiPX w hw0 f (.cons x (.cons acc ρ)) ≤ B) :
    kiPX w hw0 (.foldM K l z f) ρ ≤
      exprExtra (pqEMF w) l ρ + exprExtra (pqEMF w) z ρ + K * B :=
  CanonKiTExactXCore.exactX_foldM_le _ _ _ K l z (kiPComp w hw0 f) ρ fun _ _ x hx acc _ =>
    hf x hx acc

theorem exprRename_castPB {k M : ℕ+} (h : k = M) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ (PBT k)) :
    exprRename ξ (CanonComp.castPB h e) = CanonComp.castPB h (exprRename ξ e) := by
  subst h; rfl

theorem exprRename_widenPBE (k M : ℕ+) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ (PBT k)) :
    exprRename ξ (widenPBE k M e) = widenPBE k M (exprRename ξ e) := by
  unfold widenPBE
  split_ifs with h hlt
  · exact exprRename_castPB h ξ e
  · rw [exprRename_castPB _ ξ]; rfl
  · rfl

theorem exprRename_widenSigDom (m M : ℕ+) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprRename ξ (widenSigDom m M e) = widenSigDom m M (exprRename ξ e) := by
  unfold widenSigDom
  split_ifs with h
  · subst h; rfl
  · simp only [exprRename, exprRename_widenPBE]; rfl

theorem kiPComp_compRename_comm {w : ℕ} (hw0 : 0 < w)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t) :
    kiPComp w hw0 (compRename ξ c) = compRename ξ (kiPComp w hw0 c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query pt e =>
    cases pt with
    | sigSign m =>
      exact congrArg (Comp.query (I := kiPrJ w hw0) (.inl (.sigSign tightWidths.sig)))
        (exprRename_widenSigDom m tightWidths.sig ξ e).symm
    | sigVerify m =>
      exact congrArg (Comp.query (I := kiPrJ w hw0) (.inl (.sigVerify tightWidths.sig)))
        (exprRename_widenSigDom m tightWidths.sig ξ e).symm
    | hkdfDerive96 m =>
      exact congrArg (Comp.query (I := kiPrJ w hw0) (.inl (.hkdfDerive96 tightWidths.hkdf)))
        (exprRename_widenPBE m tightWidths.hkdf ξ e).symm
    | _ => rfl
  | bind c k ihc ihk =>
    change Comp.bind (kiPComp w hw0 (compRename ξ c)) (kiPComp w hw0 (compRename (liftRen ξ) k)) =
      Comp.bind (compRename ξ (kiPComp w hw0 c)) (compRename (liftRen ξ) (kiPComp w hw0 k))
    rw [ihc ξ, ihk (liftRen ξ)]
  | ite b c d ihc ihd =>
    change Comp.ite _ (kiPComp w hw0 (compRename ξ c)) (kiPComp w hw0 (compRename ξ d)) =
      Comp.ite _ (compRename ξ (kiPComp w hw0 c)) (compRename ξ (kiPComp w hw0 d))
    rw [ihc ξ, ihd ξ]
  | caseOpt e n s ihn ihs =>
    change Comp.caseOpt _ (kiPComp w hw0 (compRename ξ n)) (kiPComp w hw0 (compRename (liftRen ξ) s)) =
      Comp.caseOpt _ (compRename ξ (kiPComp w hw0 n)) (compRename (liftRen ξ) (kiPComp w hw0 s))
    rw [ihn ξ, ihs (liftRen ξ)]
  | caseSum e l r ihl ihr =>
    change Comp.caseSum _ (kiPComp w hw0 (compRename (liftRen ξ) l)) (kiPComp w hw0 (compRename (liftRen ξ) r)) =
      Comp.caseSum _ (compRename (liftRen ξ) (kiPComp w hw0 l)) (compRename (liftRen ξ) (kiPComp w hw0 r))
    rw [ihl (liftRen ξ), ihr (liftRen ξ)]
  | iter n e body ih =>
    change Comp.iter n _ (kiPComp w hw0 (compRename (liftRen ξ) body)) =
      Comp.iter n _ (compRename (liftRen ξ) (kiPComp w hw0 body))
    rw [ih (liftRen ξ)]
  | findM K l p ih =>
    change Comp.findM K _ (kiPComp w hw0 (compRename (liftRen ξ) p)) =
      Comp.findM K _ (compRename (liftRen ξ) (kiPComp w hw0 p))
    rw [ih (liftRen ξ)]
  | anyM K l p ih =>
    change Comp.anyM K _ (kiPComp w hw0 (compRename (liftRen ξ) p)) =
      Comp.anyM K _ (compRename (liftRen ξ) (kiPComp w hw0 p))
    rw [ih (liftRen ξ)]
  | mapM K l p ih =>
    change Comp.mapM K _ (kiPComp w hw0 (compRename (liftRen ξ) p)) =
      Comp.mapM K _ (compRename (liftRen ξ) (kiPComp w hw0 p))
    rw [ih (liftRen ξ)]
  | consumeFirstM K l p mk ih =>
    change Comp.consumeFirstM K _ (kiPComp w hw0 (compRename (liftRen ξ) p)) _ =
      Comp.consumeFirstM K _ (compRename (liftRen ξ) (kiPComp w hw0 p)) _
    rw [ih (liftRen ξ)]
  | foldM K l z f ih =>
    change Comp.foldM K _ _ (kiPComp w hw0 (compRename (liftRen (liftRen ξ)) f)) =
      Comp.foldM K _ _ (compRename (liftRen (liftRen ξ)) (kiPComp w hw0 f))
    rw [ih (liftRen (liftRen ξ))]

theorem kiPX_compRename {w : ℕ} (hw0 : 0 < w) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (ρ : Env Γ) (ρ' : Env Δ) (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    kiPX w hw0 (compRename ξ c) ρ' = kiPX w hw0 c ρ := by
  dsimp only [kiPX]
  rw [kiPComp_compRename_comm hw0 ξ c]
  exact CanonKiTExactXCore.exactX_compRename _ _ _ (kiPComp w hw0 c) ξ ρ ρ' hρ

theorem kiPX_runAt2 {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqPrimIface [A, B] R) (ρ : Env Γ) :
    kiPX w hw0 (runAt2 aE bE c) ρ =
      exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) aE ρ +
        kiPX w hw0 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  unfold runAt2
  rw [kiPX_bind_ret, kiPX_bind_ret,
    exprExtra_exprRename _ aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl),
    kiPX_compRename hw0 ren2 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) ρ))
      (fun | .zero => rfl | .succ .zero => rfl),
    Nat.add_assoc]

theorem kiPX_runAt3 {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C] R) (ρ : Env Γ) :
    kiPX w hw0 (runAt3 aE bE cE c) ρ =
      exprExtra (pqEMF w) cE ρ + exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) aE ρ +
        kiPX w hw0 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  unfold runAt3
  rw [kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret,
    exprExtra_exprRename _ bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl),
    exprExtra_exprRename _ aE (fun u => .succ (.succ u)) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ u)) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl),
    kiPX_compRename hw0 ren3 c
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil)))
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)))
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)]
  omega

theorem kiPX_runAt4 {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D] R) (ρ : Env Γ) :
    kiPX w hw0 (runAt4 aE bE cE dE c) ρ =
      exprExtra (pqEMF w) dE ρ + exprExtra (pqEMF w) cE ρ +
      exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) aE ρ +
        kiPX w hw0 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  unfold runAt4
  rw [kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret,
    exprExtra_exprRename _ cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl),
    exprExtra_exprRename _ bE (fun u => .succ (.succ u)) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ u)) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl),
    exprExtra_exprRename _ aE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl),
    kiPX_compRename hw0 ren4 c
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil))))
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))))
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
           | .succ (.succ (.succ .zero)) => rfl)]
  omega

theorem kiPX_runAt5 {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E] R) (ρ : Env Γ) :
    kiPX w hw0 (runAt5 aE bE cE dE eE c) ρ =
      exprExtra (pqEMF w) eE ρ + exprExtra (pqEMF w) dE ρ + exprExtra (pqEMF w) cE ρ +
      exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) aE ρ +
        kiPX w hw0 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
          (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))) := by
  unfold runAt5
  rw [kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret,
    exprExtra_exprRename _ dE .succ ρ (.cons (eE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval dE .succ ρ (.cons (eE.eval ρ) ρ) (fun _ => rfl),
    exprExtra_exprRename _ cE (fun u => .succ (.succ u)) ρ
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)) (fun _ => rfl),
    exprRename_eval cE (fun u => .succ (.succ u)) ρ
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)) (fun _ => rfl),
    exprExtra_exprRename _ bE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ))) (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ))) (fun _ => rfl),
    exprExtra_exprRename _ aE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))) (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))) (fun _ => rfl),
    kiPX_compRename hw0 ren5 c
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
        (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil)))))
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
        (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))))
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
           | .succ (.succ (.succ .zero)) => rfl
           | .succ (.succ (.succ (.succ .zero))) => rfl)]
  omega

theorem kiPX_runAt6 {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E, F] R) (ρ : Env Γ) :
    kiPX w hw0 (runAt6 aE bE cE dE eE fE c) ρ =
      exprExtra (pqEMF w) fE ρ + exprExtra (pqEMF w) eE ρ + exprExtra (pqEMF w) dE ρ +
      exprExtra (pqEMF w) cE ρ + exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) aE ρ +
        kiPX w hw0 c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
          (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) .nil)))))) := by
  unfold runAt6
  rw [kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret, kiPX_bind_ret,
    exprExtra_exprRename _ eE .succ ρ (.cons (fE.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval eE .succ ρ (.cons (fE.eval ρ) ρ) (fun _ => rfl),
    exprExtra_exprRename _ dE (fun u => .succ (.succ u)) ρ
      (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)) (fun _ => rfl),
    exprRename_eval dE (fun u => .succ (.succ u)) ρ
      (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)) (fun _ => rfl),
    exprExtra_exprRename _ cE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))) (fun _ => rfl),
    exprRename_eval cE (fun u => .succ (.succ (.succ u))) ρ
      (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))) (fun _ => rfl),
    exprExtra_exprRename _ bE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))) (fun _ => rfl),
    exprRename_eval bE (fun u => .succ (.succ (.succ (.succ u)))) ρ
      (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))) (fun _ => rfl),
    exprExtra_exprRename _ aE (fun u => .succ (.succ (.succ (.succ (.succ u))))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))))
      (fun _ => rfl),
    exprRename_eval aE (fun u => .succ (.succ (.succ (.succ (.succ u))))) ρ
      (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ)))))
      (fun _ => rfl),
    kiPX_compRename hw0 ren6 c
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
        (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) .nil))))))
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
        (.cons (dE.eval ρ) (.cons (eE.eval ρ) (.cons (fE.eval ρ) ρ))))))
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
           | .succ (.succ (.succ .zero)) => rfl
           | .succ (.succ (.succ (.succ .zero))) => rfl
           | .succ (.succ (.succ (.succ (.succ .zero)))) => rfl)]
  omega

/-! ### AVL `roShadowQueryC` Tight `kiPX` Bound -/

theorem kiPX_avlInsertAtPathC_le {w : ℕ} (hw0 : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list _))
    (keyE : Expr pqAtomicOps Γ K)
    (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ) :
    kiPX w hw0 (avlInsertAtPathC cap tblE pathE keyE valE) ρ ≤
      exprExtra (pqEMF w) tblE ρ + exprExtra (pqEMF w) pathE ρ +
        exprExtra (pqEMF w) keyE ρ + exprExtra (pqEMF w) valE ρ := by
  unfold avlInsertAtPathC
  rw [kiPX_bind_ret]; simp only [exprExtra]
  rw [kiPX_bind_ret]; simp only [exprExtra]
  have htail : ∀ (Γ2 : List (Ty pqAtomicSig))
      (ρ2 : Env (.prod .nat (.prod (.tbl (.prod K V)) (.prod (.tbl _) (.list _))) :: Γ2)),
      kiPX w hw0
        (.bind (.foldM (avlHeightCap cap) (.snd (.snd (.snd .v0)))
            (.pair (.fst .v0) (.fst (.snd (.snd .v0))))
            (.ret (avlRebalanceStepE .v0 .v1)))
          (.ret (.pair (.fst .v0) (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.snd .v0)))))) ρ2 = 0 := by
    intro Γ2 ρ2
    apply Nat.eq_zero_of_le_zero
    refine (kiPX_bind_le hw0 _ _ ρ2 (B₁ := 0) (B₂ := 0) ?_ (fun _ _ => le_rfl)).trans (by omega)
    refine (kiPX_foldM_le hw0 (avlHeightCap cap) _ _ _ ρ2 (B := 0) fun x _ acc => ?_).trans
      (by simp [exprExtra, Expr.v0])
    change exprExtra (pqEMF w) (avlRebalanceStepE .v0 .v1) (.cons x (.cons acc ρ2)) ≤ 0
    rw [exprExtra_eq_zero_of_noOp (pqEMF w) _ avlRebalanceStepE_noOp _]
  rw [htail]
  simp only [Expr.v0,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE,
    exprExtra, Nat.add_zero]
  omega

theorem kiPX_avlSearchB192C_le {w : ℕ} (hw0 : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.base (.bytes ⟨192, by decide⟩)) V))
    (keyE : Expr pqAtomicOps Γ (.base (.bytes ⟨192, by decide⟩))) (ρ : Env Γ) :
    kiPX w hw0 (avlSearchB192C cap tblE keyE) ρ ≤
      exprExtra (pqEMF w) tblE ρ + exprExtra (pqEMF w) keyE ρ +
        avlHeightCap cap * (63 * (keyE.eval ρ).length + 86) +
        139 * ((keyE.eval ρ).length / w + 1) := by
  unfold avlSearchB192C
  rw [kiPX_bind_ret]; simp only [exprExtra]
  refine (Nat.add_le_add_left (kiPX_bind_le hw0 _ _ _
    (B₁ := avlHeightCap cap * (63 * (keyE.eval ρ).length + 86))
    (B₂ := 139 * ((keyE.eval ρ).length / w + 1)) ?_ ?_) _).trans (by omega)
  · refine (kiPX_iter_le hw0 (avlHeightCap cap) _ _ _
      (B := 63 * (keyE.eval ρ).length + 86) fun a => ?_).trans (by simp [exprExtra, Expr.v0])
    rw [kiPX_ite]
    simp only [exprExtra, Expr.v0, Nat.add_zero, Nat.zero_add]
    by_cases hcur : (a.1 == 0) = true
    · change (if (a.1 == 0) = true then _ else _) ≤ _
      simp only [hcur]; exact Nat.zero_le _
    · change (if (a.1 == 0) = true then _ else _) ≤ _
      simp only [hcur, Bool.false_eq_true, ↓reduceIte]
      simp only [kiPX_ret, exprExtra, Expr.eval, Env.get, Expr.v1, Expr.v2,
        Nat.max_self, Nat.add_zero, Nat.zero_add]
      have hlt := pqEMF_opX_bytesLtOp_le w 192 192 (keyE.eval ρ) ((tblE.eval ρ).2.2.1 a.1).1
      have hmin : min (keyE.eval ρ).length ((tblE.eval ρ).2.2.1 a.1).1.length ≤
          (keyE.eval ρ).length := Nat.min_le_left _ _
      exact hlt.trans (by omega)
  · intro res _
    simp only [kiPX_ret, exprExtra, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
    have heq := pqEMF_opX_bytesEq_le w 192 192 (keyE.eval ρ) ((tblE.eval ρ).2.2.1 res.2.1).1
    have hmin : min (keyE.eval ρ).length ((tblE.eval ρ).2.2.1 res.2.1).1.length ≤
        (keyE.eval ρ).length := Nat.min_le_left _ _
    have hdiv := Nat.div_le_div_right (c := w) hmin
    have h1 := heq.trans (Nat.mul_le_mul_left 139 (Nat.add_le_add_right hdiv 1))
    simp only [Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
    exact h1

theorem kiPX_sampleDrKey96AtomicC_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    kiPX w hw0 (sampleDrKey96AtomicC (I := pqPrimIface) rfl) ρ ≤ 4326 := by
  have h1 : ∀ {Δ : List (Ty pqAtomicSig)} (env : Env Δ),
      kiPX w hw0 (samplePbytes32C (I := pqPrimIface) rfl) env ≤ 1442 := by
    intro Δ env
    have hdef : (samplePbytes32C (I := pqPrimIface) rfl : Comp pqAtomicOps pqPrimIface Δ (PB 32)) =
        .bind (.sample (_root_.ReductionDsl.UniformSamplerTag.base .bv256) .unit)
          (.ret (aop .bv256ToPbytes32 .v0)) := rfl
    rw [hdef]
    refine (kiPX_bind_le hw0 _ _ _ (B₁ := 6) (B₂ := 1436) ?_ ?_).trans (by decide)
    · rw [kiPX_sample_eq]; simp [exprExtra]
    · intro x _; simp [kiPX_ret, aop, exprExtra, Expr.v0, pqEMF_opX_bv256ToPbytes32]
  unfold sampleDrKey96AtomicC
  refine (kiPX_bind_le hw0 _ _ _ (B₁ := 1442) (B₂ := 2884) (h1 ρ) fun _ _ => ?_).trans (by decide)
  refine (kiPX_bind_le hw0 _ _ _ (B₁ := 1442) (B₂ := 1442) (h1 _) fun _ _ => ?_).trans (by decide)
  exact (kiPX_bind_le hw0 _ _ _ (B₁ := 1442) (B₂ := 0) (h1 _) fun _ _ => le_rfl).trans (by decide)

theorem kiPX_roShadowQueryC_le {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ _) (tblE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ (PB 192))
    (ρ : Env Γ)
    (hro : exprExtra (pqEMF w) roListE ρ = 0)
    (htb : exprExtra (pqEMF w) tblE ρ = 0)
    (hsc : exprExtra (pqEMF w) secE ρ = 0) :
    kiPX w hw0 (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) ρ ≤
      (2 * bits cap) * (63 * (secE.eval ρ).length + 86) +
        139 * ((secE.eval ρ).length / 64 + 1) + 4332 := by
  unfold roShadowQueryC
  rw [kiPX_bind_ret]
  have he0 : exprExtra (pqEMF w) (.pair roListE (.pair tblE (.pair secE
      (aop (.pbytesToBytes 192) secE)))) ρ = 6 := by
    simp [exprExtra, hro, htb, hsc, pqEMF_opX_pbytesToBytes]
  rw [he0]
  set tup := (Expr.pair roListE (.pair tblE (.pair secE
    (aop (.pbytesToBytes 192) secE)))).eval ρ
  have hkey_len : tup.2.2.2.length = (secE.eval ρ).length := by
    show (CryptoVerification.E2E.ofU8 (secE.eval ρ)).length = (secE.eval ρ).length
    simp [CryptoVerification.E2E.ofU8]
  refine (Nat.add_le_add_left (kiPX_bind_le hw0 _ _ (.cons tup ρ)
    (B₁ := (2 * bits cap) * (63 * (secE.eval ρ).length + 86) +
      139 * ((secE.eval ρ).length / 64 + 1))
    (B₂ := 4326) ?_ ?_) 6).trans (by omega)
  · have hs := kiPX_avlSearchB192C_le hw0 cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))
      (.cons tup ρ)
    have hex0 : exprExtra (pqEMF w) (.fst (.snd .v0) : Expr pqAtomicOps _ _) (.cons tup ρ) = 0 := rfl
    have hex1 : exprExtra (pqEMF w) (.snd (.snd (.snd .v0)) : Expr pqAtomicOps _ _) (.cons tup ρ) = 0 := rfl
    have hkey : (Expr.snd (.snd (.snd .v0)) : Expr pqAtomicOps _ _).eval (.cons tup ρ) = tup.2.2.2 := rfl
    rw [hex0, hex1, hkey] at hs
    have hh : avlHeightCap cap = 2 * bits cap := rfl
    rw [hh, hkey_len] at hs
    have hdivw : 139 * ((secE.eval ρ).length / w + 1) ≤ 139 * ((secE.eval ρ).length / 64 + 1) :=
      Nat.mul_le_mul_left 139 (Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1)
    exact hs.trans (by omega)
  · intro sr _
    rw [kiPX_caseOpt]
    have hexF : exprExtra (pqEMF w) (.fst .v0 : Expr pqAtomicOps _ _) (.cons sr (.cons tup ρ)) = 0 := rfl
    have hevF : (Expr.fst .v0 : Expr pqAtomicOps _ _).eval (.cons sr (.cons tup ρ)) = sr.1 := rfl
    rw [hexF, hevF, Nat.zero_add]
    cases sr.1 with
    | some _ =>
      dsimp only [Option.elim]
      simp [kiPX_ret, exprExtra, Expr.v0, Expr.v2]
    | none =>
      dsimp only [Option.elim]
      refine (kiPX_bind_le hw0 _ _ _ (B₁ := 4326) (B₂ := 0)
        (kiPX_sampleDrKey96AtomicC_le hw0 _) fun _ _ => ?_).trans (by omega)
      refine (kiPX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
      · exact (kiPX_avlInsertAtPathC_le hw0 cap _ _ _ _ _).trans
          (by simp [exprExtra, Expr.v0, Expr.v1, Expr.v2])
      · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v1, Expr.v3]

theorem loopX_eq_zero_local {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x, f x = 0) : loopX K xs f = 0 := by
  have h0 := loopX_le_mul K 0 xs f (fun x _ => (hf x).le)
  omega

theorem foldrX_eq_zero_local {α β : Type} (f : α → β → β) (c : α → β → ℕ)
    (xs : List α) (z : β) (hc : ∀ x acc, c x acc = 0) : foldrX f c xs z = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change c a (l.foldr f z) + foldrX f c l z = 0
    rw [hc, ih]

theorem exprExtra_sitesNoOp {w : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprOpsB (fun _ => false) e = true → ∀ ρ : Env Γ, exprExtra (pqEMF w) e ρ = 0 := by
  intro Γ t e h ρ
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => simp [exprOpsB] at h
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih => exact ih h ρ
  | add a b0 iha ihb | sub a b0 iha ihb | lt a b0 iha ihb | eqN a b0 iha ihb | and a b0 iha ihb
  | pair a b0 iha ihb | cons a b0 iha ihb | take a b0 iha ihb | appendL _ a b0 iha ihb
  | tget a b0 iha ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, iha h.1 ρ, ihb h.2 ρ]
  | letE x b0 ihx ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihx h.1 ρ, ihb h.2 (.cons (x.eval ρ) ρ)]
  | ite c a b0 ihc iha ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihc h.1.1 ρ, iha h.1.2 ρ, ihb h.2 ρ, Nat.max_self]
  | caseOpt e n s ihe ihn ihs =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact ihn h.1.2 ρ
      | some v => exact ihs h.2 (.cons v ρ)
  | caseSum e l r ihe ihl ihr =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact ihl h.1.2 (.cons a ρ)
      | inr b0 => exact ihr h.2 (.cons b0 ρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1 ρ, Nat.zero_add]
      exact loopX_eq_zero_local K _ _ fun x => ihq h.2 (.cons x ρ)
  | foldrB K l z f ihl ihz ihf =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1.1 ρ, ihz h.1.2 ρ, Nat.zero_add]
      exact foldrX_eq_zero_local _ _ _ _ fun x acc => ihf h.2 (.cons x (.cons acc ρ))
  | tset m i a ihm ihi iha =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihm h.1.1 ρ, ihi h.1.2 ρ, iha h.2 ρ]

theorem shcrRoListAtomicE_exprExtra_zero {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    (vE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hv : exprOpsB (fun _ => false) vE = true) (ρ : Env Γ) :
    exprExtra (pqEMF w) (shcrRoListAtomicE vE) ρ = 0 :=
  exprExtra_sitesNoOp (shcrRoListAtomicE vE)
    (by simp only [shcrRoListAtomicE, exprOpsB, exprOpsB_rename, hv, Bool.true_and]; rfl) ρ

/-! ### `shcrOpB` / `shcrPTagB` / `shcrCompW` Structural `kiPX` Bound Under `ShcrCap` -/

/-- Exact syntactic operator filter for all non-AVL parts of `KeyInd.shcr`. -/
@[expose] def shcrOpB : AtomicPureOp → Bool
  | .pbytesLit m bs => decide (bs.length ≤ 36 ∧ bs.length ≤ shcrWidthCap m)
  | .pbytesCat m n => decide (shcrWidthCap m + shcrWidthCap n ≤ shcrWidthCap (m + n))
  | .pbytesCons _ m => decide (shcrWidthCap m + 1 ≤ shcrWidthCap (m + 1))
  | .pbytesWiden m d => decide (shcrWidthCap m ≤ shcrWidthCap (m + d))
  | .pbytesTakeK _ k => decide ((k : ℕ) ≤ shcrWidthCap k)
  | .pbytesDrop _ | .pbytesLen _ | .pbytesEq _ _ | .pu32OfNat | .pu32Eq | .bv256ToPbytes32 => true
  | .finVal N => decide (N ≤ 2 ^ 32)
  | _ => false

theorem shcrOpB_imp_opShcrCapB (o : AtomicPureOp) (h : shcrOpB o = true) :
    PqCanonKiShcrResClose.opShcrCapB o = true := by
  cases o <;> simp only [shcrOpB, PqCanonKiShcrResClose.opShcrCapB, decide_eq_true_eq,
    Bool.false_eq_true] at h ⊢
  all_goals first | exact h | exact h.2

/-- Tight static per-operator `opX` upper bound under `ShcrCap` (`64 ≤ w ≤ 192`). -/
@[expose] def shcrOpW : AtomicPureOp → ℕ
  | .pbytesLit m bs => 1377 * ((m : ℕ) + bs.length) + 5508
  | .pbytesCat m n => 38 * (shcrWidthCap m + shcrWidthCap n) + 66
  | .pbytesCons _ m => 38 * shcrWidthCap m + 66
  | .pbytesTakeK m _ => 38 * shcrWidthCap m + 66
  | .pbytesDrop m => 38 * shcrWidthCap m + 66
  | .pbytesEq m n => 139 * (min (shcrWidthCap m) (shcrWidthCap n) / 64 + 1)
  | .pbytesWiden _ _ | .pbytesLen _ | .pu32OfNat | .pu32Eq | .finVal _ | .bv256ToPbytes32 => 10000
  | _ => 0

theorem shcrOpW_sound {w : ℕ} (hw64 : 64 ≤ w) (o : AtomicPureOp) (ho : shcrOpB o = true)
    {x : (pqAtomicOps.dom o).denote} (hx : LeafAll ShcrCap (pqAtomicOps.dom o) x) :
    (pqEMF w).opX o x ≤ shcrOpW o := by
  cases o <;> simp only [shcrOpB, decide_eq_true_eq, Bool.false_eq_true] at ho
  case pbytesLit m bs =>
    cases x
    exact (pqEMF_opX_pbytesLit_le hw64 m bs ho.1).trans (by
      have hlen := ho.1
      change 1377 * ((m : ℕ) + bs.length) + 1377 * (1 + ((bs.length + 31) / 32 + 1)) ≤
        1377 * ((m : ℕ) + bs.length) + 5508
      omega)
  case pbytesCat m n =>
    rcases x with ⟨a, b⟩
    rw [pqEMF_opX_pbytesCat]
    have ha : a.length ≤ shcrWidthCap m := hx.1
    have hb : b.length ≤ shcrWidthCap n := hx.2
    dsimp only [shcrOpW]; omega
  case pbytesCons b0 m =>
    rw [pqEMF_opX_pbytesCons]
    have ha : x.length ≤ shcrWidthCap m := hx
    dsimp only [shcrOpW]; omega
  case pbytesWiden m d =>
    rw [pqEMF_opX_pbytesWiden]; dsimp only [shcrOpW]; decide
  case pbytesTakeK m k =>
    rw [pqEMF_opX_pbytesTakeK]
    have ha : x.length ≤ shcrWidthCap m := hx
    dsimp only [shcrOpW]; omega
  case pbytesDrop m =>
    rcases x with ⟨_, bs⟩
    rw [pqEMF_opX_pbytesDrop]
    have ha : bs.length ≤ shcrWidthCap m := hx.2
    dsimp only [shcrOpW]; omega
  case pbytesLen m =>
    rw [pqEMF_opX_pbytesLen]; dsimp only [shcrOpW]; decide
  case pbytesEq m n =>
    rcases x with ⟨a, b⟩
    have h := pqEMF_opX_pbytesEq_le w m n a b
    have ha : a.length ≤ shcrWidthCap m := hx.1
    have hb : b.length ≤ shcrWidthCap n := hx.2
    have hm : min a.length b.length ≤ min (shcrWidthCap m) (shcrWidthCap n) :=
      min_le_min ha hb
    have hdiv : min a.length b.length / w ≤ min (shcrWidthCap m) (shcrWidthCap n) / 64 :=
      le_trans (Nat.div_le_div_left hw64 (by decide)) (Nat.div_le_div_right hm)
    exact h.trans (Nat.mul_le_mul_left 139 (Nat.add_le_add_right hdiv 1))
  case pu32OfNat =>
    rw [pqEMF_opX_pu32OfNat]; dsimp only [shcrOpW]; decide
  case pu32Eq =>
    exact pqEMF_opX_pu32Eq_le hw64 x.1 x.2
  case finVal N =>
    exact pqEMF_opX_finVal_le_10k hw64 ho x
  case bv256ToPbytes32 =>
    rw [pqEMF_opX_bv256ToPbytes32]; dsimp only [shcrOpW]; decide

/-- Exact syntactic `PTag` filter for `KeyInd.shcr` (`m ∈ {33, 1569}` on `sig*`, `m = 192` on `hkdf`). -/
@[expose] def shcrPTagB : PTag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps => true
  | .sigSign m | .sigVerify m => decide ((m : ℕ) = 33 ∨ (m : ℕ) = 1569)
  | .hkdfDerive96 m => decide ((m : ℕ) = 192)

/-- Tight per-`PTag` `queryX` upper bound under `ShcrCap` (`w ≤ 192`, `cap = keyIndAnsCap`). -/
@[expose] def shcrPTagW : PTag → ℕ
  | .x25519Base | .isCanonical | .pow8 | .sigPkGen => 61000000
  | .x25519 | .kemKeyGen | .kemEncaps | .kemDecaps => 112000000
  | .sigSign _ | .sigVerify _ => 215000000
  | .hkdfDerive96 _ => 318000000

theorem toQ_prim_le_sigDdh (pt : PTag) (x : (pqAuthPrimIface.dom (.inl pt)).denote) :
    (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl pt) x)).length ≤
      (BitCodec.encode
        (Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhToQ (.inl (.inl pt)) x)).length := by
  change (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl pt) x)).length ≤
    (false :: BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl pt) x)).length
  simp

theorem exprExtra_widenPBE_le6 (w : ℕ) (m M : ℕ+) (hm : (m : ℕ) ≤ (M : ℕ))
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT m)) (ρ : Env Γ) :
    exprExtra (pqEMF w) (widenPBE m M e) ρ ≤ exprExtra (pqEMF w) e ρ + 6 ∧
    (widenPBE m M e).eval ρ = e.eval ρ := by
  unfold widenPBE
  split_ifs with heq hlt
  · subst heq; dsimp only [CanonComp.castPB]; exact ⟨by omega, rfl⟩
  · have hcastX : ∀ {k₁ k₂ : ℕ+} (hk : k₁ = k₂) (a : Expr pqAtomicOps Γ (PBT k₁)),
        exprExtra (pqEMF w) (CanonComp.castPB hk a) ρ = exprExtra (pqEMF w) a ρ := by
      intro k₁ k₂ hk a; subst hk; rfl
    have hcastV : ∀ {k₁ k₂ : ℕ+} (hk : k₁ = k₂) (a : Expr pqAtomicOps Γ (PBT k₁)),
        (CanonComp.castPB hk a).eval ρ = a.eval ρ := by
      intro k₁ k₂ hk a; subst hk; rfl
    rw [hcastX, hcastV]
    simp only [exprExtra, pqEMF_opX_pbytesWiden]
    exact ⟨le_rfl, rfl⟩
  · exfalso; exact hlt (lt_of_le_of_ne hm (fun hv => heq (PNat.eq hv)))

theorem exprExtra_widenSigDom_le (w : ℕ) (m M : ℕ+) (hm : (m : ℕ) ≤ (M : ℕ))
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    exprExtra (pqEMF w) (widenSigDom m M e) ρ ≤ exprExtra (pqEMF w) e ρ + 6 ∧
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom
  split_ifs with heq
  · subst heq; dsimp only [CanonComp.castPB]; exact ⟨by omega, rfl⟩
  · obtain ⟨hx, hv⟩ := exprExtra_widenPBE_le6 w m M hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    refine ⟨?_, ?_⟩
    · simp only [exprExtra] at hx ⊢; omega
    · dsimp only [Expr.eval, Env.get]; rw [hv]; exact Prod.ext rfl (Prod.ext rfl rfl)

theorem kiPX_query_shcrPTag_le {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (pt : PTag) (hpt : shcrPTagB pt = true)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (pqPrimIface.dom pt)) (ρ : Env Γ)
    (hx : LeafAll ShcrCap (pqPrimIface.dom pt) (e.eval ρ)) :
    kiPX w hw0 (.query pt e) ρ ≤ exprExtra (pqEMF w) e ρ + shcrPTagW pt := by
  have hcap : keyIndAnsCap = 131072 := by unfold keyIndAnsCap; rfl
  have hbase : ∀ (g : AuthPTag) (v : (pqAuthPrimIface.dom g).denote),
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX g v ≤
        49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g v)).length + 8927394 := by
    intro g v
    unfold pqECNatAuthPrim
    exact (pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
      (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw0) keyIndAnsCap g v).trans
      (by rw [hcap]; omega)
  cases pt with
  | x25519Base =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519Base) (e.eval ρ) ≤ _
    have hq := hbase (.inl .x25519Base) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .x25519Base (e.eval ρ)).trans
      (toQ_x25519Base_encode_len_le (e.eval ρ))
    have hl : (e.eval ρ).length ≤ 116508 := hx
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | isCanonical =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .isCanonical) (e.eval ρ) ≤ _
    have hq := hbase (.inl .isCanonical) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .isCanonical (e.eval ρ)).trans
      (toQ_isCanonical_encode_len_le (e.eval ρ))
    have hl : (e.eval ρ).length ≤ 116508 := hx
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | pow8 =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .pow8) (e.eval ρ) ≤ _
    have hq := hbase (.inl .pow8) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .pow8 (e.eval ρ)).trans (toQ_pow8_encode_len_le (e.eval ρ))
    have hl : (e.eval ρ).length ≤ 116508 := hx
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | sigPkGen =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .sigPkGen) (e.eval ρ) ≤ _
    have hq := hbase (.inl .sigPkGen) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .sigPkGen (e.eval ρ)).trans
      (toQ_sigPkGen_encode_len_le (e.eval ρ))
    have hl : (e.eval ρ).length ≤ 116508 := hx
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | x25519 =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519) (e.eval ρ) ≤ _
    have hq := hbase (.inl .x25519) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .x25519 (e.eval ρ)).trans
      (toQ_x25519_encode_len_le (e.eval ρ).1 (e.eval ρ).2)
    have h1 : (e.eval ρ).1.length ≤ 116508 := hx.1
    have h2 : (e.eval ρ).2.length ≤ 116508 := hx.2
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | kemKeyGen =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .kemKeyGen) (e.eval ρ) ≤ _
    have hq := hbase (.inl .kemKeyGen) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .kemKeyGen (e.eval ρ)).trans
      (toQ_kemKeyGen_encode_len_le (e.eval ρ))
    have hl : (e.eval ρ).length ≤ 233016 := hx
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | kemEncaps =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .kemEncaps) (e.eval ρ) ≤ _
    have hq := hbase (.inl .kemEncaps) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .kemEncaps (e.eval ρ)).trans
      (toQ_kemEncaps_encode_len_le (e.eval ρ).1 (e.eval ρ).2)
    have h1 : (e.eval ρ).1.length ≤ 116508 := hx.1
    have h2 : (e.eval ρ).2.length ≤ 116508 := hx.2
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | kemDecaps =>
    change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .kemDecaps) (e.eval ρ) ≤ _
    have hq := hbase (.inl .kemDecaps) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh .kemDecaps (e.eval ρ)).trans
      (toQ_kemDecaps_encode_len_le (e.eval ρ).1 (e.eval ρ).2)
    have h1 : (e.eval ρ).1.length ≤ 116508 := hx.1
    have h2 : (e.eval ρ).2.length ≤ 116508 := hx.2
    exact (Nat.add_le_add_left hq _).trans (by dsimp only [shcrPTagW]; omega)
  | sigSign m =>
    simp only [shcrPTagB, decide_eq_true_eq] at hpt
    have hm : (m : ℕ) ≤ (tightWidths.sig : ℕ) := by change (m : ℕ) ≤ 1569; omega
    have hmCap : shcrWidthCap m = 116509 := by
      rcases hpt with h33 | h1569 <;> [rw [h33]; rw [h1569]] <;> rfl
    obtain ⟨hwx, hwev⟩ := exprExtra_widenSigDom_le w m tightWidths.sig hm e ρ
    change exprExtra (pqEMF w) (widenSigDom m tightWidths.sig e) ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl (.sigSign tightWidths.sig))
        ((widenSigDom m tightWidths.sig e).eval ρ) ≤ _
    rw [hwev]
    have hq := hbase (.inl (.sigSign tightWidths.sig)) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh (.sigSign tightWidths.sig) (e.eval ρ)).trans
      (toQ_sigSign_encode_len_le tightWidths.sig (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2)
    have h1 : (e.eval ρ).1.length ≤ 116508 := hx.1
    have h2 : (e.eval ρ).2.1.length ≤ 116509 := by have : (e.eval ρ).2.1.length ≤ shcrWidthCap m := hx.2.1; omega
    have h3 : (e.eval ρ).2.2.length ≤ 233016 := hx.2.2
    exact (Nat.add_le_add hwx hq).trans (by dsimp only [shcrPTagW]; omega)
  | sigVerify m =>
    simp only [shcrPTagB, decide_eq_true_eq] at hpt
    have hm : (m : ℕ) ≤ (tightWidths.sig : ℕ) := by change (m : ℕ) ≤ 1569; omega
    have hmCap : shcrWidthCap m = 116509 := by
      rcases hpt with h33 | h1569 <;> [rw [h33]; rw [h1569]] <;> rfl
    obtain ⟨hwx, hwev⟩ := exprExtra_widenSigDom_le w m tightWidths.sig hm e ρ
    change exprExtra (pqEMF w) (widenSigDom m tightWidths.sig e) ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl (.sigVerify tightWidths.sig))
        ((widenSigDom m tightWidths.sig e).eval ρ) ≤ _
    rw [hwev]
    have hq := hbase (.inl (.sigVerify tightWidths.sig)) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh (.sigVerify tightWidths.sig) (e.eval ρ)).trans
      (toQ_sigVerify_encode_len_le tightWidths.sig (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2)
    have h1 : (e.eval ρ).1.length ≤ 116508 := hx.1
    have h2 : (e.eval ρ).2.1.length ≤ 116509 := by have : (e.eval ρ).2.1.length ≤ shcrWidthCap m := hx.2.1; omega
    have h3 : (e.eval ρ).2.2.length ≤ 233016 := hx.2.2
    exact (Nat.add_le_add hwx hq).trans (by dsimp only [shcrPTagW]; omega)
  | hkdfDerive96 m =>
    simp only [shcrPTagB, decide_eq_true_eq] at hpt
    have hm : (m : ℕ) ≤ (tightWidths.hkdf : ℕ) := by change (m : ℕ) ≤ 192; omega
    have hmCap : shcrWidthCap m = 699048 := by rw [hpt]; rfl
    obtain ⟨hwx, hwev⟩ := exprExtra_widenPBE_le6 w m tightWidths.hkdf hm e ρ
    change exprExtra (pqEMF w) (widenPBE m tightWidths.hkdf e) ρ +
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl (.hkdfDerive96 tightWidths.hkdf))
        ((widenPBE m tightWidths.hkdf e).eval ρ) ≤ _
    rw [hwev]
    have hq := hbase (.inl (.hkdfDerive96 tightWidths.hkdf)) (e.eval ρ)
    have ht := (toQ_prim_le_sigDdh (.hkdfDerive96 tightWidths.hkdf) (e.eval ρ)).trans
      (toQ_hkdfDerive96_encode_len_le tightWidths.hkdf (e.eval ρ))
    have h1 : (e.eval ρ).length ≤ 699048 := by have : (e.eval ρ).length ≤ shcrWidthCap m := hx; omega
    exact (Nat.add_le_add hwx hq).trans (by dsimp only [shcrPTagW]; omega)

/-- Static computable expression extra-time upper bound under `ShcrCap`. -/
@[expose] def shcrExprW : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => shcrExprW a + shcrOpW o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    shcrExprW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => shcrExprW a + shcrExprW b
  | _, _, .ite c a b => shcrExprW c + max (shcrExprW a) (shcrExprW b)
  | _, _, .tset m i a => shcrExprW m + shcrExprW i + shcrExprW a
  | _, _, .caseOpt e n s => shcrExprW e + max (shcrExprW n) (shcrExprW s)
  | _, _, .caseSum e l r => shcrExprW e + max (shcrExprW l) (shcrExprW r)
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p => shcrExprW l + K * shcrExprW p
  | _, _, .foldrB K l z f => shcrExprW l + shcrExprW z + K * shcrExprW f

/-- Static computable `Comp` extra-time upper bound under `ShcrCap` (for `shcrOpB` + `shcrPTagB`). -/
@[expose] def shcrCompW :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Comp pqAtomicOps pqPrimIface Γ t → ℕ
  | _, _, .ret e => shcrExprW e
  | _, _, .sample _ e => shcrExprW e + 6
  | _, _, .query pt e => shcrExprW e + shcrPTagW pt
  | _, _, .bind c k => shcrCompW c + shcrCompW k
  | _, _, .ite b c d => shcrExprW b + max (shcrCompW c) (shcrCompW d)
  | _, _, .caseOpt e n s => shcrExprW e + max (shcrCompW n) (shcrCompW s)
  | _, _, .caseSum e l r => shcrExprW e + max (shcrCompW l) (shcrCompW r)
  | _, _, .iter K e body => shcrExprW e + K * shcrCompW body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p => shcrExprW l + K * shcrCompW p
  | _, _, .consumeFirstM K l p mk => shcrExprW l + K * (shcrCompW p + shcrExprW mk)
  | _, _, .foldM K l z f => shcrExprW l + shcrExprW z + K * shcrCompW f

/-- Syntactic boolean `QueriesIn` checker on `Comp pqAtomicOps pqPrimIface`. -/
@[expose] def queriesInB (p : PTag → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Comp pqAtomicOps pqPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query pt _ => p pt
  | _, _, .bind c k => queriesInB p c && queriesInB p k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
    queriesInB p c && queriesInB p d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesInB p b

theorem exprOps_of_shcrOpB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprOpsB shcrOpB e = true →
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps
        (LeafAllWalk.OpLeaf (O := pqAtomicOps) ShcrCap) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a ih =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨opLeaf_shcrCap o (shcrOpB_imp_opShcrCapB o h1), ih h2⟩
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => exact ih
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; exact ⟨iha h1, ihb h2⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb | foldrB _ c a b ihc iha ihb =>
    intro h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨ihc h1, iha h2, ihb h3⟩

theorem envLeaf_cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {x : t.denote} {ρ : Env Γ} (hx : LeafAll ShcrCap t x) (hρ : EnvLeaf ShcrCap ρ) :
    EnvLeaf ShcrCap (.cons x ρ) := ⟨hx, hρ⟩

theorem exprExtra_le_shcrExprW {w : ℕ} (hw64 : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprOpsB shcrOpB e = true →
      ∀ {ρ : Env Γ}, EnvLeaf ShcrCap ρ →
        exprExtra (pqEMF w) e ρ ≤ shcrExprW e ∧ LeafAll ShcrCap t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro _ ρ hρ; exact ⟨le_rfl, LeafAllWalk.envLeaf_get ShcrCap ρ v hρ⟩
  | unit | bool _ | nat _ | none => intro _ _ _; exact ⟨le_rfl, trivial⟩
  | nil => intro _ _ _; exact ⟨le_rfl, fun _ h => nomatch h⟩
  | op o a ih =>
    intro h ρ hρ
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨iha, hla⟩ := ih ha hρ
    exact ⟨Nat.add_le_add iha (shcrOpW_sound hw64 o ho hla),
      opLeaf_shcrCap o (shcrOpB_imp_opShcrCapB o ho) (a.eval ρ) hla⟩
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | len a ih =>
    intro h ρ hρ; exact ⟨(ih h hρ).1, trivial⟩
  | fst a ih => intro h ρ hρ; obtain ⟨x, l⟩ := ih h hρ; exact ⟨x, l.1⟩
  | snd a ih => intro h ρ hρ; obtain ⟨x, l⟩ := ih h hρ; exact ⟨x, l.2⟩
  | inl a ih | some a ih => intro h ρ hρ; exact ih h hρ
  | inr a ih => intro h ρ hρ; exact ih h hρ
  | tconst a ih => intro h ρ hρ; obtain ⟨x, l⟩ := ih h hρ; exact ⟨x, fun _ => l⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨Nat.add_le_add (iha h1 hρ).1 (ihb h2 hρ).1, trivial⟩
  | pair a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, la⟩ := iha h1 hρ; obtain ⟨xb, lb⟩ := ihb h2 hρ
    exact ⟨Nat.add_le_add xa xb, la, lb⟩
  | cons a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, la⟩ := iha h1 hρ; obtain ⟨xb, lb⟩ := ihb h2 hρ
    refine ⟨Nat.add_le_add xa xb, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact la
    · exact lb y hy'
  | take a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, _⟩ := iha h1 hρ; obtain ⟨xb, lb⟩ := ihb h2 hρ
    exact ⟨Nat.add_le_add xa xb, fun y hy => lb y (List.mem_of_mem_take hy)⟩
  | appendL _ a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, la⟩ := iha h1 hρ; obtain ⟨xb, lb⟩ := ihb h2 hρ
    refine ⟨Nat.add_le_add xa xb, fun y hy => ?_⟩
    dsimp only [Expr.eval] at hy
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy1 | hy2
    · exact la y hy1
    · exact lb y hy2
  | tget a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, la⟩ := iha h1 hρ; obtain ⟨xb, _⟩ := ihb h2 hρ
    exact ⟨Nat.add_le_add xa xb, la _⟩
  | letE a b iha ihb =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xa, la⟩ := iha h1 hρ
    obtain ⟨xb, lb⟩ := ihb h2 (envLeaf_cons la hρ)
    exact ⟨Nat.add_le_add xa xb, lb⟩
  | ite c a b ihc iha ihb =>
    intro h ρ hρ
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    obtain ⟨xc, _⟩ := ihc h1 hρ
    obtain ⟨xa, la⟩ := iha h2 hρ; obtain ⟨xb, lb⟩ := ihb h3 hρ
    refine ⟨by dsimp only [exprExtra, shcrExprW]; omega, ?_⟩
    dsimp only [Expr.eval]; split_ifs <;> [exact la; exact lb]
  | tset m i a ihm ihi iha =>
    intro h ρ hρ
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    obtain ⟨xm, lm⟩ := ihm h1 hρ; obtain ⟨xi, _⟩ := ihi h2 hρ; obtain ⟨xa, la⟩ := iha h3 hρ
    refine ⟨by dsimp only [exprExtra, shcrExprW]; omega, fun j => ?_⟩
    dsimp only [Expr.eval, Function.update]
    split_ifs <;> [exact la; exact lm j]
  | caseOpt e n s ihe ihn ihs =>
    intro h ρ hρ
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    obtain ⟨xe, le⟩ := ihe h1 hρ
    dsimp only [exprExtra, shcrExprW, Expr.eval]
    cases hv : e.eval ρ with
    | none =>
      obtain ⟨xn, ln⟩ := ihn h2 hρ
      exact ⟨by dsimp only [Option.elim]; omega, ln⟩
    | some v =>
      rw [hv] at le
      obtain ⟨xs, ls⟩ := ihs h3 (envLeaf_cons le hρ)
      exact ⟨by dsimp only [Option.elim]; omega, ls⟩
  | caseSum e l r ihe ihl ihr =>
    intro h ρ hρ
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    obtain ⟨xe, le⟩ := ihe h1 hρ
    dsimp only [exprExtra, shcrExprW, Expr.eval]
    cases hv : e.eval ρ with
    | inl v =>
      rw [hv] at le
      obtain ⟨xl, ll⟩ := ihl h2 (envLeaf_cons le hρ)
      exact ⟨by dsimp only [Sum.elim]; omega, ll⟩
    | inr v =>
      rw [hv] at le
      obtain ⟨xr, lr⟩ := ihr h3 (envLeaf_cons le hρ)
      exact ⟨by dsimp only [Sum.elim]; omega, lr⟩
  | findB K l p ihl ihp =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xl, ll⟩ := ihl h1 hρ
    have hloop := loopX_le_mul K (shcrExprW p) (l.eval ρ)
      (fun x => exprExtra (pqEMF w) p (.cons x ρ))
      (fun x hx => (ihp h2 (envLeaf_cons (ll x (List.mem_of_mem_take hx)) hρ)).1)
    exact ⟨Nat.add_le_add xl hloop,
      exprLeaf (P := ShcrCap) (.findB K l p) ρ (exprOps_of_shcrOpB (.findB K l p) h) hρ⟩
  | anyB K l p ihl ihp =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xl, ll⟩ := ihl h1 hρ
    have hloop := loopX_le_mul K (shcrExprW p) (l.eval ρ)
      (fun x => exprExtra (pqEMF w) p (.cons x ρ))
      (fun x hx => (ihp h2 (envLeaf_cons (ll x (List.mem_of_mem_take hx)) hρ)).1)
    exact ⟨Nat.add_le_add xl hloop, trivial⟩
  | mapB K l p ihl ihp =>
    intro h ρ hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨xl, ll⟩ := ihl h1 hρ
    have hloop := loopX_le_mul K (shcrExprW p) (l.eval ρ)
      (fun x => exprExtra (pqEMF w) p (.cons x ρ))
      (fun x hx => (ihp h2 (envLeaf_cons (ll x (List.mem_of_mem_take hx)) hρ)).1)
    exact ⟨Nat.add_le_add xl hloop,
      exprLeaf (P := ShcrCap) (.mapB K l p) ρ (exprOps_of_shcrOpB (.mapB K l p) h) hρ⟩
  | foldrB K l z f ihl ihz ihf =>
    intro h ρ hρ
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    obtain ⟨xl, ll⟩ := ihl h1 hρ
    obtain ⟨xz, lz⟩ := ihz h2 hρ
    have hfold : ∀ (xs : List _) (acc0 : _),
        (∀ x ∈ xs, LeafAll ShcrCap _ x) → LeafAll ShcrCap _ acc0 →
        foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => exprExtra (pqEMF w) f (.cons x (.cons acc ρ))) xs acc0 ≤
          xs.length * shcrExprW f ∧
        LeafAll ShcrCap _ (xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) acc0) := by
      intro xs
      induction xs with
      | nil => intro acc0 _ hacc; exact ⟨by simp [foldrX], hacc⟩
      | cons x xs ih =>
        intro acc0 hxs hacc
        obtain ⟨ih1, ih2⟩ := ih acc0 (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hacc
        obtain ⟨xf, lf⟩ := ihf h3 (envLeaf_cons (hxs x (.head xs)) (envLeaf_cons ih2 hρ))
        change exprExtra (pqEMF w) f (.cons x (.cons _ ρ)) + foldrX _ _ xs acc0 ≤
            (x :: xs).length * shcrExprW f ∧ _
        simp only [List.length_cons, Nat.succ_mul]
        exact ⟨by omega, lf⟩
    obtain ⟨hf1, hf2⟩ := hfold ((l.eval ρ).take K) (z.eval ρ)
      (fun x hx => ll x (List.mem_of_mem_take hx)) lz
    have hlen : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hmul : ((l.eval ρ).take K).length * shcrExprW f ≤ K * shcrExprW f :=
      Nat.mul_le_mul_right _ hlen
    dsimp only [exprExtra, shcrExprW]
    exact ⟨by omega, hf2⟩

theorem queriesInB_rename {p : PTag → Bool} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t) :
    queriesInB p (compRename ξ c) = queriesInB p c := by
  induction c generalizing Δ <;> simp_all [compRename, queriesInB]

theorem shcrPTagB_imp_inRange (pt : PTag) (h : shcrPTagB pt = true) :
    AuthPTagInRange tightWidths (.inl pt) := by
  cases pt with
  | sigSign m | sigVerify m =>
    simp only [shcrPTagB, decide_eq_true_eq] at h
    show (m : ℕ) ≤ 1569; omega
  | hkdfDerive96 m =>
    simp only [shcrPTagB, decide_eq_true_eq] at h
    show (m : ℕ) ≤ 192; omega
  | _ => trivial

theorem queriesIn_authRange_of_shcrPTagB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      queriesInB shcrPTagB c = true →
      QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query pt _, h => shcrPTagB_imp_inRange pt h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨queriesIn_authRange_of_shcrPTagB c h1, queriesIn_authRange_of_shcrPTagB k h2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
    queriesIn_authRange_of_shcrPTagB b h

theorem compLeaf_of_shcrOpB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (hc : compOpsB shcrOpB c = true)
    {ρ : Env Γ} (hρ : EnvLeaf ShcrCap ρ) :
    ∀ v ∈ gsupp pqPrimIface kiPrimA0 (wireEval c ρ), LeafAll ShcrCap t v :=
  (compLeaf (P := ShcrCap) kiPrimA0 smpLeaf_shcrCap ansLeaf_shcrCap c ρ
    (compOps_of_scB (fun o ho => opLeaf_shcrCap o (shcrOpB_imp_opShcrCapB o ho)) c hc) hρ).2

/-- **Master structural `kiPX ≤ shcrCompW` theorem** for all non-AVL computations in `KeyInd.shcr`. -/
theorem kiPX_le_shcrCompW {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      compOpsB shcrOpB c = true →
      queriesInB shcrPTagB c = true →
      ∀ {ρ : Env Γ}, EnvLeaf ShcrCap ρ →
        kiPX w hw0 c ρ ≤ shcrCompW c := by
  intro Γ t c
  induction c with
  | ret e =>
    intro ho _ ρ hρ; exact (exprExtra_le_shcrExprW hw64 e ho hρ).1
  | sample _ e =>
    intro ho _ ρ hρ
    rw [kiPX_sample_eq]
    exact Nat.add_le_add_right (exprExtra_le_shcrExprW hw64 e ho hρ).1 6
  | query pt e =>
    intro ho hq ρ hρ
    obtain ⟨he, hl⟩ := exprExtra_le_shcrExprW hw64 e ho hρ
    exact (kiPX_query_shcrPTag_le hw0 hw192 pt hq e ρ hl).trans
      (Nat.add_le_add_right he _)
  | bind c k ihc ihk =>
    intro ho hq ρ hρ
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    refine kiPX_bind_le hw0 c k ρ (ihc ho1 hq1 hρ) fun x hx => ?_
    have hx0 := kiPSupp_subset hw0 c
      (queriesIn_authRange_of_shcrPTagB c hq1) ρ hx
    exact ihk ho2 hq2 (envLeaf_cons (compLeaf_of_shcrOpB c ho1 hρ x hx0) hρ)
  | ite b c d ihc ihd =>
    intro ho hq ρ hρ
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    rw [kiPX_ite]
    have hb := (exprExtra_le_shcrExprW hw64 b ho1 hρ).1
    have hc := ihc ho2 hq1 hρ; have hd := ihd ho3 hq2 hρ
    dsimp only [shcrCompW]; split_ifs <;> omega
  | caseOpt e n s ihn ihs =>
    intro ho hq ρ hρ
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    rw [kiPX_caseOpt]
    obtain ⟨he, hl⟩ := exprExtra_le_shcrExprW hw64 e ho1 hρ
    dsimp only [shcrCompW]
    cases hv : e.eval ρ with
    | none =>
      have hn := ihn ho2 hq1 hρ
      dsimp only [Option.elim]; omega
    | some v =>
      rw [hv] at hl
      have hs := ihs ho3 hq2 (envLeaf_cons hl hρ)
      dsimp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
    intro ho hq ρ hρ
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    rw [kiPX_caseSum]
    obtain ⟨he, hl⟩ := exprExtra_le_shcrExprW hw64 e ho1 hρ
    dsimp only [shcrCompW]
    cases hv : e.eval ρ with
    | inl v =>
      rw [hv] at hl
      have hl' := ihl ho2 hq1 (envLeaf_cons hl hρ)
      dsimp only [Sum.elim]; omega
    | inr v =>
      rw [hv] at hl
      have hr' := ihr ho3 hq2 (envLeaf_cons hl hρ)
      dsimp only [Sum.elim]; omega
  | iter K e body ih =>
    intro ho hq ρ hρ
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨he, hl⟩ := exprExtra_le_shcrExprW hw64 e ho1 hρ
    have hiter : ∀ k x0, LeafAll ShcrCap _ x0 → ∀ a,
        a ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (_root_.ReductionDsl.iterM (fun x => wireEval (kiPComp w hw0 body) (.cons x ρ)) k x0) →
        LeafAll ShcrCap _ a := by
      intro k
      induction k with
      | zero => intro x0 hx0 a ha; rw [mem_gsupp_pure ha]; exact hx0
      | succ k ihk =>
        intro x0 hx0 a ha
        obtain ⟨prev, hprev, htail⟩ := mem_gsupp_bind ha
        have hprev0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap body
          (queriesIn_authRange_of_shcrPTagB body hq) (.cons x0 ρ) hprev
        exact ihk prev (compLeaf_of_shcrOpB body ho2 (envLeaf_cons hx0 hρ) prev hprev0) a htail
    exact (CanonKiTExactXCore.exactX_iter_le _ _ _ K e (kiPComp w hw0 body) ρ
      (B := shcrCompW body) fun j _ a ha => ih ho2 hq (envLeaf_cons (hiter j (e.eval ρ) hl a ha) hρ)).trans
      (Nat.add_le_add_right he _)
  | findM K l p ih =>
    intro ho hq ρ hρ
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨hlx, hll⟩ := exprExtra_le_shcrExprW hw64 l ho1 hρ
    exact (CanonKiTExactXCore.exactX_findM_le _ _ _ K l (kiPComp w hw0 p) ρ (B := shcrCompW p)
      fun x hx => ih ho2 hq (envLeaf_cons (hll x (List.mem_of_mem_take hx)) hρ)).trans
      (Nat.add_le_add_right hlx _)
  | anyM K l p ih =>
    intro ho hq ρ hρ
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨hlx, hll⟩ := exprExtra_le_shcrExprW hw64 l ho1 hρ
    exact (CanonKiTExactXCore.exactX_anyM_le _ _ _ K l (kiPComp w hw0 p) ρ (B := shcrCompW p)
      fun x hx => ih ho2 hq (envLeaf_cons (hll x (List.mem_of_mem_take hx)) hρ)).trans
      (Nat.add_le_add_right hlx _)
  | mapM K l p ih =>
    intro ho hq ρ hρ
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨hlx, hll⟩ := exprExtra_le_shcrExprW hw64 l ho1 hρ
    exact (CanonKiTExactXCore.exactX_mapM_le _ _ _ K l (kiPComp w hw0 p) ρ (B := shcrCompW p)
      fun x hx => ih ho2 hq (envLeaf_cons (hll x (List.mem_of_mem_take hx)) hρ)).trans
      (Nat.add_le_add_right hlx _)
  | consumeFirstM K l p mk ih =>
    intro ho hq ρ hρ
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hlx, hll⟩ := exprExtra_le_shcrExprW hw64 l ho1 hρ
    exact (CanonKiTExactXCore.exactX_consumeFirstM_le _ _ _ K l (kiPComp w hw0 p) mk ρ
      (B := shcrCompW p + shcrExprW mk) fun x hx => by
        have hxSc := hll x (List.mem_of_mem_take hx)
        exact Nat.add_le_add (ih ho2 hq (envLeaf_cons hxSc hρ))
          (exprExtra_le_shcrExprW hw64 mk ho3 (envLeaf_cons hxSc hρ)).1).trans
      (Nat.add_le_add_right hlx _)
  | foldM K l z f ih =>
    intro ho hq ρ hρ
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hlx, hll⟩ := exprExtra_le_shcrExprW hw64 l ho1 hρ
    obtain ⟨hzx, hzl⟩ := exprExtra_le_shcrExprW hw64 z ho2 hρ
    have hfoldSc : ∀ (xs : List _) (z0 acc : _),
        (∀ x ∈ xs, LeafAll ShcrCap _ x) → LeafAll ShcrCap _ z0 →
        acc ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (_root_.ReductionDsl.foldML (fun y a => wireEval (kiPComp w hw0 f) (.cons y (.cons a ρ)))
            z0 xs) →
        LeafAll ShcrCap _ acc := by
      intro xs
      induction xs with
      | nil => intro z0 acc _ hz0 hacc; rw [mem_gsupp_pure hacc]; exact hz0
      | cons x xs ihxs =>
        intro z0 acc hxs hz0 hacc
        dsimp only [_root_.ReductionDsl.foldML] at hacc
        obtain ⟨prev, hprev, htail⟩ := mem_gsupp_bind hacc
        have hprev0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap f
          (queriesIn_authRange_of_shcrPTagB f hq) (.cons x (.cons z0 ρ)) hprev
        have hpSc := compLeaf_of_shcrOpB f ho3
          (envLeaf_cons (hxs x (.head xs)) (envLeaf_cons hz0 hρ)) prev hprev0
        exact ihxs prev acc (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hpSc htail
    exact (CanonKiTExactXCore.exactX_foldM_le _ _ _ K l z (kiPComp w hw0 f) ρ (B := shcrCompW f)
      fun j _ x hx acc hacc => ih ho3 hq
        (envLeaf_cons (hll x (List.mem_of_mem_take hx))
          (envLeaf_cons
            (hfoldSc ((l.eval ρ).take j) (z.eval ρ) acc
              (fun y hy => hll y (List.mem_of_mem_take hy)) hzl hacc)
            hρ))).trans (Nat.add_le_add_right (Nat.add_le_add hlx hzx) _)

/-! ### Legacy AST `shcrOpB` / `shcrPTagB` / `shcrCompW` Bounds on Individual `KeyInd.shcr` Helpers -/

@[expose] def legacyShcrOpB : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → Bool
  | .inl (.lit m bs) => decide (bs.length ≤ 36 ∧ bs.length ≤ shcrWidthCap m)
  | .inl (.cat m n) => decide (shcrWidthCap m + shcrWidthCap n ≤ shcrWidthCap (m + n))
  | .inl (.cons _ m) => decide (shcrWidthCap m + 1 ≤ shcrWidthCap (m + 1))
  | .inl (.widen m d) => decide (shcrWidthCap m ≤ shcrWidthCap (m + d))
  | .inl (.takeK _ k) => decide ((k : ℕ) ≤ shcrWidthCap k)
  | .inl (.drop _) | .inl (.len _) | .inl (.eq _ _) | .inr .ofNat | .inr .eq => true
  | _ => false

theorem exprOpsB_mapExpr_shcrOpB {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    exprOpsB shcrOpB (mapExpr e) = exprOpsB legacyShcrOpB e := by
  have hop : ∀ (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
      {Δ : List (Ty pqAtomicSig)}
      (a : Expr pqAtomicOps Δ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))),
      exprOpsB shcrOpB (mapOpExpr o a) = (legacyShcrOpB o && exprOpsB shcrOpB a) := by
    intro o Δ a; rcases o with o | o <;> cases o <;> rfl
  induction e <;> simp [mapExpr, exprOpsB, *]

@[expose] def legacyShcrPTagB : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps => true
  | .sigSign m | .sigVerify m => decide ((m : ℕ) = 33 ∨ (m : ℕ) = 1569)
  | .hkdfDerive96 m => decide ((m : ℕ) = 192)
  | _ => false

@[expose] def legacyQueriesInB :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig},
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .sample _root_.SignalPqxdh.LegacyCosted.PSamp.msgKeys80 _ => false
  | _, _, .sample _ _ => true
  | _, _, .query g _ => legacyShcrPTagB g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    legacyQueriesInB c && legacyQueriesInB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => legacyQueriesInB b

theorem compOpsB_mapComp_shcrOpB :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      compOpsB legacyShcrOpB c = true →
      legacyQueriesInB c = true →
      compOpsB shcrOpB (mapComp tlPrimKeyInd c) = true := by
  intro Γ t c
  induction c with
  | ret e => intro h _; exact (exprOpsB_mapExpr_shcrOpB e).trans h
  | sample s _ =>
    intro _ hq
    cases s with
    | msgKeys80 => nomatch hq
    | _ => rfl
  | query g e =>
    intro h hq
    have he := (exprOpsB_mapExpr_shcrOpB e).trans h
    cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ => exact he
    | _ => nomatch hq
  | bind c k ihc ihk =>
    intro ho hq
    dsimp only [legacyQueriesInB] at hq
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    dsimp only [mapComp, compOpsB]; rw [ihc ho1 hq1, ihk ho2 hq2]; rfl
  | ite e c d ihc ihd | caseOpt e c d ihc ihd | caseSum e c d ihc ihd =>
    intro ho hq
    dsimp only [legacyQueriesInB] at hq
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    dsimp only [mapComp, compOpsB]
    rw [(exprOpsB_mapExpr_shcrOpB e).trans ho1, ihc ho2 hq1, ihd ho3 hq2]; rfl
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    intro ho hq
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho
    dsimp only [mapComp, compOpsB]
    rw [(exprOpsB_mapExpr_shcrOpB e).trans ho1, ihb ho2 hq]; rfl
  | consumeFirstM _ l b mk ihb =>
    intro ho hq
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    dsimp only [mapComp, compOpsB]
    rw [(exprOpsB_mapExpr_shcrOpB l).trans ho1, ihb ho2 hq,
      (exprOpsB_mapExpr_shcrOpB mk).trans ho3]; rfl
  | foldM _ l z b ihb =>
    intro ho hq
    obtain ⟨ho12, ho3⟩ := Bool.and_eq_true_iff.1 ho
    obtain ⟨ho1, ho2⟩ := Bool.and_eq_true_iff.1 ho12
    dsimp only [mapComp, compOpsB]
    rw [(exprOpsB_mapExpr_shcrOpB l).trans ho1, (exprOpsB_mapExpr_shcrOpB z).trans ho2,
      ihb ho3 hq]; rfl

theorem queriesInB_mapComp_shcrPTagB :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      legacyQueriesInB c = true →
      queriesInB shcrPTagB (mapComp tlPrimKeyInd c) = true := by
  intro Γ t c
  induction c with
  | ret _ => intro _; rfl
  | sample s _ =>
    intro hq; cases s with
    | msgKeys80 => nomatch hq
    | _ => rfl
  | query g _ =>
    intro hq; cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ =>
      dsimp only [legacyQueriesInB] at hq
      dsimp only [mapComp, tlPrimKeyInd,
        Computational.Proofs.SignalPqxdh.AtomicLift.mapKeyIndPrimTag, queriesInB]
      exact hq
    | _ => nomatch hq
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
    intro hq; dsimp only [legacyQueriesInB] at hq
    obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hq
    dsimp only [mapComp, queriesInB]; rw [ihc hq1, ihk hq2]; rfl
  | iter _ _ b ihb | findM _ _ b ihb | anyM _ _ b ihb | mapM _ _ b ihb
  | consumeFirstM _ _ b _ ihb | foldM _ _ _ b ihb =>
    intro hq; exact ihb hq

/-- Helper bounding `kiPX` of `mapComp tlPrimKeyInd leg` directly by `shcrCompW (mapComp tlPrimKeyInd leg)`. -/
theorem kiPX_mapComp_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true)
    {ρ : Env (embedCtx Γ)} (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (mapComp tlPrimKeyInd leg) ρ ≤ shcrCompW (mapComp tlPrimKeyInd leg) :=
  kiPX_le_shcrCompW hw64 hw192 hw0 (mapComp tlPrimKeyInd leg)
    (compOpsB_mapComp_shcrOpB leg ho hq) (queriesInB_mapComp_shcrPTagB leg hq) hρ

/-! ### Closed Modular `shcrCompW` Bounds on Individual Legacy Pieces -/

theorem shcrCompW_extractLeg_le (K : ℕ) :
    shcrCompW (mapComp tlPrimKeyInd (shcrExtractLeg K)) ≤ 115000000 * K + 1000 := by
  have h1 : shcrCompW (mapComp tlPrimKeyInd (shcrExtractLeg 1)) ≤ 115000000 :=
    of_decide_eq_true (by as_aux_lemma => kernel_rfl)
  have h0 : shcrCompW (mapComp tlPrimKeyInd (shcrExtractLeg 0)) ≤ 1000 :=
    of_decide_eq_true (by as_aux_lemma => kernel_rfl)
  dsimp only [shcrExtractLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrExtractC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV, mapComp, shcrCompW] at h1 h0 ⊢
  rw [Nat.one_mul] at h1
  rw [Nat.zero_mul, Nat.add_zero] at h0
  have hm : K * _ ≤ K * 115000000 := Nat.mul_le_mul_left K (le_trans (Nat.le_add_left _ _)
    (le_trans (Nat.le_add_right _ _) h1))
  omega

theorem envLeaf_nil : EnvLeaf (S := pqAtomicSig) ShcrCap .nil := trivial

theorem compLeaf_of_opShcrCapB {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hc : compOpsB opShcrCapB c = true)
    (hq : queriesInB shcrPTagB c = true)
    {ρ : Env Γ} (hρ : EnvLeaf ShcrCap ρ)
    (v : t.denote) (hv : KiPMem w hw0 c ρ v) :
    LeafAll ShcrCap t v :=
  (compLeaf (P := ShcrCap) kiPrimA0 smpLeaf_shcrCap ansLeaf_shcrCap c ρ
    (compOps_of_scB opLeaf_shcrCap c hc) hρ).2 v
    (kiPSupp_subset hw0 c (queriesIn_authRange_of_shcrPTagB c hq) ρ hv)

theorem compOpsB_roShadowQueryC_shcrCap (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192))
    (hro : exprOpsB opShcrCapB roListE = true)
    (htb : exprOpsB opShcrCapB tblE = true)
    (hsc : exprOpsB opShcrCapB secE = true) :
    compOpsB opShcrCapB
      (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true := by
  refine compOpsB_bind ?_ ?_
  · simp [compOpsB, exprOpsB, opShcrCapB, hro, htb, hsc]
  · as_aux_lemma => kernel_rfl

theorem queriesInB_roShadowQueryC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    queriesInB shcrPTagB (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true := by
  unfold roShadowQueryC
  exact Bool.and_eq_true_iff.mpr ⟨rfl, by as_aux_lemma => kernel_rfl⟩

theorem exprOpsB_shcrRoListAtomicE_sc {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hs : exprOpsB opShcrCapB sE = true) :
    exprOpsB opShcrCapB (shcrRoListAtomicE sE) = true := by
  simp only [shcrRoListAtomicE, exprOpsB, exprOpsB_rename, hs, Bool.true_and]; rfl

theorem roShadowQueryC_gsupp_shcrCap {w cap : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty pqAtomicSig)}
    {roListE : Expr pqAtomicOps Γ roListAtomicTy}
    {tblE : Expr pqAtomicOps Γ roAvlTy}
    {secE : Expr pqAtomicOps Γ (PB 192)}
    {ρ : Env Γ}
    {roOut : (Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (Ty.prod roListAtomicTy roAvlTy)).denote}
    (hro : KiPMem w hw0 (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) ρ roOut)
    (hroOp : exprOpsB opShcrCapB roListE = true)
    (htbOp : exprOpsB opShcrCapB tblE = true)
    (hscOp : exprOpsB opShcrCapB secE = true)
    (hρ : EnvLeaf ShcrCap ρ) :
    LeafAll ShcrCap (.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy)) roOut :=
  compLeaf_of_opShcrCapB hw0 (roShadowQueryC tlPrimKeyInd cap roListE tblE secE)
    (compOpsB_roShadowQueryC_shcrCap cap roListE tblE secE hroOp htbOp hscOp)
    (queriesInB_roShadowQueryC cap roListE tblE secE) hρ roOut hro

/-! ### Legacy AST Weight Functions (`legExprW` / `legCompW`) Avoiding `embedTy` Kernel Recursion -/

@[expose] def legOpW : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → ℕ
  | .inl (.lit w bs) => shcrOpW (.pbytesLit w bs)
  | .inl (.cat m n) => shcrOpW (.pbytesCat m n)
  | .inl (.cons b w) => shcrOpW (.pbytesCons b w)
  | .inl (.widen w d) => shcrOpW (.pbytesWiden w d)
  | .inl (.takeK w k) => shcrOpW (.pbytesTakeK w k)
  | .inl (.take w) => shcrOpW (.pbytesTake w)
  | .inl (.drop w) => shcrOpW (.pbytesDrop w)
  | .inl (.len w) => shcrOpW (.pbytesLen w)
  | .inl (.eq m n) => shcrOpW (.pbytesEq m n)
  | .inl .varint => shcrOpW .pbVarint
  | .inr (.lit k) => shcrOpW (.pu32Lit k)
  | .inr .ofNat => shcrOpW .pu32OfNat
  | .inr .toNat => shcrOpW .pu32ToNat
  | .inr .eq => shcrOpW .pu32Eq

@[expose] def legSampW : _root_.SignalPqxdh.LegacyCosted.PSamp → ℕ
  | .bool | .index _ => 6
  | .bytes32 => 10006
  | .random64 => 20012 + shcrOpW (.pbytesCat 32 32)
  | .drKey96 => 30018
  | .msgKeys80 => 30018

@[expose] def legPTagW : _root_.SignalPqxdh.LegacyCosted.PTag → ℕ
  | .x25519Base | .isCanonical | .pow8 | .sigPkGen => 61000000
  | .x25519 | .kemKeyGen | .kemEncaps | .kemDecaps => 112000000
  | .sigSign _ | .sigVerify _ => 215000000
  | .hkdfDerive96 _ => 318000000
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext | .deriveMsgKeys _ => 1000000
  | .aeadEnc _ _ c => shcrOpW (.pbytesLit c []) + 1000000
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadDec _ _ _ => 1000000

@[expose] def legExprW :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig},
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => legExprW a + legOpW o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    legExprW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => legExprW a + legExprW b
  | _, _, .ite c a b => legExprW c + max (legExprW a) (legExprW b)
  | _, _, .tset m i a => legExprW m + legExprW i + legExprW a
  | _, _, .caseOpt e n s => legExprW e + max (legExprW n) (legExprW s)
  | _, _, .caseSum e l r => legExprW e + max (legExprW l) (legExprW r)
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p => legExprW l + K * legExprW p
  | _, _, .foldrB K l z f => legExprW l + legExprW z + K * legExprW f

@[expose] def legCompW :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig},
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t → ℕ
  | _, _, .ret e => legExprW e
  | _, _, .sample s _ => legSampW s
  | _, _, .query pt e => legExprW e + legPTagW pt
  | _, _, .bind c k => legCompW c + legCompW k
  | _, _, .ite b c d => legExprW b + max (legCompW c) (legCompW d)
  | _, _, .caseOpt e n s => legExprW e + max (legCompW n) (legCompW s)
  | _, _, .caseSum e l r => legExprW e + max (legCompW l) (legCompW r)
  | _, _, .iter K e body => legExprW e + K * legCompW body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p => legExprW l + K * legCompW p
  | _, _, .consumeFirstM K l p mk => legExprW l + K * (legCompW p + legExprW mk)
  | _, _, .foldM K l z f => legExprW l + legExprW z + K * legCompW f

theorem shcrExprW_mapExpr_eq {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    shcrExprW (mapExpr e) = legExprW e := by
  have hop : ∀ (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
      {Δ : List (Ty pqAtomicSig)}
      (a : Expr pqAtomicOps Δ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))),
      shcrExprW (mapOpExpr o a) = shcrExprW a + legOpW o := by
    intro o Δ a; rcases o with o | o <;> cases o <;> rfl
  induction e <;> simp [mapExpr, shcrExprW, legExprW, *]

theorem mapComp_sample_prim {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp)
    (u : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .unit) :
    mapComp tlPrimKeyInd (Comp.sample (I := _root_.SignalPqxdh.LegacyCosted.pqPrimIface) s u) =
      mapSamp aiPrim s := rfl

theorem shcrCompW_mapSamp_le (s : _root_.SignalPqxdh.LegacyCosted.PSamp)
    {Δ : List (Ty pqAtomicSig)} :
    shcrCompW (mapSamp (Γ := Δ) aiPrim s) ≤ legSampW s := by
  cases s <;>
    dsimp only [mapSamp, aiPrim, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
      shcrCompW, shcrExprW, shcrOpW, legSampW, Expr.v0, Expr.v1, Expr.v2, PNat.val, Subtype.val] <;>
    omega

theorem shcrCompW_mapQuery_le (pt : _root_.SignalPqxdh.LegacyCosted.PTag)
    {Δ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Δ (embedTy pt.dom)) :
    shcrCompW (tlPrimKeyInd.mapQuery pt a) ≤ shcrExprW a + legPTagW pt := by
  cases pt <;>
    simp only [tlPrimKeyInd, aiPrim, mapKeyIndPrimTag,
      Computational.Proofs.SignalPqxdh.AtomicLift.aop, shcrCompW, shcrExprW,
      shcrPTagW, shcrOpW, legPTagW, PNat.val_ofNat, List.length] <;>
    omega

theorem shcrCompW_mapComp_le :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      shcrCompW (mapComp tlPrimKeyInd c) ≤ legCompW c := by
  intro Γ t c
  induction c with
  | ret e => exact (shcrExprW_mapExpr_eq e).le
  | sample s u =>
    exact (congrArg shcrCompW (mapComp_sample_prim s u)).le.trans (shcrCompW_mapSamp_le s)
  | query pt e =>
    dsimp only [mapComp, legCompW]
    rw [← shcrExprW_mapExpr_eq e]
    exact shcrCompW_mapQuery_le pt (mapExpr e)
  | bind c k ihc ihk => dsimp only [mapComp, shcrCompW, legCompW]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [mapComp, shcrCompW, legCompW]; rw [shcrExprW_mapExpr_eq]
    have := max_le_max ihc ihd; omega
  | iter K e b ihb | findM K e b ihb | anyM K e b ihb | mapM K e b ihb =>
    dsimp only [mapComp, shcrCompW, legCompW]; rw [shcrExprW_mapExpr_eq]
    have := Nat.mul_le_mul_left K ihb; omega
  | consumeFirstM K l p mk ihp =>
    dsimp only [mapComp, shcrCompW, legCompW]
    rw [shcrExprW_mapExpr_eq l, shcrExprW_mapExpr_eq mk]
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right ihp (legExprW mk)); omega
  | foldM K l z f ihf =>
    dsimp only [mapComp, shcrCompW, legCompW]
    rw [shcrExprW_mapExpr_eq l, shcrExprW_mapExpr_eq z]
    have := Nat.mul_le_mul_left K ihf; omega

@[expose] def legNoOpE :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig},
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    legNoOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => legNoOpE a && legNoOpE b
  | _, _, .ite c a b => legNoOpE c && legNoOpE a && legNoOpE b
  | _, _, .tset m i a => legNoOpE m && legNoOpE i && legNoOpE a
  | _, _, .caseOpt e n s => legNoOpE e && legNoOpE n && legNoOpE s
  | _, _, .caseSum e l r => legNoOpE e && legNoOpE l && legNoOpE r
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => legNoOpE l && legNoOpE p
  | _, _, .foldrB _ l z f => legNoOpE l && legNoOpE z && legNoOpE f

@[expose] def legPureNoOpC {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) : Bool :=
  match c with
  | .ret e => legNoOpE e
  | .sample _ _ | .query _ _ => false
  | .bind c k => legPureNoOpC c && legPureNoOpC k
  | .ite e c k | .caseOpt e c k | .caseSum e c k =>
    legNoOpE e && legPureNoOpC c && legPureNoOpC k
  | .iter _ e b | .findM _ e b | .anyM _ e b | .mapM _ e b =>
    legNoOpE e && legPureNoOpC b
  | .consumeFirstM _ l b mk => legNoOpE l && legPureNoOpC b && legNoOpE mk
  | .foldM _ l z b => legNoOpE l && legNoOpE z && legPureNoOpC b

theorem legExprW_noOp
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t}
    (h : legNoOpE e = true := by rfl) :
    legExprW e ≤ 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op _ _ => exact Bool.noConfusion h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have := iha h1; have := ihb h2; dsimp only [legExprW]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    have := ih1 h1; have := ih2 h2; have := ih3 h3; dsimp only [legExprW]; omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have e1 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (ihl h1)
    have e2 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (ihp h2)
    dsimp only [legExprW]; rw [e1, e2, Nat.mul_zero]
  | foldrB K _ _ _ ihl ihz ihf =>
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    have e1 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (ihl h1)
    have e2 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (ihz h2)
    have e3 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (ihf h3)
    dsimp only [legExprW]; rw [e1, e2, e3, Nat.mul_zero]

theorem legCompW_noOp
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t}
    (h : legPureNoOpC c = true := by rfl) :
    legCompW c ≤ 0 := by
  induction c with
  | ret _ => exact legExprW_noOp h
  | sample _ _ | query _ _ => exact Bool.noConfusion h
  | bind _ _ ihc ihk =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have := ihc h1; have := ihk h2; dsimp only [legCompW]; omega
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    have := legExprW_noOp h1; have := ihc h2; have := ihd h3
    dsimp only [legCompW]; omega
  | iter K _ _ ihb | findM K _ _ ihb | anyM K _ _ ihb | mapM K _ _ ihb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have e1 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (legExprW_noOp h1)
    have e2 : legCompW _ = 0 := Nat.eq_zero_of_le_zero (ihb h2)
    dsimp only [legCompW]; rw [e1, e2, Nat.mul_zero]
  | consumeFirstM K _ _ _ ihb =>
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    have e1 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (legExprW_noOp h1)
    have e2 : legCompW _ = 0 := Nat.eq_zero_of_le_zero (ihb h2)
    have e3 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (legExprW_noOp h3)
    dsimp only [legCompW]; rw [e1, e2, e3, Nat.mul_zero]
  | foldM K _ _ _ ihb =>
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    have e1 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (legExprW_noOp h1)
    have e2 : legExprW _ = 0 := Nat.eq_zero_of_le_zero (legExprW_noOp h2)
    have e3 : legCompW _ = 0 := Nat.eq_zero_of_le_zero (ihb h3)
    dsimp only [legCompW]; rw [e1, e2, e3, Nat.mul_zero]

theorem legCompW_ret_noOp
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t}
    (h : legNoOpE e = true := by rfl) :
    legCompW (.ret e) ≤ 0 :=
  legExprW_noOp h

theorem legCompW_bindV_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ a)
    (k : Var (a :: Δ) a → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (a :: Δ) b)
    {B₁ B₂ B : ℕ} (hc : legCompW c ≤ B₁) (hk : legCompW (k .zero) ≤ B₂) (hB : B₁ + B₂ ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ≤ B := by
  show legCompW c + legCompW (k .zero) ≤ B; omega

theorem legCompW_letV_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ a)
    (k : Var (a :: Δ) a → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (a :: Δ) b)
    {B₁ B₂ B : ℕ} (he : legExprW e ≤ B₁) (hk : legCompW (k .zero) ≤ B₂) (hB : B₁ + B₂ ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ≤ B := by
  show legExprW e + legCompW (k .zero) ≤ B; omega

theorem legCompW_ite_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ a)
    {B₀ B₁ B₂ B : ℕ} (he : legExprW e ≤ B₀) (hc : legCompW c ≤ B₁) (hd : legCompW d ≤ B₂)
    (hB : B₀ + max B₁ B₂ ≤ B) :
    legCompW (.ite e c d) ≤ B := by
  show legExprW e + max (legCompW c) (legCompW d) ≤ B
  have hm := max_le_max hc hd; omega

theorem legCompW_caseOptV_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt a))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ b)
    (ks : Var (a :: Δ) a → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (a :: Δ) b)
    {B₀ B₁ B₂ B : ℕ} (he : legExprW e ≤ B₀) (hn : legCompW kn ≤ B₁) (hs : legCompW (ks .zero) ≤ B₂)
    (hB : B₀ + max B₁ B₂ ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ≤ B := by
  show legExprW e + max (legCompW kn) (legCompW (ks .zero)) ≤ B
  have hm := max_le_max hn hs; omega

theorem legCompW_findMV_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (M : ℕ) (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.list a))
    (p : Var (a :: Δ) a → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (a :: Δ) .bool)
    {B₀ B₁ B : ℕ} (hxs : legExprW xs ≤ B₀) (hp : legCompW (p .zero) ≤ B₁) (hB : B₀ + M * B₁ ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV M xs p) ≤ B := by
  show legExprW xs + M * legCompW (p .zero) ≤ B
  have hm := Nat.mul_le_mul_left M hp; omega

theorem legCompW_anyMV_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (M : ℕ) (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.list a))
    (p : Var (a :: Δ) a → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (a :: Δ) .bool)
    {B₀ B₁ B : ℕ} (hxs : legExprW xs ≤ B₀) (hp : legCompW (p .zero) ≤ B₁) (hB : B₀ + M * B₁ ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.anyMV M xs p) ≤ B := by
  show legExprW xs + M * legCompW (p .zero) ≤ B
  have hm := Nat.mul_le_mul_left M hp; omega

theorem legExprW_eLet2_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b c : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (ea : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ a)
    (eb : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ b)
    (k : Var (a :: .prod a b :: Δ) a → Var (b :: a :: .prod a b :: Δ) b →
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (b :: a :: .prod a b :: Δ) c)
    {B₁ B₂ B₃ B : ℕ}
    (ha : legExprW ea ≤ B₁) (hb : legExprW eb ≤ B₂) (hk : legExprW (k .zero .zero) ≤ B₃)
    (hB : B₁ + B₂ + B₃ ≤ B) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet2 ea eb k) ≤ B := by
  show (legExprW ea + legExprW eb) + (0 + (0 + legExprW (k .zero .zero))) ≤ B
  omega

theorem legExprW_eCaseOpt_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt a))
    (kn : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ b)
    (ks : Var (a :: Δ) a → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (a :: Δ) b)
    {B₀ B₁ B₂ B : ℕ}
    (he : legExprW e ≤ B₀) (hn : legExprW kn ≤ B₁) (hs : legExprW (ks .zero) ≤ B₂)
    (hB : B₀ + max B₁ B₂ ≤ B) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt e kn ks) ≤ B := by
  show legExprW e + max (legExprW kn) (legExprW (ks .zero)) ≤ B
  have hm := max_le_max hn hs; omega

theorem legExprW_ite_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (c : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ .bool)
    (t f : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ a)
    {B₀ B₁ B₂ B : ℕ}
    (hc : legExprW c ≤ B₀) (ht : legExprW t ≤ B₁) (hf : legExprW f ≤ B₂)
    (hB : B₀ + max B₁ B₂ ≤ B) :
    legExprW (.ite c t f) ≤ B := by
  show legExprW c + max (legExprW t) (legExprW f) ≤ B
  have hm := max_le_max ht hf; omega

theorem legExprW_eAny_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (K : ℕ) (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.list a))
    (p : Var (a :: Δ) a → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (a :: Δ) .bool)
    {B₀ B₁ B : ℕ}
    (hxs : legExprW xs ≤ B₀) (hp : legExprW (p .zero) ≤ B₁) (hB : B₀ + K * B₁ ≤ B) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eAny K xs p) ≤ B := by
  show legExprW xs + K * legExprW (p .zero) ≤ B
  have hm := Nat.mul_le_mul_left K hp; omega

theorem legExprW_getDBytes_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (o : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    {B₀ : ℕ} (ho : legExprW o ≤ B₀) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.getDBytes o) ≤ B₀ + 100000 := by
  have hl : shcrOpW (.pbytesLit 32 []) ≤ 100000 := by decide
  exact legExprW_eCaseOpt_le o _ _ ho
    (by show 0 + shcrOpW (.pbytesLit 32 []) ≤ 100000; omega)
    legExprW_noOp (by omega)

theorem legExprW_optBytesEq32_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (ha : legExprW a ≤ 0) (hb : legExprW b ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.optBytesEq a b) ≤ 260000 := by
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  refine legExprW_eLet2_le a b _ (B₁ := 0) (B₂ := 0) (B₃ := 260000) ha hb ?_ (by omega)
  refine legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 260000)
    legExprW_noOp ?_ ?_ (by omega)
  · exact legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 0)
      legExprW_noOp legExprW_noOp legExprW_noOp (by omega)
  · exact legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 260000)
      legExprW_noOp legExprW_noOp
      (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 260000; omega) (by omega)

theorem legCompW_qPow8_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    {B₀ B : ℕ} (he : legExprW e ≤ B₀) (hB : B₀ + 61000000 ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qPow8 e) ≤ B := by
  show legExprW e + 61000000 ≤ B; omega

theorem legCompW_findHonestHC_le (S : Setup) (K : ℕ)
    {Γ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (ikP8 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hik : legExprW ikP8 ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findHonestHC S K st ikP8) ≤
      61300000 * K := by
  have hd : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findHonestHC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 61300000 * K) hik ?_ (by omega)
  refine legCompW_findMV_le _ _ _ (B₀ := 0) (B₁ := 61300000) legExprW_noOp ?_
    (by have := Nat.mul_le_mul_right 61300000 hd; omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 300000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000
  omega

theorem legCompW_isGameSpkHC_le (S : Setup) (K : ℕ)
    {Γ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (pkP8 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hpk : legExprW pkP8 ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isGameSpkHC S K st pkP8) ≤
      61300000 * K := by
  have hd : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isGameSpkHC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 61300000 * K) hpk ?_ (by omega)
  refine legCompW_anyMV_le _ _ _ (B₀ := 0) (B₁ := 61300000) legExprW_noOp ?_
    (by have := Nat.mul_le_mul_right 61300000 hd; omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 300000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000
  omega

theorem legCompW_isGameOpkHC_le (S : Setup) (K : ℕ)
    {Γ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (pkP8 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hpk : legExprW pkP8 ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isGameOpkHC S K st pkP8) ≤
      61300000 * K := by
  have hd : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isGameOpkHC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 61300000 * K) hpk ?_ (by omega)
  refine legCompW_anyMV_le _ _ _ (B₀ := 0) (B₁ := 61300000) legExprW_noOp ?_
    (by have := Nat.mul_le_mul_right 61300000 hd; omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 300000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000
  omega

theorem legCompW_honestPeerHC_le (S : Setup) (K : ℕ)
    {Γ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (ikP8 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hik : legExprW ikP8 ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.honestPeerHC S K st ikP8) ≤
      61300000 * K := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.honestPeerHC
  exact legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 0)
    (legCompW_findHonestHC_le S K st ikP8 hik)
    legCompW_ret_noOp (by omega)

theorem legCompW_checkProvHC_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (bu : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (ikP8 : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (spkP8 : Var Γ₄ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (opkP8 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    (hopk : legExprW opkP8 ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.checkProvHC S K st bu ikP8 spkP8 opkP8) ≤
      185000000 * K := by
  have hd : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hp32 : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  have hp1568 : shcrOpW (.pbytesEq 1568 1568) ≤ 260000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.checkProvHC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 185000000 * K) hopk ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 123000000 * K)
    (legCompW_findHonestHC_le S K st _ legExprW_noOp) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 123000000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 61600000 * K) ?_ ?_ (by omega)
  · refine legCompW_anyMV_le _ _ _ (B₀ := 0) (B₁ := 61300000) legExprW_noOp ?_
      (by have := Nat.mul_le_mul_right 61300000 hd; omega)
    refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 300000)
      (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
    show (0 + 0) + ((0 + 0) + shcrOpW (.pbytesEq 32 32)) ≤ 300000
    omega
  · refine legCompW_letV_le _ _ (B₁ := 300000 * K) (B₂ := 61300000 * K) ?_ ?_ (by omega)
    · exact legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) legExprW_noOp
        (by show (0 + 0) + ((0 + 0) + shcrOpW (.pbytesEq 1568 1568)) ≤ 300000; omega)
        (by omega)
    · refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 0) ?_ legCompW_ret_noOp (by omega)
      refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 61300000 * K)
        legExprW_noOp legCompW_ret_noOp ?_ (by omega)
      refine legCompW_anyMV_le _ _ _ (B₀ := 0) (B₁ := 61300000) legExprW_noOp ?_
        (by have := Nat.mul_le_mul_right 61300000 hd; omega)
      refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 300000)
        (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
      show (0 + 0) + ((0 + 0) + shcrOpW (.pbytesEq 32 32)) ≤ 300000
      omega

theorem legExprW_and_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ .bool)
    {B₁ B₂ B : ℕ} (ha : legExprW a ≤ B₁) (hb : legExprW b ≤ B₂) (hB : B₁ + B₂ ≤ B) :
    legExprW (.and a b) ≤ B := by
  show legExprW a + legExprW b ≤ B; omega

theorem legExprW_pair_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (ea : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ a)
    (eb : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ b)
    {B₁ B₂ B : ℕ} (ha : legExprW ea ≤ B₁) (hb : legExprW eb ≤ B₂) (hB : B₁ + B₂ ≤ B) :
    legExprW (.pair ea eb) ≤ B := by
  show legExprW ea + legExprW eb ≤ B; omega

theorem legCompW_partnerHC_le
    {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (s : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy)
    (r : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ] :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.partnerHC (Δ := Δ) s r) ≤ 308000000 := by
  have hp32 : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  have hp1568 : shcrOpW (.pbytesEq 1568 1568) ≤ 260000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.partnerHC
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 247000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 186000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 125000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 64000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61100000) (B₂ := 2900000)
    (legCompW_qPow8_le _ (legExprW_getDBytes_le _ legExprW_noOp) (by omega)) ?_ (by omega)
  show legExprW _ ≤ 2900000
  refine legExprW_and_le _ _ (B₁ := 2600000) (B₂ := 260000) ?_
    (by show (0 + 0) + shcrOpW (.pbytesEq 1568 1568) ≤ 260000; omega) (by omega)
  refine legExprW_and_le _ _ (B₁ := 2300000) (B₂ := 260000) ?_
    (by show (0 + 0) + shcrOpW (.pbytesEq 1568 1568) ≤ 260000; omega) (by omega)
  refine legExprW_and_le _ _ (B₁ := 2000000) (B₂ := 260000) ?_
    (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 260000; omega) (by omega)
  refine legExprW_and_le _ _ (B₁ := 1000000) (B₂ := 260000) ?_
    (legExprW_optBytesEq32_le _ _ legExprW_noOp legExprW_noOp) (by omega)
  refine legExprW_and_le _ _ (B₁ := 600000) (B₂ := 260000) ?_
    (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 260000; omega) (by omega)
  exact legExprW_and_le _ _ (B₁ := 260000) (B₂ := 260000)
    (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 260000; omega)
    (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 260000; omega) (by omega)

theorem legCompW_sDrKey96_le {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96 :
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _) ≤ 40000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96, legCompW, legSampW]; omega

theorem legCompW_sBytes32_le {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 :
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _) ≤ 11000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32, legCompW, legSampW]; omega

theorem legCompW_sRandom64_le {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sRandom64 :
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _) ≤ 33000000 := by
  have hc : shcrOpW (.pbytesCat 32 32) ≤ 32700000 := by decide
  show 20012 + shcrOpW (.pbytesCat 32 32) ≤ 33000000; omega

theorem legCompW_recordRespHC_le (S : Setup) (K : ℕ)
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (p : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ _)
    (hp : legExprW p ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.recordRespHC S K p) ≤
      308000000 * K + 40000 := by
  have hd : min K S.N_dh ≤ K := Nat.min_le_left _ _
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.recordRespHC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 308000000 * K + 40000) hp ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 308000000 * K + 40000) legExprW_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 308000000 * K) (B₂ := 40000) ?_ ?_ (by omega)
  · exact legCompW_findMV_le _ _ _ (B₀ := 0) (B₁ := 308000000) legExprW_noOp
      (legCompW_partnerHC_le _ _)
      (by have := Nat.mul_le_mul_right 308000000 hd; omega)
  · exact legCompW_bindV_le _ _ (B₁ := 40000) (B₂ := 0)
      (legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 40000) (B₂ := 0)
        legExprW_noOp legCompW_sDrKey96_le legCompW_ret_noOp (by omega))
      legCompW_ret_noOp (by omega)

theorem legCompW_bundleP8C_zero_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (bu : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (hbu : legExprW bu ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bundleP8C bu) ≤ 185000000 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bundleP8C
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 185000000) hbu ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 124000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 63000000)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 0)
    (legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 61000000)
      legExprW_noOp legCompW_ret_noOp
      (legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 0)
        (legCompW_qPow8_le _ legExprW_noOp le_rfl) legCompW_ret_noOp (by omega))
      (by omega))
    legCompW_ret_noOp (by omega)

theorem legCompW_initFinishPostRoCH_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT)
    (bu : Var Γ₃ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₄ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (ekSk : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sc : Var Γ₆ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                        (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    (ekPk : Var Γ₇ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (dk : Var Γ₈ _root_.SignalPqxdh.LegacyCosted.drKeyT)
    (roNew : Var Γ₉ _)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₅ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₆ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₇ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₈ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₉ Δ] :
    legCompW (initFinishPostRoCH (Δ := Δ) S K st sid bu uE ekSk sc ekPk dk roNew) ≤
      190000000 + 620000000 * K := by
  have hs : min K S.N_sess_tot ≤ K := Nat.min_le_left _ _
  unfold initFinishPostRoCH
  refine legCompW_bindV_le _ _ (B₁ := 185000000) (B₂ := 5000000 + 620000000 * K)
    (legCompW_bundleP8C_zero_le _ legExprW_noOp) ?_ (by omega)
  iterate 4 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 5000000 + 620000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 5000000 + 558000000 * K)
    (legCompW_honestPeerHC_le S K st _ legExprW_noOp) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 185000000 * K) (B₂ := 5000000 + 370000000 * K)
    (legCompW_checkProvHC_le S K st bu _ _ _ legExprW_noOp) ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 5000000 + 370000000 * K)
    legExprW_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 308000000 * K) (B₂ := 5000000 + 62000000 * K) ?_ ?_ (by omega)
  · exact legCompW_findMV_le _ _ _ (B₀ := 0) (B₁ := 308000000) legExprW_noOp
      (legCompW_partnerHC_le _ _)
      (by have := Nat.mul_le_mul_right 308000000 hs; omega)
  · refine legCompW_bindV_le _ _ (B₁ := 40000) (B₂ := 61300000 * K)
      (legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 40000) (B₂ := 0)
        legExprW_noOp legCompW_sDrKey96_le legCompW_ret_noOp (by omega)) ?_ (by omega)
    exact legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 0)
      (legCompW_findHonestHC_le S K st _ legExprW_noOp)
      legCompW_ret_noOp (by omega)

end ExactXEngine

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXCore
