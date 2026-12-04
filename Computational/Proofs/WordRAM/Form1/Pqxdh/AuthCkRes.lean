/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.PqTagCapAuth
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed

/-!
# `PQ-AU-RES-ck` (`#7`) Resource, Honest-Response, & Query-Cap Closers (`AuthCkRes`)

Closes `au_ck_chainHonest : AuthCkCH S` and `au_ck_queryCap : AuthCkQC S` at `pqCanonQFix` and
`pqCanonQKind`, with Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) witnesses.
-/

public section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkRes

open Classical (propDecidable)
open OracleComp (IsQueryBoundP)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMCfg RAMMacros RAMSnapshot ShortAnsAt
  ramRunPhase restrictAnsAt specAnsAt stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup authSpec primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B authRdec bundleV pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight primQueryBudget
  samplerZeroQueryWeight stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF aNone aRecvUnfresh ahsBase ahsfHybrid authHybridStateFixedTy authStateTy bindV corruptFixedB drKeyTy eCaseOpt eMap fhstSetBase genOpkFixedB genSpkFixedB idealShadowTy initPrin1KeyFixedB letV prfCkStTy primW primWS queries_letC recvQTy registerFixedB sendQTy v parMatchedSess?)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim authQenc_eq compRename
  compRename_queries embedEnv embedTy embedVal embedVal_projVal exprRename_eval mapComp_queries_le
  mapExpr mapExpr_eval one_le_pqAuthPrimIface_qCost projVal projVal_embedVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH (prfCk1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE fixedRootRoCacheE
  fixedSetRoCacheE fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1
  liftExpr2 registerFixedKB roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy
  roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncFixedShadowRespC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (shadowArmC_queries
  shadowBind2C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (authCkRecvKB
  authCkSendKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckBaseArmC
  ckRebuildE liftAuthPrim1 prfCk1KeyKindProgH prfCkKindHandleC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH (prfCkKindInitC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH (authCkRecvKB_queries_prim_le
  authCkSendKB_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (dispatchAuthQ_queries_le
  roFixedShadowArmC_queries_zero roRootFixedShadowArmC_queries_zero
  syncFixedShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed (genOpkFixedKB_queries_prim_le
  genSpkFixedKB_queries_prim_le initPrin1KeyFixedKB_queries_prim_le registerFixedKB_queries_prim_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (ckH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR mapQueryComp pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (ckH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfCk1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1
  queries_clampPhase1 totalQueries_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_of_shortAnsAt
  isVarAuthPTag nativeAnsAG pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap authPqMFRedsOf
  canonAuCkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK CkInHonest
  PrimAnsHonest RAMHandleLoopHonestResp UnboundedAuthSide authNIO liftChalPred pqPrimAnsBudget
  primChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (au_ck_wireRedR_queryCaps
  ckInHonest_encode_le_authNIO primAnsHonest_shortAnsAt queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (authQ_send_recv_short gsupp_shadowArmC
  gsupp_shadowBind2C)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (mem_gsupp_liftAuthPrim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP legWP_sound pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest AuthCkCH AuthCkQC
  canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (ParamAuthSide
  UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim (AuCkDynReachG AuCkShortDom auCkAns
  auCkDynReach_of auCkPhaseFacts auCk_fin_out_dec auCk_fin_qfit auCk_fin_touched_lt
  auCk_init_touched_lt auCk_kernel_of_side auCk_step_out_canon auCk_step_qfit auCk_step_touched_lt
  auCk_wireRedR_guarded_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (CkBaseInv CkFhstInv CkHonestSt
  CkHonestStMid CkShadowInv CkSt HonestPrimAns RespFit RespFitR ckBaseInv_stUpd ckHonestStMid_heq
  ckHonestSt_raw_init drKey32_to_bytes32 encode_rdec_le_of_respFit
  evalRAMPhase_honest_of_phaseOKG_short_wireIso eval_asOpkEntries eval_asPrincipals eval_asRoCache
  eval_asRootRoCache eval_asSpkBundles eval_iasCk1_1 eval_iasDrKey eval_iasRk1 eval_v_refl
  eval_v_step gsupp_canonAuCk_init_to_raw_gen gsupp_canonAuCk_subset
  guardedQueriesWithin_of_compQFit_le guardedQueriesWithin_of_queries_zero honest_aeadDec
  honest_aeadEnc honest_chainKdfNext honest_kemEncaps honest_kemKeyGen honest_sigSign
  honest_spqrInitSend honest_x25519Base isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short
  legWP_bindV_triv legWP_caseOptV legWP_finishAuthHybridSendHC legWP_finishAuthRecvCkC
  legWP_hkdfRoC_bytes legWP_ite legWP_letE legWP_letU legWP_letas legWP_prepareAuthHybridRecvHC
  legWP_query legWP_recvFinishTagRunC legWP_rootRoC_bytes legWP_sampAtCkC legWP_sample
  prfCk1KeyKindProgH_eq_mk projVal_rsf projVal_rsf_sh ramPhaseHaltsAt_of_phaseOKG_short_wireIso
  roListV rootListV supportWhere_sub_gsupp syncRoBothC_preserves_ex)

attribute [local instance] propDecidable

/-! ## 1. `AuCkShortDom` → `auCkAns` & Per-Phase Executed-Query Bounds on `canonAuCkR` -/
section ShortAnsAndPhaseQueries

private theorem auCkShortDom_budget_le_authAnsCap (t : AuthPTag) (x : t.dom.denote)
    (hx : AuCkShortDom t x) (hVar : isVarAuthPTag t = true) : pqPrimAnsBudget (t.enc x) ≤ authAnsCap := by
  have hle : ∀ n : Nat, n < 2 ^ 5 - 1 → (BitCodec.encode n).length ≤ 12 := fun n _ => by
    have h1 := encode_nat_len_le n; have h2 : Nat.log 2 (n + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega); omega
  have h14 := hle 14 (by decide); have h15 := hle 15 (by decide); have h17 := hle 17 (by decide); have h18 := hle 18 (by decide)
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  rcases t with t0 | t0
  · cases t0 <;> cases hVar
  · cases t0 with
    | spqrInitSend _ _ =>
        rcases x with ⟨k, r⟩; obtain ⟨hk, hr⟩ := hx; change 2 * (enc (14 : Nat) ++ enc k ++ enc r).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len k, encode_bytes_len r]; omega
    | spqrInitRecv _ _ =>
        rcases x with ⟨k, m⟩; obtain ⟨hk, hm⟩ := hx; change 2 * (enc (15 : Nat) ++ enc k ++ enc m).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len k, encode_bytes_len m]; omega
    | aeadEnc _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩; obtain ⟨hck, hmk, hiv, had, hpt⟩ := hx
        change 2 * (enc (17 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc pt).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv, encode_bytes_len ad, encode_bytes_len pt]; omega
    | aeadDec _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩; obtain ⟨hck, hmk, hiv, had, hct⟩ := hx
        change 2 * (enc (18 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc ct).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv, encode_bytes_len ad, encode_bytes_len ct]; omega
    | _ => cases hVar

set_option linter.style.haveILetI false in
private theorem auCk_shortAnsAt_to_auCkAns (w : ℕ) (hw : 0 < w) :
    letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote), (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
    ∀ g x y, AuCkShortDom g x → ShortAnsAt (wireSpec (kiPrJ w hw)) (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y → auCkAns w hw g x y :=
  letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote), (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
  fun g x y hDom hShort => auPTagCapG_of_shortAnsAt g x y hShort (auCkShortDom_budget_le_authAnsCap g x hDom)

private theorem canonPrimReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths cm)).queries (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  (queries_reSampC (I := pqAuthPrimIface) f (fun _ => 1) (fun _ => 0) (canonAuthPrimC tightWidths cm)).trans
    (canonAuthPrimC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) cm)

private theorem canonAuCkR_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCkR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw (clampIn1 (prfCk1KeyKindProgH S b)).init).trans ?_
  rw [queries_clampPhase1]; dsimp only [prfCk1KeyKindProgH]; rw [shadowInitC_queries]; exact prfCkKindInitC_queries_prim_le S b

private theorem canonAuCkR_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCkR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  refine (canonPrimReSamp_queries_unit w hw (prfCk1KeyKindProgH S b).finish).trans_le ?_
  have hle := queries_unit_le_cost one_le_pqAuthPrimIface_qCost (prfCk1KeyKindProgH S b).finish
  have hUnif : (prfCk1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have hTot := ckH_totalCost_le_RAM S b; dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : (prfCk1KeyKindProgH S b).finish.cost ≤ stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfCk1KeyKindProgH_splitCert S b).fix_le; have hs := (prfCk1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

private noncomputable def prfCkOnlineArmC (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (inner : Comp pqxdhOps pqPrimIface [.prod (.prod prfCkStTy arg) idealShadowTy] (.prod RSF idealShadowTy)) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy arg, CkSt, (authCodec S).Q] (.prod (authCodec S).R CkSt) :=
  shadowBind2C (liftAuthPrim1 inner (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)) (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

private theorem canonAuCkR_handle_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuCkR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 := by
  refine (canonPrimReSamp_queries_unit w hw (prfCk1KeyKindProgH S b).handle).trans_le ?_
  set F := AuthKindFuels.ofBudget S b; have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]; set M_on := min b.q_on b.q_total
  have hEqMin : min F.K_on S.N_dh = min M_on S.N_dh := by rw [hKon]
  have hLift1 : ∀ {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)),
      (liftAuthPrim1 c e).queries (fun _ => 1) (fun _ => 0) ≤ c.queries primW primWS := by
    intro a r c Γ e; have hm := mapComp_queries_le tlAuthPrim primW primWS (fun _ => 1) (fun g _ => by cases g <;> exact le_rfl) c
    unfold liftAuthPrim1; simp only [Comp.queries, Nat.zero_add]; erw [compRename_queries]; exact hm
  have hOnline : ∀ {arg : Ty pqSig} (inner : Comp pqxdhOps pqPrimIface [.prod (.prod prfCkStTy arg) idealShadowTy] (.prod RSF idealShadowTy))
      {Q : ℕ}, inner.queries primW primWS ≤ Q → (prfCkOnlineArmC S F inner).queries (fun _ => 1) (fun _ => 0) ≤ Q := by
    intro _ inner _ hq; unfold prfCkOnlineArmC; rw [shadowBind2C_queries]; simp only [Comp.queries, Nat.add_zero]
    rw [syncFixedShadowRespC_queries_zero, Nat.add_zero]; exact (hLift1 _ _).trans hq
  have hBase : ∀ {arg : Ty pqSig} (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF) {Γ : List (Ty pqAtomicSig)} {Q : ℕ},
      (step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
        (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).queries primW primWS ≤ Q →
      (ckBaseArmC S step (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) ≤ Q := by
    intro _ _ _ _ hq; unfold ckBaseArmC; simp only [Comp.queries, Nat.add_zero]; refine (hLift1 _ _).trans ?_; simp only [letV, queries_letC]; exact hq
  change (prfCkKindHandleC S F).queries (fun _ => 1) (fun _ => 0) ≤ _; unfold prfCkKindHandleC; dsimp only
  refine le_trans (dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
    (Q := 32 + 26 * min M_on S.N_dh) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
  · rw [shadowArmC_queries]; exact (hBase _ (initPrin1KeyFixedKB_queries_prim_le F _ _)).trans (by omega)
  · rw [shadowArmC_queries]; exact (hBase _ (Nat.zero_le 0)).trans (by omega)
  · rw [shadowArmC_queries]; exact (hBase _ (genSpkFixedKB_queries_prim_le F _ _)).trans (by omega)
  · rw [shadowArmC_queries]; exact (hBase _ (genOpkFixedKB_queries_prim_le F _ _)).trans (by omega)
  · refine hOnline _ ?_; simp only [letV, queries_letC]; exact (authCkSendKB_queries_prim_le S F.K_on F.K_ro true _ _ _ _ _).trans (by omega)
  · refine hOnline _ ?_; simp only [letV, queries_letC]; exact (authCkSendKB_queries_prim_le S F.K_on F.K_ro false _ _ _ _ _).trans (by omega)
  · refine hOnline _ ?_; simp only [letV, bindV, queries_letC, Comp.queries, Nat.add_zero]; exact (authCkRecvKB_queries_prim_le S F.K_on F.K_ro true _ _ _ _ _).trans (by omega)
  · refine hOnline _ ?_; simp only [letV, bindV, queries_letC, Comp.queries, Nat.add_zero]; exact (authCkRecvKB_queries_prim_le S F.K_on F.K_ro false _ _ _ _ _).trans (by omega)
  · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]; erw [roFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]; omega
  · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]; erw [roRootFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]; omega
  · rw [shadowArmC_queries]; simp only [Comp.queries]; omega
  · rw [shadowArmC_queries]; exact (hBase _ (registerFixedKB_queries_prim_le _ _)).trans (by omega)

private theorem dispatchAuthQ_ck_kind1_guarded (S : Setup) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (kiPrJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : CkSt.denote) (t : AuthQuery S) (ht : (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh))
    (hComp : Comp pqAtomicOps pqAuthPrimIface [CkSt, (authCodec S).Q] (.prod (authCodec S).R CkSt))
    (a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hDisp : hComp = dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0) (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (kiPrJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths hComp)) (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hDisp]; rcases ht with ⟨sec, rfl⟩ | ⟨rk, dh, rfl⟩
  · dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
    refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
    change (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
    rw [canonPrimReSamp_queries_unit w hw _]; erw [compRename_queries]; exact hzRo
  · dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
    refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
    change (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
    rw [canonPrimReSamp_queries_unit w hw _]; erw [compRename_queries]; exact hzRt

private theorem canonAuCkR_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (kiPrJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuCkR S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (kiPrJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuCkR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b; let s' : CkSt.denote := s
  let roArm : Comp pqAtomicOps pqAuthPrimIface [PB 192, CkSt, (authCodec S).Q] (.prod (authCodec S).R CkSt) :=
    shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))
  let rtArm : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CkSt, (authCodec S).Q] (.prod (authCodec S).R CkSt) :=
    shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))
  have hzRo : roArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [roArm]; rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    erw [roFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  have hzRt : rtArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [rtArm]; rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    erw [roRootFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  have ht : (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh) := by
    cases t with | roQuery sec => exact Or.inl ⟨sec, rfl⟩ | roRootQuery rk dh => exact Or.inr ⟨rk, dh, rfl⟩ | _ => cases hk
  exact dispatchAuthQ_ck_kind1_guarded S w hw A Q Q_cap s' t ht (prfCkKindHandleC S F) _ _ _ _
    (prfCkOnlineArmC (arg := sendQTy) S F _) (prfCkOnlineArmC (arg := sendQTy) S F _)
    (prfCkOnlineArmC (arg := recvQTy) S F _) (prfCkOnlineArmC (arg := recvQTy) S F _) roArm rtArm _ _ rfl hzRo hzRt
end ShortAnsAndPhaseQueries

/-! ## 2. Online Send/Recv `LegWP`, Ro/RoRoot Shadow Arms, & `ckHonestSt_step` -/
section OnlineArmsAndStep
set_option linter.unusedSimpArgs false

private noncomputable def ckSendInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod prfCkStTy sendQTy) idealShadowTy] (.prod RSF idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (.snd (v s))) fun idx =>
  letV (.fst (.snd (.snd (v s)))) fun chalP => letV (.snd (.snd (.snd (v s)))) fun fhst =>
  authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh

private noncomputable def ckRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod prfCkStTy recvQTy) idealShadowTy] (.prod RSF idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (.snd (v s))) fun idx =>
  letV (.fst (.snd (.snd (v s)))) fun chalP => letV (.snd (.snd (.snd (v s)))) fun fhst =>
  bindV (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r => .ret (.pair (v r) (v sh))

private theorem legWP_authCkSendKB {S : Setup} {K_on K_ro n : ℕ} {opk : Bool}
    {s0 : prfCkStTy.denote} {x0 : sendQTy.denote} {sh0 : idealShadowTy.denote} (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨ (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hm0 : x0.2.2.2.1.length ≤ n) (hm1 : x0.2.2.2.2.length ≤ n)
    (hChal : s0.2.2.1.1.length ≤ 32 ∧ s0.2.2.1.2.length ≤ 32) (hFhst : CkFhstInv s0.2.2.2) (hSh : CkShadowInv sh0) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (.snd (v s))) fun idx =>
       letV (.fst (.snd (.snd (v s)))) fun chalP => letV (.snd (.snd (.snd (v s)))) fun fhst =>
       authCkSendKB S K_on K_ro opk idx chalP fhst x sh)
      (.cons ((s0, x0), sh0) .nil) (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CkShadowInv rs.2) := by
  have hNone : RespFit q (aNone.eval .nil) ∧ CkFhstInv s0.2.2.2 ∧ CkShadowInv sh0 := ⟨trivial, hFhst, hSh⟩
  refine legWP_letas s0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    legWP_letas s0.2.1 rfl <| legWP_letas s0.2.2.1 rfl <| legWP_letas s0.2.2.2 rfl ?_
  unfold authCkSendKB
  refine legWP_letas (aNone.eval .nil, s0.2.2.2) rfl <| legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas s0.2.2.2.1 (by simp [Env.get]) <| legWP_letU fun _ =>
    legWP_letas s0.2.2.2.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas x0.2.2.1 (by simp [Expr.eval, Env.get]) <| legWP_letas x0.2.2.2.1 (by simp [Expr.eval, Env.get]) <|
    legWP_letas x0.2.2.2.2 (by simp [Expr.eval, Env.get]) <| legWP_letU fun _ => legWP_ite (fun _ => hNone) fun hneLen => ?_
  have hmEq : x0.2.2.2.1.length = x0.2.2.2.2.length := by simpa [Expr.eval, Env.get, beq_iff_eq] using hneLen
  refine legWP_ite (fun _ => hNone) fun _ => legWP_caseOptV (fun _ => hNone) fun uPair huf => ?_
  have huOK := hFhst.prin_ok uPair (List.mem_of_mem_take (List.mem_of_find?_eq_some huf))
  refine legWP_letas uPair.2 rfl <| legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_letE fun msgPlain hmp => ?_
  have hmpLen : msgPlain.length ≤ n := by rw [hmp]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; split_ifs <;> assumption
  have hmpEq : msgPlain.length = x0.2.2.2.1.length := by rw [hmp]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; split_ifs <;> omega
  refine legWP_bindV_triv _ rfl fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_sample fun ekASk _ => legWP_sample fun _ _ => legWP_sample fun ephASk _ => legWP_sample fun spqrCoins hSpqr =>
    legWP_bindV_triv _ rfl fun _ => legWP_query (.sigVerify 33) trivial fun _ _ =>
    legWP_query (.sigVerify 1569) trivial fun _ _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_query .kemEncaps trivial fun _ henc => legWP_caseOptV (fun _ => hNone) fun sc hsc0 => ?_
  have hsc := honest_kemEncaps henc hsc0
  refine legWP_letas sc.1 rfl <| legWP_letas sc.2 (by simp [Expr.eval, Env.get]) <|
    legWP_query .x25519Base trivial fun ekAPk hek => legWP_query .x25519Base trivial fun ephAPk heph => ?_
  have hek32 := (honest_x25519Base hek).le; have heph32 := (honest_x25519Base heph).le
  refine legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas (ekASk, (ekAPk, (sc.1, (sc.2, (ephASk, ephAPk))))) (by simp [Expr.eval, Env.get]) <|
    legWP_ite (fun _ => ?_) (fun _ => ?_)
  · refine legWP_sample fun drKey hdk => legWP_sample fun rk1 hrk1 => ?_
    have hdkB := drKey32_to_bytes32 hdk
    refine legWP_query (.spqrInitSend 32 _) ⟨hdk.2.2.le, hSpqr.le⟩ fun _ hsp =>
      legWP_caseOptV (fun _ => hNone) fun sp hsp0 => ?_
    have hpq := honest_spqrInitSend hsp hdk.2.2.le hSpqr.le hsp0
    refine legWP_letas sp.2.1 rfl <| legWP_letas sp.2.2 (by simp [Expr.eval, Env.get]) <| legWP_letU fun _ =>
      legWP_sampAtCkC (by simpa [Env.get] using hChal) fun pCK hpCK => ?_
    refine legWP_letas pCK.1 rfl <| legWP_letas pCK.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query (.deriveMsgKeys 32) trivial fun _ _ => legWP_letU fun _ =>
      legWP_query (.aeadEnc 8318 _ _) (by simpa [LegDomShort, Expr.eval, Env.get] using hmpLen) fun aeadCt hct => ?_
    have hctLe : aeadCt.length ≤ x0.2.2.2.1.length + 24 := by have hc0 := honest_aeadEnc hct; simpa [Expr.eval, Env.get, hmpEq] using hc0
    exact legWP_finishAuthHybridSendHC _ _ _ _ q (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (by simp only [Expr.eval, eval_asRoCache, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get]
          exact ⟨hq, hmEq, huOK.2.1, hek32, hsc.2.le, heph32, hpq, hctLe, hdkB, hrk1.le, hpCK.2, hFhst.ro_ok, hFhst.root_ok⟩)
      fun out h => ⟨h.1, h.2.1, h.2.2⟩
  · refine legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
      legWP_query .x25519 trivial fun _ _ => legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ => ?_
    refine legWP_hkdfRoC_bytes (by simpa [Env.get] using hFhst.ro_ok) fun drOut ⟨hdkB, hroC'⟩ => ?_
    refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query .x25519 trivial fun _ _ => ?_
    refine legWP_rootRoC_bytes (by simpa [Env.get] using hFhst.root_ok) fun rkOut ⟨hrk1, hrtC'⟩ => ?_
    refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp [Expr.eval, Env.get]) <|
      legWP_letas rkOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query .chainKdfSeed trivial fun _ _ => legWP_query .chainKdfNext trivial fun ck11 hck11 =>
      legWP_query (.spqrInitSend 32 _) ⟨hdkB.2.2, hSpqr.le⟩ fun _ hsp => legWP_caseOptV (fun _ => hNone) fun sp hsp0 => ?_
    have hpq := honest_spqrInitSend hsp hdkB.2.2 hSpqr.le hsp0
    refine legWP_letas sp.2.1 rfl <| legWP_letas sp.2.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query (.deriveMsgKeys 32) trivial fun _ _ => legWP_letU fun _ =>
      legWP_query (.aeadEnc 8318 _ _) (by simpa [LegDomShort, Expr.eval, Env.get] using hmpLen) fun aeadCt hct => ?_
    have hctLe : aeadCt.length ≤ x0.2.2.2.1.length + 24 := by have hc0 := honest_aeadEnc hct; simpa [Expr.eval, Env.get, hmpEq] using hc0
    exact legWP_finishAuthHybridSendHC _ _ _ _ q (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
          exact ⟨hq, hmEq, huOK.2.1, hek32, hsc.2.le, heph32, hpq, hctLe, hdkB, hrk1, (honest_chainKdfNext hck11).le, hroC', hrtC'⟩)
      fun out h => ⟨h.1, h.2.1, h.2.2⟩

private theorem legWP_authCkRecvKB {S : Setup} {K_on K_ro n : ℕ} {opk : Bool}
    {s0 : prfCkStTy.denote} {x0 : recvQTy.denote} {sh0 : idealShadowTy.denote}
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hPqr : msg0.pqRatchetMsg.length ≤ n) (hCt : msg0.aeadCt.length ≤ n)
    (hChal : s0.2.2.1.1.length ≤ 32 ∧ s0.2.2.1.2.length ≤ 32) (hFhst : CkFhstInv s0.2.2.2) (hSh : CkShadowInv sh0) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (.snd (v s))) fun idx =>
       letV (.fst (.snd (.snd (v s)))) fun chalP => letV (.snd (.snd (.snd (v s)))) fun fhst =>
       bindV (authCkRecvKB S K_on K_ro opk idx chalP fhst x sh) fun r => .ret (.pair (v r) (v sh)))
      (.cons ((s0, x0), sh0) .nil) (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CkShadowInv rs.2) := by
  refine legWP_letas s0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    legWP_letas s0.2.1 rfl <| legWP_letas s0.2.2.1 rfl <| legWP_letas s0.2.2.2 rfl <|
    LegWP.mono (authCkRecvKB S K_on K_ro opk _ _ _ _ _)
      (P := fun rsf => RespFit q rsf.1 ∧ CkFhstInv rsf.2) (fun r hr => ⟨hr.1, hr.2, hSh⟩) ?_
  unfold authCkRecvKB
  refine legWP_letas s0.2.2.2.1 rfl <| legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas (preKeyMsgV msg0) (by simpa [Expr.eval, Env.get] using hMsg) <| legWP_letU fun _ =>
    legWP_prepareAuthHybridRecvHC opk _ _ _ _ msg0 (by simpa [Env.get] using hMsg)
      (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (legWP_caseOptV (fun _ => ⟨trivial, hFhst⟩) fun _ h => by cases h) ?_
  rintro prep0 ⟨hkem, hBase, hMatched, hTag⟩
  refine legWP_caseOptV (fun h => by cases h) fun prep hprep => ?_; cases Option.some.inj hprep
  refine legWP_letas prep0.2.2.2.2.2.2.2.2.1.1 rfl <| legWP_letas prep0.2.2.2.2.2.2.2.2.2 rfl <|
    legWP_letU fun _ => legWP_ite (fun _ => ?_) (fun _ => ?_)
  · refine legWP_caseOptV (fun _ => ?_) (fun s hm => ?_)
    · refine legWP_sample fun drKey hdk => legWP_sample fun rk1 hrk1 => ?_
      have hdkB := drKey32_to_bytes32 hdk
      refine legWP_query (.spqrInitRecv 32 _) ⟨hdk.2.2.le, by simpa [LegDomShort, Expr.eval, Env.get, preKeyMsgV] using hPqr⟩
        fun _ _ => legWP_caseOptV
          (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag) (fun _ _ _ _ _ _ h => by cases h) fun out h => ⟨h.1, h.2⟩)
          fun _ _ => legWP_letU fun _ => ?_
      refine legWP_sampAtCkC (by simpa [Env.get] using hChal) fun pCK hpCK => ?_
      exact legWP_finishAuthRecvCkC _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hCt hkem
        (by simpa [Expr.eval, Env.get] using hdkB) (by simpa [Expr.eval, Env.get] using hrk1.le)
        (by simpa [Env.get] using hpCK.2) (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag) fun out h => ⟨h.1, h.2⟩
    · simp only [parMatchedSess?, eval_v_step, eval_v_refl, Env.get] at hm; have hsOK := hMatched s hm
      refine legWP_ite (fun _ => ?_) (fun _ => ?_)
      · refine legWP_query (.spqrInitRecv 32 _) ⟨hsOK.1.2.2, by simpa [LegDomShort, Expr.eval, Env.get, preKeyMsgV] using hPqr⟩
          fun _ _ => legWP_caseOptV
            (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag) (fun _ _ _ _ _ _ h => by cases h) fun out h => ⟨h.1, h.2⟩)
            fun _ _ => legWP_finishAuthRecvCkC _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hCt hkem
              (by simpa [eval_iasDrKey, Env.get] using hsOK.1) (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
              (by simpa [Expr.eval, eval_iasCk1_1, Env.get] using hsOK.2.2) (by simpa [Env.get] using hBase)
              (by simpa [Env.get] using hTag) fun out h => ⟨h.1, h.2⟩
      · refine legWP_sample fun rk1 hrk1 => legWP_query (.spqrInitRecv 32 _)
          ⟨hsOK.1.2.2, by simpa [LegDomShort, Expr.eval, Env.get, preKeyMsgV] using hPqr⟩
          fun _ _ => legWP_caseOptV
            (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag) (fun _ _ _ _ _ _ h => by cases h) fun out h => ⟨h.1, h.2⟩)
            fun _ _ => legWP_letU fun _ => ?_
        refine legWP_sampAtCkC (by simpa [Env.get] using hChal) fun pCK hpCK => ?_
        exact legWP_finishAuthRecvCkC _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hCt hkem
          (by simpa [eval_iasDrKey, Env.get] using hsOK.1) (by simpa [Expr.eval, Env.get] using hrk1.le)
          (by simpa [Env.get] using hpCK.2) (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag) fun out h => ⟨h.1, h.2⟩
  · refine legWP_hkdfRoC_bytes (by simpa [Env.get] using hBase.ro_ok) fun drOut ⟨hdkB, hroC'⟩ => ?_
    refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rkOut ⟨hrk1, hrtC'⟩ => ?_
    refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp [Expr.eval, Env.get]) <|
      legWP_letas rkOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query .chainKdfSeed trivial fun _ _ => legWP_query .chainKdfNext trivial fun ck11 hck11 =>
      legWP_query (.spqrInitRecv 32 _) ⟨hdkB.2.2, by simpa [LegDomShort, Expr.eval, Env.get, preKeyMsgV] using hPqr⟩
        fun _ _ => legWP_caseOptV
          (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag) (fun _ _ _ _ _ _ h => by simp [Expr.eval] at h) fun out h => ⟨h.1, h.2⟩)
          fun _ _ => legWP_query (.deriveMsgKeys 32) trivial fun _ _ => legWP_letU fun _ =>
            legWP_query (.aeadDec 8318 _ _) (by simpa [LegDomShort, Expr.eval, Env.get, preKeyMsgV] using hCt)
              fun pt? hdec => legWP_letE fun resV hresV => ?_
    refine legWP_recvFinishTagRunC _ _ _ q (by simpa [Env.get] using hTag)
      (fun dk' rk' ck' pt' ro' rt' hsome => ?_) fun out hout => ⟨hout.1, hout.2⟩
    simp only [eval_v_refl, Env.get] at hsome; rw [hresV] at hsome
    cases pt? with
    | none => simp [eCaseOpt, Expr.eval] at hsome
    | some pt =>
        have hpt : pt.length ≤ msg0.aeadCt.length := by have h0 := honest_aeadDec hdec rfl; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
        simp only [eCaseOpt, Expr.eval, eval_v_step, eval_v_refl, Env.get] at hsome; cases hsome
        refine ⟨?_, hroC', hrtC'⟩; dsimp only [RespFit, aRecvUnfresh, authRdec, RespFitR, Expr.eval, Env.get]
        rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;>
          exact ⟨hkem, hdkB.1, hdkB.2.1, hdkB.2.2, hrk1, (honest_chainKdfNext hck11).le, hpt⟩

private def GsuppOK {ι : Type} {T : _root_.OracleSpec ι} (I : Iface pqAtomicSig T) (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp I A (wireEval c ρ), P y
private theorem GsuppOK.run {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : GsuppOK I A c ρ P) {y : t.denote} (hy : y ∈ gsupp I A (wireEval c ρ)) : P y := h y hy
private theorem GsuppOK.ret {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : GsuppOK I A (.ret e) ρ P := fun _ hy => (mem_gsupp_pure hy).symm ▸ h
private theorem GsuppOK.bind {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : GsuppOK I A c ρ R) (hk : ∀ x, R x → GsuppOK I A k (.cons x ρ) P) : GsuppOK I A (.bind c k) ρ P :=
  fun y hy => let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; hk x (hc x hx) y hyk
private theorem GsuppOK.letC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (hk : GsuppOK I A k (.cons (e.eval ρ) ρ) P) : GsuppOK I A (.bind (.ret e) k) ρ P :=
  GsuppOK.bind (GsuppOK.ret rfl) (fun _ hx => hx.symm ▸ hk)
private theorem GsuppOK.ite {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    {ρ : Env Γ} {P : t.denote → Prop} (ht : b.eval ρ = true → GsuppOK I A c ρ P)
    (hf : b.eval ρ = false → GsuppOK I A d ρ P) : GsuppOK I A (.ite b c d) ρ P := fun y hy => by
  cases hb : b.eval ρ <;> [exact hf hb y (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hy);
    exact ht hb y (by simpa only [wireEval, hb, ↓reduceIte] using hy)]
private theorem GsuppOK.shadowArmC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ} {R : (Ty.prod r σR).denote → Prop} {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (harm : GsuppOK I A arm (.cons xv (.cons p.1 ρ)) R) (hP : ∀ out, R out → P (out.1, (out.2, p.2))) :
    GsuppOK I A (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowArmC (P := fun x y z => P (x, (y, z))) A (fun out hout => hP out (harm out hout))
private theorem GsuppOK.shadowBind2C {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)} {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)} {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop} {R₁ : (Ty.prod t sh).denote → r₁.denote → Prop}
    {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : GsuppOK I A pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost1 : ∀ out, R₀ out → GsuppOK I A post1 (.cons out.1 (.cons xv (.cons p.1 ρ))) (R₁ out))
    (hpost2 : ∀ out, R₀ out → ∀ rv, R₁ out rv → GsuppOK I A post2 (.cons rv (.cons xv (.cons p.1 ρ))) (fun res => P (res.1, (res.2, out.2)))) :
    GsuppOK I A (shadowBind2C pre post1 post2) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowBind2C (P := fun x y z => P (x, (y, z))) A (fun out hout rv hrv res hres =>
    hpost2 out (hpre out hout) rv (hpost1 out (hpre out hout) rv hrv) res hres)
private theorem GsuppOK.liftAuthPrim1 {n : ℕ} {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {P : r.denote → Prop}
    (h : LegWP (pullAns HonestPrimAns) (LegDomShort n n n) c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns (liftAuthPrim1 c e) ρ (fun y => P (projVal r y)) := by
  have hs := (legWP_sound HonestPrimAns n n n c (.cons (projVal a (e.eval ρ)) .nil) h).2
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by simp only [embedEnv, embedVal_projVal]
  rw [hEnv] at hs; exact fun y hy => hs y (mem_gsupp_liftAuthPrim1 HonestPrimAns c e ρ hy)

private theorem eval_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]; rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun {_} wv => match wv with | .zero => rfl | .succ w => nomatch w),
    ← show embedEnv (.cons (projVal a (argE.eval ρ)) .nil) = .cons (argE.eval ρ) .nil from
      congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)), mapExpr_eval]
private theorem eval_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a)) (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ = embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]; rw [exprRename_eval arg0 Var.succ ρ _ (fun {_} _ => rfl),
    exprRename_eval (mapExpr e) _ (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) _
      (fun {_} wv => match wv with | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => nomatch w),
    ← show embedEnv (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil)) =
        .cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil) from
      congrArg₂ Env.cons (embedVal_projVal a _) (congrArg (Env.cons · .nil) (embedVal_projVal b _)), mapExpr_eval]

private theorem embedVal_roList (l : (Ty.list (.prod (B 192) drKeyTy)).denote) : embedVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_roList (l : (embedTy (.list (.prod (B 192) drKeyTy))).denote) : projVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem embedVal_rtList (l : (Ty.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))).denote) : embedVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_rtList (l : (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))).denote) : projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem eval_fixedRoCacheE {Γ : List (Ty pqAtomicSig)} (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = roListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRoCacheE; rw [eval_liftExpr1]; exact embedVal_roList _
private theorem eval_fixedRootRoCacheE {Γ : List (Ty pqAtomicSig)} (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = rootListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRootRoCacheE; rw [eval_liftExpr1]; exact embedVal_rtList _
private theorem ckFhstInv_fhstSetBase {Γ : List (Ty pqSig)} (fhst : Expr pqxdhOps Γ authHybridStateFixedTy) (base' : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) (hb : CkBaseInv (base'.eval ρ)) : CkFhstInv ((fhstSetBase fhst base').eval ρ) := hb

private theorem ckFhstInv_fixedSetRo {Γ : List (Ty pqAtomicSig)} (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (roE : Expr pqAtomicOps Γ (embedTy (.list (.prod (B 192) drKeyTy)))) (ρ : Env Γ)
    (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ))) (hRo : ∀ kv ∈ roE.eval ρ, DrKeyBytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRoCacheE fhstE roE).eval ρ)) := by
  unfold fixedSetRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_roList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.prin_ok)
    (by simpa [eval_asSpkBundles, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [eval_asOpkEntries, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.opk_ok)
    (by simpa [Expr.eval, Env.get] using hRo) (by simpa [eval_asRootRoCache, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.root_ok))
private theorem ckFhstInv_fixedSetRootRo {Γ : List (Ty pqAtomicSig)} (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (rtE : Expr pqAtomicOps Γ (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))))) (ρ : Env Γ)
    (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ))) (hRt : ∀ kv ∈ rtE.eval ρ, Pair32Bytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE fhstE rtE).eval ρ)) := by
  unfold fixedSetRootRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_rtList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.prin_ok)
    (by simpa [eval_asSpkBundles, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [eval_asOpkEntries, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.opk_ok)
    (by simpa [eval_asRoCache, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.ro_ok) (by simpa [Expr.eval, Env.get] using hRt))

private theorem GsuppOK.syncRoBoth (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2) (hRt : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2) :
    GsuppOK pqAuthPrimIface HonestPrimAns (syncRoBothC cap roListE rootListE roBothE) ρ
      (fun both' => ∃ L m hBnd, RoBothAvlInv L m hBnd both') :=
  fun _ hboth' => syncRoBothC_preserves_ex _ _ _ ρ hAvl hRo hRt hboth'

private theorem GsuppOK.roStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {rtT : roRootAvlTy.denote} (rtTbl : RoRootAvlInv L m hBnd rtT) (ht : RoAvlInv L m hBnd (tblE.eval ρ)) (hSec : (secE.eval ρ).length ≤ L) :
    GsuppOK aiAuthPrim.toIface HonestPrimAns (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ
      (fun out => DrKeyBytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (out.2.2, rtT)) ∧
        ∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) :=
  fun _ hout => let ⟨h1, h2, h3⟩ := roShadowStepC_preserves aiAuthPrim HonestPrimAns cap roListE tblE secE ρ rfl ht hSec hout
    ⟨h1, ⟨L, m + 1, _, h2, rtTbl.mono le_rfl (Nat.le_succ m) (by omega)⟩, h3⟩
private theorem GsuppOK.roRootStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    {roT : roAvlTy.denote} (roTbl : RoAvlInv L m hBnd roT) (ht : RoRootAvlInv L m hBnd (tblE.eval ρ)) (hInp : (inpE.eval ρ).1.length ≤ L ∧ (inpE.eval ρ).2.length ≤ L) :
    GsuppOK aiAuthPrim.toIface HonestPrimAns (roRootShadowStepC aiAuthPrim cap rootListE tblE inpE) ρ
      (fun out => Pair32Bytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (roT, out.2.2)) ∧
        ∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) :=
  fun _ hout => let ⟨h1, h2, h3⟩ := roRootShadowStepC_preserves aiAuthPrim HonestPrimAns cap rootListE tblE inpE ρ rfl ht hInp hout
    ⟨h1, ⟨L, m + 1, _, roTbl.mono le_rfl (Nat.le_succ m) (by omega), h2⟩, h3⟩

private noncomputable def dispEvalAux {S : Setup} {σ out : Ty pqAtomicSig}
    (q : (authCodec S).Q.denote) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [σ, (authCodec S).Q]) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [σ, (authCodec S).Q]) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [σ, (authCodec S).Q]) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [σ, (authCodec S).Q]) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [σ, (authCodec S).Q]) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [σ, (authCodec S).Q]) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [σ, (authCodec S).Q]) out) :
    OracleComp (unifSpec + wireSpec pqAuthPrimIface) out.denote :=
  match q with
  | .inl x => wireEval a0 (.cons x ρ) | .inr (.inl x) => wireEval a1 (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval a2 (.cons x ρ) | .inr (.inr (.inr (.inl x))) => wireEval a3 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval a4 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval a5 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval a6 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval a7 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval a8 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval a9 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval a10 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval a11 (.cons x ρ)

private theorem wireEval_dispAux {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (q : (authCodec S).Q.denote) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    wireEval (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons q .nil)) =
    dispEvalAux q (.cons s (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  dsimp only [dispatchAuthQ, dispEvalAux, wireEval, Expr.eval, Env.get]
  rcases q with x | x | x | x | x | x | x | x | x | x | x | x; · rfl
  all_goals dsimp only [wireEval, Expr.eval, Env.get, Expr.v0]; exact wireEval_rename _ _ (.cons x (.cons s (.cons _ .nil))) _ (fun {_} wv => by cases wv <;> rfl)

private theorem dispEvalAux_qenc {S : Setup} {σ out : Ty pqAtomicSig}
    (t : AuthQuery S) (ρ : Env [σ, (authCodec S).Q]) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    dispEvalAux (out := out) ((authCodec S).qenc t) ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
    match t with
    | .initPrin u => wireEval a0 (.cons u.val ρ) | .corruptIK u => wireEval a1 (.cons u.val ρ)
    | .genSPK u j => wireEval a2 (.cons (u.val, j.val) ρ) | .genOPK u j o => wireEval a3 (.cons (u.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 => wireEval a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .sendNoOPK u i bu m0 m1 => wireEval a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .recvOPK u j o msg => wireEval a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
    | .recvNoOPK u j l msg => wireEval a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
    | .roQuery sec => wireEval a8 (.cons sec ρ) | .roRootQuery rk dh => wireEval a9 (.cons (rk, dh) ρ)
    | .revealDhSecrets => wireEval a10 (.cons () ρ) | .registerKey sk => wireEval a11 (.cons sk ρ) := by
  rw [authQenc_eq t]; cases t <;> rfl

private theorem GsuppOK.dispAuthQ {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (t : AuthQuery S) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) {P : out.denote → Prop}
    (h0 : ∀ u, t = .initPrin u → GsuppOK pqAuthPrimIface HonestPrimAns a0 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h1 : ∀ u, t = .corruptIK u → GsuppOK pqAuthPrimIface HonestPrimAns a1 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h2 : ∀ u j, t = .genSPK u j → GsuppOK pqAuthPrimIface HonestPrimAns a2 (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h3 : ∀ u j o, t = .genOPK u j o → GsuppOK pqAuthPrimIface HonestPrimAns a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → GsuppOK pqAuthPrimIface HonestPrimAns a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → GsuppOK pqAuthPrimIface HonestPrimAns a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h6 : ∀ u j o msg, t = .recvOPK u j o msg → GsuppOK pqAuthPrimIface HonestPrimAns a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h7 : ∀ u j l msg, t = .recvNoOPK u j l msg → GsuppOK pqAuthPrimIface HonestPrimAns a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h8 : ∀ sec, t = .roQuery sec → GsuppOK pqAuthPrimIface HonestPrimAns a8 (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h9 : ∀ rk dh, t = .roRootQuery rk dh → GsuppOK pqAuthPrimIface HonestPrimAns a9 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h10 : t = .revealDhSecrets → GsuppOK pqAuthPrimIface HonestPrimAns a10 (.cons () (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h11 : ∀ sk, t = .registerKey sk → GsuppOK pqAuthPrimIface HonestPrimAns a11 (.cons sk (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
        a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  intro y hy; rw [wireEval_dispAux, dispEvalAux_qenc] at hy; cases t with
  | initPrin u => exact h0 u rfl y hy | corruptIK u => exact h1 u rfl y hy
  | genSPK u j => exact h2 u j rfl y hy | genOPK u j o => exact h3 u j o rfl y hy
  | sendOPK u i bu m0 m1 => exact h4 u i bu m0 m1 rfl y hy | sendNoOPK u i bu m0 m1 => exact h5 u i bu m0 m1 rfl y hy
  | recvOPK u j o msg => exact h6 u j o msg rfl y hy | recvNoOPK u j l msg => exact h7 u j l msg rfl y hy
  | roQuery sec => exact h8 sec rfl y hy | roRootQuery rk dh => exact h9 rk dh rfl y hy
  | revealDhSecrets => exact h10 rfl y hy | registerKey sk => exact h11 sk rfl y hy

attribute [local irreducible] GsuppOK

private theorem GsuppOK.syncFixed (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authFixedAtomicTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListV (projVal authHybridStateFixedTy (rsfE.eval ρ).2).1.1, DrKeyBytes32 kv.2)
    (hRt : ∀ kv ∈ rootListV (projVal authHybridStateFixedTy (rsfE.eval ρ).2).1.1, Pair32Bytes32 kv.2) :
    GsuppOK pqAuthPrimIface HonestPrimAns (syncFixedShadowRespC cap rsfE roBothE) ρ
      (fun rv => rv.1 = (rsfE.eval ρ).1 ∧ rv.2.1 = (rsfE.eval ρ).2 ∧ ∃ L m hBnd, RoBothAvlInv L m hBnd rv.2.2) := by
  unfold syncFixedShadowRespC; apply GsuppOK.letC
  refine GsuppOK.bind (GsuppOK.syncRoBoth cap _ _ _ _ hAvl ?_ ?_) (fun _ hboth' => GsuppOK.ret ⟨rfl, rfl, hboth'⟩)
  · rw [eval_fixedRoCacheE]; exact hRo
  · rw [eval_fixedRootRoCacheE]; exact hRt

private theorem ckHonestSt_ckRebuildE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy prfCkStTy)) (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (ρ : Env Γ) (sh : shA.denote)
    (hLen : (sE.eval ρ).2.2.1.1.length ≤ 32 ∧ (sE.eval ρ).2.2.1.2.length ≤ 32)
    (hFhst : CkFhstInv (projVal authHybridStateFixedTy (fsE.eval ρ).1)) (hSh : CkShadowInv (projVal idealShadowTy sh))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (fsE.eval ρ).2) : CkHonestSt ((ckRebuildE sE fsE).eval ρ, sh) := ⟨hLen, hFhst, hSh, hAvl⟩

private theorem ckBaseArm_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (s : CkSt.denote) (ρ : Env Γ) (hSt : CkHonestSt s)
    (hWP : LegWP (pullAns HonestPrimAns) (LegDomShort n n n) (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
      (.cons (projVal authHybridStateFixedTy s.1.1.2.2.2, projVal arg xv) .nil) (fun rsf => RespFit t rsf.1 ∧ CkFhstInv rsf.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (ckBaseArmC S step)) (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ CkHonestSt (out.2, s.2)) ?_ (fun _ h => h)
  unfold ckBaseArmC; refine GsuppOK.bind (GsuppOK.liftAuthPrim1 _ _ _ (by
    have hEq : projVal (.prod authHybridStateFixedTy arg) (s.1.1.2.2.2, xv) = (projVal authHybridStateFixedTy s.1.1.2.2.2, projVal arg xv) := rfl
    exact hEq ▸ hWP)) (fun rsf hrsf => ?_)
  rw [projVal_rsf] at hrsf
  exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht rsf.1 hrsf.1,
    ckHonestSt_ckRebuildE (.fst .v2) (.pair (.snd .v0) (.snd .v2)) _ s.2 hSt.1 hrsf.2 hSt.2.2.1 hSt.2.2.2⟩

private theorem ckOnlineArm_honest {S : Setup} {b : QueryBudget} {arg : Ty pqSig}
    (inner : Comp pqxdhOps pqPrimIface [.prod (.prod prfCkStTy arg) idealShadowTy] (.prod RSF idealShadowTy))
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (s : CkSt.denote) (ρ : Env Γ) (hSt : CkHonestSt s)
    (hWP : LegWP (pullAns HonestPrimAns) (LegDomShort n n n) inner
      (.cons ((projVal prfCkStTy s.1.1, projVal arg xv), projVal idealShadowTy s.2) .nil)
      (fun rs => RespFit t rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CkShadowInv rs.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (shadowBind2C (liftAuthPrim1 inner (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CkHonestSt vr.2) := by
  refine GsuppOK.shadowBind2C
    (R₁ := fun (out : (Ty.prod (embedTy RSF) shA).denote) (rv : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      rv.1 = out.1.1 ∧ rv.2.1 = out.1.2 ∧ ∃ L m hBnd, RoBothAvlInv L m hBnd rv.2.2)
    (GsuppOK.liftAuthPrim1 _ _ _ hWP) (fun out hout => ?_) (fun out hout rv hrv => ?_)
  · rw [projVal_rsf_sh] at hout; exact GsuppOK.syncFixed _ _ _ _ hSt.2.2.2 hout.2.1.ro_ok hout.2.1.root_ok
  · rw [projVal_rsf_sh] at hout; obtain ⟨hrv1, hrv2, hAvl'⟩ := hrv
    exact GsuppOK.ret ⟨hrv1.symm ▸ encode_rdec_le_of_respFit hn t ht out.1.1 hout.1,
      ckHonestSt_ckRebuildE (.fst .v2) (.snd .v0) _ out.2 hSt.1 (hrv2.symm ▸ hout.2.1) hout.2.2 hAvl'⟩

private theorem ckRoArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (sec : Bytes) (ht : ((authGame S).encQ (.roQuery sec)).length ≤ n) {Γ : List (Ty pqAtomicSig)} (s : CkSt.denote) (ρ : Env Γ) (hSt : CkHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) (.cons sec (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) vr.1)).length ≤ n ∧ CkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ CkHonestSt (out.2, s.2)) ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roQuery sec) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, ckHonestSt_ckRebuildE (.fst .v2) (.snd .v0) _ s.2 hSt.1 hr0.2.1 hSt.2.2.1 hr0.2.2⟩)
  unfold roFixedShadowArmC; apply GsuppOK.letC; refine GsuppOK.ite (fun _ => ?_) (fun _ => ?_)
  · exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ trivial, hSt.2.1, hSt.2.2.2⟩
  · obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2.2
    refine GsuppOK.bind (GsuppOK.roStep F.K_cap (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0) _
      (hAvl.2.mono (Nat.le_max_left L sec.length) le_rfl le_rfl) (hAvl.1.mono (Nat.le_max_left L sec.length) le_rfl le_rfl)
      (Nat.le_max_right L sec.length)) (fun stepOut ⟨hdk, hAvl', hList⟩ => ?_)
    have hRo' : ∀ kv ∈ stepOut.2.1, DrKeyBytes32 kv.2 := fun kv hkv => by
      rcases hList kv hkv with hmem | ⟨_, hd⟩ <;> [exact hSt.2.1.ro_ok kv (by rwa [eval_fixedRoCacheE] at hmem); exact hd]
    refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ ?_, ckFhstInv_fixedSetRo _ _ _ hSt.2.1 hRo', hAvl'⟩
    unfold aDrKeyAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hdk

private theorem ckRoRootArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (rk dh : Bytes) (ht : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n) {Γ : List (Ty pqAtomicSig)} (s : CkSt.denote) (ρ : Env Γ) (hSt : CkHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) (.cons (rk, dh) (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) vr.1)).length ≤ n ∧ CkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ CkHonestSt (out.2, s.2)) ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, ckHonestSt_ckRebuildE (.fst .v2) (.snd .v0) _ s.2 hSt.1 hr0.2.1 hSt.2.2.1 hr0.2.2⟩)
  unfold roRootFixedShadowArmC; apply GsuppOK.letC; refine GsuppOK.ite (fun _ => ?_) (fun _ => ?_)
  · exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ trivial, hSt.2.1, hSt.2.2.2⟩
  · obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2.2
    refine GsuppOK.bind (GsuppOK.roRootStep F.K_cap (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0) _
      (hAvl.1.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
      (hAvl.2.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      (fun stepOut ⟨hkp, hAvl', hList⟩ => ?_)
    have hRt' : ∀ kv ∈ stepOut.2.1, Pair32Bytes32 kv.2 := fun kv hkv => by
      rcases hList kv hkv with hmem | ⟨_, hd⟩ <;> [exact hSt.2.1.root_ok kv (by rwa [eval_fixedRootRoCacheE] at hmem); exact hd]
    refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ ?_, ckFhstInv_fixedSetRootRo _ _ _ hSt.2.1 hRt', hAvl'⟩
    unfold aRootKdfAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hkp

private theorem legWP_initPrinKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' => initPrin1KeyFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.initPrin u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_; unfold initPrin1KeyFixedKB initPrin1KeyFixedB
  refine legWP_letas fhst.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_sample fun s0 hs0 => legWP_query .x25519Base trivial fun _ hik => ?_
  have hik32 := (honest_x25519Base hik).le
  refine ⟨⟨hik32, hik32⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e he => ?_) (by simpa [Env.get] using hF.spk_ok) (by simpa [Env.get] using hF.opk_ok)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hs0.le, hik32, hs0.le, hik32⟩; exact hF.prin_ok e hm]

private theorem legWP_corruptKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' => corruptFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.corruptIK u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_; unfold corruptFixedKB corruptFixedB
  refine legWP_letas fhst.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun e hf => ?_
  have heOK := hF.prin_ok e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine ⟨⟨heOK.1, heOK.2.2.1⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e' he' => ?_) (by simpa [Env.get] using hF.spk_ok) (by simpa [Env.get] using hF.opk_ok)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [eMap, Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he'
  obtain ⟨e0, he0, rfl⟩ := he'; have h0 := hF.prin_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0

private theorem legWP_genSpkKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genSpkFixedKB F f x)
      (.cons (fhst, (u.val, j.val)) .nil) (fun rsf => RespFit (.genSPK u j) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, j.val) rfl ?_; unfold genSpkFixedKB genSpkFixedB
  refine legWP_letas fhst.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun uE hf => ?_
  have huOK := hF.prin_ok uE (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine legWP_sample fun _ hspkSk => legWP_query .x25519Base trivial fun _ hspkPk =>
    legWP_sample fun _ _ => legWP_query (.sigSign 33) trivial fun _ hsig1 =>
    legWP_sample fun _ _ => legWP_query .kemKeyGen trivial fun _ hkp =>
    legWP_sample fun _ _ => legWP_query (.sigSign 1569) trivial fun _ hsig2 => ?_
  have hp1 := (honest_x25519Base hspkPk).le; have hs1 := (honest_sigSign hsig1).le
  have hkp' := honest_kemKeyGen hkp; have hs2 := (honest_sigSign hsig2).le
  refine ⟨⟨huOK.2.1, hp1, hs1, fun _ hp => by simp [Expr.eval, Option.map] at hp, hkp'.1.le, hs2⟩,
    ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [Env.get] using hF.prin_ok) (fun e he => ?_) (by simpa [Env.get] using hF.opk_ok)
      (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asSpkBundles, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hspkSk.le, hp1, hs1, hkp'.2.le, hkp'.1.le, hs2⟩; exact hF.spk_ok e hm]

private theorem legWP_genOpkKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genOpkFixedKB F f x)
      (.cons (fhst, (u.val, (j.val, o.val))) .nil) (fun rsf => RespFit (.genOPK u j o) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, (j.val, o.val)) rfl ?_; unfold genOpkFixedKB genOpkFixedB
  refine legWP_letas fhst.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_sample fun _ hsk => legWP_query .x25519Base trivial fun _ hpk => ?_
  have hpk32 := (honest_x25519Base hpk).le
  refine ⟨hpk32, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Env.get] using hF.prin_ok) (by simpa [Env.get] using hF.spk_ok) (fun e he => ?_)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hsk.le, hpk32⟩; exact hF.opk_ok e hm]

private theorem legWP_registerKB {S : Setup} {n : ℕ}
    (sk : Bytes) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun sk' => registerFixedKB f sk')
      (.cons (fhst, sk) .nil) (fun rsf => RespFit (S := S) (.registerKey sk) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas sk rfl ?_; unfold registerFixedKB registerFixedB
  refine legWP_letas fhst.1.1 (by simp [Env.get]) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_query .x25519Base trivial fun _ hpk => legWP_query .pow8 trivial fun _ _ =>
      ⟨(honest_x25519Base hpk).le, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa [Env.get] using hF.prin_ok) (by simpa [Env.get] using hF.spk_ok)
        (by simpa [Env.get] using hF.opk_ok) (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩

private theorem ckKindHandle_honest_ok {S : Setup} {b : QueryBudget} {n : ℕ}
    (hn : authWireMin ≤ n) (s : CkSt.denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) (hSt : CkHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (prfCkKindHandleC S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CkHonestSt vr.2) := by
  have hShort := authQ_send_recv_short t ht; set F := AuthKindFuels.ofBudget S b; unfold prfCkKindHandleC; dsimp only
  refine GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl; exact ckBaseArm_honest (arg := .nat) (fun fhst u' => initPrin1KeyFixedKB F fhst u') hn (.initPrin u) ht u.val s _ hSt (legWP_initPrinKB u _ hSt.2.1)
  · rintro u rfl; exact ckBaseArm_honest (arg := .nat) (fun fhst u' => corruptFixedKB F fhst u') hn (.corruptIK u) ht u.val s _ hSt (legWP_corruptKB u _ hSt.2.1)
  · rintro u j rfl; exact ckBaseArm_honest (arg := .prod .nat .nat) (fun fhst x => genSpkFixedKB F fhst x) hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_genSpkKB u j _ hSt.2.1)
  · rintro u j o rfl; exact ckBaseArm_honest (arg := .prod .nat (.prod .nat .nat)) (fun fhst x => genOpkFixedKB F fhst x) hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_genOpkKB u j o _ hSt.2.1)
  · rintro u i bu m0 m1 rfl; have ⟨hm0, hm1⟩ := hShort.1 u i bu m0 m1 rfl
    exact ckOnlineArm_honest (b := b) (arg := sendQTy) (ckSendInner S F true) hn (.sendOPK u i bu m0 m1) ht
      (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) s _ hSt
      (by rw [projVal_embedVal]; exact legWP_authCkSendKB (.sendOPK u i bu m0 m1) (Or.inl ⟨u, i, bu, rfl⟩) (hm0.trans (Nat.div_le_self n 9)) (hm1.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1 hSt.2.2.1)
  · rintro u i bu m0 m1 rfl; have ⟨hm0, hm1⟩ := hShort.2.1 u i bu m0 m1 rfl
    exact ckOnlineArm_honest (b := b) (arg := sendQTy) (ckSendInner S F false) hn (.sendNoOPK u i bu m0 m1) ht
      (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) s _ hSt
      (by rw [projVal_embedVal]; exact legWP_authCkSendKB (.sendNoOPK u i bu m0 m1) (Or.inr ⟨u, i, bu, rfl⟩) (hm0.trans (Nat.div_le_self n 9)) (hm1.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1 hSt.2.2.1)
  · rintro u j o msg rfl; have ⟨hpqr, hct⟩ := hShort.2.2.1 u j o msg rfl
    exact ckOnlineArm_honest (b := b) (arg := recvQTy) (ckRecvInner S F true) hn (.recvOPK u j o msg) ht
      (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) s _ hSt
      (by rw [projVal_embedVal]; exact legWP_authCkRecvKB (.recvOPK u j o msg) msg rfl (Or.inl ⟨u, j, o, rfl⟩) (hpqr.trans (Nat.div_le_self n 9)) (hct.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1 hSt.2.2.1)
  · rintro u j l msg rfl; have ⟨hpqr, hct⟩ := hShort.2.2.2 u j l msg rfl
    exact ckOnlineArm_honest (b := b) (arg := recvQTy) (ckRecvInner S F false) hn (.recvNoOPK u j l msg) ht
      (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) s _ hSt
      (by rw [projVal_embedVal]; exact legWP_authCkRecvKB (.recvNoOPK u j l msg) msg rfl (Or.inr ⟨u, j, l, rfl⟩) (hpqr.trans (Nat.div_le_self n 9)) (hct.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1 hSt.2.2.1)
  · rintro sec rfl; exact ckRoArm_honest hn sec ht s _ hSt
  · rintro rk dh rfl; exact ckRoRootArm_honest hn rk dh ht s _ hSt
  · rintro rfl; exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      (fun _ hout => by rcases hout with rfl; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht (Sum.inl ()) trivial, hSt⟩)
  · rintro sk rfl; exact ckBaseArm_honest (arg := B 32) (fun fhst sk' => registerFixedKB fhst sk') hn (.registerKey sk) ht sk s _ hSt (legWP_registerKB sk _ hSt.2.1)

private theorem ckKindHandle_honest {S : Setup} {b : QueryBudget} {n : ℕ}
    (hn : authWireMin ≤ n) (s : CkSt.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : CkHonestSt s) {vr : ((authCodec S).R.prod CkSt).denote}
    (hv0 : vr ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (prfCkKindHandleC S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CkHonestSt vr.2 :=
  (ckKindHandle_honest_ok hn s t ht hSt).run hv0

private theorem canonAuCkR_eq_mk (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    canonAuCkR S b w hw = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) := rfl

attribute [local irreducible] prfCk1KeyKindProgH

private def CkHonestStTop {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w) :
    (canonAuCkR S b w hw).σ.denote → Prop := @CkHonestStMid S b
private theorem ckHonestStTop_heq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    HEq (@CkHonestStTop S b w hw) (@CkHonestStMid S b) := HEq.rfl

attribute [local irreducible] CkHonestStTop canonAuCkR

private theorem ckHonestSt_init {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (x : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) (vr : (Ty.unit.prod (canonAuCkR S b w hw).σ).denote)
    (hv : vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns (wireEval (canonAuCkR S b w hw).init (.cons x .nil))) :
    @CkHonestStTop S b w hw vr.2 :=
  gsupp_canonAuCk_init_to_raw_gen hw (canonAuCkR_eq_mk S b hw) (ckH_inRange S b)
    (@CkHonestStMid S b) (@CkHonestStTop S b w hw) (ckHonestStTop_heq S b hw) x
    (ckHonestSt_raw_init S b (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x) ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩) vr hv

private theorem gsupp_canonAuCk_handle_at {S : Setup} {w : ℕ} (hw : 0 < w) {σ0 : Ty pqAtomicSig}
    {initC : Comp pqAtomicOps pqAuthPrimIface [@Ty.prod pqAtomicSig (PB 32) (PB 32)] (.prod .unit σ0)}
    {handleC : Comp pqAtomicOps pqAuthPrimIface [σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {finishC : Comp pqAtomicOps pqAuthPrimIface [σ0, .bool] .bool}
    {R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    {C : CostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    (hR_eq : R = { σ := σ0, init := initC, handle := handleC, finish := finishC })
    (hC : C = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 R)))
    (hQ : RedQueriesIn (AuthPTagInRange tightWidths) R)
    (P0 : σ0.denote → Prop) (P : C.σ.denote → Prop) (hP : HEq P P0) (t : AuthQuery S) (Q : (authCodec S).R.denote → Prop)
    (hH : ∀ s : σ0.denote, P0 s → ∀ vr ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval handleC (.cons s (.cons ((authCodec S).qenc t) .nil))), Q vr.1 ∧ P0 vr.2)
    (s : C.σ.denote) (hSt : P s) {vr : ((authCodec S).R.prod C.σ).denote}
    (hv : vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval C.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) : Q vr.1 ∧ P vr.2 := by
  subst hC; subst hR_eq; cases hP
  exact hH s hSt vr (gsupp_canonAuCk_subset hw handleC hQ.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)

private theorem ckHonestSt_step {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuCkR S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : @CkHonestStTop S b w hw s)
    {vr : ((authCodec S).R.prod (canonAuCkR S b w hw).σ).denote}
    (hv : vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonAuCkR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ @CkHonestStTop S b w hw vr.2 :=
  gsupp_canonAuCk_handle_at hw (prfCk1KeyKindProgH_eq_mk S b) (canonAuCkR_eq_mk S b hw) (ckH_inRange S b)
    CkHonestSt (@CkHonestStTop S b w hw) ((ckHonestStTop_heq S b hw).trans (ckHonestStMid_heq S b)) t
    (fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
    (fun s0 hs0 _ hv0 => ckKindHandle_honest hn s0 t ht hs0 hv0) s hSt hv
end OnlineArmsAndStep

/-! ## 3. Closing `au_ck_chainHonest : AuthCkCH S`, `au_ck_queryCap : AuthCkQC S`, & Witnesses -/
section ClosersAndWitnesses

attribute [local irreducible] GuardedQueriesWithin wireRedR CkHonestStTop canonAuCkR prfCk1KeyKindProgH

set_option linter.style.haveILetI false in
private theorem close_au_ck_chainHonest (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (C : CostedReduction pqAtomicOps (kiPrJ w hw0) (authSpec S) (authCodec S)
      (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool)
    (rc : RedCode) (StHon : C.σ.denote → Prop)
    (Pm : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (ckWire (authGame S))
        (wireBridgeT (kiPrJ w hw0)) 35 sEnc (auCkAns w hw0) (pqAuthEMF w)
        (pqECNatAuthPrimG w hw0 authAnsCap) C rc (canonAuthHeadlineFuels S b n).ckKs)
    (hQInit : C.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hQFin : C.finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot))
    (hQStep0 : C.handle.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (hQStep1 : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ s (t : AuthQuery S), (authGame S).kind t = 1 → GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
        AuCkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) (wireEval C.handle (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hTInit : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) C rc
      ∀ x, ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.initP R0.tInit (RAMSnapshot.empty numRegs) ((ckWire (authGame S)).cIn.encode x)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n))
    (hTStep : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
        (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk → ((ckWire (authGame S)).game.encQ t).length ≤ n →
        (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) → Pm.Inv (k + 1) rem snap s → Pm.Reach (k + 1) rem s →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0)) (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step C.handle)
            (stepFuel w (phaseFuel 35 rc.step C.handle) (canonAuthHeadlineFuels S b n).ckKs (ckWire (authGame S)).game t)
            snap ((ckWire (authGame S)).game.encQ t)) → ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n))
    (hCanon : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
        (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk → ((ckWire (authGame S)).game.encQ t).length ≤ n →
        Pm.Inv (k + 1) rem snap s → Pm.Reach (k + 1) rem s → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0)) (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step C.handle)
            (stepFuel w (phaseFuel 35 rc.step C.handle) (canonAuthHeadlineFuels S b n).ckKs (ckWire (authGame S)).game t)
            snap ((ckWire (authGame S)).game.encQ t)) → out = BitCodec.encode ((ckWire (authGame S)).game.decR t out))
    (hTFin : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) C rc
      ∀ k rem snap s c₀, ((ckWire (authGame S)).cAOut.encode c₀).length ≤ n →
        (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) → Pm.Inv k rem snap s → Pm.Reach k rem s →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs}, some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap ((ckWire (authGame S)).cAOut.encode c₀)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n))
    (hFinDec : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) C rc
      ∀ k rem snap s c₀, ((ckWire (authGame S)).cAOut.encode c₀).length ≤ n → Pm.Inv k rem snap s → Pm.Reach k rem s →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs}, some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap ((ckWire (authGame S)).cAOut.encode c₀)) →
          ∃ o' tail, (ckWire (authGame S)).cOut.decode out = some (o', tail))
    (hQFStep : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
        (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk → ((ckWire (authGame S)).game.encQ t).length ≤ n →
        Pm.Reach (k + 1) rem s →
        compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
          AuCkShortDom C.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hQFFin : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ k rem s c₀, Pm.Reach k rem s →
        compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
          AuCkShortDom C.finish (.cons s (.cons c₀ .nil)))
    (hStInit : ∀ x (vr : (Ty.unit.prod C.σ).denote),
      vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAns (wireEval C.init (.cons x .nil)) → StHon vr.2)
    (hStStep : ∀ (s : C.σ.denote) (t : AuthQuery S), ((authGame S).encQ t).length ≤ n → StHon s →
      ∀ {vr : ((authCodec S).R.prod C.σ).denote},
        vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAns
          (wireEval C.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ StHon vr.2) :
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest (ckWire (authGame S))
      (withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) C rc)
        (canonAuthHeadlineFuels S b n).ckKs) := by
  letI : BitCodec (wireSpec (kiPrJ w hw0)).Domain := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote) := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q) := (kiPrWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote), (wireSpec (kiPrJ w hw0)).Range q) := (kiPrWS w hw0).pairCodec
  let q_off := b.q_ro + b.q_roRoot; let nIO := authNIO n; let Sp := canonSpace S b q_off nIO; let Ans := auCkAns w hw0
  let AnsS : AnsPred (kiPrJ w hw0) := fun g x y =>
    ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ Ans g x y
  let R_ck := withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) C rc) (canonAuthHeadlineFuels S b n).ckKs
  have hGQ_step : ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk → ((ckWire (authGame S)).game.encQ t).length ≤ n → Pm.Reach (k + 1) rem s →
      GuardedQueriesWithin (kiPrJ w hw0) AnsS AuCkShortDom (fun _ => 1) (pqCanonQKind S b q_off kk)
        (wireEval C.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro k rem s t kk hk hrem hlen hRc; fin_cases kk
    · exact guardedQueriesWithin_of_compQFit_le AnsS AuCkShortDom C.handle _ hQStep0 (hQFStep k rem s t 0 hk hrem hlen hRc)
    · exact hQStep1 s t hk
  let Good_wc := fun k rem (snap : RAMSnapshot numRegs) => (∀ a ∈ snap.touched, a < Sp) ∧ armGood Pm.Inv Pm.Reach k rem snap
  have hHalts := handleChainHaltsByKind_of_inv (ckWire (authGame S)) R_ck w RAMMacros.none 2 b.q_total (authKindCounts b)
    (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO Sp pqPrimAnsBudget Good_wc
    (fun x hx => ramPhaseHaltsAt_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none sEnc Ans
      AuCkShortDom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ C.init (.cons x .nil) id _ _ (Pm.init x hx)
      (auCk_shortAnsAt_to_auCkAns w hw0) (guardedQueriesWithin_of_queries_zero AnsS AuCkShortDom (pqCanonQFix S b q_off) _ _ hQInit)
      (fun ho => hTInit x hx ho) (fun out _ vr _ ht hvg hrel => ⟨ht, ⟨(), out, rfl⟩, ht, vr.2, hrel.2, Pm.reachInit x hx vr hvg⟩))
    (fun k rem snap ⟨hT, s, hI, hRc⟩ bv hbv => ramPhaseHaltsAt_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none sEnc Ans
      AuCkShortDom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ C.finish (.cons s (.cons bv .nil)) id _ _
      (Pm.fin k rem snap s bv hbv hI hRc) (auCk_shortAnsAt_to_auCkAns w hw0)
      (guardedQueriesWithin_of_compQFit_le AnsS AuCkShortDom C.finish _ hQFin (hQFFin k rem s bv hRc))
      (fun ho => hTFin k rem snap s bv hbv hT hI hRc ho)
      (fun _ _ _ ho_ans ht _ _ => ⟨ht, hFinDec k rem snap s bv hbv hI hRc ho_ans⟩))
    (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => ramPhaseHaltsAt_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none sEnc Ans
      AuCkShortDom _ _ (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget _ _ C.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _ _
      (Pm.step k rem snap s t kk hk hrem hlen hI hRc) (auCk_shortAnsAt_to_auCkAns w hw0) (hGQ_step k rem s t kk hk hrem hlen hRc)
      (fun ho => hTStep k rem snap s t kk hk hrem hlen hT hI hRc ho)
      (fun out _ vr ho_ans ht hvg hrel => ⟨ht, hCanon k rem snap s t kk hk hrem hlen hI hRc ho_ans,
        ht, vr.2, hrel.2, Pm.reachStep k rem s t kk hk hrem hlen hRc vr hvg⟩))
  let Good_hon := fun k rem (snap : RAMSnapshot numRegs) => ∃ s : C.σ.denote, Pm.Inv k rem snap s ∧ Pm.Reach k rem s ∧ StHon s
  have hLoop : ∀ k rem snap, Good_hon k rem snap →
      RAMHandleLoopHonestResp (ckWire (authGame S)) R_ck w RAMMacros.none 2 n PrimAnsHonest k rem snap := by
    intro k; induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
        rintro rem snap ⟨s, hI, hRc, hSt⟩ t kk hk hrem hlen p hp
        have hp' := evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none sEnc Ans
          AuCkShortDom _ _ (pqCanonQKind S b q_off kk) pqPrimAnsBudget PrimAnsHonest _ _ C.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out snap' => out = BitCodec.encode ((ckWire (authGame S)).game.decR t out) ∧ out.length ≤ n ∧ Good_hon k (Function.update rem kk (rem kk - 1)) snap')
          (Pm.step k rem snap s t kk hk hrem hlen hI hRc) primAnsHonest_shortAnsAt (auCk_shortAnsAt_to_auCkAns w hw0) (hGQ_step k rem s t kk hk hrem hlen hRc)
          (fun out _ vr ho_ans hvW hvg hrel => by
            have hcan := hCanon k rem snap s t kk hk hrem hlen hI hRc ho_ans
            obtain ⟨hlenR, hSt'⟩ := hStStep s t hlen hSt (supportWhere_sub_gsupp (I₁ := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAns _ hvW)
            exact ⟨hcan, by rw [hcan, hrel.1]; exact hlenR, vr.2, hrel.2, Pm.reachStep k rem s t kk hk hrem hlen hRc vr hvg, hSt'⟩) p hp
        exact ⟨hp'.1, hp'.2.1, ih _ _ hp'.2.2⟩
  refine ⟨hHalts, fun x hx p₀ hp₀ => ?_⟩; have hxFit := ckInHonest_encode_le_authNIO (S := S) n x hx
  exact hLoop b.q_total (authKindCounts b) p₀.2 (evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none sEnc
    Ans AuCkShortDom _ _ (pqCanonQFix S b q_off) pqPrimAnsBudget PrimAnsHonest _ _ C.init (.cons x .nil) id _
    (fun _ snap₀ => Good_hon b.q_total (authKindCounts b) snap₀) (Pm.init x hxFit) primAnsHonest_shortAnsAt (auCk_shortAnsAt_to_auCkAns w hw0)
    (guardedQueriesWithin_of_queries_zero AnsS AuCkShortDom (pqCanonQFix S b q_off) _ _ hQInit)
    (fun _ _ vr _ hvW hvg hrel => ⟨vr.2, hrel.2, Pm.reachInit x hxFit vr hvg,
      hStInit x vr (supportWhere_sub_gsupp (I₁ := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAns _ hvW)⟩) p₀ hp₀)

/-- **`#7 PQ-AU-RES-ck` (`chain_halts` + `honestResp`):** closes `AuthCkCH S` at `pqCanonQFix` and `pqCanonQKind`. -/
theorem au_ck_chainHonest (S : Setup) : AuthCkCH S where
  ok b w n hs := by
    have hw0 : 0 < w := by have := hs.1.1; omega
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]; dsimp only [authPqMFRedsOf]
    exact close_au_ck_chainHonest S b hw0 (canonAuCkR S b w hw0)
      (canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n)) (@CkHonestStTop S b w hw0) (auCkPhaseFacts S b hs)
      (canonAuCkR_init_queries_zero S b w hw0) (canonAuCkR_finish_queries_le S b w hw0)
      (canonAuCkR_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
      (canonAuCkR_handle_kind1_guarded S b w hw0 _ AuCkShortDom (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1))
      (auCk_init_touched_lt S b hs) (auCk_step_touched_lt S b hs) (auCk_step_out_canon S b hs)
      (auCk_fin_touched_lt S b hs) (auCk_fin_out_dec S b hs) (auCk_step_qfit S b hs) (auCk_fin_qfit S b hs)
      (ckHonestSt_init hw0) (fun s t ht hSt _ hv => ckHonestSt_step hw0 hs.2.1 s t ht hSt hv)

set_option linter.style.haveILetI false in
private theorem close_au_ck_queryCap (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (kProg : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool)
    (C : CostedReduction pqAtomicOps (kiPrJ w hw0) (authSpec S) (authCodec S) (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool)
    (hC : C = reSampR (pqBaseSampFn w hw0) (canonAuthPrimR tightWidths kProg))
    (R_ck : OracleRAMTransducer) (oa : OracleComp (unifSpec + authSpec S) Bool) (x : Bytes × Bytes) (j : Fin 1)
    (hQPrim : kProg.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hSim : KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) (canonAuthPrimR tightWidths kProg) (ckWire (authGame S)) R_ck w b.q_total oa x)
    (hDom : letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
      letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x' y => ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x'⟩ y ∧ auCkAns w hw0 g x' y)
        AuCkShortDom (fun _ => 0) 0 (wireRedR C (fun _ => oa) x)) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (R_ck.evalKernel w RAMMacros.none (ckWire (authGame S)) (fun _ => oa) x b.q_total))
      (fun q => liftChalPred (W := specAnsAt primSpec pqPrimAnsBudget) (primChalPreds j) q = true) (![primQueryBudget S b] j) := by
  rw [hC] at hDom
  let B_ws := pqAuthPrimWireSecW tightWidths; let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  letI : BitCodec (wireSpec (kiPrJ w hw0)).Domain := (B_ws.reSamp f).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote) := (B_ws.reSamp f).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q) := (B_ws.reSamp f).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote), (wireSpec (kiPrJ w hw0)).Range q) := (B_ws.reSamp f).pairCodec
  exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short
    B_ws f (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) (auCkAns w hw0) (fun _ _ _ h => h)
    AuCkShortDom pqPrimAnsBudget (primChalPreds j) (canonAuthPrimR tightWidths kProg) (ckWire (authGame S)) R_ck w b.q_total oa x
    (fun g x' a hq ha => auCk_shortAnsAt_to_auCkAns w hw0 g x' (B_ws.ansBack g x' a) hq
      ((shortAnsAt_wireIso_iff (B_ws.reSamp f).wireIso pqPrimAnsBudget ⟨g, x'⟩ a).mp ha))
    hSim hDom (au_ck_wireRedR_queryCaps hw0 kProg hQPrim oa hTot x j)

attribute [local irreducible] OracleRAMTransducer.evalKernel IsQueryBoundP

/-- Parametric `#7 PQ-AU-RES-ck` (`queryCaps`) over `ParamAuthSide` + `AuCkDynReachG` (`hqn : q_cap ≤ n`, ZERO upper bound on `n`). -/
theorem au_ck_queryCap_of_side (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide) :
    ∀ x, CkInHonest x → ∀ oa, AdvGameBounded (authGame S) b.q_total (authKindCounts b) q_cap oa → AuthAdvOK S b oa → ∀ j : Fin 1,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        ((canonAuthHeadlineReds S b w n).ck.evalKernel w RAMMacros.none (ckWire (authGame S)) (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt primSpec pqPrimAnsBudget) (primChalPreds j) q = true) (![primQueryBudget S b] j) :=
  fun x hHon oa hAdv hOK j =>
    let hw0 : 0 < w := by have := hSide.1.1; omega
    close_au_ck_queryCap S b hw0 (clampIn1 (prfCk1KeyKindProgH S b)) (canonAuCkR S b w hw0) (canonAuCkR_eq_mk S b hw0)
      (canonAuthHeadlineReds S b w n).ck oa x j
      ((totalQueries_clampIn1 _ _ (prfCk1KeyKindProgH S b) b.q_total).trans_le (prfCk1KeyKindProgH_q_prim S b))
      hAdv.1 (auCk_kernel_of_side S b hSide D ⟨⟨oa⟩, hOK⟩ hAdv.2.2 x.1 x.2 hHon) (auCk_wireRedR_guarded_of_side S b hSide D x hAdv)

/-- **`#7 PQ-AU-RES-ck` (`queryCaps`):** closes `AuthCkQC S` via `au_ck_queryCap_of_side`. -/
theorem au_ck_queryCap (S : Setup) : AuthCkQC S where
  ok b _ _ hs :=
    { queryCaps := fun x hHon _ oa hAdv hOK j =>
        au_ck_queryCap_of_side S b (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) x hHon oa hAdv hOK j }

end ClosersAndWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkRes
