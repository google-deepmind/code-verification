/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Guard  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.WireBijIso  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Session-Step Semantic & Answer Closers for `#67` (`HaltedPrefixSmSem`, L3)

Untrusted, proofs only (`Computational/Proofs/`, `0` `sorry`, `std3` axioms only, no option
raises). Supplies the `#67` (`COMP-SESS-1`) Track-B `PSuppNF` closers for both session-query
branches of `prefixHandlePreHalted` and `prefixHandlePostHalted`:

1. **Query-Free Interface Swap (`SameKeySessNoQ` / `SameOpComp`, §1):**
   * Transports any `KSuppNF` triple on a target-query-free computation `cK` over
     `e2eKeyIndTargetIface S ℓ Pt` (under `compKindAnsPred S ℓ Pt MP w hw0 capK`) directly to a
     `PSuppNF` triple on the matching computation `cP` over `e2eSessionTargetIface ℓ Pt` under any
     `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)` satisfying `MPrimGuardOn A` (discharged for both
     `prefixLiftAnsPred` and `prefixHonestAnsPred`).
   * Proves `sameKeySessNoQ_haltedStepLocalSmGenC` across the entire `haltedStepLocalSmGenC` tree.

2. **Local Halted DR Step (`haltedStepLocalSmGenC`, §2):**
   * Reuses `#66`'s closed DR receive/send infrastructure (`drReceiveSemNF_full`,
     `haltedDrTrStep_gs_cl5`, `haltedDrChStep_gs_cl5`, `{tr,ch,dl,ij,cr}ArmGsTransWF`) via
     `stepGenC_KSuppNF_of_arms` at `(qTot' := u + 1, m' := 0)` together with `drvSt`-preservation,
     send-wire tracker membership, and `gsWFW_sat_ghostSt` to prove `PSuppNF` advancing
     `PrefixStateSem S ℓ b qStart u → PrefixStateSem S ℓ b qStart (u + 1)`, preserving canonical
     `KindGsInv S ℓ`, and establishing full `PrefixHandleAnsPost ℓ (u + 1) (.inr y.1)`.
   * Proves `two_prefixQTot_add_two_le_144` unconditionally from `RAMWidthOK` across all
     `64 ≤ w ≤ 192`, closing both Stage 1 (`PrefixReach1Sem`) and Stage 2 (`PrefixReach2Sem`).

3. **Promoted External Session Step (`extSmStepHaltedC`, §3):**
   * Proves unconditional `PSuppNF` preservation of `PrefixStateSem` (`u → u'`), `KindGsInv S ℓ`,
     and `Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u')` for **every** `A : AnsPred` (no session
     answer restriction needed for `phases_sim` / `reach_ok`).
   * Proves `extSmStepHaltedC_honest_resp` under `PrefixSessHonestAns` (and directly under
     `restrictHonest (MPrimSessHonest ℓ) ∘ₛ eW.impl`), establishing
     `ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t _ ∧ BhAnsWordWFSat w S ℓ t _` for
     `post_honest_resp`.

4. **Four Zero-Hypothesis `X25519Pt` Witnesses (§4):**
   * `haltedPrefixSmSem_witness_regimeA_w64` (`w = 64, n = 2 ^ 20, ℓ = 1024`),
   * `haltedPrefixSmSem_witness_regimeA_lmax` (`w = 64, n = 2 ^ 20, ℓ = 999999`),
   * `haltedPrefixSmSem_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130, ℓ = 2 ^ 20`),
   * `haltedPrefixSmSem_witness_regimeB_lmax` (`w = 192, n = 2 ^ 130, ℓ = 999999`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.MainSecurity (ramTime)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey maxForwardJumps)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.Costed (E2ESessionTag E2EUnifBase e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface Ops Sig Ty UniformSamplerTag
  Var anyML atomicBaseSamplers atomicE2EOps atomicSig consumeFirstML e2eKeyIndTargetIface
  e2eSessionTargetIface findML foldML iterM liftRen mapML recvResultDec smQT smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr liftSampleComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT
  finishLocalSmE2EE finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC
  haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedDlCore runLiftedIjCore smRecvTailTy
  wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (prependHonestWireAtomicE sessHTy
  stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp lift1Comp liftSessionComp)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV eLet letV v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EInstIkACorrE extSmStepC forwardExtSmC
  isBobAcceptSmRE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvBase drvCorrPrins drvInstMeta drvInsts
  drvRevSpks drvSetInstMetaE imBobAccepted)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp renExpr wk1Comp wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed
  honestExchangeFailsC issue1275FixEsC nextKemCandC swapChunk64StepC)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eAnsFwd e2eToP modelRawTbl
  modelRawTbl_isSome)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_ansGuard_run)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap
  prefixLiftAnsPred prefixLiftAnsPred_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF
  drRecvTailReachNF get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindC_renameM
  renComp_eq_renameM renExpr_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach (haltedDrChStep_gs_cl5
  haltedDrTrStep_gs_cl5)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF (chArmGsTransWF
  crArmGsTransWF dlArmGsTransWF ijArmGsTransWF trArmGsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.renComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (appLiftPrep_inl_ans
  appLiftPrep_inr_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns (chArmC_ans_none
  trArmC_ans_none)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC pureifyComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (finRetE_eval_fst
  kindAnsSemSm_of_none kindAnsSemSm_of_recvAnsWF stepAns_inl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (stepReach_fin stepReach_inl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (KESuppNF.pair_reassoc
  get_wk5Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF (trackE_shTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx finRetE
  inlRetE nInstOf outT prepE prepOutAT stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms
  stepOutT topE topT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
  (prefixHandleAnsPost_guard_dflt prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (caseOpt_inv
  foldr_set_len_aux foldr_set_mem_aux ite_inv mem_gsupp_caseOpt_none mem_gsupp_caseOpt_some
  mem_gsupp_ite_false mem_gsupp_ite_true mem_gsupp_of_comp_eq mem_gsupp_wk1 qFree_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  compUnInl_wireEval liftE_eq_ret_of_qFree lowerPrefixOpC lowerPrefixOpC_bind
  lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixAnsSemSm
  PrefixHandleAnsPost PrefixKeyLenInv PrefixReach1Sem PrefixReach2Sem PrefixStateSem prefixAnsShpSm
  prefixReachShp prefixReachShp_le prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR hwPos
  isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionTargetIfaceR prefixLiftIface
  prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest SessHonestAns
  sessAnsWordWF_imp_bhAnsWordWFSat sessHonestAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl gsupp_inlR_eq gsupp_wireCoins_eq
  mem_gsupp_bind_iff mem_gsupp_query_iff)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Query-Free Interface Swap (`SameKeySessNoQ` / `SameOpComp`, `KSuppNF` → `PSuppNF`) -/

section InterfaceSwap

/-- Inner `withOpQ` interface of `compKindIface S ℓ Pt MP w hw0` (before `Iface.addRest`). -/
abbrev kindOpIface (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + keyIndSpec S)) :=
  let I_rs := e2eKeyIndTargetIfaceR S ℓ Pt w hw0
  withOpQ I_rs (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl I_rs)

/-- Compositional `liftC ∘ reSampC` lowering onto `kindOpIface S ℓ Pt MP w hw0`. -/
@[expose] def lowerKindOpC (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t :=
  let I_rs := e2eKeyIndTargetIfaceR S ℓ Pt w hw0
  liftC I_rs (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl I_rs)
    (reSampC (atomicSampFn ℓ Pt w hw0) c)

theorem gsupp_lowerKindC_eq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) (ρ : Env Γ) :
    gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval (lowerKindC S ℓ MP w hw0 c) ρ) =
      gsupp (kindOpIface S ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerKindOpC S ℓ Pt MP w hw0 c) ρ) := by
  dsimp only [lowerKindC, pureifyComp, lowerKindOpC]
  rw [compUnInl_wireEval, compUnInl_wireEval]
  exact gsupp_inlR_eq _ _ A _ ρ

/-- Active `MPrimG` answer guard condition on `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)`. -/
@[expose] def MPrimGuardOn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) : Prop :=
  ∀ (o : (KO ℓ MP).Op) (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote)
    (y : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get ho).raw).denote),
    A (.inl (.inl ⟨o, ho⟩)) x y →
      isNonHmacE2EOp o = true →
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => e2eOpGuardCap ℓ o)
          ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)
          ((prefixWireBij ℓ Pt MP w hw0).ansFwd (.inl (.inl ⟨o, ho⟩)) x y)

theorem mprimGuardOn_prefixLiftAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (capM capS : ℕ) :
    MPrimGuardOn (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) :=
  fun _ _ _ _ h => h

/-- Pullback of `MPrimSessHonest ℓ` along `prefixWireBij` onto `prefixLiftIface`. -/
@[expose] def prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    AnsPred (prefixLiftIface ℓ Pt MP w hw0) :=
  fun g x y =>
    MPrimSessHonest ℓ ((prefixWireBij ℓ Pt MP w hw0).toQ g x)
      ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y)

private theorem shortAnsAt_sum_inl_iff {ιP ι₁ ι₂ : Type}
    {P : OracleSpec ιP} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec P.Domain] [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : P.Domain, P.Range q)]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (C : ℕ) (pq : P.Domain) (r : P.Range pq) :
    ShortAnsAt (P + W₁) (fun _ => C) (.inl pq) r ↔
      ShortAnsAt (P + W₂) (fun _ => C) (.inl pq) r := by
  unfold ShortAnsAt
  dsimp only
  change (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', P.Range q')).length ≤
      (false :: BitCodec.encode pq).length + C ↔
    (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', P.Range q')).length ≤
      (false :: BitCodec.encode pq).length + C
  exact Iff.rfl

theorem mprimGuardOn_prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    MPrimGuardOn (prefixHonestAnsPred ℓ Pt MP w hw0) := by
  intro o ho x y hA
  have hShort :
      ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
        (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26))
        ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)
        ((prefixWireBij ℓ Pt MP w hw0).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
    let pq := (e2eToP ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
      (.inl ⟨o, ho⟩) x)
    let r := (e2eAnsFwd ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
      (.inl ⟨o, ho⟩) x y)
    have hP : ShortAnsAt (MPrimG ℓ Pt) (mprimTightBudget ℓ) pq r := hA
    unfold ShortAnsAt at hP ⊢
    dsimp only [ansBudgetSum]
    change (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', (MPrimG ℓ Pt).Range q')).length ≤
      (false :: BitCodec.encode pq).length + mprimTightBudget ℓ pq
    simp only [List.length_cons]
    omega
  exact prefixLiftAnsPred_of_shortAnsAt MP hw0 (capM := 9 * ℓ + 2 ^ 23)
    (capS := 18 * ℓ + 2 ^ 26) (bSess := 18 * ℓ + 2 ^ 26) le_rfl le_rfl
    (.inl (.inl ⟨o, ho⟩)) x y hShort trivial

private theorem mprimGuardOn_imp_compKindAnsPred {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote)
    (yK : (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote)
    (yP : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw).denote)
    (hy : HEq yK yP)
    (hAp : A (.inl (.inl ⟨o, hoP⟩)) x yP) :
    compKindAnsPred S ℓ Pt MP w hw0 capK (.inl (.inl ⟨o, hoK⟩)) x yK := by
  intro hnh
  have hSp := hA o hoP x yP hAp hnh
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  all_goals
    cases eq_of_heq hy
    exact (shortAnsAt_sum_inl_iff (e2eOpGuardCap ℓ _) _ _).1 hSp

private theorem qFree_sess_eq_kind (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      simp only [qFree, modelRawTbl_isSome, qFree_sess_eq_kind S ℓ Pt MP a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_sess_eq_kind S ℓ Pt MP a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [qFree, qFree_sess_eq_kind S ℓ Pt MP a, qFree_sess_eq_kind S ℓ Pt MP b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [qFree, qFree_sess_eq_kind S ℓ Pt MP a, qFree_sess_eq_kind S ℓ Pt MP b,
        qFree_sess_eq_kind S ℓ Pt MP c]

/-- Structural correspondence between `kindOpIface` and `prefixOpIface` computations whose `.query`
nodes are exclusively tabled primitive ops `.inl ⟨o, ho⟩`. -/
inductive SameOpComp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
      Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t →
      Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t → Prop
  | ret {Γ t} (e : Expr (KO ℓ MP) Γ t) : SameOpComp (.ret e) (.ret e)
  | sample {Γ} (s : (atomicBaseSamplers ℓ Pt).Samp)
      (e : Expr (KO ℓ MP) Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
      SameOpComp (t := (atomicBaseSamplers ℓ Pt).sTy s)
        (Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s e)
        (Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s e)
  | query_op {Γ t} (o : (KO ℓ MP).Op)
      (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
      (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
      (hK : ((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw = t)
      (hP : ((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw = t)
      (e : Expr (KO ℓ MP) Γ ((KO ℓ MP).dom o)) :
      SameOpComp
        (castComp hK (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e))
        (castComp hP (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e))
  | bind {Γ a b} {cK cP kK kP} :
      SameOpComp (Γ := Γ) (t := a) cK cP →
      SameOpComp (Γ := a :: Γ) (t := b) kK kP →
      SameOpComp (.bind cK kK) (.bind cP kP)
  | ite {Γ t} (b : Expr (KO ℓ MP) Γ .bool) {cK cP dK dP} :
      SameOpComp (Γ := Γ) (t := t) cK cP →
      SameOpComp (Γ := Γ) (t := t) dK dP →
      SameOpComp (.ite b cK dK) (.ite b cP dP)
  | caseOpt {Γ a t} (e : Expr (KO ℓ MP) Γ (.opt a)) {nK nP sK sP} :
      SameOpComp (Γ := Γ) (t := t) nK nP →
      SameOpComp (Γ := a :: Γ) (t := t) sK sP →
      SameOpComp (.caseOpt e nK sK) (.caseOpt e nP sP)
  | caseSum {Γ a b t} (e : Expr (KO ℓ MP) Γ (.sum a b)) {lK lP rK rP} :
      SameOpComp (Γ := a :: Γ) (t := t) lK lP →
      SameOpComp (Γ := b :: Γ) (t := t) rK rP →
      SameOpComp (.caseSum e lK rK) (.caseSum e lP rP)
  | iter {Γ t} (n : ℕ) (e : Expr (KO ℓ MP) Γ t) {bK bP} :
      SameOpComp (Γ := t :: Γ) (t := t) bK bP →
      SameOpComp (.iter n e bK) (.iter n e bP)
  | findM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP →
      SameOpComp (.findM K l pK) (.findM K l pP)
  | anyM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP →
      SameOpComp (.anyM K l pK) (.anyM K l pP)
  | mapM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {fK fP} :
      SameOpComp (Γ := a :: Γ) (t := b) fK fP →
      SameOpComp (.mapM K l fK) (.mapM K l fP)
  | consumeFirstM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP}
      (mk : Expr (KO ℓ MP) (a :: Γ) a) :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP →
      SameOpComp (.consumeFirstM K l pK mk) (.consumeFirstM K l pP mk)
  | foldM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) (z : Expr (KO ℓ MP) Γ b) {fK fP} :
      SameOpComp (Γ := a :: b :: Γ) (t := b) fK fP →
      SameOpComp (.foldM K l z fK) (.foldM K l z fP)

theorem SameOpComp.renameM {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    SameOpComp (cK.renameM ξ) (cP.renameM ξ) := by
  induction h generalizing Δ with
  | ret e => exact .ret (e.renameM ξ)
  | sample s e => exact .sample s (e.renameM ξ)
  | query_op o hoK hoP hK hP e =>
      have h1 :
          (castComp hK (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e)).renameM ξ =
            castComp hK
              (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) (e.renameM ξ)) := by
        cases hK; rfl
      have h2 :
          (castComp hP (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e)).renameM ξ =
            castComp hP
              (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) (e.renameM ξ)) := by
        cases hP; rfl
      exact h1.symm ▸ h2.symm ▸ .query_op o hoK hoP hK hP (e.renameM ξ)
  | bind _ _ ih1 ih2 => exact .bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite b _ _ ih1 ih2 => exact .ite (b.renameM ξ) (ih1 ξ) (ih2 ξ)
  | caseOpt e _ _ ih1 ih2 => exact .caseOpt (e.renameM ξ) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum e _ _ ih1 ih2 => exact .caseSum (e.renameM ξ) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n e _ ih => exact .iter n (e.renameM ξ) (ih (liftRen ξ))
  | findM K l _ ih => exact .findM K (l.renameM ξ) (ih (liftRen ξ))
  | anyM K l _ ih => exact .anyM K (l.renameM ξ) (ih (liftRen ξ))
  | mapM K l _ ih => exact .mapM K (l.renameM ξ) (ih (liftRen ξ))
  | consumeFirstM K l mk _ ih =>
      exact .consumeFirstM K (l.renameM ξ) (mk.renameM (liftRen ξ)) (ih (liftRen ξ))
  | foldM K l z _ ih =>
      exact .foldM K (l.renameM ξ) (z.renameM ξ) (ih (liftRen (liftRen ξ)))

private theorem dite_true {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : P) : dite P t e = t h := by
  cases inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private theorem dite_false {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : ¬ P) : dite P t e = e h := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private theorem ite_true {α : Sort _} {P : Prop} [inst : Decidable P]
    (t e : α) (h : P) : ite P t e = t := by
  cases inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private theorem ite_false {α : Sort _} {P : Prop} [inst : Decidable P]
    (t e : α) (h : ¬ P) : ite P t e = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private theorem sameOpComp_guardQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t)
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (hc : SameOpComp cK cP) :
    SameOpComp (guardQ (modelRawTbl ℓ Pt (keyIndSpec S) MP) e cK)
      (guardQ (modelRawTbl ℓ Pt (SessG ℓ) MP) e cP) := by
  unfold guardQ
  rw [qFree_sess_eq_kind S ℓ Pt MP e]
  split_ifs
  · exact .ret e
  · exact hc

private theorem sameOpComp_tabled_op_tail {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true) :
    SameOpComp (Γ := (KO ℓ MP).dom o :: Γ) (t := (KO ℓ MP).cod o)
      (.bind (.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) (.var .zero))
        (.ret (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).postE Γ)))
      (.bind (.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) (.var .zero))
        (.ret (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).postE Γ))) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  · exact .bind (.query_op (MP := MP) (.inl (.inr .decEncCheck)) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind
      (.query_op (MP := MP) (.inl (.inr .checkRatchetKeyOnCurve)) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind (.query_op (MP := MP) (.inr (.inl (.inl .ptEncPk))) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind (.query_op (MP := MP) (.inr (.inl (.inr .ptDecPk))) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind (.query_op (MP := MP) (.inr (.inr (.inl os))) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind
      (.query_op (MP := MP) (.inr (.inr (.inr (.inl osp)))) hoK hoP rfl rfl (.var .zero))
      (.ret _)
  · exact .bind
      (.query_op (MP := MP) (.inr (.inr (.inr (.inr op)))) hoK hoP rfl rfl (.var .zero))
      (.ret _)

theorem sameOpComp_liftE (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      SameOpComp
        (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) e)
        (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)
  | _, _, .var v => .ret (.var v)
  | _, _, .unit => .ret .unit
  | _, _, .bool b => .ret (.bool b)
  | _, _, .nat n => .ret (.nat n)
  | _, _, .none => .ret .none
  | _, _, .nil => .ret .nil
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 a) (.ret _))
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 a)
        (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 b).renameM _) (.ret _)))
  | _, _, .ite c a b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 c)
        (.ite (.var .zero)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 a).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 b).renameM _)))
  | _, _, .caseOpt e n s =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (.caseOpt (.var .zero)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 n).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 s).renameM _)))
  | _, _, .caseSum e l r =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (.caseSum (.var .zero)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 l).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 r).renameM _)))
  | _, _, .letE e b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (sameOpComp_liftE S ℓ Pt MP w hw0 b))
  | _, _, .findB K l p =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.findM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 p).renameM _)))
  | _, _, .anyB K l p =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.anyM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 p).renameM _)))
  | _, _, .mapB K l f =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.mapM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 f).renameM _)))
  | _, _, .foldrB K l z f =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.bind (.foldM K (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 z).renameM _)
            (.foldM K (.var (.succ .zero)) (.var .zero)
              ((sameOpComp_liftE S ℓ Pt MP w hw0 f).renameM _)))))
  | _, _, .tset m i a =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 m)
        (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 i).renameM _)
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 a).renameM _) (.ret _))))
  | _, _, .op o a => by
      have iha := sameOpComp_liftE S ℓ Pt MP w hw0 a
      by_cases hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true
      · have hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true := by
          rw [modelRawTbl_isSome] at hoK ⊢; exact hoK
        have hLK : liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) (.op o a) =
          .bind (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) a)
            (.bind (.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) (.var .zero))
              (.ret (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).postE _))) := by
          dsimp only [liftE]; exact dite_true hoK
        have hLP : liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (.op o a) =
          .bind (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) a)
            (.bind (.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) (.var .zero))
              (.ret (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).postE _))) := by
          dsimp only [liftE]; exact dite_true hoP
        exact hLK.symm ▸ hLP.symm ▸ .bind iha (sameOpComp_tabled_op_tail o hoK hoP)
      · have hoKf : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = false :=
          Bool.eq_false_iff.2 hoK
        have hoPf : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = false := by
          rw [modelRawTbl_isSome] at hoKf ⊢; exact hoKf
        have hLK : liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) (.op o a) =
          guardQ (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a)
            (.bind (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
              (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) a) (.ret (.op o (.var .zero)))) := by
          dsimp only [liftE]; simp only [hoKf, Bool.false_eq_true, ↓reduceDIte]
        have hLP : liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (.op o a) =
          guardQ (modelRawTbl ℓ Pt (SessG ℓ) MP) (.op o a)
            (.bind (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) a) (.ret (.op o (.var .zero)))) := by
          dsimp only [liftE]; simp only [hoPf, Bool.false_eq_true, ↓reduceDIte]
        exact hLK.symm ▸ hLP.symm ▸ sameOpComp_guardQ _ (.bind iha (.ret _))

/-- Target-query-free structural identity between `e2eKeyIndTargetIface S ℓ Pt` and
`e2eSessionTargetIface ℓ Pt` computations (omitting `.query`). -/
inductive SameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
      Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t →
      Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t → Prop
  | ret {Γ t} (e : Expr (KO ℓ MP) Γ t) : SameKeySessNoQ (.ret e) (.ret e)
  | sample {Γ} (s : (atomicBaseSamplers ℓ Pt).Samp)
      (e : Expr (KO ℓ MP) Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
      SameKeySessNoQ (t := (atomicBaseSamplers ℓ Pt).sTy s)
        (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e)
        (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e)
  | bind {Γ a b} {cK cP kK kP} :
      SameKeySessNoQ (Γ := Γ) (t := a) cK cP →
      SameKeySessNoQ (Γ := a :: Γ) (t := b) kK kP →
      SameKeySessNoQ (.bind cK kK) (.bind cP kP)
  | ite {Γ t} (b : Expr (KO ℓ MP) Γ .bool) {cK cP dK dP} :
      SameKeySessNoQ (Γ := Γ) (t := t) cK cP →
      SameKeySessNoQ (Γ := Γ) (t := t) dK dP →
      SameKeySessNoQ (.ite b cK dK) (.ite b cP dP)
  | caseOpt {Γ a t} (e : Expr (KO ℓ MP) Γ (.opt a)) {nK nP sK sP} :
      SameKeySessNoQ (Γ := Γ) (t := t) nK nP →
      SameKeySessNoQ (Γ := a :: Γ) (t := t) sK sP →
      SameKeySessNoQ (.caseOpt e nK sK) (.caseOpt e nP sP)
  | caseSum {Γ a b t} (e : Expr (KO ℓ MP) Γ (.sum a b)) {lK lP rK rP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := t) lK lP →
      SameKeySessNoQ (Γ := b :: Γ) (t := t) rK rP →
      SameKeySessNoQ (.caseSum e lK rK) (.caseSum e lP rP)
  | iter {Γ t} (n : ℕ) (e : Expr (KO ℓ MP) Γ t) {bK bP} :
      SameKeySessNoQ (Γ := t :: Γ) (t := t) bK bP →
      SameKeySessNoQ (.iter n e bK) (.iter n e bP)
  | findM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP →
      SameKeySessNoQ (.findM K l pK) (.findM K l pP)
  | anyM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP →
      SameKeySessNoQ (.anyM K l pK) (.anyM K l pP)
  | mapM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {fK fP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := b) fK fP →
      SameKeySessNoQ (.mapM K l fK) (.mapM K l fP)
  | consumeFirstM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP}
      (mk : Expr (KO ℓ MP) (a :: Γ) a) :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP →
      SameKeySessNoQ (.consumeFirstM K l pK mk) (.consumeFirstM K l pP mk)
  | foldM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) (z : Expr (KO ℓ MP) Γ b) {fK fP} :
      SameKeySessNoQ (Γ := a :: b :: Γ) (t := b) fK fP →
      SameKeySessNoQ (.foldM K l z fK) (.foldM K l z fP)

theorem sameOpComp_lower_of_sameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (h : SameKeySessNoQ cK cP) :
    SameOpComp (lowerKindOpC S ℓ Pt MP w hw0 cK) (lowerPrefixOpC ℓ Pt MP w hw0 cP) := by
  induction h with
  | ret e => exact sameOpComp_liftE S ℓ Pt MP w hw0 e
  | sample s e =>
      by_cases hqP : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
      · have hqK : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true :=
          (qFree_sess_eq_kind S ℓ Pt MP e).symm.trans hqP
        have hLK : lowerKindOpC S ℓ Pt MP w hw0
            (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e) =
            Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s e := by
          dsimp only [lowerKindOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_false Bool.false_ne_true).trans (ite_true _ _ hqK)
        have hLP : lowerPrefixOpC ℓ Pt MP w hw0
            (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e) =
            Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s e := by
          dsimp only [lowerPrefixOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_false Bool.false_ne_true).trans (ite_true _ _ hqP)
        exact hLK.symm ▸ hLP.symm ▸ .sample s e
      · have hqK : ¬ qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true :=
          fun h => hqP ((qFree_sess_eq_kind S ℓ Pt MP e).trans h)
        have hLK : lowerKindOpC S ℓ Pt MP w hw0
            (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e) =
            .bind (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
              (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) e)
              (Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s (.var .zero)) := by
          dsimp only [lowerKindOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_false Bool.false_ne_true).trans (ite_false _ _ hqK)
        have hLP : lowerPrefixOpC ℓ Pt MP w hw0
            (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e) =
            .bind (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)
              (Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s (.var .zero)) := by
          dsimp only [lowerPrefixOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_false Bool.false_ne_true).trans (ite_false _ _ hqP)
        exact hLK.symm ▸ hLP.symm ▸
          .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e) (.sample s (.var .zero))
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | ite b _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP b]
      split_ifs
      · exact .ite b ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 b)
          (.ite (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]
      split_ifs
      · exact .caseOpt e ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
          (.caseOpt (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]
      split_ifs
      · exact .caseSum e ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
          (.caseSum (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | iter n e _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]
      split_ifs
      · exact .iter n e ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e) (.iter n (.var .zero) (ih.renameM _))
  | findM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]
      split_ifs
      · exact .findM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.findM K (.var .zero) (ih.renameM _))
  | anyM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]
      split_ifs
      · exact .anyM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.anyM K (.var .zero) (ih.renameM _))
  | mapM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]
      split_ifs
      · exact .mapM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.mapM K (.var .zero) (ih.renameM _))
  | consumeFirstM K l mk _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l, qFree_sess_eq_kind S ℓ Pt MP mk]
      split_ifs
      · exact .consumeFirstM K l mk ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
          (.bind (.mapM K (.var .zero)
              (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 mk).renameM _) (.ret _)))
            (.bind (.consumeFirstM K (.var .zero) _ (.bind (.ret _) (ih.renameM _)))
              (.ret _)))
  | foldM K l z _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l, qFree_sess_eq_kind S ℓ Pt MP z]
      split_ifs
      · exact .foldM K l z ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 z).renameM _)
            (.foldM K (.var (.succ .zero)) (.var .zero) (ih.renameM _)))

private theorem mem_gsupp_castComp_iff {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) (y : t₂.denote) :
    y ∈ gsupp I₀ A₀ (wireEval (castComp h c) ρ) ↔
      (h.symm ▸ y) ∈ gsupp I₀ A₀ (wireEval c ρ) := by
  cases h; rfl

theorem gsupp_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ) :
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval cP ρ) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK)) (wireEval cK ρ) := by
  induction h with
  | ret e =>
      intro v hv
      simpa [wireEval, gsupp] using hv
  | sample s e =>
      intro v hv
      have hP := gsupp_wireCoins_eq (I := prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        ((prefixOpIface ℓ Pt MP w hw0).smp.samp s (e.eval ρ))
      have hK := gsupp_wireCoins_eq (I := kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        ((kindOpIface S ℓ Pt MP w hw0).smp.samp s (e.eval ρ))
      exact Eq.mp (congrArg (v ∈ ·) (hP.trans hK.symm)) hv
  | query_op o hoK hoP hK hP e =>
      intro y hy
      let yP : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw).denote := hP.symm ▸ y
      let yK : (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote := hK.symm ▸ y
      have hyP : yP ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e) ρ) :=
        (mem_gsupp_castComp_iff hP _ ρ y).1 hy
      have hyA : A (.inl (.inl ⟨o, hoP⟩)) (e.eval ρ) yP :=
        (mem_gsupp_query_iff (AnsPred.inl A) (.inl ⟨o, hoP⟩) e ρ yP).1 hyP
      have hhyK : HEq yK y := by dsimp only [yK]; subst hK; rfl
      have hhyP : HEq yP y := by dsimp only [yP]; subst hP; rfl
      have hyB : compKindAnsPred S ℓ Pt MP w hw0 capK (.inl (.inl ⟨o, hoK⟩)) (e.eval ρ) yK :=
        mprimGuardOn_imp_compKindAnsPred capK hA o hoK hoP (e.eval ρ) yK yP
          (hhyK.trans hhyP.symm) hyA
      have hyK : yK ∈ gsupp (kindOpIface S ℓ Pt MP w hw0)
          (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
          (wireEval (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e) ρ) :=
        (mem_gsupp_query_iff (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
          (.inl ⟨o, hoK⟩) e ρ yK).2 hyB
      exact (mem_gsupp_castComp_iff hK _ ρ y).2 hyK
  | bind _ _ ih1 ih2 =>
      intro v hv
      dsimp only [wireEval] at hv ⊢
      rw [mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨x, hx, hv'⟩ := hv
      exact ⟨x, ih1 ρ hx, ih2 (.cons x ρ) hv'⟩
  | ite b _ _ ih1 ih2 =>
      dsimp only [wireEval]
      cases b.eval ρ
      · exact ih2 ρ
      · exact ih1 ρ
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [wireEval]
      cases e.eval ρ with
      | none => exact ih1 ρ
      | some x => exact ih2 (.cons x ρ)
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [wireEval]
      cases e.eval ρ with
      | inl x => exact ih1 (.cons x ρ)
      | inr x => exact ih2 (.cons x ρ)
  | iter n e hsub ih =>
      rename_i bK bP
      dsimp only [wireEval]
      have hloop : ∀ k a,
          gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
            (iterM (fun x => wireEval bP (.cons x ρ)) k a) ⊆
          gsupp (kindOpIface S ℓ Pt MP w hw0)
            (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
            (iterM (fun x => wireEval bK (.cons x ρ)) k a) := by
        intro k
        induction k with
        | zero => intro a v hv; simpa [iterM, gsupp] using hv
        | succ k' ihk =>
            intro a v hv
            rw [iterM_succ', mem_gsupp_bind_iff] at hv
            rw [iterM_succ', mem_gsupp_bind_iff]
            obtain ⟨x, hx, hv'⟩ := hv
            exact ⟨x, ihk a hx, ih (.cons x ρ) hv'⟩
      exact hloop n (e.eval ρ)
  | findM K l _ ih =>
      dsimp only [wireEval]
      induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [findML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv
          dsimp only [findML] at hv ⊢
          rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv
          refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b
          · exact ihxs hv'
          · simpa [gsupp] using hv'
  | anyM K l _ ih =>
      dsimp only [wireEval]
      induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [anyML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv
          dsimp only [anyML] at hv ⊢
          rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv
          refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b
          · exact ihxs hv'
          · simpa [gsupp] using hv'
  | mapM K l _ ih =>
      dsimp only [wireEval]
      induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [mapML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv
          dsimp only [mapML] at hv ⊢
          rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨y, hy, hv1⟩ := hv
          rw [mem_gsupp_bind_iff] at hv1
          obtain ⟨ys, hys, hv2⟩ := hv1
          refine ⟨y, ih (.cons x ρ) hy, ?_⟩
          rw [mem_gsupp_bind_iff]
          exact ⟨ys, ihxs hys, by simpa [gsupp] using hv2⟩
  | consumeFirstM K l mk _ ih =>
      dsimp only [wireEval]
      induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [consumeFirstML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv
          dsimp only [consumeFirstML] at hv ⊢
          rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv
          refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b
          · change v ∈ gsupp _ _ (consumeFirstML _ _ xs >>= _) at hv' ⊢
            obtain ⟨z, hz, hv2⟩ := mem_gsupp_bind_iff.1 hv'
            exact mem_gsupp_bind_iff.2 ⟨z, ihxs hz, by simpa [gsupp] using hv2⟩
          · simpa [gsupp] using hv'
  | foldM K l z hsub ih =>
      rename_i fK fP
      dsimp only [wireEval]
      have hloop : ∀ xs acc,
          gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
            (foldML (fun x a => wireEval fP (.cons x (.cons a ρ))) acc xs) ⊆
          gsupp (kindOpIface S ℓ Pt MP w hw0)
            (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
            (foldML (fun x a => wireEval fK (.cons x (.cons a ρ))) acc xs) := by
        intro xs
        induction xs with
        | nil => intro acc v hv; simpa [foldML, gsupp] using hv
        | cons x xs' ihxs =>
            intro acc v hv
            dsimp only [foldML] at hv ⊢
            rw [mem_gsupp_bind_iff] at hv ⊢
            obtain ⟨acc', hacc', hv'⟩ := hv
            exact ⟨acc', ih (.cons x (.cons acc ρ)) hacc', ihxs acc' hv'⟩
      exact hloop ((l.eval ρ).take K) (z.eval ρ)

/-- **One-shot `KSuppNF` → `PSuppNF` interface-swap theorem** for target-query-free computations. -/
theorem pSuppNF_of_kSuppNF_sameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hSame : SameKeySessNoQ cK cP)
    (hK : KSuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P cK R) :
    PSuppNF ℓ Pt MP w hw0 A P cP R := by
  intro ρ hP y hy
  have hyK : y ∈ gsupp (kindOpIface S ℓ Pt MP w hw0)
      (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
      (wireEval (lowerKindOpC S ℓ Pt MP w hw0 cK) ρ) :=
    gsupp_sameOpComp_subset capK hA (sameOpComp_lower_of_sameKeySessNoQ hSame) ρ hy
  rw [← gsupp_lowerKindC_eq] at hyK
  exact hK ρ hP y hyK

/-! ### `SameKeySessNoQ` across `haltedStepLocalSmGenC` -/

theorem SameKeySessNoQ.renComp {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (h : SameKeySessNoQ cK cP) (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    SameKeySessNoQ (renComp ξ cK) (renComp ξ cP) := by
  induction h generalizing Δ with
  | ret e => exact .ret _
  | sample s e => exact .sample s _
  | bind _ _ ih1 ih2 => exact .bind (ih1 ξ) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact .ite _ (ih1 ξ) (ih2 ξ)
  | caseOpt _ _ _ ih1 ih2 => exact .caseOpt _ (ih1 ξ) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact .caseSum _ (ih1 _) (ih2 _)
  | iter n _ _ ih => exact .iter n _ (ih _)
  | findM K _ _ ih => exact .findM K _ (ih _)
  | anyM K _ _ ih => exact .anyM K _ (ih _)
  | mapM K _ _ ih => exact .mapM K _ (ih _)
  | consumeFirstM K _ _ _ ih => exact .consumeFirstM K _ _ (ih _)
  | foldM K _ _ _ ih => exact .foldM K _ _ (ih _)

private theorem sameKeySessNoQ_liftSampleComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag E2EUnifBase) (a : Expr (KO ℓ MP) Γ .unit) :
    SameKeySessNoQ
      (liftSampleComp (e2eKeyIndTargetIface S ℓ Pt) rfl s a)
      (liftSampleComp (e2eSessionTargetIface ℓ Pt) rfl s a) := by
  rcases s with _ | N | (_ | _) <;> exact .sample _ a

private theorem sameKeySessNoQ_liftE2ECoinComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t),
      SameKeySessNoQ
        (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c)
        (liftE2ECoinComp (e2eSessionTargetIface ℓ Pt) rfl c)
  | _, _, .ret _ => .ret _
  | _, _, .bind c k =>
      .bind (sameKeySessNoQ_liftE2ECoinComp c) (sameKeySessNoQ_liftE2ECoinComp k)
  | _, _, .ite _ t f =>
      .ite _ (sameKeySessNoQ_liftE2ECoinComp t) (sameKeySessNoQ_liftE2ECoinComp f)
  | _, _, .caseOpt _ n s =>
      .caseOpt _ (sameKeySessNoQ_liftE2ECoinComp n) (sameKeySessNoQ_liftE2ECoinComp s)
  | _, _, .caseSum _ l r =>
      .caseSum _ (sameKeySessNoQ_liftE2ECoinComp l) (sameKeySessNoQ_liftE2ECoinComp r)
  | _, _, .query q _ => nomatch q
  | _, _, .sample s a => sameKeySessNoQ_liftSampleComp s (liftE2EExpr a)
  | _, _, .iter K _ step => .iter K _ (sameKeySessNoQ_liftE2ECoinComp step)
  | _, _, .findM K _ p => .findM K _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .anyM K _ p => .anyM K _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .mapM K _ f => .mapM K _ (sameKeySessNoQ_liftE2ECoinComp f)
  | _, _, .consumeFirstM K _ p _ => .consumeFirstM K _ _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .foldM K _ _ step => .foldM K _ _ (sameKeySessNoQ_liftE2ECoinComp step)

private theorem sameKeySessNoQ_appLiftC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) :
    SameKeySessNoQ
      (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl c argE)
      (appLiftC (e2eSessionTargetIface ℓ Pt) rfl c argE) :=
  .bind (.ret argE) ((sameKeySessNoQ_liftE2ECoinComp c).renComp _)

private theorem sameKeySessNoQ_swapChunk64StepC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt}
    (emb : KemTrackOpEmbed ℓ Pt MP.sp.C MP.sp.K (KO ℓ MP))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    SameKeySessNoQ
      (swapChunk64StepC emb (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Γ))
      (swapChunk64StepC emb (I := e2eSessionTargetIface ℓ Pt) (Γ := Γ)) :=
  .ite _ (.bind (.iter 32 _ (.ret _)) (.ret _)) (.ret _)

private theorem sameKeySessNoQ_issue1275FixEsC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt}
    (emb : KemTrackOpEmbed ℓ Pt MP.sp.C MP.sp.K (KO ℓ MP))
    {Γ : List (Ty (atomicSig ℓ Pt))} (esE : Expr (KO ℓ MP) Γ (B 2080)) :
    SameKeySessNoQ
      (issue1275FixEsC emb (I := e2eKeyIndTargetIface S ℓ Pt) esE)
      (issue1275FixEsC emb (I := e2eSessionTargetIface ℓ Pt) esE) :=
  .bind (.ret esE)
    (.bind (.iter 256 _ (.ret _))
      (.ite _ (.bind (.iter 32 _ (sameKeySessNoQ_swapChunk64StepC emb)) (.ret _)) (.ret _)))

private theorem sameKeySessNoQ_honestExchangeFailsC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt}
    (emb : KemTrackOpEmbed ℓ Pt MP.sp.C MP.sp.K (KO ℓ MP))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (seedE : Expr (KO ℓ MP) Γ BV512) (randE : Expr (KO ℓ MP) Γ BV256) :
    SameKeySessNoQ
      (honestExchangeFailsC emb (I := e2eKeyIndTargetIface S ℓ Pt) seedE randE)
      (honestExchangeFailsC emb (I := e2eSessionTargetIface ℓ Pt) seedE randE) :=
  .bind (.ret _)
    (.caseOpt _ (.ret _)
      (.ite _ (.ret _)
        (.bind (sameKeySessNoQ_issue1275FixEsC emb _) (.ret _))))

private theorem sameKeySessNoQ_nextKemCandC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt}
    (emb : KemTrackOpEmbed ℓ Pt MP.sp.C MP.sp.K (KO ℓ MP))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (trE : Expr (KO ℓ MP) Γ _) (qBE : Expr (KO ℓ MP) Γ .bool) (rqE : Expr (KO ℓ MP) Γ BV512) :
    SameKeySessNoQ
      (nextKemCandC emb (I := e2eKeyIndTargetIface S ℓ Pt) trE qBE rqE)
      (nextKemCandC emb (I := e2eSessionTargetIface ℓ Pt) trE qBE rqE) :=
  .bind (.ret _)
    (.caseOpt _
      (.ite _
        (.caseSum _ (.ret _)
          (.caseSum _ (.bind (sameKeySessNoQ_honestExchangeFailsC emb _ _) (.ret _)) (.ret _)))
        (.ret _))
      (.ret _))

private theorem sameKeySessNoQ_stepKemFailSendAtomicC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (trE : Expr (KO ℓ MP) Γ _) (qBE : Expr (KO ℓ MP) Γ .bool) (rqE : Expr (KO ℓ MP) Γ BV512) :
    SameKeySessNoQ
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) q (I := e2eKeyIndTargetIface S ℓ Pt)
        trE qBE rqE)
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) q (I := e2eSessionTargetIface ℓ Pt)
        trE qBE rqE) :=
  .bind (.bind (.ret _) (.bind (sameKeySessNoQ_nextKemCandC _ _ _ _) (.ret _))) (.ret _)

private theorem sameKeySessNoQ_finishHaltedSendBodyC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} :
    SameKeySessNoQ
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δctx))
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eSessionTargetIface ℓ Pt) q (Δctx := Δctx)) :=
  .caseOpt _ (.ret _)
    (.bind (sameKeySessNoQ_stepKemFailSendAtomicC q _ _ _) (.ite _ (.ret _) (.ret _)))

private theorem sameKeySessNoQ_recvTailC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ _) :
    SameKeySessNoQ
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      ((stOps ℓ MP).recvTailC (e2eSessionTargetIface ℓ Pt) rfl q qep gsE shE tailE) :=
  .bind (.ret _)
    (.caseSum _
      (.bind (.ret _)
        (.bind (.ret _)
          (.bind (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _)
              (.bind (.ret _)
                ((sameKeySessNoQ_liftE2ECoinComp
                  (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q)).renComp
                  (fun {_} => wk5Ren))))))))
            (.ret _))))
      (.caseSum _
        (.bind (.ret _)
          (.bind (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _)
              (.bind (.ret _) (.bind (.ret _)
                ((sameKeySessNoQ_liftE2ECoinComp
                  (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep)).renComp
                  (fun {_} => wk6Ren)))))))))
            (.ret _)))
        (.bind (.ret _)
          (.bind (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _) (.bind (.ret _)
              (.bind (.ret _) (.bind (.ret _)
                ((sameKeySessNoQ_liftE2ECoinComp
                  (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q)).renComp
                  (fun {_} => wk6Ren)))))))))
            (.ret _)))))

/-- Full syntactic query-freedom & structural correspondence of `haltedStepLocalSmGenC` between
`e2eKeyIndTargetIface S ℓ Pt` and `e2eSessionTargetIface ℓ Pt`. -/
theorem sameKeySessNoQ_haltedStepLocalSmGenC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} (b : QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt)) :
    SameKeySessNoQ
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
        σHE idxE sqE)
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl b qSt qI qep
        σHE idxE sqE) :=
  .bind (.ret _)
    (.bind (.ret _)
      (.caseSum _ (.ret _)
        (.bind (.ret _)
          (.bind
            (.caseSum _
              (.bind (.ret _)
                (.bind (sameKeySessNoQ_appLiftC _ _)
                  (.bind (.ret _) (sameKeySessNoQ_finishHaltedSendBodyC qI))))
              (.caseSum _
                (.bind (.ret _)
                  (.bind (sameKeySessNoQ_appLiftC _ _)
                    (.bind (.ret _) (sameKeySessNoQ_finishHaltedSendBodyC qI))))
                (sameKeySessNoQ_recvTailC qI (min qep (qI + 4)) _ _ _)))
            (.ret _)))))

end InterfaceSwap

/-! ## §2. `haltedStepLocalSmGenC` Semantic, `KindGsInv`, & `PrefixHandleAnsPost` Closers -/

section LocalDrStep

/-! ### §2.1. Pure `drvSt`-preservation across `prepLocalSmE2EE` (`inl`) and `finishLocalSmE2EE` -/

section DrvTailEq

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

@[expose] def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem prepLocalSmE2EE_inl_tail (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.2.2.2.2.2.2 = x.1.2.2.2.2.2 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨mt, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨fq, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  exact (Sum.inr_ne_inl h).elim

private theorem appLiftPrep_inl_tail (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt)
      (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.2.2 = (argE.eval ρ).1.2.2.2.2.2 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr p => rw [hr] at h; cases h
  | inl p =>
      rw [hr] at h
      have hp : liftVal (Pt := Pt) p = pa := Sum.inl.inj h
      subst hp
      have ht := prepLocalSmE2EE_inl_tail qStart nCorr nPrins x p hr
      obtain ⟨_, b0, cp, adv, insts, metas, rest⟩ := p
      obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, _⟩ := x
      dsimp only at ht
      subst ht
      rfl

private theorem finishLocalSmE2EE_tail (qStart : ℕ) (x : (finishLocalSmInTy S ℓ).denote) :
    ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart).eval (.cons x .nil)).2.2.2.2.2 = x.1.2.2.2.2.2 := rfl

private theorem appLiftFinish_tail (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)))
    (ρ : Env Γ) :
    ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.2.2 =
      (argE.eval ρ).1.2.2.2.2.2 := by
  have hx : argE.eval ρ = liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ)) :=
    (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hf := finishLocalSmE2EE_tail (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    qStart x
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) qStart).eval (.cons x .nil) = s' at hf ⊢
  obtain ⟨b0, cp, adv, insts, metas, rest⟩ := s'
  obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, _⟩ := x
  dsimp only at hf
  subst hf
  rfl

end DrvTailEq

/-! ### §2.2. Send/receive ciphertext slot bound & `Sat ... (prefixAnsShpSm ℓ u)` -/

section SmAnsShape

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem kT_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Every ciphertext returned by `finishHaltedSendBodyC` is prepended to `y.2.2.2` (`honestWires`). -/
private theorem finishHaltedSendBody_wire_mem (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop} :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δctx))
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET_loc _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h)
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ _ ct hct => ?_)
      rcases ρ with _ | ⟨y0, _ | ⟨v, _ | ⟨x, _⟩⟩⟩
      dsimp only [prependHonestWireAtomicE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE, Expr.eval, Expr.v0,
        Expr.v1, Expr.v2, Env.get] at hct ⊢
      obtain rfl := Option.some.inj hct
      exact ⟨x.2.2.2, List.mem_cons_self⟩

private theorem trArm_wire_mem (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) :=
  KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _)
    (finishHaltedSendBody_wire_mem q)))

private theorem chArm_wire_mem (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) :=
  KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _)
    (finishHaltedSendBody_wire_mem q)))

private theorem dlCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => y.1.1 = none) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
  · refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET_loc _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
    · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET_loc _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
      · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem ijCore_wire_none (q qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt)
        [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => y.1.1 = none) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET_loc _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
      · refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
        · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
        · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem crCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt)
        [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => y.1.1 = none) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)
  · exact KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem recvTail_wire_none (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => y.1.1 = none) := by
  change KSuppNF S ℓ MP w hw A P
    (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
    (fun _ y => y.1.1 = none)
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
  refine KSuppNF.caseSum_pure _ ?_ ?_ ?_
  · trivial
  · unfold haltedDrDlArmC runLiftedDlCore
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    refine KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none)
      ?_ ?_
    · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.renComp wk5Ren (dlCore_wire_none q) fun ρ' _ => ?_
      exact ⟨.cons (envHd ρ') (.cons (envHd (envTl ρ')) (.cons (envHd (envTl (envTl ρ')))
        (.cons (envHd (envTl (envTl (envTl ρ'))))
          (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil)))),
        trivial, get_wk5Ren ρ', fun _ hy => hy⟩
    · refine KSuppNF.ret
        (KESuppNF.pair
          (Ra := fun _ (a : (atomicSmRT ℓ Pt).denote) => a.1 = none)
          (Rb := fun _ _ => True)
          (KESuppNF.of_qFree rfl fun ρ hp => by
            rcases ρ with _ | ⟨y0, _⟩
            exact hp.2)
          (kET_loc _)
          fun _ _ _ _ h1 _ => h1)
  · refine KSuppNF.caseSum_pure _ ?_ ?_ ?_
    · trivial
    · unfold haltedDrIjArmC runLiftedIjCore
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind
        (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none)
        ?_ ?_
      · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.renComp wk6Ren (ijCore_wire_none q qep) fun ρ' _ => ?_
        rcases ρ' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, ρrest⟩⟩⟩⟩⟩⟩
        exact ⟨.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))),
          trivial, get_wk6Ren a0 a1 a2 a3 a4 a5 ρrest, fun _ hy => hy⟩
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        rcases ρ with _ | ⟨y0, _⟩
        exact hp.2
    · unfold haltedDrCrArmC runLiftedCrCore
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
      refine KSuppNF.bind
        (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none)
        ?_ ?_
      · refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
        refine KSuppNF.renComp wk6Ren (crCore_wire_none q) fun ρ' _ => ?_
        rcases ρ' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, ρrest⟩⟩⟩⟩⟩⟩
        exact ⟨.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))),
          trivial, get_wk6Ren a0 a1 a2 a3 a4 a5 ρrest, fun _ hy => hy⟩
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        rcases ρ with _ | ⟨y0, _⟩
        exact hp.2

/-- Derives `Sat (aEnc ℓ Pt) _ (prefixAnsShpSm ℓ u) a` from `PrefixAnsSemSm ℓ u a` and
`∀ ct, a.1 = some ct → ct.length ≤ 2 * ℓ + 130000` whenever `u ≤ 2 ^ 144`. -/
theorem sat_prefixAnsShpSm_of_sem {u : ℕ} (hu : u ≤ 2 ^ 144)
    {a : (atomicSmRT ℓ Pt).denote}
    (hwire : ∀ ct, a.1 = some ct → ct.length ≤ 2 * ℓ + 130000)
    (hsem : PrefixAnsSemSm ℓ u a) :
    Sat (aEnc ℓ Pt) (atomicSmRT ℓ Pt) (prefixAnsShpSm ℓ u) a := by
  rcases a with ⟨wOpt, rOpt, gOpt⟩
  have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have e25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rcases wOpt with _ | ct
    · trivial
    · have hct := hwire ct rfl
      refine ⟨?_, ?_⟩
      · change (ct.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21
        omega
      · change (aEnc ℓ Pt (.bytes 32) ct).length ≤ 9 * (2 * ℓ + 2 ^ 21) + 1
        rw [aEnc_bytes_length]
        omega
  · rcases rOpt with _ | (⟨⟩ | ⟨t, i, mOpt⟩)
    · trivial
    · trivial
    · obtain ⟨ht, hi⟩ := hsem.1 t i mOpt rfl
      refine ⟨Nat.le_trans ht (Nat.add_le_add_left (by decide : 1 ≤ 2 ^ 32) u),
        Nat.le_trans hi (Nat.le_add_left (2 ^ 32) u), ?_⟩
      · rcases mOpt with _ | m
        · trivial
        · refine ⟨?_, ?_⟩
          · change ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21
            omega
          · change (aEnc ℓ Pt .plain m).length ≤ 18 * ℓ + 2 ^ 25
            have hm : (aEnc ℓ Pt .plain m).length = 8 * ℓ := vector_bv8_length (n := ℓ) m
            rw [hm]
            omega
  · rcases gOpt with _ | g
    · trivial
    · exact gsWFW_sat_ghostSt hu (hsem.2 g rfl)

end SmAnsShape

/-! ### §2.3. `KindGsInv` & `PrefixStateSem` Conjunctive Walk on `haltedStepLocalSmGenC` -/

section ConjunctiveWalk

private theorem prefixStateSem_to_kindReachSem1 {S : Setup} {ℓ : ℕ} {Pt : Type}
    {b : QueryBudget} {qStart u : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixStateSem S ℓ b qStart u s) :
    KindReachSem S ℓ b qStart (u + 1) 1 s :=
  ⟨by omega,
   by simpa only [Nat.add_sub_cancel] using h.2.1,
   h.2.2.1,
   h.2.2.2⟩

private theorem prefixStateSem_of_kindReachSem0 {S : Setup} {ℓ : ℕ} {Pt : Type}
    {b : QueryBudget} {qStart u : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hkl : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1)
    (h : KindReachSem S ℓ b qStart (u + 1) 0 s) :
    PrefixStateSem S ℓ b qStart (u + 1) s :=
  ⟨hkl,
   by simpa only [Nat.sub_zero] using h.2.1,
   h.2.2.1,
   h.2.2.2⟩

private theorem kindGsInv_inl {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    (ans : (liftTy (Pt := Pt)
      (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (po : (prepOutAT S ℓ Pt).denote) (top : (topT S ℓ Pt).denote)
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (.cons top ρ))
    (hinl : po = .inl ans) :
    KindGsInv S ℓ
      ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  rw [hinl] at hpo
  have hdr := HaltedKindStepSem.stepReach_inl (Pt := Pt) (MP := MP) b qStart 1 0 ans po top ρ
  have _ := hdr
  -- Extract `insts` equality directly via `prepLocalSmE2EE`:
  have hinsts : ans.2.2.2.2.1 = (ρ.get (.succ .zero)).1.2.2.2.1 := by
    have hx := liftVal_unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ)
      (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ)))
    have hpo' := hpo.symm
    unfold prepE at hpo'
    rw [(stOps ℓ MP).appLiftE_eval _ _ (.cons top ρ) _ hx.symm] at hpo'
    have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
        (ρ.get (.succ .zero)).1 := by
      change top.1.1 = _; rw [htop]; rfl
    rw [← harg, ← hx]
    generalize unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ)
      (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))) = x at hpo' ⊢
    cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (nInstOf S (onlineClampedBudget b) qStart)
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).eval (.cons x .nil) with
    | inr p => rw [hr] at hpo'; cases hpo'
    | inl p =>
        rw [hr] at hpo'
        have hp : liftVal (Pt := Pt) p = ans := Sum.inl.inj hpo'
        subst hp
        have hi : p.2.2.2.2.1 = x.1.2.2.2.1 := by
          unfold prepLocalSmE2EE at hr
          rcases ite_inv hr with h | h
          · obtain rfl := Sum.inl.inj h; rfl
          rcases caseOpt_inv h with h | ⟨_, -, h⟩
          · obtain rfl := Sum.inl.inj h; rfl
          rcases caseOpt_inv h with h | ⟨_, -, h⟩
          · obtain rfl := Sum.inl.inj h; rfl
          rcases ite_inv h with h | h
          · obtain rfl := Sum.inl.inj h; rfl
          rcases caseOpt_inv h with h | ⟨_, -, h⟩
          · obtain rfl := Sum.inl.inj h; rfl
          rcases caseOpt_inv h with h | ⟨_, -, h⟩
          · obtain rfl := Sum.inl.inj h; rfl
          exact (Sum.inr_ne_inl h).elim
        obtain ⟨_, b0, cp, adv, insts, metas, rest⟩ := p
        obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, _⟩ := x
        dsimp only at hi
        exact congrArg (List.map (liftVal (Pt := Pt))) hi
  unfold KindGsInv at hGs ⊢
  intro d hd
  change d ∈ ans.2.2.2.2.1 at hd
  rw [hinsts] at hd
  exact hGs d hd

private theorem stepArmPre_active_gsTransWF {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qStart : ℕ) {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    {RT : Env _ → (sessHTy ℓ Pt).denote → Prop}
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P RT (onlineClampedBudget b) qStart ρ4) :
    GsTransWF ℓ (envHd (envTl ρ4)).1 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, -⟩ :=
    (stepArmPre_cons P RT (onlineClampedBudget b) qStart sh act po top ρ).1 h4
  rw [hinr] at hpo
  obtain ⟨hmem, hslot⟩ :=
    appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ (.cons top ρ) act hpo.symm
  have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by
    change top.1.1 = _; rw [htop]; rfl
  rw [hs] at hmem
  exact hGs ρ hPρ act.2.2.1 hmem act.1 hslot

private theorem foldr_set_mem_list {α : Type} (L i : ℕ) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if decide (acc.1 + 1 + i = L) then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons, List.mem_cons] at h
      rcases h with h | h
      · by_cases hp : decide ((xs.foldr (fun x (acc : ℕ × List α) =>
            (acc.1 + 1, (if decide (acc.1 + 1 + i = L) then val else x) :: acc.2))
            (0, [])).1 + 1 + i = L) = true
        · simp only [hp, ↓reduceIte] at h
          exact Or.inl h
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          subst h
          exact Or.inr List.mem_cons_self
      · rcases foldr_set_mem_list L i val xs h with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem localListSetE_eval_mem {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ (listSetE K lE iE valE).eval ρ) :
    y = valE.eval ρ ∨ y ∈ lE.eval ρ := by
  dsimp only [listSetE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get] at hy
  rcases foldr_set_mem_list (lE.eval ρ).length (iE.eval ρ) (valE.eval ρ)
      ((lE.eval ρ).take K) hy with rfl | hin
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take hin)

private theorem eval_letE_pair4_2221 {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)}
    {tm t1 t2 t3 t4 t5 : Ty S₀}
    (mE : Expr O₀ Γ tm)
    (e1 : Expr O₀ (tm :: Γ) t1) (e2 : Expr O₀ (tm :: Γ) t2)
    (e3 : Expr O₀ (tm :: Γ) t3) (e4 : Expr O₀ (tm :: Γ) t4)
    (e5 : Expr O₀ (tm :: Γ) t5) (ρ : Env Γ) :
    ((Expr.letE mE (.pair e1 (.pair e2 (.pair e3 (.pair e4 e5))))).eval ρ).2.2.2.1 =
      e4.eval (.cons (mE.eval ρ) ρ) := rfl

private theorem kindGsInv_fin {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    {RT : Env _ → (sessHTy ℓ Pt).denote → Prop}
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P RT (onlineClampedBudget b) qStart ρ4)
    (hgs' : GsTransWF ℓ y.2.1) :
    KindGsInv S ℓ
      ((finRetE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (.cons y ρ4)).2 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, -, -, -⟩ :=
    (stepArmPre_cons P RT (onlineClampedBudget b) qStart sh act po top ρ).1 h4
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  set nInst := nInstOf S (onlineClampedBudget b) qStart
  let argE : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v4))
      (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2))
          (.pair (.fst (.snd .v2))
            (.pair (.fst .v0) (.fst (.snd .v0))))))
  let ρ5 := Env.cons y (.cons sh (.cons act (.cons po (.cons top ρ))))
  have hx : argE.eval ρ5 = liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ5)) :=
    (liftVal_unliftVal (Pt := Pt) (argE.eval ρ5)).symm
  unfold KindGsInv
  intro da hda gs hgs_mem
  change da ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst) argE).eval ρ5).2.2.2.1 at hda
  rw [(stOps ℓ MP).appLiftE_eval (finishLocalSmE2EE (S := S) nInst) argE ρ5 _ hx] at hda
  generalize hxu : unliftVal (Pt := Pt) (argE.eval ρ5) = x at hx hda
  have hmem : ∀ d' ∈ ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nInst).eval
      (.cons x .nil)).2.2.2.1,
      d'.2.2.2.2.2 = some x.2.2.2.2.2 ∨ d' ∈ x.1.2.2.2.1 := by
    intro d' hd'
    unfold finishLocalSmE2EE at hd'
    rw [eval_letE_pair4_2221] at hd'
    rcases localListSetE_eval_mem nInst _ _ _ _ hd' with rfl | hin
    · exact Or.inl rfl
    · exact Or.inr hin
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) nInst).eval (.cons x .nil) = s' at hda hmem
  obtain ⟨b0, cp, adv, insts, metas, rest⟩ := s'
  obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix0, ctx0, qf0, r0, gs'0⟩ := x
  change da ∈ List.map (liftVal (Pt := Pt)) insts at hda
  rcases List.mem_map.1 hda with ⟨d', hd', rfl⟩
  rcases hmem d' hd' with hnew | hold
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d'
    dsimp only at hnew
    subst hnew
    have hgsEq : liftVal (Pt := Pt) gs'0 = y.2.1 := by
      have := congrArg (fun z => z.2.2.2.2.2) hx
      exact this.symm
    change gs ∈ (some (liftVal (Pt := Pt) gs'0) : Option _) at hgs_mem
    cases hgs_mem
    rw [hgsEq]
    exact hgs'
  · have hold' : liftVal (Pt := Pt) d' ∈ (ρ.get (.succ .zero)).1.2.2.2.1 := by
      have h1 : (argE.eval ρ5).1 = (ρ.get (.succ .zero)).1 := by
        change top.1.1 = _; rw [htop1]
      have h2 : List.map (liftVal (Pt := Pt)) insts' = (argE.eval ρ5).1.2.2.2.1 :=
        (congrArg (fun z => z.1.2.2.2.1) hx).symm
      rw [← h1, ← h2]
      exact List.mem_map_of_mem hold
    exact hGs ρ hPρ _ hold' gs hgs_mem

/-- `GsTransWF ℓ` across `haltedDrRecvTailC`. -/
private theorem recvTail_gsTransWF {Pt : Type} [BitCodec Pt] [Zero Pt] {S : Setup} {ℓ : ℕ}
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} (hWin : RAMWordWindow w) (cap q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt))
    (hgs : ∀ ρ, P ρ → GsTransWF ℓ (gsE.eval ρ))
    (hqfG : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) gsE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) shE = true) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  change KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
    (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
    (fun _ y => GsTransWF ℓ y.2.1)
  unfold haltedDrRecvTailC
  have hqp : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (Expr.pair gsE shE) = true := by
    simp only [qFree, hqfG, hqfS, Bool.and_self]
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) =>
      GsTransWF ℓ x.1.1)
    (KSuppNF.ret (KESuppNF.pair
      (Ra := fun _ (p : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) => GsTransWF ℓ p.1)
      (Rb := fun _ _ => True)
      (KESuppNF.of_qFree hqp fun ρ hp => hgs ρ hp)
      (fun _ _ _ _ => trivial)
      fun _ _ _ _ h _ => h)) ?_
  refine KSuppNF.caseSum_pure _ ?_ ?_ ?_
  · trivial
  · refine dlArmGsTransWF (hWin := hWin) (cap := cap) q .v0
      (KESuppNF.of_qFree rfl fun ρ1 hp => ?_)
    rcases ρ1 with _ | ⟨_, _ | ⟨p0, _⟩⟩
    exact hp.1.2
  · refine KSuppNF.caseSum_pure _ ?_ ?_ ?_
    · trivial
    · refine ijArmGsTransWF (hWin := hWin) (cap := cap) q qep .v0
        (KESuppNF.of_qFree rfl fun ρ2 hp => ?_)
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨p0, _⟩⟩⟩
      exact hp.1.1.2
    · refine crArmGsTransWF (hWin := hWin) (cap := cap) q .v0
        (KESuppNF.of_qFree rfl fun ρ2 hp => ?_)
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨p0, _⟩⟩⟩
      exact hp.1.1.2

/-- **Conjunctive Kind-side `KSuppNF` walk** of `haltedStepLocalSmGenC` at `onlineClampedBudget b`:
advances `PrefixStateSem` (`u → u + 1`), preserves `KindGsInv S ℓ`, preserves the non-instance
driver tail `y.2.1.2.2.2.2.2 = s.1.2.2.2.2.2`, and proves full `PrefixHandleAnsPost ℓ (u + 1) (.inr y.1)`. -/
theorem stepLocalSm_kind_KSuppNF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qInst u : ℕ) (hu : u + 1 ≤ 2 ^ 144)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
        y.2.1.2.2.2.2.2 = (ρ.get (.succ .zero)).1.2.2.2.2.2) := by
  set bOn := onlineClampedBudget b
  have hP_kind : ∀ ρ, P ρ → 0 < u + 1 ∧ KindReachSem S ℓ b qStart (u + 1) 1 (ρ.get (.succ .zero)) :=
    fun ρ h => ⟨Nat.succ_pos u, prefixStateSem_to_kindReachSem1 (hSem ρ h)⟩
  have hRecv := drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
  refine stepGenC_KSuppNF_of_arms (MP := MP) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
    bOn qStart qInst qep P
    (fun ρ y =>
      PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
      KindGsInv S ℓ y.2 ∧
      PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
      y.2.1.2.2.2.2.2 = (ρ.get (.succ .zero)).1.2.2.2.2.2)
    (fun _ sh => ShTrackWF ℓ sh)
    (fun _ y =>
      KindAnsSemSm ℓ (u + 1) 0 y.1 ∧
      (∀ ct, y.1.1 = some ct → ct.length ≤ 2 * ℓ + 130000) ∧
      GsWFW (u + 1) y.2.1 ∧
      GsTransWF ℓ y.2.1 ∧
      ShTrackWF ℓ y.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- `hInl`
    intro ans po top ρ hP htop hpo hinl
    have hKR := stepReach_inl (MP := MP) b qStart (u + 1) 0 ans po top ρ
      (Nat.succ_pos u) (hP_kind ρ hP).2 htop hpo hinl
    have hKA := stepAns_inl (MP := MP) bOn qStart (u + 1) 0 P ans po top ρ hP htop hpo hinl
    have hTail : ans.2.2.2.2.2.2 = (ρ.get (.succ .zero)).1.2.2.2.2.2 := by
      rw [hinl] at hpo
      have ht := appLiftPrep_inl_tail (stOps ℓ MP) (nInstOf S bOn qStart) bOn.q_total bOn.q_total
        _ (.cons top ρ) ans hpo.symm
      have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
          Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
          (ρ.get (.succ .zero)).1 := by
        change top.1.1 = _; rw [htop]; rfl
      rwa [harg] at ht
    have hAnsNone : ans.1 = (none, (none, none)) := by
      rw [hinl] at hpo
      exact appLiftPrep_inl_ans (stOps ℓ MP) (nInstOf S bOn qStart) bOn.q_total bOn.q_total
        _ (.cons top ρ) ans hpo.symm
    have hkl : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) ans.2.2.2.2.2.2.1 := by
      have hkl0 := (hSem ρ hP).1
      have hdrvEq : ans.2.2.2.2.2.2.1 = (ρ.get (.succ .zero)).1.2.2.2.2.2.1 :=
        congrArg Prod.fst hTail
      rwa [hdrvEq]
    have hAnsSem : PrefixAnsSemSm ℓ (u + 1)
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).1 := by
      simpa only [PrefixAnsSemSm, KindAnsSemSm, Nat.sub_zero] using hKA
    have hWireNone : ∀ ct,
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).1.1 = some ct →
        ct.length ≤ 2 * ℓ + 130000 := by
      intro ct hct
      change ans.1.1 = some ct at hct
      rw [hAnsNone] at hct
      cases hct
    exact ⟨prefixStateSem_of_kindReachSem0 hkl hKR,
      kindGsInv_inl (MP := MP) b qStart ans po top ρ (hGs ρ hP) htop hpo hinl,
      ⟨sat_prefixAnsShpSm_of_sem hu hWireNone hAnsSem, hAnsSem⟩,
      hTail⟩
  · -- `hTrack`
    refine trackE_shTrackWF S ℓ MP w hWin (2 ^ 17) bOn qStart Γ' _ fun act po top ρ h => ?_
    simp only [envHd_cons, envTl_cons] at h
    obtain ⟨⟨⟨hP, htop⟩, -⟩, -⟩ := h
    have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
    rw [htop1]
    exact (hSem ρ hP).2.2.2
  · -- `hTr`
    have hk_eq : (u + 1) - (0 + 1) = u := Nat.add_sub_cancel u 1
    refine (KSuppNF.and (trArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
      (KSuppNF.and (trArm_wire_mem qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
        (KSuppNF.and
          (haltedDrTrStep_gs_cl5 (k := u) hWin hu qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0
            (KESuppNF.of_qFree rfl fun ρ5 h => ?_)
            (KESuppNF.of_qFree rfl fun ρ5 h => ?_))
          (trArmGsTransWF (hWin := hWin) (cap := 2 ^ 17) qInst (min qep (qInst + 4)) .v0
            (KESuppNF.of_qFree rfl fun ρ5 h => ?_))))).conseq
      (fun _ h => h) fun _ y _ hy => ?_
    · rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩
      obtain ⟨hPρ, htop, hpo, hinr, -⟩ :=
        (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1
      rw [hinr] at hpo
      have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
          Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
          (ρ.get (.succ .zero)).1 := by
        change top.1.1 = _; rw [htop]; rfl
      have hg := HaltedKindPrepGhostSem.appLiftPrep_inr_ghostWFW (stOps ℓ MP) _ _ _ _
        (.cons top ρ) act hpo.symm b qStart (u + 1) 1 (ρ.get (.succ .zero)) hs (hP_kind ρ hPρ).2
      exact show GsWFW u act.1 from hk_eq ▸ hg
    · rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩
      exact ((stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1).2.2.2.2
    · rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩
      exact stepArmPre_active_gsTransWF b qStart hGs
        (.cons sh (.cons act (.cons po (.cons top ρ)))) h.1
    · obtain ⟨hAns, hWireM, ⟨hGs', hSh'⟩, hTrWF⟩ := hy
      have hSh'' : ShTrackWF ℓ y.2.2 := ⟨hSh'.1, hSh'.2⟩
      exact ⟨kindAnsSemSm_of_none hAns,
        fun ct hct => let ⟨pB, hpB⟩ := hWireM ct hct; hSh''.2 (ct, pB) hpB,
        ⟨hGs'.1, hGs'.2⟩, hTrWF, hSh''⟩
  · -- `hCh`
    have hk_eq : (u + 1) - (0 + 1) = u := Nat.add_sub_cancel u 1
    refine (KSuppNF.and (chArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
      (KSuppNF.and (chArm_wire_mem qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
        (KSuppNF.and
          (haltedDrChStep_gs_cl5 (k := u) hWin hu qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0
            (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
            (KESuppNF.of_qFree rfl fun ρ6 h => ?_))
          (chArmGsTransWF (hWin := hWin) (cap := 2 ^ 17) qInst (min qep (qInst + 4)) .v0
            (KESuppNF.of_qFree rfl fun ρ6 h => ?_))))).conseq
      (fun _ h => h) fun _ y _ hy => ?_
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hPρ, htop, hpo, hinr, -⟩ :=
        (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1.1
      rw [hinr] at hpo
      have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
          Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
          (ρ.get (.succ .zero)).1 := by
        change top.1.1 = _; rw [htop]; rfl
      have hg := HaltedKindPrepGhostSem.appLiftPrep_inr_ghostWFW (stOps ℓ MP) _ _ _ _
        (.cons top ρ) act hpo.symm b qStart (u + 1) 1 (ρ.get (.succ .zero)) hs (hP_kind ρ hPρ).2
      exact show GsWFW u act.1 from hk_eq ▸ hg
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      exact ((stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1.1).2.2.2.2
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      exact stepArmPre_active_gsTransWF b qStart hGs
        (.cons sh (.cons act (.cons po (.cons top ρ)))) h.1.1
    · obtain ⟨hAns, hWireM, ⟨hGs', hSh'⟩, hTrWF⟩ := hy
      have hSh'' : ShTrackWF ℓ y.2.2 := ⟨hSh'.1, hSh'.2⟩
      exact ⟨kindAnsSemSm_of_none hAns,
        fun ct hct => let ⟨pB, hpB⟩ := hWireM ct hct; hSh''.2 (ct, pB) hpB,
        ⟨hGs'.1, hGs'.2⟩, hTrWF, hSh''⟩
  · -- `hTail`
    have hk_eq : (u + 1) - (0 + 1) = u := Nat.add_sub_cancel u 1
    refine (KSuppNF.and (recvTail_wire_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
      (KSuppNF.and
        (drRecvTailReachNF (hWin := hWin) hRecv u qInst (min qep (qInst + 4)) hu _ _
          (.fst .v3) .v2 .v0
          (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
          (KESuppNF.of_qFree rfl fun ρ6 h => ?_))
        (recvTail_gsTransWF hWin (2 ^ 17) qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0
          (fun ρ6 h => ?_) rfl rfl))).conseq
      (fun _ h => h) fun _ y _ hy => ?_
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hPρ, htop, hpo, hinr, -⟩ :=
        (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1.1
      rw [hinr] at hpo
      have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
          Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
          (ρ.get (.succ .zero)).1 := by
        change top.1.1 = _; rw [htop]; rfl
      have hg := HaltedKindPrepGhostSem.appLiftPrep_inr_ghostWFW (stOps ℓ MP) _ _ _ _
        (.cons top ρ) act hpo.symm b qStart (u + 1) 1 (ρ.get (.succ .zero)) hs (hP_kind ρ hPρ).2
      exact show GsWFW u act.1 from hk_eq ▸ hg
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      exact ((stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h.1.1).2.2.2.2
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩⟩
      exact stepArmPre_active_gsTransWF b qStart hGs
        (.cons sh (.cons act (.cons po (.cons top ρ)))) h.1.1
    · obtain ⟨hNone, ⟨hRecvA, hGs', hSh'⟩, hTrWF⟩ := hy
      exact ⟨kindAnsSemSm_of_recvAnsWF (qTot := u + 1) (m := 0) (Nat.le_succ u) hRecvA,
        (by intro ct hct; change y.1.1 = some ct at hct; rw [hNone] at hct; cases hct),
        hGs', hTrWF, hSh'⟩
  · -- `hFin`
    intro y ρ4 h4 hQA
    obtain ⟨hAnsSemK, hWire, hGs', hTrWF, hSh'⟩ := hQA
    have hKR := stepReach_fin (MP := MP) b qStart (u + 1) 0 hP_kind y ρ4 h4
      (by simpa only [Nat.add_sub_cancel] using hGs') hSh'
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hPρ, htop, -, -, -⟩ :=
      (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h4
    have hTail :
        ((finRetE (MP := MP) Γ' bOn qStart).eval
          (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))).2.1.2.2.2.2.2 =
        (ρ.get (.succ .zero)).1.2.2.2.2.2 := by
      have ht := appLiftFinish_tail (stOps ℓ MP) (nInstOf S bOn qStart)
        (.pair (.fst (.fst .v4))
          (.pair (.fst (.snd .v4))
            (.pair (.snd (.snd .v2))
              (.pair (.fst (.snd .v2))
                (.pair (.fst .v0) (.fst (.snd .v0)))))))
        (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
      have harg : top.1.1 = (ρ.get (.succ .zero)).1 := by rw [htop]; rfl
      exact ht.trans (congrArg (fun z => z.2.2.2.2.2) harg)
    have hkl : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
        ((finRetE (MP := MP) Γ' bOn qStart).eval
          (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))).2.1.2.2.2.2.2.1 := by
      have hkl0 := (hSem ρ hPρ).1
      have hdrvEq := congrArg Prod.fst hTail
      rwa [hdrvEq]
    have hAnsSemP : PrefixAnsSemSm ℓ (u + 1) y.1 := by
      simpa only [PrefixAnsSemSm, KindAnsSemSm, Nat.sub_zero] using hAnsSemK
    refine ⟨prefixStateSem_of_kindReachSem0 hkl hKR,
      kindGsInv_fin (MP := MP) b qStart hGs y _ h4 hTrWF,
      ?_, hTail⟩
    rw [finRetE_eval_fst]
    exact ⟨sat_prefixAnsShpSm_of_sem hu hWire hAnsSemP, hAnsSemP⟩

private theorem liftRen_comp {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by
  funext _ v; cases v <;> rfl

private theorem expr_renameM_renameM {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha => intro f g; exact congrArg (Expr.op o) (iha f g)
  | mulK k a iha => intro f g; exact congrArg (Expr.mulK k) (iha f g)
  | divK k a iha => intro f g; exact congrArg (Expr.divK k) (iha f g)
  | modK k a iha => intro f g; exact congrArg (Expr.modK k) (iha f g)
  | not a iha => intro f g; exact congrArg Expr.not (iha f g)
  | fst a iha => intro f g; exact congrArg Expr.fst (iha f g)
  | snd a iha => intro f g; exact congrArg Expr.snd (iha f g)
  | inl a iha => intro f g; exact congrArg Expr.inl (iha f g)
  | inr a iha => intro f g; exact congrArg Expr.inr (iha f g)
  | some a iha => intro f g; exact congrArg Expr.some (iha f g)
  | len a iha => intro f g; exact congrArg Expr.len (iha f g)
  | tconst a iha => intro f g; exact congrArg Expr.tconst (iha f g)
  | add a b iha ihb => intro f g; exact congrArg₂ Expr.add (iha f g) (ihb f g)
  | sub a b iha ihb => intro f g; exact congrArg₂ Expr.sub (iha f g) (ihb f g)
  | lt a b iha ihb => intro f g; exact congrArg₂ Expr.lt (iha f g) (ihb f g)
  | eqN a b iha ihb => intro f g; exact congrArg₂ Expr.eqN (iha f g) (ihb f g)
  | and a b iha ihb => intro f g; exact congrArg₂ Expr.and (iha f g) (ihb f g)
  | pair a b iha ihb => intro f g; exact congrArg₂ Expr.pair (iha f g) (ihb f g)
  | cons a b iha ihb => intro f g; exact congrArg₂ Expr.cons (iha f g) (ihb f g)
  | take a b iha ihb => intro f g; exact congrArg₂ Expr.take (iha f g) (ihb f g)
  | appendL K a b iha ihb => intro f g; exact congrArg₂ (Expr.appendL K) (iha f g) (ihb f g)
  | tget a b iha ihb => intro f g; exact congrArg₂ Expr.tget (iha f g) (ihb f g)
  | letE a b iha ihb =>
      intro f g
      exact congrArg₂ Expr.letE (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | findB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.findB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | anyB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.anyB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | mapB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.mapB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | ite a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.ite x _ _) (iha f g)).trans
        (congrArg₂ (Expr.ite _) (ihb f g) (ihc f g))
  | tset a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.tset x _ _) (iha f g)).trans
        (congrArg₂ (Expr.tset _) (ihb f g) (ihc f g))
  | caseOpt a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseOpt x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseOpt _) (ihb f g) ((ihc (liftRen f) (liftRen g)).trans
          (by rw [liftRen_comp])))
  | caseSum a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseSum x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseSum _)
          ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((ihc (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | foldrB K a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.foldrB K x _ _) (iha f g)).trans
        (congrArg₂ (Expr.foldrB K _) (ihb f g)
          ((ihc (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp, liftRen_comp])))

private theorem comp_renameM_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (c.renameM f).renameM g = c.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t c
  induction c generalizing Δ Ξ with
  | ret e => intro f g; exact congrArg Comp.ret (expr_renameM_renameM e f g)
  | sample s e => intro f g; exact congrArg (Comp.sample s) (expr_renameM_renameM e f g)
  | query q e => intro f g; exact congrArg (Comp.query q) (expr_renameM_renameM e f g)
  | bind c k ihc ihk =>
      intro f g
      exact congrArg₂ Comp.bind (ihc f g) ((ihk (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | ite b c d ihc ihd =>
      intro f g
      exact (congrArg (fun x => Comp.ite x _ _) (expr_renameM_renameM b f g)).trans
        (congrArg₂ (Comp.ite _) (ihc f g) (ihd f g))
  | caseOpt e n s ihn ihs =>
      intro f g
      exact (congrArg (fun x => Comp.caseOpt x _ _) (expr_renameM_renameM e f g)).trans
        (congrArg₂ (Comp.caseOpt _) (ihn f g) ((ihs (liftRen f) (liftRen g)).trans
          (by rw [liftRen_comp])))
  | caseSum e l r ihl ihr =>
      intro f g
      exact (congrArg (fun x => Comp.caseSum x _ _) (expr_renameM_renameM e f g)).trans
        (congrArg₂ (Comp.caseSum _)
          ((ihl (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((ihr (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | iter n e body ihb =>
      intro f g
      exact congrArg₂ (Comp.iter n) (expr_renameM_renameM e f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | findM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.findM K) (expr_renameM_renameM l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | anyM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.anyM K) (expr_renameM_renameM l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | mapM K l body ihb =>
      intro f g
      exact congrArg₂ (Comp.mapM K) (expr_renameM_renameM l f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | consumeFirstM K l p mk ihp =>
      intro f g
      exact (congrArg (fun x => Comp.consumeFirstM K x _ _) (expr_renameM_renameM l f g)).trans
        (congrArg₂ (Comp.consumeFirstM K _)
          ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((expr_renameM_renameM mk (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | foldM K l z body ihb =>
      intro f g
      exact (congrArg (fun x => Comp.foldM K x _ _) (expr_renameM_renameM l f g)).trans
        (congrArg₂ (Comp.foldM K _) (expr_renameM_renameM z f g)
          ((ihb (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp, liftRen_comp])))

private theorem comp_renameM_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.bind c k).renameM ξ = .bind (c.renameM ξ) (k.renameM (liftRen ξ)) := rfl

private theorem comp_renameM_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.ret (I := I) e).renameM ξ = .ret (e.renameM ξ) := rfl

private theorem comp_renameM_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b c : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.caseSum e l r).renameM ξ =
      .caseSum (e.renameM ξ) (l.renameM (liftRen ξ)) (r.renameM (liftRen ξ)) := rfl

private theorem expr_renameM_pair {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {a b : Ty S₀}
    (x : Expr O Γ a) (y : Expr O Γ b) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Expr.pair x y).renameM ξ = .pair (x.renameM ξ) (y.renameM ξ) := rfl

private theorem expr_renameM_caseOpt {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Expr.caseOpt e n s).renameM ξ =
      .caseOpt (e.renameM ξ) (n.renameM ξ) (s.renameM (liftRen ξ)) := rfl

private theorem appLiftE_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {a b : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).appLiftE f argE).renameM ξ = (stOps ℓ MP).appLiftE f (argE.renameM ξ) := by
  change Expr.letE (argE.renameM ξ)
      ((renExpr wk1Ren (liftE2EExpr (Pt := Pt) f)).renameM (liftRen ξ)) =
    Expr.letE (argE.renameM ξ) (renExpr wk1Ren (liftE2EExpr (Pt := Pt) f))
  rw [renExpr_eq_renameM, renExpr_eq_renameM, expr_renameM_renameM]
  exact congrArg (Expr.letE (argE.renameM ξ))
    (congrArg (Expr.renameM · (liftE2EExpr (Pt := Pt) f))
      (by
        funext _ v
        rcases v with _ | v
        · rfl
        · cases v))

private theorem appLiftC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt)
    {a b : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (appLiftC I hsmp c argE).renameM ξ = appLiftC I hsmp c (argE.renameM ξ) := by
  change Comp.bind (.ret (argE.renameM ξ))
      ((renComp wk1Ren (liftE2ECoinComp (Pt := Pt) I hsmp c)).renameM (liftRen ξ)) =
    Comp.bind (.ret (argE.renameM ξ))
      (renComp wk1Ren (liftE2ECoinComp (Pt := Pt) I hsmp c))
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  exact congrArg (Comp.bind (.ret (argE.renameM ξ)))
    (congrArg (Comp.renameM · (liftE2ECoinComp (Pt := Pt) I hsmp c))
      (by
        funext _ v
        rcases v with _ | v
        · rfl
        · cases v))

private theorem trArmC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).trArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).trArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC, haltedDrTrArmC]
  simp only [comp_renameM_bind, comp_renameM_ret, expr_renameM_pair, appLiftC_renameM]
  rfl

private theorem chArmC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).chArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).chArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC, haltedDrChArmC]
  simp only [comp_renameM_bind, comp_renameM_ret, expr_renameM_pair, appLiftC_renameM]
  rfl

private theorem wk5Comp_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e] t)
    (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (renComp (wk5Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen ζ))))) =
    renComp (wk5Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  refine congrArg (Comp.renameM · k) ?_
  funext _ v
  rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact nomatch v

private theorem wk6Comp_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e f : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e, f] t)
    (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (renComp (wk6Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen ζ)))))) =
    renComp (wk6Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  refine congrArg (Comp.renameM · k) ?_
  funext _ v
  rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact nomatch v

private theorem runLiftedDlCore_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (dlArgE : Expr (KO ℓ MP) Γ (.prod .bool (B 32)))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (runLiftedDlCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q gsE dlArgE).renameM ξ =
    runLiftedDlCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q
      (gsE.renameM ξ) (dlArgE.renameM ξ) := by
  dsimp only [runLiftedDlCore]
  simp only [comp_renameM_bind, comp_renameM_ret, expr_renameM_pair]
  rw [wk5Comp_renameM]
  rfl

private theorem runLiftedIjCore_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (ijArgE : Expr (KO ℓ MP) Γ (.prod .bool (B 32)))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (runLiftedIjCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q qep gsE ijArgE).renameM ξ =
    runLiftedIjCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q qep
      (gsE.renameM ξ) (ijArgE.renameM ξ) := by
  dsimp only [runLiftedIjCore]
  simp only [comp_renameM_bind, comp_renameM_ret, expr_renameM_pair]
  rw [wk6Comp_renameM]
  rfl

private theorem runLiftedCrCore_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (crArgE : Expr (KO ℓ MP) Γ .bool)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (runLiftedCrCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q gsE crArgE).renameM ξ =
    runLiftedCrCore (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) I hsmp q
      (gsE.renameM ξ) (crArgE.renameM ξ) := by
  dsimp only [runLiftedCrCore]
  simp only [comp_renameM_bind, comp_renameM_ret, expr_renameM_pair]
  rw [wk6Comp_renameM]
  rfl

private theorem recvTailC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).recvTailC I hsmp q qep gsE shE tailE).renameM ξ =
      (stOps ℓ MP).recvTailC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (tailE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps, haltedDrRecvTailC,
    haltedDrDlArmC, haltedDrIjArmC, haltedDrCrArmC]
  simp only [comp_renameM_bind, comp_renameM_ret, comp_renameM_caseSum, expr_renameM_pair,
    runLiftedDlCore_renameM, runLiftedIjCore_renameM, runLiftedCrCore_renameM]
  rfl

private def stepBodyK (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ) (Δ : List (Ty (atomicSig ℓ Pt))) :
    Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (topT S ℓ Pt :: Δ) (outT S ℓ Pt) :=
  let nInst := nInstOf S b qStart
  let qepC := min qep (qInst + 4)
  .bind (.ret ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))))
    (.caseSum .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
      (.bind (.ret (.caseOpt
          ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
          (stOps ℓ MP).initTrackZeroE
          .v0))
        (.bind
          (.caseSum (.fst (.snd .v1))
            ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v2) .v1 .v0)
            (.caseSum .v0
              ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v3) .v2 .v0)
              ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC
                (.fst .v3) .v2 .v0)))
          (.ret (.pair (.fst .v0)
            (.pair ((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst)
                (.pair (.fst (.fst .v4))
                  (.pair (.fst (.snd .v4))
                    (.pair (.snd (.snd .v2))
                      (.pair (.fst (.snd .v2))
                        (.pair (.fst .v0) (.fst (.snd .v0))))))))
              ((stOps ℓ MP).listSetE nInst (.snd (.fst .v4)) (.fst (.snd .v4))
                (.snd (.snd .v0)))))))))

private theorem stepBodyK_renameM {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (stepBodyK S ℓ Pt MP b qStart qInst qep Γ).renameM (liftRen ξ) =
      stepBodyK S ℓ Pt MP b qStart qInst qep Δ := by
  dsimp only [stepBodyK]
  simp only [comp_renameM_bind, comp_renameM_ret, comp_renameM_caseSum, expr_renameM_pair,
    expr_renameM_caseOpt, appLiftE_renameM, trArmC_renameM, chArmC_renameM, recvTailC_renameM]
  rfl

private theorem gsupp_stepLocalSm_kind_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Δ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Δ .nat)
    (sqE : Expr (KO ℓ MP) Δ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) sqE = true)
    (ρ : Env Δ)
    (tVal : (topT S ℓ Pt).denote)
    (htVal : (σHE.eval ρ, (idxE.eval ρ, sqE.eval ρ)) = tVal) :
    gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
          b qStart qInst qep σHE idxE sqE)) ρ) =
    gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (stepBodyK S ℓ Pt MP b qStart qInst qep []))
        (.cons tVal .nil)) := by
  have hqTop : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (.pair σHE (.pair idxE sqE)) = true := by
    simp only [qFree, hqfS, hqfI, hqfQ, Bool.and_self]
  change gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (.bind (.ret (.pair σHE (.pair idxE sqE)))
          (stepBodyK S ℓ Pt MP b qStart qInst qep Δ))) ρ) = _
  rw [gsupp_lowerKindC_eq]
  have hOp :
      lowerKindOpC S ℓ Pt MP w hw0
        (.bind (.ret (.pair σHE (.pair idxE sqE)))
          (stepBodyK S ℓ Pt MP b qStart qInst qep Δ)) =
      .bind (.ret (.pair σHE (.pair idxE sqE)))
        (lowerKindOpC S ℓ Pt MP w hw0 (stepBodyK S ℓ Pt MP b qStart qInst qep Δ)) := by
    dsimp only [lowerKindOpC, reSampC, liftC]
    rw [liftE_eq_ret_of_qFree _ _ _ _ _ hqTop]
  rw [hOp]
  dsimp only [wireEval]
  rw [pure_bind, ← gsupp_lowerKindC_eq]
  let ξ₀ : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u → Var Δ u :=
    fun ⦃_⦄ v => nomatch v
  rw [← stepBodyK_renameM S ℓ MP b qStart qInst qep ξ₀, lowerKindC_renameM]
  exact congrArg (gsupp (compKindIface S ℓ Pt MP w hw0) A)
    (wireEval_renameM
      (lowerKindC S ℓ MP w hw0 (stepBodyK S ℓ Pt MP b qStart qInst qep []))
      (liftRen ξ₀)
      (.cons tVal .nil)
      (.cons ((Expr.pair σHE (.pair idxE sqE)).eval ρ) ρ)
      (fun _ v => by
        rcases v with _ | v
        · exact htVal
        · exact nomatch v))

private theorem kSuppNF_of_gsupp_eq {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P₁ : Env Γ₁ → Prop} {P₂ : Env Γ₂ → Prop}
    {c₁ : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ₁ t}
    {c₂ : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ₂ t}
    {R₁ : Env Γ₁ → t.denote → Prop} {R₂ : Env Γ₂ → t.denote → Prop}
    (h₁ : KSuppNF S ℓ MP w hw A P₁ c₁ R₁)
    (f : Env Γ₂ → Env Γ₁)
    (hP : ∀ ρ, P₂ ρ → P₁ (f ρ))
    (hGs : ∀ ρ,
      gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c₂) ρ) =
        gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c₁) (f ρ)))
    (hR : ∀ ρ y, P₂ ρ → R₁ (f ρ) y → R₂ ρ y) :
    KSuppNF S ℓ MP w hw A P₂ c₂ R₂ := by
  intro ρ hp y hy
  exact hR ρ y hp (h₁ (f ρ) (hP ρ hp) y (Eq.mp (congrArg (y ∈ ·) (hGs ρ)) hy))

private theorem stepLocalSm_kind_KSuppNF_args {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qInst u : ℕ) (hu : u + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) sqE = true)
    {P : Env Γ → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
        y.2.1.2.2.2.2.2 = (σHE.eval ρ).1.2.2.2.2.2) :=
  kSuppNF_of_gsupp_eq
    (stepLocalSm_kind_KSuppNF S ℓ MP qep w hWin b qStart qInst u hu
      (Γ' := Γ)
      (P := fun ρs : Env (stepCtx S ℓ Pt Γ) =>
        PrefixStateSem S ℓ b qStart u (ρs.get (.succ .zero)) ∧
        KindGsInv S ℓ (ρs.get (.succ .zero)))
      (fun _ h => h.1) (fun _ h => h.2))
    (fun ρ => .cons (idxE.eval ρ, sqE.eval ρ) (.cons (σHE.eval ρ) ρ))
    (fun ρ hP => ⟨hSem ρ hP, hGs ρ hP⟩)
    (fun ρ =>
      (gsupp_stepLocalSm_kind_eq S ℓ MP w (hwPos hWin)
        (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (onlineClampedBudget b) qStart qInst qep σHE idxE sqE hqfS hqfI hqfQ ρ
        (σHE.eval ρ, (idxE.eval ρ, sqE.eval ρ)) rfl).trans
        (gsupp_stepLocalSm_kind_eq S ℓ MP w (hwPos hWin)
          (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
          (onlineClampedBudget b) qStart qInst qep
          (Δ := stepCtx S ℓ Pt Γ) .v1 (.fst .v0) (.snd .v0) rfl rfl rfl
          (.cons (idxE.eval ρ, sqE.eval ρ) (.cons (σHE.eval ρ) ρ))
          (σHE.eval ρ, (idxE.eval ρ, sqE.eval ρ)) rfl).symm)
    (fun _ _ _ h => h)

/-- **`PSuppNF` closer for `haltedStepLocalSmGenC` on `e2eSessionTargetIface ℓ Pt`** (works for any
argument expressions `σHE, idxE, sqE` via `stepLocalSm_kind_KSuppNF_args` +
`pSuppNF_of_kSuppNF_sameKeySessNoQ`). -/
theorem haltedStepLocalSm_prefixSmSem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    (b : QueryBudget) (qStart qInst u : ℕ) (hu : u + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
        y.2.1.2.2.2.2.2 = (σHE.eval ρ).1.2.2.2.2.2) :=
  pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
    (stepLocalSm_kind_KSuppNF_args S ℓ MP qep w hWin b qStart qInst u hu σHE idxE sqE
      ((qFree_sess_eq_kind S ℓ Pt MP σHE).symm.trans hqfS)
      ((qFree_sess_eq_kind S ℓ Pt MP idxE).symm.trans hqfI)
      ((qFree_sess_eq_kind S ℓ Pt MP sqE).symm.trans hqfQ)
      hSem hGs)

/-! ### §2.4. Unconditional `2 * prefixQTot + 2 ≤ 2 ^ 144` Width Bound & Stage-1 / Stage-2 Specializations -/

private theorem two_Q_le_144_arith {Q N C M K s w : ℕ}
    (hN : 2 ^ 28 ≤ N) (hC : 2 ^ 10 * Q * 25001 ≤ C)
    (hM : 2 ^ 16 * C + 1024 * (Q * N) ≤ M) (hK : 1024 * (Q * N) ≤ K)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    2 * Q ≤ 2 ^ 144 := by
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN
  rw [e28] at hQN
  rw [e10] at hC
  rw [e16] at hM
  by_cases hwEq : w = 192
  · subst hwEq
    have e192 : (2 : ℕ) ^ 192 =
        6277101735386680763835789423207666416102355444464034512896 := by norm_num
    rw [e192] at hlt
    rw [e144]
    omega
  · have hw191 : w ≤ 191 := by omega
    have e191 : (2 : ℕ) ^ 191 =
        3138550867693340381917894711603833208051177722232017256448 := by norm_num
    have hp : 2 ^ w ≤ (2 : ℕ) ^ 191 := Nat.pow_le_pow_right (by norm_num) hw191
    have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [e191] at hp
    rw [e144]
    omega

/-- **Unconditional Stage-1 + Stage-2 `2 ^ 144` ceiling**: `RAMWordWindow w` (`64 ≤ w ≤ 192`) and
`RAMWidthOK` alone imply `2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144` with zero extra hypotheses. -/
theorem two_prefixQTot_add_two_le_144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144 := by
  unfold prefixQTot
  set Q := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1
  have hN28 : 2 ^ 28 ≤ sessionIOBound ℓ qep n + 1 := by
    simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
    omega
  have hcost : 2 ^ 10 * Q * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget, Q]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit, Q]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega))
        (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0, Q]
    exact Nat.le_add_right _ _
  have hK : 1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTimeByKind, ramTime, ramQueryIOK, Q]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hlog := Nat.lt_of_succ_le hW
  have hne : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have h2Q := two_Q_le_144_arith hN28 hcost hM hK hlt hWin.1 hWin.2
  omega

end ConjunctiveWalk

end LocalDrStep

/-! ## §3. Promoted External Session Step (`extSmStepHaltedC`) State, Shape, & Honest-Response Closers -/

section ExtSmStep

/-- Honest `SessG ℓ` answer assumption on `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)`
(satisfied by `prefixHonestAnsPred`). -/
@[expose] def PrefixSessHonestAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) : Prop :=
  ∀ (g : _root_.ReductionDsl.E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote)
    (y : ((e2eSessionTargetIface ℓ Pt).cod g).denote),
    A (.inl (.inr (.inr g))) x y →
      SessHonestAns ℓ (e2eSessionToQ ℓ Pt g x) (e2eSessionAnsFwd ℓ Pt g x y)

theorem prefixSessHonestAns_prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    PrefixSessHonestAns (prefixHonestAnsPred ℓ Pt MP w hw0) :=
  fun _ _ _ h => h

/-- Output invariant of `extSmStepHaltedC` on the driver state `s1'`: `base`, `cp`, `adv`, `insts`,
and `tail` (`drvSt` + `drvBit`) are unchanged, and `instMeta` is either unchanged or produced by
`listSetE` updating one entry's two `Bool` flags while preserving `.2.2` and not growing length. -/
@[expose] def ExtSmDrvPost {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 s1 : (drvTy S ℓ Pt).denote) : Prop :=
  s1.1 = s0.1 ∧
  s1.2.1 = s0.2.1 ∧
  s1.2.2.1 = s0.2.2.1 ∧
  s1.2.2.2.1 = s0.2.2.2.1 ∧
  s1.2.2.2.2.2 = s0.2.2.2.2.2 ∧
  (s1.2.2.2.2.1 = s0.2.2.2.2.1 ∨
    (s1.2.2.2.2.1.length ≤ s0.2.2.2.2.1.length ∧
      ∀ m' ∈ s1.2.2.2.2.1, m' ∈ s0.2.2.2.2.1 ∨ ∃ m0 ∈ s0.2.2.2.2.1, m'.2.2 = m0.2.2))

theorem extSmDrvPost_refl {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 : (drvTy S ℓ Pt).denote) : ExtSmDrvPost s0 s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- `ExtSmDrvPost` preserves `PrefixStateSem` (`u → u'`), `KindGsInv`, and full `prefixReachShp`
shape `Sat` (`u → u'`). -/
theorem extSmDrvPost_preserves {S : Setup} {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {s1' : (drvTy S ℓ Pt).denote}
    (hPost : ExtSmDrvPost s.1 s1') :
    (PrefixStateSem S ℓ b qStart u s → PrefixStateSem S ℓ b qStart u' (s1', s.2)) ∧
    (KindGsInv S ℓ s → KindGsInv S ℓ (s1', s.2)) ∧
    (Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s →
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u') (s1', s.2)) := by
  obtain ⟨hb0, hcp, hadv, hinsts, htail, hmetas⟩ := hPost
  have hdrv : s1'.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst htail
  refine ⟨fun hSem => ?_, fun hGs => ?_, fun hShp => ?_⟩
  · have hSem' := prefixStateSem_mono hu hSem
    obtain ⟨hkl, hgs, ⟨hIl, hMl, hSl⟩, htr⟩ := hSem'
    refine ⟨?_, ?_, ⟨?_, ?_, hSl⟩, htr⟩
    · rwa [hdrv]
    · rw [hinsts]; exact hgs
    · rw [hinsts]; exact hIl
    · rcases hmetas with hEq | ⟨hlen, -⟩
      · rw [hEq]; exact hMl
      · exact hlen.trans hMl
  · unfold KindGsInv at hGs ⊢
    dsimp only at hGs ⊢
    rwa [hinsts]
  · have hShp' := sat_mono (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) _ _ s
      (prefixReachShp_le S ℓ nIO hu) hShp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, trivial⟩, hShp'.2⟩
    · rw [hb0]; exact hShp'.1.1
    · rw [hcp]; exact hShp'.1.2.1
    · rw [hadv]; exact hShp'.1.2.2.1
    · rw [hinsts]; exact hShp'.1.2.2.2.1
    · rcases hmetas with hEq | ⟨hlen, hmem⟩
      · rw [hEq]; exact hShp'.1.2.2.2.2.1
      · refine ⟨hlen.trans hShp'.1.2.2.2.2.1.1, fun m' hm' => ?_⟩
        rcases hmem m' hm' with hm0 | ⟨m0, hm0, hmEq⟩
        · exact hShp'.1.2.2.2.2.1.2 m' hm0
        · have hm0S := hShp'.1.2.2.2.2.1.2 m0 hm0
          exact ⟨trivial, trivial, hmEq ▸ hm0S.2.2⟩
    · rw [hdrv]; exact hShp'.1.2.2.2.2.2.1

/-! ### §3.1. Expression & Control-Flow `PSuppNF` Combinators (Both `qFree` Branches) -/

/-- Expression-level `PSuppNF` (`lowerPrefixOpC ... (.ret e)`). -/
@[expose] def PESuppNF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (e : Expr (KO ℓ MP) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  PSuppNF ℓ Pt MP w hw0 A P (.ret e) R

theorem eval_mem_pesupp_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e)) ρ) := by
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 e hq]
  simp [wireEval, gsupp]

theorem pesupp_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ t) :
    PESuppNF ℓ Pt MP w hw0 A P e (fun _ _ => True) :=
  fun _ _ _ _ => trivial

theorem pesupp_conseq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {e : Expr (KO ℓ MP) Γ t}
    {R R' : Env Γ → t.denote → Prop}
    (h : PESuppNF ℓ Pt MP w hw0 A P e R)
    (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) :
    PESuppNF ℓ Pt MP w hw0 A P' e R' :=
  CSuppNF.conseq h hP hR

theorem psupp_bind {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c Ra)
    (hk : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.bind c k) R := by
  unfold PSuppNF
  rw [lowerPrefixOpC_bind]
  exact CSuppNF.bind hc hk

theorem pesupp_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (KO ℓ MP) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    PESuppNF ℓ Pt MP w hw0 A P e R := by
  intro ρ hP y hy
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 e hq] at hy
  rw [mem_gsupp_pure hy]
  exact h ρ hP

theorem pesupp_pair {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr (KO ℓ MP) Γ a} {eb : Expr (KO ℓ MP) Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea Ra)
    (hb : PESuppNF ℓ Pt MP w hw0 A P eb Rb) :
    PESuppNF ℓ Pt MP w hw0 A P (.pair ea eb) (fun ρ p => Ra ρ p.1 ∧ Rb ρ p.2) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    refine pesupp_of_qFree hq fun ρ hP => ?_
    exact ⟨ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ),
      hb ρ hP _ (eval_mem_pesupp_of_qFree A eb hqb ρ)⟩
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair ea eb) = false :=
      Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.pair ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea))
          (.bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)).wk1
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xa, hxa, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    obtain ⟨xb, hxb, hy2⟩ := mem_gsupp_bind hy1
    have hyEq : y = (xa, xb) := mem_gsupp_pure hy2
    rw [hyEq]
    exact ⟨ha ρ hP xa hxa, hb ρ hP xb (mem_gsupp_wk1 hxb)⟩

private theorem pesupp_letE {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr (KO ℓ MP) Γ a} {eb : Expr (KO ℓ MP) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea Ra)
    (hb : PESuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) eb
      (fun ρ' y => R (envTl ρ') y)) :
    PESuppNF ℓ Pt MP w hw0 A P (.letE ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.letE ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    refine pesupp_of_qFree hq fun ρ hP => ?_
    have hRa := ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ)
    exact hb (.cons (ea.eval ρ) ρ) ⟨hP, hRa⟩ _
      (eval_mem_pesupp_of_qFree A eb hqb (.cons (ea.eval ρ) ρ))
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.letE ea eb) = false :=
      Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.letE ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea))
          (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xa, hxa, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    exact hb (.cons xa ρ) ⟨hP, ha ρ hP xa hxa⟩ y hy1

private theorem pesupp_ite_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ec : Expr (KO ℓ MP) Γ .bool)
    {ea eb : Expr (KO ℓ MP) Γ t} {R : Env Γ → t.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea R)
    (hb : PESuppNF ℓ Pt MP w hw0 A P eb R) :
    PESuppNF ℓ Pt MP w hw0 A P (.ite ec ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.ite ec ea eb) = true
  · obtain ⟨hqc_a, hqb⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨_, hqa⟩ := Bool.and_eq_true_iff.1 hqc_a
    refine pesupp_of_qFree hq fun ρ hP => ?_
    change R ρ (if ec.eval ρ then ea.eval ρ else eb.eval ρ)
    cases ec.eval ρ
    · exact hb ρ hP _ (eval_mem_pesupp_of_qFree A eb hqb ρ)
    · exact ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ)
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.ite ec ea eb) = false :=
      Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.ite ec ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ec))
          (.ite (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea)).wk1
            (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)).wk1) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    cases cVal
    · exact hb ρ hP y (mem_gsupp_ite_false hy1)
    · exact ha ρ hP y (mem_gsupp_ite_true hy1)

private theorem psupp_ite_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr (KO ℓ MP) Γ .bool)
    {c d : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c R)
    (hd : PSuppNF ℓ Pt MP w hw0 A P d R) :
    PSuppNF ℓ Pt MP w hw0 A P (.ite b c d) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true
  · intro ρ hP y hy
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 b c d hq) hy
    exact (CSuppNF.ite (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h))
      (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h))) ρ hP y hy'
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = false := Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ite b c d) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret b))
          (.ite (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 c).wk1
            (lowerPrefixOpC ℓ Pt MP w hw0 d).wk1) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    cases bVal
    · exact hd ρ hP y (mem_gsupp_ite_false hy1)
    · exact hc ρ hP y (mem_gsupp_ite_true hy1)

private theorem psupp_caseOpt_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : PESuppNF ℓ Pt MP w hw0 A P e Re)
    (hn : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseOpt e n s) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
  · intro ρ hP y hy
    have hRe := he ρ hP _ (eval_mem_pesupp_of_qFree A e hq ρ)
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_caseOpt_of_qFree ℓ Pt MP w hw0 e n s hq) hy
    dsimp only [wireEval] at hy'
    rcases hEv : e.eval ρ with _ | x
    · rw [hEv] at hRe hy'
      exact hn ρ ⟨hP, hRe⟩ y hy'
    · rw [hEv] at hRe hy'
      exact hs (.cons x ρ) ⟨hP, hRe⟩ y hy'
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = false := Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 n).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 s).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, hopt, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    have hRe := he ρ hP optVal hopt
    rcases optVal with _ | x
    · exact hn ρ ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_some hy1)

private theorem lowerPrefixOpC_query_of_qFree (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : _root_.ReductionDsl.E2ESessionTag)
    (e : Expr (KO ℓ MP) Γ ((e2eSessionTargetIface ℓ Pt).dom g))
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.query g e) =
      .query (I := prefixOpIface ℓ Pt MP w hw0) (.inr (.inr g)) e := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]
  exact ite_true _ _ hq

/-! ### §3.2. Bounded `listGetOptE` / `listSetE` Helpers & `forwardExtSmC` Walk -/

private theorem foldr_get_mem {α : Type} (idx total : ℕ) :
    ∀ (xs : List α) {y : α},
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (idx + (acc.1 + 1) = total) then some x else acc.2))
        (0, none)).2 = some y → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons] at h
      by_cases hp : decide (idx + ((xs.foldr (fun x (acc : ℕ × Option α) =>
          (acc.1 + 1, if decide (idx + (acc.1 + 1) = total) then some x else acc.2))
          (0, none)).1 + 1) = total) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem x (foldr_get_mem idx total xs h)

/-- Prefix-side `e2eOps → atomicE2EOps` expression lifter (`HaltedPrefixSubprogsAux.liftE2EExpr`). -/
abbrev liftPfxExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    Expr (atomicE2EOps ℓ P C K decT encT) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e

private abbrev wk1RenAt {S₀ : Sig} (a : Ty S₀) (Γ : List (Ty S₀)) :
    ∀ {u}, Var [a] u → Var (a :: Γ) u :=
  @wk1Ren S₀ a Γ

private abbrev bLiftRenAt {S₀ : Sig} (τ : Ty S₀) {Γ₁ Γ₂ : List (Ty S₀)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) : ∀ {u}, Var (τ :: Γ₁) u → Var (τ :: Γ₂) u :=
  @Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen S₀ Γ₁ Γ₂ τ f

private theorem list_length_take_le_self {α : Type _} :
    ∀ (n : ℕ) (xs : List α), (xs.take n).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | n + 1, _ :: xs => Nat.succ_le_succ (list_length_take_le_self n xs)

private theorem startListGetOpt_qFree_and_mem {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} (K : ℕ)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))} {τ : Ty (e2eSig ℓ)}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (l0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (.list τ))
    (k0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ .nat)
    (hl : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) l0) = true)
    (hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) k0) = true) :
    let getE := renExpr ξ (liftPfxExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE K l0 k0))
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) getE = true ∧
      ∀ (ρ' : Env Γ') (im : (liftTy (Pt := Pt) τ).denote),
        getE.eval ρ' = some im →
        im ∈ (renExpr ξ (liftPfxExpr (Pt := Pt) l0)).eval ρ' := by
  intro getE
  have hl' : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) l0)) = true :=
    (qFree_renExpr _ ξ _).trans hl
  have hk' : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) k0)) = true :=
    (qFree_renExpr _ ξ _).trans hk
  refine ⟨?_, fun ρ' im him => ?_⟩
  · dsimp only [getE, liftPfxExpr, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE,
      eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, renExpr]
    simp only [qFree, hl', hk']
    rfl
  · dsimp only [getE, liftPfxExpr, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE,
      eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, liftVar, renExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen,
      Expr.eval, Env.get] at him
    exact List.mem_of_mem_take (foldr_get_mem
      ((renExpr ξ (liftPfxExpr (Pt := Pt) k0)).eval ρ')
      ((renExpr ξ (liftPfxExpr (Pt := Pt) l0)).eval ρ').length
      (((renExpr ξ (liftPfxExpr (Pt := Pt) l0)).eval ρ').take K) him)

private theorem listGetOpt_drvInstMeta_qFree_and_mem {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} (K : ℕ)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (σ0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eDrvStateTy S ℓ))
    (k0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ .nat)
    (hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) σ0) = true)
    (hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) k0) = true) :
    let getE := renExpr ξ (liftPfxExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE K (drvInstMeta σ0) k0))
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) getE = true ∧
      ∀ (ρ' : Env Γ') (im : (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)).denote),
        getE.eval ρ' = some im →
        im ∈ ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ').2.2.2.2.1 :=
  startListGetOpt_qFree_and_mem K ξ (drvInstMeta σ0) k0 hσ hk

private theorem pesupp_drvSetInstMeta_listSet {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (K : ℕ)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (σ0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eDrvStateTy S ℓ))
    (k0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ .nat)
    (val0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eInstMetaTy S ℓ))
    {P : Env Γ' → Prop}
    (hσ0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) σ0) = true)
    (hk0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) k0) = true)
    (hVal : PESuppNF ℓ Pt MP w hw0 A P (renExpr ξ (liftPfxExpr (Pt := Pt) val0))
      (fun ρ' vVal =>
        ∃ m0 ∈ ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ').2.2.2.2.1,
          vVal.2.2 = m0.2.2)) :
    PESuppNF ℓ Pt MP w hw0 A P
      (renExpr ξ (liftPfxExpr (Pt := Pt)
        (drvSetInstMetaE σ0
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE K (drvInstMeta σ0) k0 val0))))
      (fun ρ' s1 =>
        ExtSmDrvPost ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ') s1) := by
  have hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) σ0)) = true :=
    (qFree_renExpr _ ξ _).trans hσ0
  have hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) k0)) = true :=
    (qFree_renExpr _ ξ _).trans hk0
  let σA := renExpr ξ (liftPfxExpr (Pt := Pt) σ0)
  let kA := renExpr ξ (liftPfxExpr (Pt := Pt) k0)
  let valA := renExpr ξ (liftPfxExpr (Pt := Pt) val0)
  have hMetaA : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.fst (.snd (.snd (.snd (.snd σA))))) = true := hσ
  have hLenA : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.len (.fst (.snd (.snd (.snd (.snd σA)))))) = true := hσ
  have hSet : PESuppNF ℓ Pt MP w hw0 A P
      (renExpr ξ (liftPfxExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE K (drvInstMeta σ0) k0 val0)))
      (fun ρ' ms =>
        ms.length ≤ (σA.eval ρ').2.2.2.2.1.length ∧
        ∀ m' ∈ ms, m' ∈ (σA.eval ρ').2.2.2.2.1 ∨
          ∃ m0 ∈ (σA.eval ρ').2.2.2.2.1, m'.2.2 = m0.2.2) := by
    dsimp only [liftPfxExpr, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE, drvInstMeta,
      eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, liftVar, renExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
    refine pesupp_letE
      (pesupp_pair (pesupp_of_qFree hMetaA fun _ _ => rfl)
        (pesupp_pair (pesupp_of_qFree hk fun _ _ => rfl)
          (pesupp_pair hVal (pesupp_of_qFree hLenA fun _ _ => rfl))))
      (pesupp_of_qFree rfl fun ρ₁ ⟨_, hEqL, hEqIdx, ⟨m0, hm0, hValEq⟩, hEqTot⟩ => ?_)
    rcases ρ₁ with _ | ⟨⟨ms0, idx, vVal, tot⟩, ρ'⟩
    simp only [envHd_cons, envTl_cons] at hEqL hEqIdx hm0 hValEq hEqTot ⊢
    subst hEqL
    dsimp only [Expr.eval, Env.get,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
    refine ⟨(foldr_set_len_aux idx tot vVal ((σA.eval ρ').2.2.2.2.1.take K)).trans_le
        (list_length_take_le_self K _),
      fun m' hm' => ?_⟩
    rcases foldr_set_mem_aux idx tot vVal ((σA.eval ρ').2.2.2.2.1.take K) hm' with rfl | hmem
    · exact Or.inr ⟨m0, hm0, hValEq⟩
    · exact Or.inl (List.mem_of_mem_take hmem)
  dsimp only [liftPfxExpr, drvSetInstMetaE, drvBase, drvCorrPrins, drvRevSpks, drvInsts, eLet, v,
    Ext.wk, Ext.refl, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, liftVar,
    renExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
  refine pesupp_letE
    (pesupp_pair (pesupp_of_qFree hσ fun _ _ => rfl) hSet)
    (pesupp_of_qFree rfl fun ρ₁ ⟨_, hEqS, hLen, hMem⟩ => ?_)
  rcases ρ₁ with _ | ⟨⟨s0, ms⟩, ρ'⟩
  simp only [envHd_cons, envTl_cons] at hEqS hLen hMem ⊢
  subst hEqS
  dsimp only [Expr.eval, Env.get,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
  exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hLen, hMem⟩⟩

/-- Output invariant of `forwardExtSmC` (and `(none, (none, none))`) under `PrefixSessHonestAns`. -/
@[expose] def ExtSmRespHonest (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (r : (atomicSmRT ℓ Pt).denote) : Prop :=
  (BitCodec.encode r.1).length ≤ 18 * ℓ + 2 ^ 26 ∧
  ((BitCodec.encode (r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤
      8 * ℓ + 1024 ∧
    ∀ t0 i0 m0,
      r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = some (RecvResult.accepted t0 i0 m0) →
        t0 < 2 ^ 32 ∧ i0 < 2 ^ 33) ∧
  ((BitCodec.encode r.2.2).length ≤ 18 * ℓ + 2 ^ 26 ∧
    ∀ g0, r.2.2 = some g0 →
      g0.epoch < 2 ^ 32 ∧ g0.chainEpochs.length < 2 ^ 32 ∧ ∀ e ∈ g0.chainEpochs, e < 2 ^ 32)

theorem extSmRespHonest_none (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    ExtSmRespHonest ℓ (Pt := Pt) (none, (none, none)) :=
  ⟨by change ([false] : List Bool).length ≤ _; simp,
   ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ _ _ h => nomatch h⟩,
   ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ h => nomatch h⟩⟩

private theorem shortAnsAt_sessG_tr {ℓ : ℕ}
    {pB : Bool} {m0 : Plain ℓ} {r0 : Option (BitVec 512)} {y : Option Bytes}
    (h : ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ)
      (.inl (.inl (.inl (.inl (_root_.ReductionDsl.boolToParty pB, m0, r0))))) y) :
    (BitCodec.encode y).length ≤ 18 * ℓ + 2 ^ 26 := by
  unfold ShortAnsAt at h
  dsimp only [sessHonestAnsBudget] at h
  let q0 := (_root_.ReductionDsl.boolToParty pB, m0, r0)
  change (false :: false :: false :: false :: (BitCodec.encode q0 ++ BitCodec.encode y)).length ≤
    (false :: false :: false :: false :: BitCodec.encode q0).length + (18 * ℓ + 2 ^ 26) at h
  simp only [List.length_cons, List.length_append] at h
  omega

private theorem shortAnsAt_sessG_ch {ℓ : ℕ}
    {pB : Bool} {m0 m1 : Plain ℓ} {r0 : Option (BitVec 512)} {y : Option Bytes}
    (h : ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ)
      (.inl (.inl (.inl (.inr
        (_root_.ReductionDsl.boolToParty pB, m0, m1, r0))))) y) :
    (BitCodec.encode y).length ≤ 18 * ℓ + 2 ^ 26 := by
  unfold ShortAnsAt at h
  dsimp only [sessHonestAnsBudget] at h
  let q0 := (_root_.ReductionDsl.boolToParty pB, m0, m1, r0)
  change (false :: false :: false :: true :: (BitCodec.encode q0 ++ BitCodec.encode y)).length ≤
    (false :: false :: false :: true :: BitCodec.encode q0).length + (18 * ℓ + 2 ^ 26) at h
  simp only [List.length_cons, List.length_append] at h
  omega

private theorem shortAnsAt_sessG_dl {ℓ : ℕ}
    {pB : Bool} {c0 : Bytes} {r : Option (RecvResult (Plain ℓ))}
    (h : ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ)
      (.inl (.inl (.inr (_root_.ReductionDsl.boolToParty pB, c0)))) r) :
    (BitCodec.encode r).length ≤ 8 * ℓ + 1024 := by
  unfold ShortAnsAt at h
  dsimp only [sessHonestAnsBudget] at h
  let q0 := (_root_.ReductionDsl.boolToParty pB, c0)
  change (false :: false :: true :: (BitCodec.encode q0 ++ BitCodec.encode r)).length ≤
    (false :: false :: true :: BitCodec.encode q0).length + (8 * ℓ + 1024) at h
  simp only [List.length_cons, List.length_append] at h
  omega

private theorem shortAnsAt_sessG_ij {ℓ : ℕ}
    {pB : Bool} {c0 : Bytes} {r : Option (RecvResult (Plain ℓ))}
    (h : ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ)
      (.inl (.inr (_root_.ReductionDsl.boolToParty pB, c0))) r) :
    (BitCodec.encode r).length ≤ 8 * ℓ + 1024 := by
  unfold ShortAnsAt at h
  dsimp only [sessHonestAnsBudget] at h
  let q0 := (_root_.ReductionDsl.boolToParty pB, c0)
  change (false :: true :: (BitCodec.encode q0 ++ BitCodec.encode r)).length ≤
    (false :: true :: BitCodec.encode q0).length + (8 * ℓ + 1024) at h
  simp only [List.length_cons, List.length_append] at h
  omega

private theorem shortAnsAt_sessG_cr {ℓ : ℕ}
    {pB : Bool} {r : Option (GhostState Bytes)}
    (h : ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ)
      (.inr (_root_.ReductionDsl.boolToParty pB)) r) :
    (BitCodec.encode r).length ≤ 18 * ℓ + 2 ^ 26 := by
  unfold ShortAnsAt at h
  dsimp only [sessHonestAnsBudget] at h
  let q0 := _root_.ReductionDsl.boolToParty pB
  change (true :: (BitCodec.encode q0 ++ BitCodec.encode r)).length ≤
    (true :: BitCodec.encode q0).length + (18 * ℓ + 2 ^ 26) at h
  simp only [List.length_cons, List.length_append] at h
  omega

private theorem liftSessionComp_forwardExtSmC_eq {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (sq0 : Expr (e2eOps ℓ P C K decT encT) Γ₀ CryptoVerification.E2E.Costed.smQT) :
    liftSessionComp (Pt := Pt) (forwardExtSmC sq0) =
      .caseSum (liftPfxExpr (Pt := Pt) sq0)
        (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .tr (.var .zero))
          (.ret (.pair (.var .zero) (.pair .none .none))))
        (.caseSum (.var .zero)
          (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ch (.var .zero))
            (.ret (.pair (.var .zero) (.pair .none .none))))
          (.caseSum (.var .zero)
            (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .dl (.var .zero))
              (.ret (.pair .none (.pair (.var .zero) .none))))
            (.caseSum (.var .zero)
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ij (.var .zero))
                (.ret (.pair .none (.pair (.var .zero) .none))))
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .cr (.var .zero))
                (.ret (.pair .none (.pair .none (.var .zero)))))))) := rfl

private theorem psupp_forwardExtSm_honest {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hHon : PrefixSessHonestAns A)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀
      CryptoVerification.E2E.Costed.smQT)
    (hsq0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true)
    {P : Env Γ' → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
      (fun _ sr => ExtSmRespHonest ℓ sr) := by
  have hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) = true :=
    (qFree_renExpr _ ξ _).trans hsq0
  rw [liftSessionComp_forwardExtSmC_eq]
  dsimp only [renComp, renExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ hsq]
  refine CSuppNF.caseSum ?_ ?_
  · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree ℓ Pt MP w hw0 .tr _ rfl]
    refine CSuppNF.bind
      (Ra := fun ρ1 y =>
        SessHonestAns ℓ (e2eSessionToQ ℓ Pt .tr (envHd ρ1)) (e2eSessionAnsFwd ℓ Pt .tr (envHd ρ1) y))
      (CSuppNF.query _ _ fun ρ1 _ y hy => by
        rcases ρ1 with _ | ⟨⟨pB, m0, r0⟩, _⟩
        exact hHon .tr (pB, (m0, r0)) y hy) ?_
    rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
    refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
    rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, r0⟩, _⟩⟩
    simp only [envHd_cons, envTl_cons, Expr.eval, Env.get, e2eSessionToQ, e2eSessionAnsFwd] at hS ⊢
    dsimp only [ExtSmRespHonest]
    exact ⟨shortAnsAt_sessG_tr hS.1,
      (extSmRespHonest_none ℓ (Pt := Pt)).2⟩
  · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
    refine CSuppNF.caseSum ?_ ?_
    · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree ℓ Pt MP w hw0 .ch _ rfl]
      refine CSuppNF.bind
        (Ra := fun ρ1 y =>
          SessHonestAns ℓ (e2eSessionToQ ℓ Pt .ch (envHd ρ1))
            (e2eSessionAnsFwd ℓ Pt .ch (envHd ρ1) y))
        (CSuppNF.query _ _ fun ρ1 _ y hy => by
          rcases ρ1 with _ | ⟨⟨pB, m0, m1, r0⟩, _⟩
          exact hHon .ch (pB, (m0, (m1, r0))) y hy) ?_
      rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
      refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
      rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, m1, r0⟩, _⟩⟩
      simp only [envHd_cons, envTl_cons, Expr.eval, Env.get, e2eSessionToQ, e2eSessionAnsFwd] at hS ⊢
      dsimp only [ExtSmRespHonest]
      exact ⟨shortAnsAt_sessG_ch hS.1,
        (extSmRespHonest_none ℓ (Pt := Pt)).2⟩
    · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
      refine CSuppNF.caseSum ?_ ?_
      · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree ℓ Pt MP w hw0 .dl _ rfl]
        refine CSuppNF.bind
          (Ra := fun ρ1 y =>
            SessHonestAns ℓ (e2eSessionToQ ℓ Pt .dl (envHd ρ1))
              (e2eSessionAnsFwd ℓ Pt .dl (envHd ρ1) y))
          (CSuppNF.query _ _ fun ρ1 _ y hy => by
            rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
            exact hHon .dl (pB, c0) y hy) ?_
        rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
        refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
        rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
        simp only [envHd_cons, envTl_cons, Expr.eval, Env.get, e2eSessionToQ, e2eSessionAnsFwd] at hS ⊢
        dsimp only [ExtSmRespHonest]
        exact ⟨(extSmRespHonest_none ℓ (Pt := Pt)).1,
          ⟨shortAnsAt_sessG_dl hS.1, hS.2⟩,
          (extSmRespHonest_none ℓ (Pt := Pt)).2.2⟩
      · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
        refine CSuppNF.caseSum ?_ ?_
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree ℓ Pt MP w hw0 .ij _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              SessHonestAns ℓ (e2eSessionToQ ℓ Pt .ij (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .ij (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
              exact hHon .ij (pB, c0) y hy) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
          simp only [envHd_cons, envTl_cons, Expr.eval, Env.get, e2eSessionToQ, e2eSessionAnsFwd] at hS ⊢
          dsimp only [ExtSmRespHonest]
          exact ⟨(extSmRespHonest_none ℓ (Pt := Pt)).1,
            ⟨shortAnsAt_sessG_ij hS.1, hS.2⟩,
            (extSmRespHonest_none ℓ (Pt := Pt)).2.2⟩
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree ℓ Pt MP w hw0 .cr _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              SessHonestAns ℓ (e2eSessionToQ ℓ Pt .cr (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .cr (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨pB, _⟩
              exact hHon .cr pB y hy) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨pB, _⟩⟩
          simp only [envHd_cons, envTl_cons, Expr.eval, Env.get, e2eSessionToQ, e2eSessionAnsFwd] at hS ⊢
          dsimp only [ExtSmRespHonest]
          exact ⟨(extSmRespHonest_none ℓ (Pt := Pt)).1,
            (extSmRespHonest_none ℓ (Pt := Pt)).2.1,
            ⟨shortAnsAt_sessG_cr hS.1, hS.2⟩⟩

/-! ### §3.3. Conjunctive `PSuppNF` Walk of `extSmStepHaltedC` & Exported Closers -/

/-- Parametric conjunctive `PSuppNF` walk of `extSmStepHaltedC`: instantiated with `Q_resp := True`
for unconditional state/shape/`KindGsInv` preservation under **all** `A`, and with
`Q_resp := ExtSmRespHonest ℓ` under `PrefixSessHonestAns A`. -/
theorem extSmStepHaltedC_psupp_gen {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    {Q_resp : (atomicSmRT ℓ Pt).denote → Prop}
    (hNone : Q_resp (none, (none, none)))
    (hFwd : ∀ {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
      (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
      (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀
        CryptoVerification.E2E.Costed.smQT),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true →
      ∀ {P' : Env Γ' → Prop},
        PSuppNF ℓ Pt MP w hw0 A P'
          (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
          (fun _ sr => Q_resp sr)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun ρ y => Q_resp y.1 ∧ ExtSmDrvPost (σE.eval ρ) y.2) := by
  have hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true := by
    simp only [qFree, hqfK, hqfS, hqfQ, Bool.and_self]
  dsimp only [extSmStepHaltedC, lift1Comp, wk1Comp, extSmStepC, letV, bindV, caseOptV,
    liftSessionComp, renComp]
  unfold PSuppNF
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ hqfArg]
  refine CSuppNF.bind
    (Ra := fun ρ (vArg : (Ty.prod .nat (.prod (drvTy S ℓ Pt) (atomicSmQT ℓ Pt))).denote) =>
      vArg.2.1 = σE.eval ρ)
    (CSuppNF.ret _ fun _ _ => rfl) ?_
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
  refine CSuppNF.bind
    (Ra := fun ρ1 (vp : (Ty.prod .nat (.prod (drvTy S ℓ Pt) (atomicSmQT ℓ Pt))).denote) =>
      vp.2.1 = σE.eval (envTl ρ1))
    (CSuppNF.ret _ fun ρ1 ⟨_, hEq⟩ => by
      rcases ρ1 with _ | ⟨⟨vk, vs, vsq⟩, ρ⟩
      exact hEq) ?_
  refine psupp_ite_any _ ?_ ?_
  · refine pesupp_of_qFree rfl fun ρ2 ⟨_, hEq⟩ => ⟨hNone, ?_⟩
    rcases ρ2 with _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩
    simp only [envHd_cons, envTl_cons] at hEq ⊢
    subst hEq
    exact extSmDrvPost_refl _
  · refine psupp_caseOpt_any _ (pesupp_any _) ?_ ?_
    · refine pesupp_of_qFree rfl fun ρ2 ⟨⟨_, hEq⟩, _⟩ => ⟨hNone, ?_⟩
      rcases ρ2 with _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩
      simp only [envHd_cons, envTl_cons] at hEq ⊢
      subst hEq
      exact extSmDrvPost_refl _
    · let τp0 : Ty (e2eSig ℓ) :=
        .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
      let τd0 : Ty (e2eSig ℓ) := e2eModelInstTy S ℓ
      let τim0 : Ty (e2eSig ℓ) := e2eInstMetaTy S ℓ
      let τsq0 : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.smQT
      let τsr0 : Ty (e2eSig ℓ) :=
        CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
      let tp := liftTy (Pt := Pt) τp0
      let td := liftTy (Pt := Pt) τd0
      let tim := liftTy (Pt := Pt) τim0
      let tsq := liftTy (Pt := Pt) τsq0
      let tsr := liftTy (Pt := Pt) τsr0
      let ξ1 : ∀ {u}, Var [tp, tp] u → Var (tp :: tp :: Γ) u :=
        bLiftRenAt tp (wk1RenAt tp Γ)
      let ξ2 : ∀ {u}, Var (liftCtx (Pt := Pt) [τd0, τp0, τp0]) u → Var (td :: tp :: tp :: Γ) u :=
        bLiftRenAt td ξ1
      let ξ3 : ∀ {u}, Var (liftCtx (Pt := Pt) [τim0, τd0, τp0, τp0]) u →
          Var (tim :: td :: tp :: tp :: Γ) u :=
        bLiftRenAt tim ξ2
      let ξ4 : ∀ {u}, Var (liftCtx (Pt := Pt) [τsq0, τim0, τd0, τp0, τp0]) u →
          Var (tsq :: tim :: td :: tp :: tp :: Γ) u :=
        bLiftRenAt tsq ξ3
      let ξ5 : ∀ {u}, Var (liftCtx (Pt := Pt) [τsr0, τsq0, τim0, τd0, τp0, τp0]) u →
          Var (tsr :: tsq :: tim :: td :: tp :: tp :: Γ) u :=
        bLiftRenAt tsr ξ4
      obtain ⟨hGetQF, hGetMem⟩ := listGetOpt_drvInstMeta_qFree_and_mem
        (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) nInst_step
        (Γ₀ := [τd0, τp0, τp0]) (Γ' := td :: tp :: tp :: Γ) ξ2
        (.fst (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero))) rfl rfl
      refine psupp_caseOpt_any _
        (pesupp_of_qFree hGetQF fun _ _ => rfl) ?_ ?_
      · refine pesupp_of_qFree rfl fun ρ3 ⟨⟨⟨_, hEq⟩, _⟩, _⟩ => ⟨hNone, ?_⟩
        rcases ρ3 with _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at hEq ⊢
        subst hEq
        exact extSmDrvPost_refl _
      · refine psupp_ite_any _ ?_ ?_
        · refine pesupp_conseq (pesupp_pair (pesupp_of_qFree rfl fun _ _ => hNone)
            (pesupp_drvSetInstMeta_listSet nInst_step
              (Γ₀ := [τim0, τd0, τp0, τp0]) (Γ' := tim :: td :: tp :: tp :: Γ) ξ3
              (.fst (.snd (.var (.succ (.succ .zero)))))
              (.fst (.var (.succ (.succ .zero))))
              (.pair (.bool true) (.pair (.bool true) (.snd (.snd (.var .zero)))))
              rfl rfl
              (pesupp_of_qFree rfl fun ρ4 ⟨_, hOpt⟩ => by
                rcases ρ4 with _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩
                exact ⟨im, hGetMem _ im hOpt, rfl⟩)))
            (fun _ h => h) fun ρ4 y ⟨⟨⟨_, hEq⟩, _⟩, _⟩ hy => ?_
          rcases ρ4 with _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at hEq ⊢
          dsimp only [ξ3, ξ2, ξ1, liftPfxExpr,
            Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, liftVar, renExpr,
            bLiftRenAt, wk1RenAt,
            Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen, wk1Ren,
            Expr.eval, Env.get] at hy
          subst hEq
          exact hy
        · refine psupp_caseOpt_any _ (pesupp_any _) ?_ ?_
          · refine pesupp_of_qFree rfl fun ρ4 ⟨⟨⟨⟨_, hEq⟩, _⟩, _⟩, _⟩ => ⟨hNone, ?_⟩
            rcases ρ4 with _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hEq ⊢
            subst hEq
            exact extSmDrvPost_refl _
          · refine psupp_bind
              (Ra := fun _ sr => Q_resp sr)
              (hFwd (Γ₀ := [τsq0, τim0, τd0, τp0, τp0])
                (Γ' := tsq :: tim :: td :: tp :: tp :: Γ) ξ4 (.var .zero) rfl) ?_
            refine pesupp_conseq (pesupp_pair
              (pesupp_of_qFree (R := fun _ y => Q_resp y) rfl fun ρ6 ⟨_, hQr⟩ => by
                rcases ρ6 with _ | ⟨sr, _⟩
                exact hQr)
              (pesupp_drvSetInstMeta_listSet nInst_step
                (Γ₀ := [τsr0, τsq0, τim0, τd0, τp0, τp0])
                (Γ' := tsr :: tsq :: tim :: td :: tp :: tp :: Γ) ξ5
                (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.ite
                  (.and (.not (imBobAccepted (.var (.succ (.succ .zero)))))
                    (isBobAcceptSmRE (.var (.succ .zero)) (.var .zero)))
                  (.pair (.bool true)
                    (.pair (bhE2EInstIkACorrE b_step.q_total b_step.q_total
                        (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                        (.var (.succ (.succ (.succ .zero)))))
                      (.snd (.snd (.var (.succ (.succ .zero)))))))
                  (.var (.succ (.succ .zero))))
                rfl rfl
                (pesupp_ite_any _
                  (pesupp_conseq
                    (pesupp_pair
                      (pesupp_of_qFree (R := fun _ _ => True) rfl fun _ _ => trivial)
                      (pesupp_pair (pesupp_any _)
                        (pesupp_of_qFree
                          (R := fun (ρ6 : Env (tsr :: tsq :: tim :: td :: tp :: tp :: Γ)) z =>
                            z = (renExpr ξ5 (liftPfxExpr (Pt := Pt)
                              (Γ := [τsr0, τsq0, τim0, τd0, τp0, τp0])
                              (.snd (.snd (.var (.succ (.succ .zero))))))).eval ρ6)
                          rfl fun _ _ => rfl)))
                    (fun _ h => h) fun ρ6 vVal ⟨⟨⟨_, hOpt⟩, _⟩, _⟩ ⟨_, _, h22⟩ => by
                      rcases ρ6 with
                        _ | ⟨sr, _ | ⟨sq', _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩⟩⟩
                      exact ⟨im, hGetMem _ im hOpt, h22⟩)
                  (pesupp_of_qFree rfl fun ρ6 ⟨⟨⟨_, hOpt⟩, _⟩, _⟩ => by
                    rcases ρ6 with
                      _ | ⟨sr, _ | ⟨sq', _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩⟩⟩
                    exact ⟨im, hGetMem _ im hOpt, rfl⟩))))
              (fun _ h => h) fun ρ6 y ⟨⟨⟨⟨⟨_, hEq⟩, _⟩, _⟩, _⟩, _⟩ hy => ?_
            rcases ρ6 with
              _ | ⟨sr, _ | ⟨sq', _ | ⟨im, _ | ⟨d, _ | ⟨⟨vp1, vpS, vpQ⟩, _ | ⟨vArg, ρ⟩⟩⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hEq ⊢
            dsimp only [ξ5, ξ4, ξ3, ξ2, ξ1, liftPfxExpr,
              Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, liftVar, renExpr,
              bLiftRenAt, wk1RenAt,
              Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen, wk1Ren,
              Expr.eval, Env.get] at hy
            subst hEq
            exact hy

/-- **Unconditional `ExtSmDrvPost` closer on `extSmStepHaltedC`** (holds for **every**
`A : AnsPred` with zero session-answer assumptions). -/
theorem extSmStepHaltedC_drvPost {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun ρ y => ExtSmDrvPost (σE.eval ρ) y.2) :=
  (extSmStepHaltedC_psupp_gen (A := A) (Q_resp := fun _ => True) b_step nInst_step kE σE sqE
    hqfK hqfS hqfQ trivial (fun _ _ _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) fun _ _ _ hy => hy.2

/-! ### §3.4. Codec Bridge `ExtSmRespHonest` ⇒ `ShortAnsAt ∧ BhAnsWordWFSat` & `restrictHonest` Bridge -/

private theorem shortAns_add_inl_bh {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q}
    (h : ShortAnsAt S₁ (fun _ => nAns) q a) :
    ShortAnsAt (S₁ + S₂) (fun _ => nAns) (.inl q) a := by
  unfold ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', S₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAns_add_inr_bh {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q}
    (h : ShortAnsAt S₂ (fun _ => nAns) q a) :
    ShortAnsAt (S₁ + S₂) (fun _ => nAns) (.inr q) a := by
  unfold ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAns_single_bh {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsAt (Q →ₒ R) (fun _ => nAns) q a := by
  unfold ShortAnsAt
  dsimp only
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]
  omega

private theorem sm_lift_bh {S : Setup} {ℓ : ℕ} (sid : ℕ)
    (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq) {cap : ℕ}
    (hCap : cap ≤ bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩))
    (h : ShortAnsAt (SessG ℓ) (fun _ => cap) smq r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩) r := by
  have hS' : (BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode smq).length + cap := h
  unfold ShortAnsAt
  change (true :: (BitCodec.encode sid ++
      BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
    (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length +
      bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩)
  simp only [List.length_cons, List.length_append]
  omega

/-- **Per-value codec bridge for `ExtSmRespHonest`**: any `r` satisfying `ExtSmRespHonest ℓ r`
decodes under `e2eTargetGameCodecSat S ℓ Pt w` (`64 ≤ w ≤ 192`) to a `ShortAnsAt` and
`BhAnsWordWFSat` `BhG S ℓ` answer for **every** `t : (BhG S ℓ).Domain`. -/
theorem bhAns_of_extSmRespHonest {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w)
    (t : (BhG S ℓ).Domain) (r : (atomicSmRT ℓ Pt).denote)
    (hr : ExtSmRespHonest ℓ r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr r)) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr r)) := by
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · exact ⟨shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_single_bh kq
      (prefixHandleAnsPost_guard_dflt ℓ (Pt := Pt) 0))), trivial⟩
  · exact ⟨shortAns_add_inl_bh (shortAns_add_inr_bh (shortAns_single_bh ctl
      (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => nomatch h⟩
  · obtain ⟨hwL, ⟨hrrL, hrrW⟩, ⟨hstL, hstW⟩⟩ := hr
    rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inl_bh
        (shortAns_add_inl_bh (shortAns_single_bh qTr hwL))))), trivial⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inl_bh
        (shortAns_add_inr_bh (shortAns_single_bh qCh hwL))))), trivial⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inr_bh
        (shortAns_single_bh qDl hrrL)))),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inl (.inl (.inr qDl))) _ hrrW⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inr_bh
        (shortAns_single_bh qIj hrrL))),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inl (.inr qIj)) _ hrrW⟩
    · have hid : r.2.2.map id = r.2.2 := by cases r.2.2 <;> rfl
      refine ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inr_bh (shortAns_single_bh qCr ?_)),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inr qCr) _ ?_⟩
      · change (BitCodec.encode (r.2.2.map id)).length ≤ 18 * ℓ + 2 ^ 26
        rwa [hid]
      · change ∀ g0, r.2.2.map id = some g0 → _
        rw [hid]
        exact hstW

/-- **Honest-response `PSuppNF` closer on `extSmStepHaltedC`** under `PrefixSessHonestAns A`. -/
theorem extSmStepHaltedC_honest_resp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hHon : PrefixSessHonestAns A)
    (t : (BhG S ℓ).Domain) (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun _ y =>
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1)) ∧
        BhAnsWordWFSat w S ℓ t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1))) :=
  (extSmStepHaltedC_psupp_gen (A := A) (Q_resp := ExtSmRespHonest ℓ) b_step nInst_step kE σE sqE
    hqfK hqfS hqfQ (extSmRespHonest_none ℓ)
    (fun ξ sq0 hsq => psupp_forwardExtSm_honest hHon ξ sq0 hsq)).conseq
    (fun _ h => h) fun _ y _ hy => bhAns_of_extSmRespHonest S ℓ w hWin t y.1 hy.1

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (impl : QueryImpl S₁ (OracleComp S₂)) {β : Type} (mx : OracleComp S₁ β) :
    support (simulateQ impl mx) ⊆ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q k ih =>
      intro b hb
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hb
      obtain ⟨u, _, hb'⟩ := hb
      simp only [support_bind, support_query, Set.mem_iUnion, Set.mem_univ, exists_const]
      exact ⟨u, ih u hb'⟩

/-- **Generic `AnswersIn` → `gsupp` support bridge**: simulating any wire computation `oa` through
an implementation `impl` satisfying `AnswersIn impl A` lands inside `gsupp I A oa`. -/
theorem support_simulateQ_subset_gsupp_of_answersIn {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {A : AnsPred I} (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    support (simulateQ impl oa) ⊆ gsupp I A oa := by
  intro v hv
  have hSome : some v ∈ support (some <$> simulateQ impl oa) := by
    simp only [support_map, Set.mem_image]
    exact ⟨v, hv, rfl⟩
  rw [← simulateQ_ansGuard_run impl A hA oa] at hSome
  exact mem_support_of_mem_support_simulateQ impl _ hSome

/-- **`restrictHonest (MPrimSessHonest ℓ)` → `gsupp ... prefixHonestAnsPred` bridge** for
`HaltedPrefixRedCodeResidualWide.post_honest_resp`. -/
theorem mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest
    (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α) :
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    support (simulateQ
        (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) oa) ⊆
      gsupp (prefixLiftIface ℓ Pt MP w hw0) (prefixHonestAnsPred ℓ Pt MP w hw0) oa := by
  intro eW
  refine support_simulateQ_subset_gsupp_of_answersIn _
    (answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ)
      (prefixHonestAnsPred ℓ Pt MP w hw0) fun g x a ha => ?_) oa
  have hfb : (prefixWireBij ℓ Pt MP w hw0).ansFwd g x
      ((prefixWireBij ℓ Pt MP w hw0).ansBack g x a) = a :=
    (prefixWireBij ℓ Pt MP w hw0).fwd_back g x a
  exact Eq.mp (congrArg (MPrimSessHonest ℓ ((prefixWireBij ℓ Pt MP w hw0).toQ g x) ·) hfb.symm) ha

end ExtSmStep

/-! ## §4. Machine-Checked `X25519Pt` Witnesses (Regime A, Regime A `ℓ = 999999`, Regime B, & Regime B `ℓ = 999999`) -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
