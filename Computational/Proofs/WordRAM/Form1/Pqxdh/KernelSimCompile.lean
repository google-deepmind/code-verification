/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSimUnder
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
public import Computational.Specifications.LibsignalCli.ElfNative  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen  -- proof-setup: allow-public-import
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims

/-!
# Native macro-free `ExtCodeC`, `KernelSim` compile bridges, and `w`-free `AdvLink` assembly (L3)

Untrusted, proof-side only (L3, SHA #8).

Shared compile-and-simulation bridge consumed by both L5 (`KeyIndKernelSim.lean` /
`AbstractBridge.lean`) and L3 (`AuthKernelSim.lean`):

1. **Concrete native re-sampled macro-free `ExtCodeC` bundles (`pqECNat*`, §1):**
   `pqECNatReSamp` (specialized to `pqECNatAuthPrim`, `pqECNatAuthSigDdh`, `pqECNatPrfMk`,
   `pqECNatPrfHmac`) pairs `atomicSampCodeR` (`pqBaseSampFn w hw`), `PqQuerySer.nativeQueryCode`,
   and `concreteCompMapCfmCode`, with closed `ExtWC`, `ExtLC 1145`, `ExtRC 7`,
   `compReq ≤ 14 * cm.size`, `sampX = 6`, linear `queryX`, and `< 2 ^ 64` `descBits` dischargers
   at `τ = 9, C = 1145` (`s ≤ 2 ^ 29`).
2. **Closed `RedGenOK1` / `RedGenOK` wrappers on `reSampR (pqBaseSampFn w hw) (canon*R W R)` (§2):**
   discharge tag/argument canonicality unconditionally, requiring only `redOpsB pqMFOpB R = true`
   (or `redOps2B pqMFOpB R = true`).
3. **1-stage and 2-stage `compileRedB` / `withKindFuels` → `Link.KernelSim1` / `KernelSim2`
   (`KernelSim2Q`) bridges (§3).**
4. **Query-conditioned `nativeAnsA` → `RunEqD` / `RunEqD2` bridges and **`w`-free** native answer
   bounds via `wordCodec 1` (§4):**
   because `layEnc sEnc (B.codLay g) y` is independent of `w`, instantiating `PqPrimAnsBg` and
   `PqAuthAnsBg` at `w := 1` eliminates `12 * w ≤ nAns` completely (needed for unbounded `w` in
   `UnboundedSide` / `UnboundedAuthSide`), while two-parameter `SpqrOutBounded2 P B_msg B_st`
   covers both `SpqrOutBounded P B` (`B_msg = B_st = B`) and linear SPQR bounds
   (`B_msg = 8192, B_st = 16384`).
5. **Ready-to-call `KeyIndCanonKernelSim` → `KeyIndAdvLink` (unconditional under `2 ^ 16 ≤ nAns`)
   and `AuthCanonKernelSim` → `AuthAdvLink` (both per-`P` and quantified-`P`, §5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec OracleRAMTransducer
  RAMMacros RAMProgram RAMSnapshot RAMTransducerMid TargetWireBridge TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec capQ capQ₀ stepFuel)
open _root_.MainSecurity.RAMBound (unifAssocBridge unifBridge)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty bits pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  DdhQuery GapDhWithSign GapSigEufCma KemShCr KeyIndAdversary MessageKeys PrfChainKey PrfHmac
  PrfHmacQuery PrfMsgKeys PrfMsgKeysQuery PrimBaseSpec PrimQuery Primitives QueryBudget Setup
  SigQuery authSpec isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery keyIndSpec prfHmacSpec
  prfMsgKeysSpec primBaseImpl primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily authGdhQueryBudget
  authPrimIfacePrimQueryWeight gdhPrimQueryBudget gdhQueryBudget primQueryBudget
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire gdhWire intWire keyIndGame mkWire
  shcrWire sigWire)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (fgKeyInd1KeyGapDhKindAtomicProg pqxdhKeyInd1KeyKindCostedSims shcrKeyInd1KeyKindAtomicProg
   sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
  (shcrKeyInd1KeyKindAtomicProg_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
  (aeadCpa1KeyKindProgH_q_prim prfCk1KeyKindProgH_primBounded prfHmac1KeyKindProgH_primBounded
   prfMsgKeys1KeyKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr
   primElim0 primElimL primImpl_eq_pure primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
  (isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg prfCk1KeyKindProg prfHmac1KeyKindProg prfMsgKeys1KeyKindProg
   shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (a1g2KindProgH_elim a1s2KindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
  (shcrAuth1KeyKindProgH_eval1_elim shcrAuth1KeyKindProgH_eval2_elim)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireBridge
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA unguard
  unguard_compose)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC compReq_le_compSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize
  compileCodec_descBits_le_ramDesc_add_op dslRed2Size dslRedSize redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2
  compileCodec2_descBits_add_le_ramDesc_add_op red2OpW)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryR asmExtCodeC asmExtLC asmExtRC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ DesSerOKG
  GuardedQueriesWithin PhaseOKG RedGenOK1 RedHolesRB WireQueriesWithin compQFit compileRedB
  compileRedB_kernel_eq_implA gsupp_bind_elim phaseOKG_of_genOKC run_eq_of_implA_q
  run_simulateQ_ansGuard_inl simulateQ_ansGuard_run_qinv wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt MidRelQ ReachOK2QY RedGenOK
  RedHoles2NYB compileRed2B compileRed2B_eval1Kernel_coup_optNQ compileRed2B_eval2_eq_atQY
  answersInOpt_liftImpl simOpt)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel optionT_lift_inj' simulateQ_wireEval1
  simulateQ_wireEval2 wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ
  wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ
  wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_R
  atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.PqSampR (atomicSampCodeR_L64 pqSampR)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extL pqEMF_extR pqEMF_extWOp_K
  pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif run_liftImpl)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval1_transport eval2_transport
  eval_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
  (withKindFuels2_compileRed2B_PW_descBits withKindFuels_compileCodecB_descBits)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer
  (withKindFuels_compileRedB_kernel_eq_of_phases)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (eval1Kernel_coup_phases_kind
  eval2Kernel_eq_phases_kind)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort IntCacheShort MkCacheShort
  SpqrOutBounded aeadEnc_length_le authBg authBg_aeadDec_of authBg_aeadEnc_of authBg_chainKdfNext
  authBg_chainKdfSeed authBg_default authBg_deriveMsgKeys authBg_primVal_inl authBg_rootCreateChain
  authBg_spqrInitRecv_of authBg_spqrInitSend_of authChalBg authChalBg_hm_default
  authChalBg_intReal_inr authChalBg_mk_default authChalBg_mkReal_inr authSigDdhBg
  authSigDdhBg_default authSigDdhBg_gdhReal_inr authSigDdhBg_sigReal_inr capDefault
  intCacheShort_nil intReal_preserves_short mkCacheShort_nil mkReal_preserves_short)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (answersInSInv_capChal capChal
  capQ_eq_self simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (answersInSInv_capChalS
  simulateQ_capQ_run_eq_of_stateful)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_prim0
  coinUnif_capChalS_primL cpaSplit_cpaAdvOf_choose implS_prim_liftTarget_add runEqD2_reSampR2
  runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 aeadIndCpa_eq_of_runEqD2
  capChalS cpaSplit gapDhWithSign_eq_of_runEqD gapDhWithSign_eq_of_runEqD_base
  gapSigEufCma_eq_of_runEqD gapSigEufCma_eq_of_runEqD_base gdhReal intReal
  kemShCr_eq_of_runEqD2 mkReal prfChainKey_eq_of_runEqD prfHmac_eq_of_runEqD
  prfMsgKeys_eq_of_runEqD shcrYOK sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthAdvLink AuthReds KeyIndAdvLink
  KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest GdhInHonest
  ShcrIn₁Honest SigInHonest authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthC pqPrimToAuthR2
  pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (AuthPrfCpaHElim AuthSigGdhHPrimCap KernelSim1
  KernelSim1Aux KernelSim2 KernelSim2Aux WireCompat a1g2KindProgH_ddh_sig_caps
  a1s2KindProgH_sig_ddh_caps aeadCpa1KeyKindProg_choose_len_le answersInSInv_keyIndGdhReal
  answersInSInv_keyIndPrim_capChalS answersInSInv_keyIndSigReal capQ₀_eq_capQ coinUnif_gdhReal
  coinUnif_intReal coinUnif_mkReal coinUnif_primBaseImpl coinUnif_sigReal keyIndPrimAnsPred
  keyIndPrimAnsPred_default keyIndPrimAnsPred_primBaseImpl keyIndSigDdhAnsPred pqBaseSampFn
  pqBaseSampFn_deq pqPrimToAuthR2_totalQueries primBaseImpl_inl reSampR2_authPrim_primBounded
  runEqD2_pqPrimToAuthR2 runEqD_of_authCoinDropRel_primElimL runEqD_of_coinDropRel_primElimL
  runEqD_of_primElim0 runEqD_of_primElimL
  runEqD_pqSigDdhToAuthR runEqD_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonAuthSigDdhTag CanonPrfHmacTag CanonPrfMkArg CanonWidths QueriesArgIn RedQueriesArgIn ansBridgeReSamp canonAuthPTag canonAuthPrimC canonAuthPrimC_pqMFOpB canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 canonAuthPrimR2_queriesIn canonAuthPrimR_queriesIn canonAuthSigDdhC canonAuthSigDdhC_pqMFOpB canonAuthSigDdhR canonAuthSigDdhR_queriesIn canonPrfHmacC canonPrfHmacC_pqMFOpB canonPrfHmacR canonPrfHmacR_queriesIn canonPrfMkC canonPrfMkC_pqMFOpB canonPrfMkR canonPrfMkR_queriesArgIn mapQueryComp pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW pqAuthSigDdhW_bridgeCompat pqAuthSigDdhWireSecW pqPrfHmacW_bridgeCompat pqPrfHmacWireSecW pqPrfMkW_bridgeCompat pqPrfMkWireSecW queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange
  ckH_inRange gdhKH_toAuth_inRange ramDescH_add_lt_two_pow_64_29 reSampR2_canonAuthPrimR2_runEqD2
  reSampR2_canon_cpaH_runEqD2 reSampR_canonAuthPrimR_eval reSampR_canonAuthSigDdhR_eval
  reSampR_canon_hmH_eval reSampR_canon_mkH_eval shcrAH_inRange shcrK_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_ck
  clampFixedBounded_gdh clampFixedBounded_of_shcrYOK clampFixedBounded_shcr1 clampFixedBounded_sig
  clampIn1 clampIn1_eval clampIn2 pqSigDdhToAuthR_clampIn1 redQueriesIn2_clampIn2
  redQueriesIn_clampIn1 runEqD2_clampIn2 totalQueries_clampIn2)

/-! ## 1. Native re-sampled macro-free `ExtCodeC` bundles (`pqECNat*`) and resource bounds -/

section ExtCodeNat

/-- Generic native re-sampled macro-free `ExtCodeC` bundle: `atomicSampCodeR` +
`PqIfaceQuerySer.nativeQueryCode` + `concreteCompMapCfmCode`. Matches the `asmExtCodeC` argument of
`CanonComp.pq*_redGenOK*` definitionally (`rfl`). -/
@[expose] def pqECNatReSamp {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI I f) :=
  asmExtCodeC (atomicSampCodeR w hw hI) ((querySerReSamp Sr f).nativeQueryCode hw cap)
    concreteCompMapCfmCode

/-- Native macro-free `ExtCodeC` on `reSampI pqAuthPrimIface (pqBaseSampFn w hw)`. -/
@[expose] def pqECNatAuthPrim (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) cap

/-- Native macro-free `ExtCodeC` on `reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)`. -/
@[expose] def pqECNatAuthSigDdh (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) cap

/-- Native macro-free `ExtCodeC` on `reSampI pqPrfMkIface (pqBaseSampFn w hw)` (`6 ≤ w`). -/
@[expose] def pqECNatPrfMk (w : Nat) (hw6 : 6 ≤ w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) :=
  pqECNatReSamp w (by omega) (pqBaseSampFn w (by omega)) rfl (pqPrfMkQuerySer hw6) cap

/-- Native macro-free `ExtCodeC` on `reSampI pqPrfHmacIface (pqBaseSampFn w hw)`. -/
@[expose] def pqECNatPrfHmac (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqPrfHmacQuerySer hw) cap

section Bounds

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

/-- Sampler extra `sampX = 6` (`XS = 0`). -/
theorem pqECNatReSamp_sampX (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat)
    (s : (reSampI I f).smp.Samp) (x : ((reSampI I f).smp.sDom s).denote) :
    (pqECNatReSamp w hw f hI Sr cap).sampX s x = 6 := by
  change (atomicSampCodeR w hw hI).XS s x + 6 = 6
  generalize reSampI I f = J at hI s x
  cases J; dsimp only [pqSampR] at hI; subst hI; rfl

/-- Exact bit-length query-extra upper bound (`68 * cap` via `DesSlope.ndesSlopeTD`) for
`pqECNatReSamp`. -/
theorem pqECNatReSamp_queryX_bits_le (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat)
    (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSamp w hw f hI Sr cap).queryX g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * cap + w + 14306 := by
  have hxq := (querySerReSamp Sr f).XQ_bits_le hw cap g x
  change ((querySerReSamp Sr f).nativeQueryCode hw cap).XQ g x + 6 ≤ _
  exact le_trans (Nat.add_le_add_right hxq 6) (by
    dsimp only [ansBridgeReSamp] at hxq ⊢
    omega)

/-- **`ExtWC N`** for `pqECNatReSamp` (`512 ≤ N`, `w ≤ N`, `wordCap w ≤ N`, `cap ≤ N`). -/
theorem pqECNatReSamp_extWC {N w cap : Nat} (hw : 0 < w) (hN : 512 ≤ N) (hwN : w ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) :
    ExtWC N (pqECNatReSamp w hw f hI Sr cap) :=
  asmExtWC _ _ _ (by omega)
    (atomicSampCodeR_W hw (by omega) hwc hN hI)
    ((querySerReSamp Sr f).queryW hw (by omega) hwN hcap)
    (concreteCompMapCfmCode_W (by omega))

/-- **`ExtLC C`** for `pqECNatReSamp` (`64 ≤ w`, `1145 ≤ C`). -/
theorem pqECNatReSamp_extLC {C w cap : Nat} (hw64 : 64 ≤ w) (hC : 1145 ≤ C) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ExtLC C (pqECNatReSamp w (by omega) f hI Sr cap) := by
  have hqL1145 := (querySerReSamp Sr f).queryL (by omega) cap
  have hqLC : QueryL C ((querySerReSamp Sr f).nativeQueryCode (by omega) cap) :=
    ⟨fun g => le_trans (hqL1145.len_le g) hC⟩
  exact asmExtLC _ _ _ (by omega)
    (atomicSampCodeR_L64 hw64 (by omega) hI) hqLC
    (concreteCompMapCfmCode_L (by omega))

/-- **`ExtRC 7`** for `pqECNatReSamp`. -/
theorem pqECNatReSamp_extRC (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat) :
    ExtRC 7 (pqECNatReSamp w hw f hI Sr cap) := by
  have hqR7 : QueryR 7 ((querySerReSamp Sr f).nativeQueryCode hw cap) :=
    ⟨fun g => le_trans (((querySerReSamp Sr f).queryR hw cap).req_le g) (by decide)⟩
  exact asmExtRC _ _ _ (by decide)
    (atomicSampCodeR_R hw (by decide) hI) hqR7
    (concreteCompMapCfmCode_R le_rfl)

end Bounds

end ExtCodeNat

/-! ## 2. Closed `RedGenOK1` / `RedGenOK` wrappers on `reSampR (pqBaseSampFn w hw) (canon*R W R)` -/

section CanonRedGen

@[simp] theorem compOpsB_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) (f : SampFn I) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    compOpsB p (reSampC f c) = compOpsB p c := by
  induction c <;> simp_all [reSampC, compOpsB] <;> rfl

@[simp] theorem redOpsB_reSampR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (p : O.Op → Bool) (f : SampFn I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    redOpsB p (reSampR f R) = redOpsB p R := by
  simp [redOpsB, reSampR]

@[simp] theorem redOps2B_reSampR2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool) (f : SampFn I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B p (reSampR2 f R) = redOps2B p R := by
  simp [redOps2B, reSampR2]

@[simp] theorem redOpsB_canonAuthPrimR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonAuthPrimR W R) = redOpsB pqMFOpB R := by
  dsimp only [redOpsB, canonAuthPrimR, CanonComp.mapQueryRed]
  rw [ ← canonAuthPrimC_pqMFOpB W R.init, ← canonAuthPrimC_pqMFOpB W R.handle,
    ← canonAuthPrimC_pqMFOpB W R.finish ]
  rfl

@[simp] theorem redOps2B_canonAuthPrimR2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (canonAuthPrimR2 W R) = redOps2B pqMFOpB R := by
  dsimp only [redOps2B, canonAuthPrimR2, CanonComp.mapQueryRed2]
  rw [ ← canonAuthPrimC_pqMFOpB W R.init, ← canonAuthPrimC_pqMFOpB W R.handlePre,
    ← canonAuthPrimC_pqMFOpB W R.chDone, ← canonAuthPrimC_pqMFOpB W R.resume,
    ← canonAuthPrimC_pqMFOpB W R.handlePost, ← canonAuthPrimC_pqMFOpB W R.finish ]
  rfl

@[simp] theorem redOpsB_canonAuthSigDdhR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonAuthSigDdhR W R) = redOpsB pqMFOpB R := by
  dsimp only [redOpsB, canonAuthSigDdhR, CanonComp.mapQueryRed]
  rw [ ← canonAuthSigDdhC_pqMFOpB W R.init, ← canonAuthSigDdhC_pqMFOpB W R.handle,
    ← canonAuthSigDdhC_pqMFOpB W R.finish ]
  rfl

@[simp] theorem redOpsB_canonPrfMkR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonPrfMkR W R) = redOpsB pqMFOpB R := by
  dsimp only [redOpsB, canonPrfMkR, CanonComp.mapQueryRed]
  rw [ ← canonPrfMkC_pqMFOpB W R.init, ← canonPrfMkC_pqMFOpB W R.handle,
    ← canonPrfMkC_pqMFOpB W R.finish ]
  rfl

@[simp] theorem redOpsB_canonPrfHmacR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonPrfHmacR W R) = redOpsB pqMFOpB R := by
  dsimp only [redOpsB, canonPrfHmacR, CanonComp.mapQueryRed]
  rw [ ← canonPrfHmacC_pqMFOpB W R.init, ← canonPrfHmacC_pqMFOpB W R.handle,
    ← canonPrfHmacC_pqMFOpB W R.finish ]
  rfl

end CanonRedGen

/-! ## 3. `compileRedB` / `withKindFuels` → `KernelSim1` & `KernelSim2` / `KernelSim2Q` bridges -/

section KernelSimBridges

/-- **2-stage `KernelSim2` enriched with `GuardedQueriesWithin` along `wireEval1` and reachable
`wireEval2` continuations** (needed when `Ans` is `nativeAnsA nAns` and target-level answer bounds
hold on a query-domain invariant `Q`, such as `AuthDomShort`). When `Q` holds syntactically on all
AST query nodes (`RedQueriesArgIn2 Q`), any plain `Link.KernelSim2` upgrades to `KernelSim2Q`
unconditionally (`KernelSim2.toQ_of_argIn`). -/
@[expose] def KernelSim2QAux {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (J : Iface pqAtomicSig T)
    [cD : BitCodec (wireSpec J).Domain]
    [cP : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (Ans : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps J G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote
      (Ty.unit : Ty pqAtomicSig).denote (Ty.bool : Ty pqAtomicSig).denote out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  ∃ RelMid : RAMTransducerMid G (Ty.bool : Ty pqAtomicSig).denote R.r →
      Mid G (Ty.bool : Ty pqAtomicSig).denote Rd.π.denote Rd.σ.denote ch.denote → Prop,
    Coup (fun p q => p.1 = q.1 ∧ RelMid p.2 q.2)
      (simulateQ (liftImpl (implA J Ans))
        (R.eval1Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
          (fun _ => oa) x qFuel))
      (simulateQ (liftImpl (implA J Ans))
        (wireEval1 Rd (fun _ => oa) x qFuel wire.cAOut.defaultVal)) ∧
    GuardedQueriesWithin J Ans Q (fun _ => 0) 0
      (wireEval1 Rd (fun _ => oa) x qFuel wire.cAOut.defaultVal) ∧
    (∀ mid m, RelMid mid m → ∀ y : rIn2.denote, YOK y →
      GuardedQueriesWithin J Ans Q (fun _ => 0) 0
        (wireEval2 Rd m y qFuel wire.cAOut.defaultVal) ∧
      simulateQ (implA J Ans)
          (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
            mid y qFuel) =
        simulateQ (implA J Ans) (wireEval2 Rd m y qFuel wire.cAOut.defaultVal))

/-- Query-conditioned 2-stage `KernelSim2` over `B : WireSec W T I` and `reSampR2 f Rd`. -/
@[expose] def KernelSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  KernelSim2QAux (reSampI I f) (cD := (B.reSamp f).domCodec) (cP := (B.reSamp f).pairCodec)
    Ans Q (reSampR2 f Rd) YOK wire R w qFuel oa x

/-- **1-stage non-step compiler holes (`RedInitFinHolesRB`):** exact subset of `RedHolesRB`
consumed by `kernelSim1_withKindFuels_holes` (`xStep`, `reqStep`, `dsStep`, and `fitsStep` are
omitted so `rc.step.xMax` never needs `Fits w` at `w = 64`). -/
structure RedInitFinHolesRB {S : Sig} {O : Ops S} {ιG ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {G : OracleSpec ιG} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel → InvN n snap s →
    Reach n s → X (.cons s (.cons b .nil)) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
  dsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b) R.finish
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- **1-stage `withKindFuels (compileRedB …) ks` → `Link.KernelSim1`** from `RedInitFinHolesRB` +
per-query `PhaseOKG` on `handle` (never touches `rc.step.xMax` / `dsStep`). -/
theorem kernelSim1_withKindFuels_holes {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    {Bm w qFuel : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    (rc : RedCode) (ks : List Nat)
    (InvN : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : Nat → Rd.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hHoles : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      RedInitFinHolesRB (I := reSampI I f) Bm w RAMMacros.none enc Ans Q_in E EC (reSampR f Rd) rc
        (wire.withBridge (wireBridgeT (reSampI I f))) InvN Reach x qFuel)
    (hB : 28 ≤ Bm) (hw : 23 * w + 30 ≤ 128 * Bm)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel Bm rc.step (reSampR f Rd).handle) ks wire.game t)
    (hstep : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.step (reSampR f Rd).handle)
          (fS t) snap (wire.game.encQ t) (reSampR f Rd).handle (.cons s (.cons (Cd.qenc t) .nil))
          id (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
            wire.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa) :
    KernelSim1 B_ws f Ans Rd wire
      (withKindFuels (compileRedB Bm w E EC (reSampR f Rd) rc) ks) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    obtain ⟨XI, hXI, bXI⟩ := hHoles.xInit
    obtain ⟨XF, hXF, bXF⟩ := hHoles.xFin
    exact withKindFuels_compileRedB_kernel_eq_of_phases (reSampR f Rd) rc ks
      (wire.withBridge (wireBridgeT (reSampI I f))) InvN Reach x qFuel fS hfS
      hHoles.reachInit hHoles.reachStep
      (phaseOK_of_genOKC ((hHoles.gen hB hw).init hXI) rc.init hHoles.reqInit _ _ _ bXI _ _
        hHoles.dsInit hHoles.fitsInit)
      hstep
      (fun n snap s b hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).finish hXF) rc.fin
        hHoles.reqFin _ _ _ (bXF n snap s b hn hs hr) _ _ (hHoles.dsFin n snap s b hn hs hr)
        (hHoles.fitsFin n snap s b hn hs hr))
      (fun _ => oa) (fun _ => hQ) (fun _ => hG)

/-- **2-stage non-step compiler holes (`RedNonStepHoles2NYB`):** exact subset of `RedHoles2NYB`
consumed by `kernelSim2_withKindFuels2_holes` (`xPre`, `xPost`, `reqPre`, `reqPost`, `dsPre`,
`dsPost`, `fitsPre`, and `fitsPost` are omitted so `rc.pre.xMax` / `rc.post.xMax` never need
`Fits w` at `w = 64`). -/
structure RedNonStepHoles2NYB {S : Sig} {O : Ops S} {ιG ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {G : OracleSpec ιG} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    X (.cons s (.cons b .nil)) ≤ rc.cd.xMax
  xRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s →
    Reach2 n s → X (.cons s (.cons b (.cons y .nil))) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqCD : compReq E EC R.chDone ≤ rc.cd.room
  reqRes : compReq E EC R.resume ≤ rc.res.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2)
  dsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    DesSerOKG I w M enc A rc.cd (compilePhase w E EC rc.cd R.chDone) (compLen E EC R.chDone)
      (B * R.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode b) R.chDone
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
        ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s)
  dsRes : ∀ snap pv s (t : ιG) y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
    DesSerOKG I w M enc A rc.res (compilePhase w E EC rc.res R.resume) (compLen E EC R.resume)
      (B * R.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) R.resume
      (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2)
  dsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b ++ ws.cIn₂.encode y) R.finish
      (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

/-- **2-stage `withKindFuels2 (compileRed2B …) ksPre ksPost` → `Link.KernelSim2`** from
`RedNonStepHoles2NYB` + per-query `PhaseOKG` on `handlePre` and `handlePost`. -/
theorem kernelSim2_withKindFuels2_holes {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → Rd.π.denote → Rd.σ.denote → Prop)
    (Reach1 Reach2 : Nat → Rd.σ.denote → Prop) (ReachP : Rd.π.denote → Rd.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hHoles : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      RedNonStepHoles2NYB (I := reSampI I f) Bm w RAMMacros.none enc Ans Q_in YOK E EC
        (reSampR2 f Rd) rc (wire.withBridges (wireBridgeT (reSampI I f)) (wireBridgeT (reSampI I f)))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qFuel qFuel x)
    (hB : 28 ≤ Bm) (hw : 23 * w + 30 ≤ 128 * Bm)
    (fP fO : G.Domain → Nat)
    (hfP : ∀ t : G.Domain, Q_in t →
      fP t ≤ stepFuel w (phaseFuel Bm rc.pre (reSampR2 f Rd).handlePre) ksPre wire.game t)
    (hfO : ∀ t : G.Domain, Q_in t →
      fO t ≤ stepFuel w (phaseFuel Bm rc.post (reSampR2 f Rd).handlePost) ksPost wire.game t)
    (hpre : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, Q_in t → n < qFuel → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.pre (reSampR2 f Rd).handlePre) (fP t) snap (wire.game.encQ t)
          (reSampR2 f Rd).handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel (reSampR2 f Rd) t wire.game wire.cCh (Inv1 n) InvP))
    (hpost : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, Q_in t → n < qFuel → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.post (reSampR2 f Rd).handlePost) (fO t) snap (wire.game.encQ t)
          (reSampR2 f Rd).handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × Rd.σ.denote) =>
            wire.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hG : AllGameQueries Q_in oa) :
    KernelSim2 B_ws f Ans Rd YOK wire
      (withKindFuels2 (compileRed2B Bm w E EC (reSampR2 f Rd) rc) ksPre ksPost) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
  let J := reSampI I f
  obtain ⟨XI, hXI, bXI⟩ := hHoles.xInit
  obtain ⟨XC, hXC, bXC⟩ := hHoles.xCD
  obtain ⟨XR, hXR, bXR⟩ := hHoles.xRes
  obtain ⟨XF, hXF, bXF⟩ := hHoles.xFin
  refine ⟨MidRelQ (reSampR2 f Rd) Q_in
      (fun snap s => Inv2 qFuel snap s ∧ Reach2 qFuel s)
      (fun snap pv s => InvP snap pv s ∧ ReachP pv s),
    eval1Kernel_coup_phases_kind (reSampR2 f Rd) _ _ _ _ _ _ _ _ _ _ _ _ ksPre ksPost
      (wire.withBridges (wireBridgeT J) (wireBridgeT J))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qFuel qFuel x fP hfP
      hHoles.reach.rInit hHoles.reach.rPre hHoles.reach.rCD
      (phaseOK_of_genOKC ((hHoles.gen hB hw).init hXI) rc.init hHoles.reqInit _ _ _ bXI _ _
        hHoles.dsInit hHoles.fitsInit)
      hpre
      (fun n snap s b hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).chDone hXC) rc.cd
        hHoles.reqCD _ _ _ (bXC n snap s b hn hs hr) _ _ (hHoles.dsCD n snap s b hn hs hr)
        (hHoles.fitsCD n snap s b hn hs hr))
      (liftImpl (implA J Ans)) (answersInOpt_liftImpl _ Ans (answersIn_implA Ans))
      (fun _ => oa) (fun _ => hG),
    fun mid m hm y hy => eval2Kernel_eq_phases_kind (reSampR2 f Rd) _ _ _ _ _ _ _ _ _ _ _ _
      ksPre ksPost (wire.withBridges (wireBridgeT J) (wireBridgeT J))
      Inv2 InvP Reach2 ReachP qFuel fO hfO hHoles.reach.rRes hHoles.reach.rPost
      (fun snap pv s t y' ht hy' hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).resume hXR)
        rc.res hHoles.reqRes _ _ _ (bXR snap pv s y' hy' hs hr) _ _
        (hHoles.dsRes snap pv s t y' ht hy' hs hr) (hHoles.fitsRes snap pv s y' hy' hs hr))
      hpost
      (fun n snap s b y' hy' hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).finish hXF)
        rc.fin hHoles.reqFin _ _ _ (bXF n snap s b y' hy' hn hs hr) _ _
        (hHoles.dsFin n snap s b y' hy' hn hs hr) (hHoles.fitsFin n snap s b y' hy' hn hs hr))
      mid m hm y hy⟩

end KernelSimBridges

/-! ## 4. Query-conditioned `nativeAnsA` → `RunEqD` / `RunEqD2` & `w`-free native answer bounds -/

section QueryConditionedWire

/-- `WireQueriesWithin` is invariant under `f <$>` (only leaf values change; the query tree is
identical). -/
theorem wireQueriesWithin_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → Nat} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) α) (rem : Nat) :
    WireQueriesWithin I Q wt (f <$> oa) rem ↔ WireQueriesWithin I Q wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WireQueriesWithin]
  | query_bind t mx ih =>
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [← map_eq_bind_pure_comp, WireQueriesWithin, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun y => ih y (rem - wt g)

/-- Query-conditioned `AnswersInSInv` (`fun g x y => Q g x → A g x y`) gives `AnswersInSInvQ` at any
weight function `wt` and constant invariant `fun _ => Inv`. -/
theorem answersInSInvQ_of_imp {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {I : Iface S T}
    {spec' : OracleSpec ι'} {σ : Type}
    {impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {A : AnsPred I} {Inv : σ → Prop}
    (h : AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv) (wt : I.Tag → Nat) :
    AnswersInSInvQ impl Q wt A (fun _ => Inv) :=
  ⟨fun _ u s hs p hp => h.1 u s hs p hp,
   fun _ g x s _ hqx hs p hp =>
     let hp' := h.2 g x s hs p hp
     ⟨hp'.1 hqx, hp'.2⟩⟩

/-- **Query-conditioned distributional coupling transport (`=ᵈ`)**: weakens
`QueryCapTransferPrimS.bind_run'_evalDistEq_of_coup_implA` from unguarded `AnswersInSInv impl A Inv`
to `AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv` whenever `GuardedQueriesWithin` holds on
`Y` (`X` inherits `GuardedQueriesWithin` automatically via the shared coupling witness `K` and
`wireQueriesWithin_map_iff`). -/
theorem bind_run'_evalDistEq_of_coup_implA_q {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [OracleSpec.AnswerMeasure spec']
    {σ : Type} (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv)
    {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hQY : GuardedQueriesWithin I A Q (fun _ => 0) 0 Y)
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a =ᵈ g b) :
    ((simulateQ impl X).run' s >>= f) =ᵈ ((simulateQ impl Y).run' s >>= g) := by
  have hAQ := answersInSInvQ_of_imp hA (fun _ => 0)
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1
    rwa [OptionT.run_map] at h2
  have hQK : WireQueriesWithin I Q (fun _ => 0) K 0 := by
    have hY0 : WireQueriesWithin I Q (fun _ => 0) (Option.map Prod.snd <$> K) 0 := by
      rw [hproj Prod.snd Y hJ2]; exact hQY
    exact (wireQueriesWithin_map_iff (Option.map Prod.snd) K 0).mp hY0
  have hQX : GuardedQueriesWithin I A Q (fun _ => 0) 0 X := by
    unfold GuardedQueriesWithin
    rw [← hproj Prod.fst X hJ1]
    exact (wireQueriesWithin_map_iff (Option.map Prod.fst) K 0).mpr hQK
  let Z := (simulateQ impl K).run s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 Z0 →
      (fun z : Option (α × β) × σ => (z.1.map pr, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s := by
    intro δ pr Z0 hpr hQZ
    have h := congrArg (fun z => (simulateQ impl z).run s) (hproj pr Z0 hpr)
    simp only [simulateQ_map, StateT.run_map] at h
    rw [h, simulateQ_ansGuard_run_qinv impl Q (fun _ => 0) A (fun _ => Inv) hAQ Z0 hQZ s hs]
  have hZX := hZ Prod.fst X hJ1 hQX
  have hZY := hZ Prod.snd Y hJ2 hQY
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ)
      (D : OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := by
    intro δ Z0 h D
    rw [StateT.run'_eq, bind_map_left, bind_map_left]
    rfl
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  rw [hrw X f D, hrw Y g D, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rcases hzo : z.1 with _ | ⟨a, b⟩
  · exfalso
    have hm : (z.1.map Prod.fst, z.2) ∈
        support ((fun z : Option (α × β) × σ => (z.1.map Prod.fst, z.2)) <$> Z) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hz
    rw [hZX, support_map] at hm
    obtain ⟨p, -, hp⟩ := hm
    rw [hzo] at hp
    simp at hp
  · have hzK : z.1 ∈ support K := by
      have hz' : z.1 ∈ support ((simulateQ impl K).run' s) := by
        rw [StateT.run'_eq, support_map]
        exact Set.mem_image_of_mem _ hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') impl K s hz'
    rw [hzo] at hzK
    exact hfg a b (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

/-- **1-stage query-conditioned `RunEqD` from `Link.KernelSim1`**: requires `AnswersInSInv` only on
queries satisfying `Q` (`fun g x y => Q g x → Ans g x y`). -/
theorem runEqD_wire_of_kernelSim1_q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote) (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans Rd wire R w qFuel oa x)
    (hQW : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
      (wireRedR (reSampR f Rd) (fun _ => oa) x))
    {Good : ImplClass T}
    (hGood : ∀ σ (chal : QueryImpl T (StateT σ ProbComp)) s, Good σ chal s →
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
        (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s) :
    RunEqD Good (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f Rd).eval (fun _ => oa) x) :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    let J := reSampI I f
    have hcompat : BridgeCompatJ (B.reSamp f).wireIso wire.bridge :=
      hw_br ▸ B.reSamp_bridgeCompat f hB
    refine RunEqD.of_run_eq fun σ chal s hg => ?_
    obtain ⟨Inv, hA, hs⟩ := hGood σ chal s hg
    have htr : R.eval w RAMMacros.none wire (fun _ => oa) x qFuel =
        R.eval w RAMMacros.none (wire.withBridge (wireBridgeT J)) (fun _ => oa) x qFuel :=
      eval_transport (B.reSamp f).wireIso R w RAMMacros.none wire _ (fun _ => oa) x qFuel
        fun q => by rw [hcompat q, wireBridgeT_toQueryImpl]
    rw [htr]
    have hEq := run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0 (chal ∘ₛ wireBridge J)
      (fun _ => Inv) (answersInSInvQ_of_imp hA (fun _ => 0)) wire.cOut.defaultVal hSim hQW s hs
    rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose,
      Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_wireRedR] at hEq
    rw [OracleRAMTransducer.eval, show (wire.withBridge (wireBridgeT J)).bridge.toQueryImpl =
      wireBridge J from wireBridgeT_toQueryImpl J]
    exact hEq

/-- **2-stage query-conditioned `RunEqD2` from `KernelSim2Q`**: requires `hd`, `hG₁`, and `hG₂`
only on queries satisfying `Q` (`fun g x y => Q g x → Ans g x y`). -/
theorem runEqD2_wire_of_kernelSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (hw₁ : wire.bridge₁ = br) (hw₂ : wire.bridge₂ = br)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2Q B f Ans Q Rd YOK wire R w qFuel oa x)
    {k : ℕ} (ps : Fin k → ιT → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ιT) → T i)
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
    (hd : ∀ g x', Q g x' → Ans g x' ((reSampI I f).dec g x' (d ((reSampI I f).enc g x'))))
    (hG₁ : ∀ impl, Good₁ impl → ∀ g x' u, Q g x' →
      u ∈ support (impl ((reSampI I f).enc g x')) → Ans g x' ((reSampI I f).dec g x' u))
    (hG₂ : ∀ σ (impl₂ : QueryImpl T (StateT σ ProbComp)) s, Good₂ σ impl₂ s →
      ∃ Inv, AnswersInSInv (capChalS ps d impl₂ ∘ₛ wireBridge (reSampI I f))
        (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv (b₂, s))
    (hY₁ : ∀ j, IsQueryBoundP ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j,
      IsQueryBoundP ((reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal)
        (fun i => ps j i = true) (b₂ j)) :
    RunEqD2 Good₁ Good₂ YOK
      (capQ ps b₁ d (R.eval1 w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun mid y => capQ ps b₂ d (R.eval2 w RAMMacros.none wire mid y qFuel))
      ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun m y => (reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal) :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    let J := reSampI I f
    have hc₁ : BridgeCompatJ (B.reSamp f).wireIso wire.bridge₁ := hw₁ ▸ B.reSamp_bridgeCompat f hB
    have hc₂ : BridgeCompatJ (B.reSamp f).wireIso wire.bridge₂ := hw₂ ▸ B.reSamp_bridgeCompat f hB
    obtain ⟨RelMid, hK₁, hQW₁, hK₂⟩ := hSim
    intro impl hg₁ β Φ hΦ
    have hev₁ := eval1_transport (B.reSamp f).wireIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
      (R := R) (wd := w) (M := RAMMacros.none) (w := wire)
      (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) (fun _ => oa) x qFuel
    have hev₂ : ∀ mid y, R.eval2 w RAMMacros.none wire mid y qFuel =
        R.eval2 w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J)) mid y qFuel :=
      fun mid y => eval2_transport (B.reSamp f).wireIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
        (R := R) (wd := w) (M := RAMMacros.none) (w := wire)
        (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y qFuel
    simp only [hev₁, hev₂]
    let ws' := wire.withBridges (wireBridgeT J) (wireBridgeT J)
    have hA₁ : AnswersInSInv (capChal ps d impl ∘ₛ wireBridge J)
        (fun g x' y => Q g x' → Ans g x' y) (fun _ => True) :=
      answersInSInv_capChal ps d impl (fun g x' y => Q g x' → Ans g x' y)
        (fun g x' hq => hd g x' hq) (fun g x' u hu hq => hG₁ impl hg₁ g x' u hq hu)
    have hL : simulateQ impl (capQ ps b₁ d (R.eval1 w RAMMacros.none ws' (fun _ => oa) x qFuel)) =
        (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
          (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) x qFuel)).run' b₁ := by
      rw [simulateQ_capQ, QueryImpl.simulateQ_compose]
      change (simulateQ (capChal ps d impl) (simulateQ ws'.bridge₁.toQueryImpl
        (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) x qFuel))).run' b₁ = _
      dsimp only [ws', TwoStageWireSpec.withBridges]
      rw [wireBridgeT_toQueryImpl]
    have hR : simulateQ impl ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal) =
        (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
          (wireEval1 (reSampR2 f Rd) (fun _ => oa) x qFuel wire.cAOut.defaultVal)).run' b₁ := by
      conv_lhs => rw [← capQ_eq_self ps b₁ d _ hY₁]
      rw [simulateQ_capQ, QueryImpl.simulateQ_compose, simulateQ_wireEval1]
    rw [hL, hR]
    refine bind_run'_evalDistEq_of_coup_implA_q (I := J) Ans Q _ (fun _ => True) hA₁ hK₁ hQW₁ b₁
      trivial _ _ fun p q hpq => ?_
    rw [hpq.1]
    refine hΦ q.1 _ _ fun y hy => RunEqD.of_run_eq fun σ impl₂ s hg₂ => ?_
    obtain ⟨Inv, hA₂, hs⟩ := hG₂ σ impl₂ s hg₂
    obtain ⟨hQW₂, hK₂eq⟩ := hK₂ p.2 q.2 hpq.2 y hy
    refine simulateQ_capQ_run_eq_of_stateful ps b₂ d impl₂ _ _ s ?_ (hY₂ q.2 y hy)
    have hRun := run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0
      (capChalS ps d impl₂ ∘ₛ wireBridge J) (fun _ => Inv) (answersInSInvQ_of_imp hA₂ (fun _ => 0))
      ws'.cOut.defaultVal hK₂eq hQW₂ (b₂, s) hs
    rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
    change (simulateQ (capChalS ps d impl₂) (simulateQ ws'.bridge₂.toQueryImpl
      (R.eval2Kernel w RAMMacros.none ws' p.2 y qFuel))).run (b₂, s) = _
    dsimp only [ws', TwoStageWireSpec.withBridges]
    rwa [wireBridgeT_toQueryImpl]

/-! ### Syntactic `QueriesArgIn` → `GuardedQueriesWithin` for `wireRedR`, `wireEval1`, `wireEval2` -/

theorem queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    cm.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction cm <;> simp_all [Comp.queries]

/-- Syntactic `QueriesArgIn Q cm` discharges `compQFit A Q cm ρ` at every environment `ρ`. -/
theorem compQFit_of_queriesArgIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Q : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesArgIn Q cm → ∀ ρ : Env Γ, compQFit A Q cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, ρ => h ρ
  | _, _, .bind c k, h, ρ =>
      ⟨compQFit_of_queriesArgIn A c h.1 ρ,
       fun x _ => compQFit_of_queriesArgIn A k h.2 (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ => by
      dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_queriesArgIn A c h.1 ρ;
        exact compQFit_of_queriesArgIn A d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_of_queriesArgIn A n h.1 ρ
      | some x => exact compQFit_of_queriesArgIn A s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_of_queriesArgIn A l h.1 (.cons x ρ)
      | inr y => exact compQFit_of_queriesArgIn A r h.2 (.cons y ρ)
  | _, _, .iter _ _ body, hb, ρ =>
      fun _ _ a _ => compQFit_of_queriesArgIn A body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ
  | _, _, .mapM _ _ p, hp, ρ | _, _, .consumeFirstM _ _ p _, hp, ρ =>
      fun x _ => compQFit_of_queriesArgIn A p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
      fun _ _ x _ acc _ => compQFit_of_queriesArgIn A f hf (.cons x (.cons acc ρ))

theorem wireEval_queriesWithin_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (h : compQFit A Q cm ρ) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireEval cm ρ) := by
  have h0 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) cm ρ h
  rwa [queries_zero] at h0

theorem wireHandlerImpl_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {σ : Ty S}
    (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ)) (hh : QueriesArgIn Q h)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ s : σ.denote,
      GuardedQueriesWithin I A Q (fun _ => 0) 0 ((simulateQ (wireHandlerImpl h) oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    exact GuardedQueriesWithin.pure 0 _
  | query_bind q mx ih =>
    intro s
    rcases q with u | t
    · have hrun : ((simulateQ (wireHandlerImpl h)
          (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s) =
          liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
            fun v => (simulateQ (wireHandlerImpl h) (mx v)).run s := by
        simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
      rw [hrun]
      unfold GuardedQueriesWithin
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind]
      exact fun v => ih v s
    · have hrun : ((simulateQ (wireHandlerImpl h)
          (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s) =
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
            (simulateQ (wireHandlerImpl h) (mx (Cd.rdec t v.1))).run v.2 := by
        simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
      rw [hrun]
      exact GuardedQueriesWithin.bind
        (wireEval_queriesWithin_zero A Q h _ (compQFit_of_queriesArgIn A h hh _))
        fun v _ => ih (Cd.rdec t v.1) v.2

/-- Unconditional `GuardedQueriesWithin` for `wireRedR` from syntactic `RedQueriesArgIn Q R`. -/
theorem wireRedR_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (hR : RedQueriesArgIn Q R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRedR R Adv x) := by
  unfold wireRedR wireRed
  refine GuardedQueriesWithin.bind
    (wireEval_queriesWithin_zero A Q R.init _ (compQFit_of_queriesArgIn A R.init hR.init _))
    (n₂ := 0 + 0) fun p _ => ?_
  exact GuardedQueriesWithin.bind
    (wireHandlerImpl_queriesWithin_of_argIn A R.handle hR.handle (Adv p.1) p.2)
    fun r _ => wireEval_queriesWithin_zero A Q R.finish _
      (compQFit_of_queriesArgIn A R.finish hR.finish _)

theorem wireRun1_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hpre : QueriesArgIn Q R.handlePre) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (n : ℕ) (s : R.σ.denote),
      GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRun1 R dflt oa n s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n s
    rw [wireRun1_pure]
    exact GuardedQueriesWithin.pure 0 _
  | query_bind q mx ih =>
    intro n s
    rcases q with u | t
    · rw [wireRun1_inl]
      unfold GuardedQueriesWithin
      change WireQueriesWithin I Q (fun _ => 0)
        (simulateQ (ansGuard I A)
          (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun x =>
            wireRun1 R dflt (mx x) n s)).run 0
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind]
      exact fun x => ih x n s
    · cases n with
      | zero =>
        rw [wireRun1_inr_zero]
        exact GuardedQueriesWithin.pure 0 _
      | succ n =>
        rw [wireRun1_inr_succ]
        refine GuardedQueriesWithin.bind
          (wireEval_queriesWithin_zero A Q R.handlePre _
            (compQFit_of_queriesArgIn A R.handlePre hpre _))
          (n₂ := 0) fun o _ => ?_
        rcases o with ⟨v, s'⟩ | ⟨_, _, _⟩
        · exact ih (Cd.rdec t v) n s'
        · exact GuardedQueriesWithin.pure 0 _

theorem wireRunFuel_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {σ : Ty S}
    (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ)) (hh : QueriesArgIn Q h) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (n : ℕ) (s : σ.denote),
      GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRunFuel h dflt oa n s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n s
    rw [wireRunFuel_pure]
    exact GuardedQueriesWithin.pure 0 _
  | query_bind q mx ih =>
    intro n s
    rcases q with u | t
    · rw [wireRunFuel_inl]
      unfold GuardedQueriesWithin
      change WireQueriesWithin I Q (fun _ => 0)
        (simulateQ (ansGuard I A)
          (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun x =>
            wireRunFuel h dflt (mx x) n s)).run 0
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind]
      exact fun x => ih x n s
    · cases n with
      | zero =>
        rw [wireRunFuel_inr_zero]
        exact GuardedQueriesWithin.pure 0 _
      | succ n =>
        rw [wireRunFuel_inr_succ]
        exact GuardedQueriesWithin.bind
          (GuardedQueriesWithin.map _ (wireEval_queriesWithin_zero A Q h _
            (compQFit_of_queriesArgIn A h hh _)))
          (n₂ := 0) fun r _ => ih r.1 n r.2

/-- Syntactic argument-aware query predicate across all six phases of a `TwoStageCostedReduction`. -/
structure RedQueriesArgIn2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (Q : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : QueriesArgIn Q R.init
  handlePre : QueriesArgIn Q R.handlePre
  chDone : QueriesArgIn Q R.chDone
  resume : QueriesArgIn Q R.resume
  handlePost : QueriesArgIn Q R.handlePost
  finish : QueriesArgIn Q R.finish

/-- Unconditional `GuardedQueriesWithin` for `wireEval1` from `RedQueriesArgIn2 Q R`. -/
theorem wireEval1_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (hR : RedQueriesArgIn2 Q R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireEval1 R Adv x fuel dflt) := by
  unfold wireEval1
  refine GuardedQueriesWithin.bind
    (wireEval_queriesWithin_zero A Q R.init _ (compQFit_of_queriesArgIn A R.init hR.init _))
    (n₂ := 0 + 0) fun p _ => ?_
  refine GuardedQueriesWithin.bind
    (wireRun1_queriesWithin_of_argIn A R hR.handlePre dflt (Adv p.1) fuel p.2)
    (n₂ := 0) fun m _ => ?_
  rcases m with ⟨b, s'⟩ | ⟨_, _, _, _, _⟩
  · exact GuardedQueriesWithin.bind
      (wireEval_queriesWithin_zero A Q R.chDone _ (compQFit_of_queriesArgIn A R.chDone hR.chDone _))
      (n₂ := 0) fun _ _ => GuardedQueriesWithin.pure 0 _
  · exact GuardedQueriesWithin.pure 0 _

/-- Unconditional `GuardedQueriesWithin` for `wireEval2` from `RedQueriesArgIn2 Q R`. -/
theorem wireEval2_queriesWithin_of_argIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (A : AnsPred I) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (hR : RedQueriesArgIn2 Q R)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireEval2 R m y fuel dflt) := by
  unfold wireEval2
  rcases m with ⟨b, s⟩ | ⟨t, _, p, s, k⟩
  · simp only [pure_bind]
    exact wireEval_queriesWithin_zero A Q R.finish _
      (compQFit_of_queriesArgIn A R.finish hR.finish _)
  · dsimp only
    refine GuardedQueriesWithin.bind
      (GuardedQueriesWithin.map (fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
        (wireEval_queriesWithin_zero A Q R.resume _
          (compQFit_of_queriesArgIn A R.resume hR.resume _)))
      (n₂ := 0) fun v _ =>
        GuardedQueriesWithin.bind
          (wireRunFuel_queriesWithin_of_argIn A R.handlePost hR.handlePost dflt (k v.1) fuel v.2)
          (n₂ := 0) fun q _ =>
            wireEval_queriesWithin_zero A Q R.finish _
              (compQFit_of_queriesArgIn A R.finish hR.finish _)

/-- Plain `Link.KernelSim2` upgrades to `KernelSim2Q` unconditionally whenever `RedQueriesArgIn2 Q Rd`
holds syntactically. -/
theorem kernelSim2_toQ_of_argIn {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} {B : WireSec W T I} {f : SampFn I} {Ans : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    {Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out}
    {YOK : rIn2.denote → Prop}
    {wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote}
    {R : TwoStageRAMTransducer} {w qFuel : ℕ}
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (hSim : KernelSim2 B f Ans Rd YOK wire R w qFuel oa x)
    (hQ : RedQueriesArgIn2 Q Rd) :
    KernelSim2Q B f Ans Q Rd YOK wire R w qFuel oa x :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    have hQR : RedQueriesArgIn2 (I := reSampI I f) Q (reSampR2 f Rd) :=
      ⟨(queriesArgIn_reSampC f Rd.init).mpr hQ.init,
       (queriesArgIn_reSampC f Rd.handlePre).mpr hQ.handlePre,
       (queriesArgIn_reSampC f Rd.chDone).mpr hQ.chDone,
       (queriesArgIn_reSampC f Rd.resume).mpr hQ.resume,
       (queriesArgIn_reSampC f Rd.handlePost).mpr hQ.handlePost,
       (queriesArgIn_reSampC f Rd.finish).mpr hQ.finish⟩
    obtain ⟨RelMid, hK₁, hK₂⟩ := hSim
    exact ⟨RelMid, hK₁,
      wireEval1_queriesWithin_of_argIn (I := reSampI I f) (aOut := .bool) Ans (reSampR2 f Rd) hQR
        (fun _ => oa) x qFuel wire.cAOut.defaultVal,
      fun mid m hm y hy =>
        ⟨wireEval2_queriesWithin_of_argIn (I := reSampI I f) (aOut := .bool) Ans (reSampR2 f Rd) hQR
          m y qFuel wire.cAOut.defaultVal,
         hK₂ mid m hm y hy⟩⟩

/-! ### `w`-Free native answer bounds via `wordCodec 1` & two-parameter `SpqrOutBounded2` -/

/-- `KeyInd` tag domain on `pqAuthPrimIface`: only the 11 handshake `PTag`s (`.inl t`). -/
@[expose] def KeyIndPrimDom : pqAuthPrimIface.Tag → Prop
  | .inl _ => True
  | .inr _ => False

/-- `KeyInd` tag domain on `pqAuthSigAndDdhIface`: `.inl (.inl t)` and `.inr c`. -/
@[expose] def KeyIndSigDdhDom : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr _ => True

private theorem keyIndPrimDom_canon (W : CanonWidths)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    RedQueriesArgIn2 (fun g _ => KeyIndPrimDom g) (canonAuthPrimR2 W (pqPrimToAuthR2 R)) := by
  have hc : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t),
      QueriesArgIn (fun g _ => KeyIndPrimDom g) (canonAuthPrimC W (pqPrimToAuthC c)) := by
    intro Γ t c
    induction c with
    | ret _ | sample _ _ => trivial
    | query t0 e =>
        cases t0 <;> exact fun _ => trivial
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  exact ⟨hc R.init, hc R.handlePre, hc R.chDone, hc R.resume, hc R.handlePost, hc R.finish⟩

private theorem keyIndSigDdhDom_canon (W : CanonWidths)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :
    RedQueriesArgIn (fun g _ => KeyIndSigDdhDom g) (canonAuthSigDdhR W (pqSigDdhToAuthR R)) := by
  have hc : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      QueriesArgIn (fun g _ => KeyIndSigDdhDom g) (canonAuthSigDdhC W (pqSigDdhToAuthC c)) := by
    intro Γ t c
    induction c with
    | ret _ | sample _ _ => trivial
    | query g e =>
        rcases g with t0 | (m | ⟨⟩)
        · cases t0 <;> exact fun _ => trivial
        · exact fun _ => trivial
        · exact fun _ => trivial
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  exact ⟨hc R.init, hc R.handle, hc R.finish⟩

private theorem keyIndPrimAnsPred1_to_native {nAns : ℕ} (h16 : 2 ^ 16 ≤ nAns)
    {g : pqAuthPrimIface.Tag} {x : (pqAuthPrimIface.dom g).denote}
    {y : (pqAuthPrimIface.cod g).denote}
    (hg : KeyIndPrimDom g) (hy : keyIndPrimAnsPred 1 nAns g x y) :
    pqAuthPrimAnsBridge.nativeAnsA nAns g x y := by
  rcases g with t | _
  · refine pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos (.inl t) y ?_
    refine le_trans hy ?_
    cases t <;>
      simp only [Computational.Proofs.WordRAM.Form1.PqPrimAnsBg.primBg] <;> omega
  · exact hg.elim

private theorem keyIndSigDdhAnsPred1_to_native {nAns : ℕ} (h16 : 2 ^ 16 ≤ nAns)
    {g : pqAuthSigAndDdhIface.Tag} {x : (pqAuthSigAndDdhIface.dom g).denote}
    {y : (pqAuthSigAndDdhIface.cod g).denote}
    (hg : KeyIndSigDdhDom g) (hy : keyIndSigDdhAnsPred 1 nAns g x y) :
    pqAuthSigDdhAnsBridge.nativeAnsA nAns g x y := by
  rcases g with (t | _) | (m | ⟨⟩)
  · refine pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos (.inl (.inl t)) y ?_
    refine le_trans hy ?_
    cases t <;>
      simp only [Computational.Proofs.WordRAM.Form1.PqTagCapSig.sigBg] <;> omega
  · exact hg.elim
  · exact pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos (.inr (.inl m)) y hy
  · refine pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos (.inr (.inr ())) y ?_
    refine le_trans hy ?_
    simp only [Computational.Proofs.WordRAM.Form1.PqTagCapSig.sigBg]
    omega

/-- **Two-parameter SPQR output-byte bound** separating `pqMsg` cap `B_msg` from state cap `B_st`:
covers both `PqAuthAnsBg.SpqrOutBounded P B` (`B_msg = B_st = B`) and linear SPQR bounds
`stA, pqMsg ≤ k + r + 8128` / `stB ≤ k + m + 8160` (`B_msg = 8192, B_st = 16384`). -/
@[expose] def SpqrOutBounded2 (P : Primitives) (B_msg B_st : Nat) : Prop :=
  (∀ k r stA salt? pqMsg, k.length ≤ 32 → r.length ≤ 32 →
    P.spqrInitSend k r = some (stA, salt?, pqMsg) → stA.length ≤ B_st ∧ pqMsg.length ≤ B_msg) ∧
  (∀ k m stB salt?, k.length ≤ 32 → m.length ≤ B_msg →
    P.spqrInitRecv k m = some (stB, salt?) → stB.length ≤ B_st)

/-- Any `P` satisfying linear SPQR output bounds (`stA, pqMsg ≤ k.length + r.length + 8128` and
`stB ≤ k.length + m.length + 8160`) satisfies `SpqrOutBounded2 P 8192 16384`. -/
theorem spqrOutBounded2_of_linear {P : Primitives}
    (hSend : ∀ k r stA salt? pqMsg, P.spqrInitSend k r = some (stA, salt?, pqMsg) →
      stA.length ≤ k.length + r.length + 8128 ∧ pqMsg.length ≤ k.length + r.length + 8128)
    (hRecv : ∀ k m stB salt?, P.spqrInitRecv k m = some (stB, salt?) →
      stB.length ≤ k.length + m.length + 8160) :
    SpqrOutBounded2 P 8192 16384 :=
  ⟨fun k r stA salt? pqMsg hk hr hs =>
     let ⟨h1, h2⟩ := hSend k r stA salt? pqMsg hs
     ⟨by omega, by omega⟩,
   fun k m stB salt? hk hm hr =>
     let h1 := hRecv k m stB salt? hr
     by omega⟩

private theorem authBg1_le_nAns {nAns : ℕ} (h16 : 2 ^ 16 ≤ nAns) (t : AuthPTag) :
    authBg 1 nAns t ≤ nAns := by
  rcases t with t0 | _
  · cases t0 <;> dsimp only [authBg] <;> omega
  · exact le_rfl

private theorem authPrim_word1_primVal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (h16 : 2 ^ 16 ≤ nAns) (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (hx : AuthDomShort B_msg B_pt B_ct g x) :
    pqAuthPrimAnsBridge.nativeAnsA nAns g x
      (pqAuthPrimIface.dec g x (primVal P (AuthPTag.enc g x))) := by
  refine pqAuthPrimAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos (authBg1_le_nAns h16) ?_
  have h12 : 12 * 1 ≤ nAns := by omega
  rcases g with t | t
  · exact authBg_primVal_inl hP Nat.one_pos h12 h16 t x
  · cases t with
    | rootCreateChain => exact authBg_rootCreateChain hP Nat.one_pos h12 h16 x
    | chainKdfSeed => exact authBg_chainKdfSeed hP Nat.one_pos h12 h16 x
    | chainKdfNext => exact authBg_chainKdfNext hP Nat.one_pos h12 h16 x
    | deriveMsgKeys s => exact authBg_deriveMsgKeys hP Nat.one_pos h12 h16 s x
    | spqrInitSend p c =>
      exact authBg_spqrInitSend_of hP Nat.one_pos p c x B_st B_msg (by omega)
        (fun stA salt? pqMsg hs => hSpqr.1 x.1 x.2 stA salt? pqMsg hx.1 hx.2 hs)
    | spqrInitRecv p c =>
      exact authBg_spqrInitRecv_of hP Nat.one_pos p c x B_st (by omega)
        (fun stB salt? hr => hSpqr.2 x.1 x.2 stB salt? hx.1 hx.2 hr)
    | aeadEnc a m c => exact authBg_aeadEnc_of hP Nat.one_pos a m c x B_pt hx (by omega)
    | aeadDec a c m => exact authBg_aeadDec_of hP Nat.one_pos a c m x B_ct hx (by omega)

end QueryConditionedWire

/-! ## 5. Ready-to-call `KeyIndCanonKernelSim` → `KeyIndAdvLink` & `AuthCanonKernelSim` → `AuthAdvLink` -/

section ReadyLinks

/-- **Canonicalized `KeyInd` kernel simulation bundle (`tightWidths`, `nativeAnsA nAns`):**
all 3 `KeyInd` arms compiled on `canon*R tightWidths` with `pqECNatAuthSigDdh` / `pqECNatAuthPrim`.
Feeds `keyIndAdvLink_of_canonKernelSim` with **zero extra hypotheses** beyond `0 < w` and
`2 ^ 16 ≤ nAns` (no `12 * w ≤ nAns`, no `w ≤ 192`, no `SpqrOutBounded`). -/
structure KeyIndCanonKernelSim (S : Setup) (b : QueryBudget) (w nAns : ℕ) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
        (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths
          (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthPrimAnsBridge.nativeAnsA nAns)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))
        (shcrYOK P) (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

theorem primOnly_isPrimQuery' {ιX : Type} :
    PrimOnly (isPrimQuery (ι := ιX)) := Link.primOnly_isPrimQuery

theorem sigCap_split' :
    ∀ j : Fin 3,
      PrimOnly (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j) ∨
        PrimFree (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j) := Link.sigCap_split

theorem sigCap_coin_false' :
    ∀ (j : Fin 3) (n : ℕ),
      (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false :=
  Link.sigCap_coin_false

theorem gdhCap_split' :
    ∀ j : Fin 3,
      PrimOnly (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) ∨
        PrimFree (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) := Link.gdhCap_split

theorem gdhCap_coin_false' :
    ∀ (j : Fin 3) (n : ℕ),
      (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false :=
  Link.gdhCap_coin_false

theorem prim0Cap_coin_false' :
    ∀ (j : Fin 1) (n : ℕ), (![isPrimQuery₀] j) (Sum.inl n : ℕ ⊕ PrimQuery) = false := by
  intro j n; fin_cases j; rfl

theorem prfCap_split' {ιX : Type} :
    ∀ j : Fin 2,
      PrimOnly (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j) ∨
        PrimFree (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j) := by
  intro j; fin_cases j
  · exact Or.inr fun _ => rfl
  · exact Or.inl primOnly_isPrimQuery'

theorem prfCap_coin_false' {ιX : Type} :
    ∀ (j : Fin 2) (n : ℕ),
      (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j)
        (Sum.inl (Sum.inl n)) = false := by
  intro j n; fin_cases j <;> rfl

abbrev liftImplS {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) : QueryImpl spec (StateT Unit ProbComp) :=
  Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl impl

theorem absorb_liftImpl_primBaseImpl' (P : Primitives) (t : PrimBaseSpec.Domain) :
    simulateQ (liftImplS (primBaseImpl P)) (primElim0 P t) =
      liftImplS (primBaseImpl P) t := by
  apply StateT.ext; intro u
  rw [run_liftImpl, absorb_primBaseImpl P t]
  dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl]
  rw [StateT.run_lift]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

theorem absorb_liftImpl_gdhReal' (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (t : ((ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery))) :
    simulateQ (liftImplS (gdhReal P isValidDhTriple sc))
        (primElimL sigAndDdhSpec P t) =
      liftImplS (gdhReal P isValidDhTriple sc) t :=
  Link.absorb_liftImpl_gdhReal P isValidDhTriple sc t

theorem implS_prim_liftImpl_gdhReal' (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes) (q : PrimQuery) :
    liftImplS (gdhReal P isValidDhTriple sc) (Sum.inl (Sum.inr q)) =
      pure (primVal P q) :=
  Link.implS_prim_liftImpl_gdhReal P isValidDhTriple sc q

private theorem answersInSInv_mono {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {I : Iface S T}
    {spec' : OracleSpec ι'} {σ : Type}
    {impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))}
    {A A' : AnsPred I} {Inv : σ → Prop}
    (h : AnswersInSInv impl A Inv) (hAA' : ∀ g x y, A g x y → A' g x y) :
    AnswersInSInv impl A' Inv :=
  ⟨h.1, fun g x s hs p hp =>
    let hp' := h.2 g x s hs p hp
    ⟨hAA' g x p.1 hp'.1, hp'.2⟩⟩

theorem simulateQ_query_eq' {ι : Type} {spec : OracleSpec ι} {M : Type → Type}
    [Monad M] [LawfulMonad M] (impl : QueryImpl spec M) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  change simulateQ impl (liftM (OracleSpec.query q)) = impl q
  simp

private theorem runEqD_wire_canonKeyIndSigDdh {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {w nAns qFuel : ℕ} (hw : 0 < w)
    (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) rIn.denote Unit Bool
      out.denote)
    (hw_br : wire.bridge = unifAssocBridge primSpec sigAndDdhSpec)
    (R : OracleRAMTransducer) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR R0)) wire R w qFuel oa x)
    (hEv : (reSampR (pqBaseSampFn w hw)
        (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR R0))).eval (fun _ => oa) x =
      (reSampR (pqBaseSampFn w hw) (pqSigDdhToAuthR R0)).eval (fun _ => oa) x) :
    RunEqD
      (fun _ chal s =>
        CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv
            (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
            (fun g x' y => KeyIndSigDdhDom g → pqAuthSigDdhAnsBridge.nativeAnsA nAns g x' y) Inv ∧
            Inv s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      (R0.eval (fun _ => oa) x) := by
  let fs : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let RdS := canonAuthSigDdhR tightWidths (pqSigDdhToAuthR R0)
  have hQ0 := keyIndSigDdhDom_canon tightWidths R0
  have hQR : RedQueriesArgIn (I := reSampI pqAuthSigAndDdhIface fs)
      (fun g _ => KeyIndSigDdhDom g) (reSampR fs RdS) :=
    ⟨(queriesArgIn_reSampC fs RdS.init).mpr hQ0.init,
     (queriesArgIn_reSampC fs RdS.handle).mpr hQ0.handle,
     (queriesArgIn_reSampC fs RdS.finish).mpr hQ0.finish⟩
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ chal s =>
    CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface fs).fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface fs))
        (fun g x' y => KeyIndSigDdhDom g → pqAuthSigDdhAnsBridge.nativeAnsA nAns g x' y) Inv ∧
        Inv s
  have hWire : RunEqD Good₁
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR fs RdS).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1_q (pqAuthSigDdhWireSecW tightWidths)
      (pqAuthSigDdhW_bridgeCompat tightWidths) fs (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
      (fun g _ => KeyIndSigDdhDom g) RdS wire hw_br R w qFuel oa x hSim
      (wireRedR_queriesWithin_of_argIn (I := reSampI pqAuthSigAndDdhIface fs)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns) (reSampR fs RdS) hQR (fun _ => oa) x)
      (fun _ _ _ hg => hg.2)
  rw [hEv] at hWire
  exact hWire.trans ((runEqD_reSampR fs (pqBaseSampFn_deq w hw) (pqSigDdhToAuthR R0) oa x
      (fun _ _ _ hg => hg.1)).trans
    (runEqD_pqSigDdhToAuthR R0 oa x))

/-- **Unconditional `w`-free `KeyIndAdvLink` from `KeyIndCanonKernelSim`** (`0 < w`,
`2 ^ 16 ≤ nAns`; NO `12 * w ≤ nAns` and NO `w ≤ 192`). -/
theorem keyIndAdvLink_of_canonKernelSim {S : Setup} {b : QueryBudget} {w nAns : ℕ} (hw : 0 < w)
    (h16 : 2 ^ 16 ≤ nAns) {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : KeyIndCanonKernelSim S b w nAns hw R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  have h12_1 : 12 * 1 ≤ nAns := by omega
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let GoodS : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ _ chal s =>
    CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)).fwdU m) chal ∧
      ∃ Inv, AnswersInSInv
        (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
        (fun g x' y => KeyIndSigDdhDom g → pqAuthSigDdhAnsBridge.nativeAnsA nAns g x' y) Inv ∧
        Inv s
  refine Link.keyIndAdvLink_of_armRunEq GoodS GoodS ?_ ?_ ?_ ?_ ?_
  · intro P hP pk hpk
    have hpkLen : SigInHonest pk := by
      obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
    have hWS := runEqD_wire_canonKeyIndSigDdh hw (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))
      (sigWire (keyIndGame S)) rfl R.sig A.1.run pk (hSim.sig_kernel pk hpkLen)
      (reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
        (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)))
        (by rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ (sigKH_toAuth_inRange S b))
        (fun _ => A.1.run) pk)
    rwa [clampIn1_eval _ _ (clampFixedBounded_sig hpkLen)] at hWS
  · intro P hP sk
    exact ⟨coinUnif_capChalS_primL _ _ sigCap_coin_false' _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True,
      answersInSInv_mono
        (answersInSInv_keyIndSigReal hP P.isValidDhTriple sk Nat.one_pos h12_1 h16 _)
        (fun _ _ _ hy hg => keyIndSigDdhAnsPred1_to_native h16 hg hy),
      trivial⟩
  · intro P hP pk sk hkp
    let Rd0 := pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)
    let RdC := canonAuthPrimR2 tightWidths Rd0
    obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
      (q_prim := primQueryBudget S b) fp RdC
      ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) Rd0 b.q_total).le.trans
        ((pqPrimToAuthR2_totalQueries (shcrKeyInd1KeyKindAtomicProg S b)
          b.q_total).le.trans (shcrKeyInd1KeyKindAtomicProg_q_prim S b)))
    have hStage := runEqD2_wire_of_kernelSim2Q
      (Good₁ := fun impl => impl = primBaseImpl P)
      (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (pqAuthPrimWireSecW tightWidths)
      (pqAuthPrimW_bridgeCompat tightWidths) fp (pqAuthPrimAnsBridge.nativeAnsA nAns)
      (fun g _ => KeyIndPrimDom g) RdC (shcrYOK P) (shcrWire (keyIndGame S)) rfl rfl R.shcr w
      b.q_total A.1.run (pk, sk)
      (kernelSim2_toQ_of_argIn (hSim.shcr_kernel pk sk hkp P hP)
        (keyIndPrimDom_canon tightWidths (shcrKeyInd1KeyKindAtomicProg S b)))
      ![isPrimQuery₀] ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      (fun g x' hg => keyIndPrimAnsPred1_to_native h16 hg
        (keyIndPrimAnsPred_default Nat.one_pos h12_1 h16 g x'))
      (fun impl himpl g x' u hg hu => by
        subst himpl
        exact keyIndPrimAnsPred1_to_native h16 hg
          (keyIndPrimAnsPred_primBaseImpl hP Nat.one_pos h12_1 h16 g x' u hu))
      (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs
        exact ⟨fun _ => True,
          answersInSInv_mono (answersInSInv_keyIndPrim_capChalS hP Nat.one_pos h12_1 h16 _)
            (fun _ _ _ hy hg => keyIndPrimAnsPred1_to_native h16 hg hy),
          trivial⟩)
      (fun j => by fin_cases j; exact hY₁ _ _)
      (fun m y _ j => by fin_cases j; exact hY₂ m y)
    have hCanon2 := reSampR2_canonAuthPrimR2_runEqD2
      (Good₁ := fun impl => impl = primBaseImpl P)
      (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (YOK := shcrYOK P) tightWidths fp Rd0 (shcrK_toAuth_inRange S b)
      (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
    have hSamp2 := runEqD2_reSampR2 (Good₁ := fun impl => impl = primBaseImpl P)
      (Good₂ := fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (YOK := shcrYOK P) fp (pqBaseSampFn_deq w hw)
      (fun impl himpl m => by
        subst himpl; dsimp only; rw [simulateQ_query_eq', primBaseImpl_inl])
      (fun σ impl s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
      Rd0 (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
    exact ((hStage.trans hCanon2).trans hSamp2).trans
      (runEqD2_pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b) A.1.run (pk, sk)
        b.q_total b.q_total false)
  · intro P hP U V hUV
    have hUVLen : GdhInHonest (U, V) := by
      obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
      exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    have hWG := runEqD_wire_canonKeyIndSigDdh hw
      (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))
      (gdhWire (keyIndGame S)) rfl R.gdh A.1.run (U, V) (hSim.gdh_kernel U V hUVLen)
      (reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)))
        (by rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ (gdhKH_toAuth_inRange S b))
        (fun _ => A.1.run) (U, V))
    rwa [clampIn1_eval _ _ (clampFixedBounded_gdh (uv := (U, V)) hUVLen)] at hWG
  · intro P hP sc
    exact ⟨coinUnif_capChalS_primL _ _ gdhCap_coin_false' _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True,
      answersInSInv_mono
        (answersInSInv_keyIndGdhReal hP P.isValidDhTriple sc Nat.one_pos h12_1 h16 _)
        (fun _ _ _ hy hg => keyIndSigDdhAnsPred1_to_native h16 hg hy),
      trivial⟩

/-! ### `AuthCanonKernelSim` and `w`-free `AuthAdvLink` (per-`P` and quantified-`P`) -/

/-- Concrete `AuthDomShort` lifted to `pqAuthSigAndDdhIface`. -/
@[expose] def AuthSigDdhDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

/-- Concrete `AuthChalDomShort` on `pqPrfMkIface`. -/
@[expose] def AuthMkDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

/-- Concrete `AuthChalDomShort` on `pqPrfHmacIface`. -/
@[expose] def AuthHmDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

/-- Structure-wrapped 1-stage `GuardedQueriesWithin` along `wireRedR (reSampR f Rd)` so `whnf` never
unfolds `Rd`'s AST when unifying domain arguments `(U, V)` or `(a, c)`. -/
structure CanonDom1 {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {I : Iface pqAtomicSig T} (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop where
  out : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
    (wireRedR (reSampR f Rd) (fun _ => oa) x)

/-- **Canonicalized `Auth` kernel simulation bundle (`tightWidths`, `nativeAnsA nAns`):**
all 7 hoisted `Auth` arms compiled on `canon*R tightWidths` with `pqECNat*`, carrying
`CanonDom1` (`GuardedQueriesWithin` for `AuthDomShort B_msg B_pt B_ct`) along the 5 one-stage runs
and the 2 two-stage `KernelSim2Q` runs. -/
structure AuthCanonKernelSim (S : Setup) (b : QueryBudget) (w n nAns B_msg B_pt B_ct : ℕ)
    (hw : 0 < w) (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  sig_dom :
    ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthPrimAnsBridge.nativeAnsA nAns) (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
        (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  gdh_dom :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthPrimAnsBridge.nativeAnsA nAns)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  ck_dom :
    ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthPrimAnsBridge.nativeAnsA nAns)
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c)
  mk_kernel :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqPrfMkAnsBridge.nativeAnsA nAns)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  mk_dom :
    CanonDom1 (pqBaseSampFn w hw) (pqPrfMkAnsBridge.nativeAnsA nAns)
      (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ()
  cpa_kernel :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqAuthPrimAnsBridge.nativeAnsA nAns) (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqPrfHmacAnsBridge.nativeAnsA nAns)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ()
  int_dom :
    CanonDom1 (pqBaseSampFn w hw) (pqPrfHmacAnsBridge.nativeAnsA nAns)
      (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()

private theorem authNativeAns_prim_default {nAns B_msg B_pt B_ct : ℕ} (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote)
    (_ : AuthDomShort B_msg B_pt B_ct g x) :
    pqAuthPrimAnsBridge.nativeAnsA nAns g x
      (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) :=
  pqAuthPrimAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos (authBg1_le_nAns h16)
    (authBg_default Nat.one_pos (by omega) h16 g x)

private theorem authNativeAns_primBaseImpl {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (h16 : 2 ^ 16 ≤ nAns) (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote)
    (u : PrimBaseSpec.Range (pqAuthPrimIface.enc g x))
    (hx : AuthDomShort B_msg B_pt B_ct g x)
    (hu : u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x))) :
    pqAuthPrimAnsBridge.nativeAnsA nAns g x (pqAuthPrimIface.dec g x u) := by
  have heq : primBaseImpl P (pqAuthPrimIface.enc g x) = pure (primVal P (AuthPTag.enc g x)) :=
    primImpl_eq_pure P _
  rw [heq, support_pure, Set.mem_singleton_iff] at hu
  subst hu
  exact authPrim_word1_primVal hP hSpqr h16 hB_spqr hB_pt hB_ct g x hx

private theorem authPrim_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hDef : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImp : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (ps : Fin k → ℕ ⊕ PrimQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault PrimBaseSpec)
      (liftImplS (primBaseImpl P)) ∘ₛ wireBridge pqAuthPrimIface)
      (fun g x y => AuthDomShort B_msg B_pt B_ct g x → AnsPrim g x y) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImplS (primBaseImpl P)) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) hDef (fun g x s _ p hp hx => ?_)
  dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl] at hp
  rw [StateT.run_lift] at hp
  obtain ⟨u, hu, rfl⟩ := by simpa [map_eq_bind_pure_comp] using hp
  exact hImp g x u hx hu

private theorem authSigReal_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hDef : ∀ g x, AnsSigDdh g x
      (pqAuthSigAndDdhIface.dec g x (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))))
    (hPrim : ∀ t x, AuthDomShort B_msg B_pt B_ct t x →
      AnsSigDdh (.inl t) x (pqAuthPrimIface.dec t x (primVal P (AuthPTag.enc t x))))
    (hInr : ∀ c x s p, p ∈ support ((sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inr c) x)).run s) →
      AnsSigDdh (.inr c) x (pqAuthSigAndDdhIface.dec (.inr c) x p.1))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (sigReal P isValidDhTriple sk) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun g x _ => hDef g x) (fun g x s _ p hp hx => ?_)
  rcases g with t | c
  · have heq : (sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hPrim t x hx
  · exact hInr c x s p hp

private theorem authGdhReal_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hDef : ∀ g x, AnsSigDdh g x
      (pqAuthSigAndDdhIface.dec g x (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))))
    (hPrim : ∀ t x, AuthDomShort B_msg B_pt B_ct t x →
      AnsSigDdh (.inl t) x (pqAuthPrimIface.dec t x (primVal P (AuthPTag.enc t x))))
    (hInr : ∀ c x u, u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inr c) x)) →
      AnsSigDdh (.inr c) x (pqAuthSigAndDdhIface.dec (.inr c) x u))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImplS (gdhReal P isValidDhTriple sc)) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImplS (gdhReal P isValidDhTriple sc)) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun g x _ => hDef g x) (fun g x s _ p hp hx => ?_)
  have hmem : ∃ u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc g x)), (u, s) = p := by
    dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl] at hp
    rw [StateT.run_lift] at hp
    obtain ⟨u, hu, rfl⟩ := by simpa [map_eq_bind_pure_comp] using hp
    exact ⟨u, hu, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hmem
  rcases g with t | c
  · have heq : gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inl t) x) =
        pure (primVal P (AuthPTag.enc t x)) := primImpl_eq_pure P _
    rw [heq, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact hPrim t x hx
  · exact hInr c x u hu

private theorem authMkReal_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    (c : Bool) (mkSeed : Bytes) {AnsMk : AnsPred pqPrfMkIface}
    (hDef : ∀ g x, AnsMk g x
      (pqPrfMkIface.dec g x (capDefault (PrimBaseSpec + prfMsgKeysSpec) (pqPrfMkIface.enc g x))))
    (hPrim : ∀ t x, AuthDomShort B_msg B_pt B_ct t x →
      AnsMk (.inl t) x (pqAuthPrimIface.dec t x (primVal P (AuthPTag.enc t x))))
    (hInr : ∀ sTag x s, MkCacheShort s → ∀ p,
      p ∈ support ((mkReal P c mkSeed (pqPrfMkIface.enc (.inr sTag) x)).run s) →
      AnsMk (.inr sTag) x (pqPrfMkIface.dec (.inr sTag) x p.1))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfMsgKeysQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec))
      (mkReal P c mkSeed) ∘ₛ wireBridge pqPrfMkIface)
      (fun g x y => AuthMkDomShort B_msg B_pt B_ct g x → AnsMk g x y) (fun bs => MkCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (mkReal P c mkSeed) _ MkCacheShort
    (mkReal_preserves_short P c mkSeed) (fun g x _ => hDef g x) (fun g x s hs p hp hx => ?_)
  rcases g with t | sTag
  · have heq : (mkReal P c mkSeed (pqPrfMkIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hPrim t x hx
  · exact hInr sTag x s hs p hp

private theorem authIntReal_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    (c : Bool) (key : Bytes) {AnsHm : AnsPred pqPrfHmacIface}
    (hDef : ∀ g x, AnsHm g x
      (pqPrfHmacIface.dec g x (capDefault (PrimBaseSpec + prfHmacSpec) (pqPrfHmacIface.enc g x))))
    (hPrim : ∀ t x, AuthDomShort B_msg B_pt B_ct t x →
      AnsHm (.inl t) x (pqAuthPrimIface.dec t x (primVal P (AuthPTag.enc t x))))
    (hInr : ∀ mTag x s, IntCacheShort s → ∀ p,
      p ∈ support ((intReal P c key (pqPrfHmacIface.enc (.inr mTag) x)).run s) →
      AnsHm (.inr mTag) x (pqPrfHmacIface.dec (.inr mTag) x p.1))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
      (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
      (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y) (fun bs => IntCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (intReal P c key) _ IntCacheShort
    (intReal_preserves_short P c key) (fun g x _ => hDef g x) (fun g x s hs p hp hx => ?_)
  rcases g with t | mTag
  · have heq : (intReal P c key (pqPrfHmacIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hPrim t x hx
  · exact hInr mTag x s hs p hp

theorem runEqD2_cpa_family' {S : Setup}
    (Fam : _root_.SignalPqxdh.Security.Auth1KeyCostedReductionFamily S)
    {b : QueryBudget} {w : ℕ} {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    {Good₁ : QueryImpl PrimBaseSpec ProbComp → Prop} {Good₂ : ImplClass PrimBaseSpec}
    {YOK : Option Bytes → Prop}
    (h : RunEqD2 Good₁ Good₂ YOK
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.cpa.eval1 w RAMMacros.none (cpaWire (authGame S)) (fun _ => A.1.run) () b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.cpa.eval2 w RAMMacros.none (cpaWire (authGame S)) st y b.q_total))
      ((Fam.cpa b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (Fam.cpa b).eval2 m y b.q_total false)) :
    RunEqD2 Good₁ Good₂ YOK
      (cpaSplit <$> (R.cpaAdv S b w A).choose) (R.cpaAdv S b w A).dist
      (cpaSplit <$> (Fam.eval.cpa b A).choose) (Fam.eval.cpa b A).dist := by
  dsimp only [AuthReds.cpaAdv, _root_.SignalPqxdh.Security.Auth1KeyCostedReductionFamily.eval]
  rw [cpaSplit_cpaAdvOf_choose, capQ₀_eq_capQ]
  have hc : (cpaSplit <$> do
        let r ← (Fam.cpa b).eval1 (fun _ => A.1.run) () b.q_total false
        pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) =
      (Fam.cpa b).eval1 (fun _ => A.1.run) () b.q_total false := by
    simp only [cpaSplit, map_bind, map_pure, Prod.mk.eta, bind_pure]
  rw [hc]
  exact h

theorem runEqD_wire_canon1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (RdC Rd0 : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote) (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans RdC wire R w qFuel oa x)
    (hQW : CanonDom1 f Ans Q RdC oa x)
    (hEv : (reSampR f RdC).eval (fun _ => oa) x = (reSampR f Rd0).eval (fun _ => oa) x) :
    RunEqD
      (fun _ chal s =>
        CoinUnif (fun m => (reSampI I f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      (Rd0.eval (fun _ => oa) x) := by
  have hWire : RunEqD
      (fun _ chal s =>
        CoinUnif (fun m => (reSampI I f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f RdC).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1_q B hB f Ans Q RdC wire hw_br R w qFuel oa x hSim hQW.out
      (fun _ _ _ hg => hg.2)
  rw [hEv] at hWire
  exact hWire.trans (runEqD_reSampR f hf Rd0 oa x (fun _ _ _ hg => hg.1))

private theorem authShcr_arm_gen {S : Setup} {b : QueryBudget}
    {w B_msg B_pt B_ct : ℕ} (hw : 0 < w)
    {AnsPrim : AnsPred pqAuthPrimIface}
    {Rshcr : TwoStageRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hDef : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImp : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (pk sk : Bytes) (hkp : ShcrIn₁Honest (pk, sk))
    (hSim : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      AnsPrim (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
      (shcrWire (authGame S)) Rshcr w b.q_total A.1.run (pk, sk)) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (shcrYOK P)
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval1 w RAMMacros.none (shcrWire (authGame S)) (fun _ => A.1.run) (pk, sk)
          b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval2 w RAMMacros.none (shcrWire (authGame S)) st y b.q_total))
      ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProg S b).eval2 m y b.q_total false) := by
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ()
  let Rd0 := clampIn2 (shcrAuth1KeyKindProgH S b)
  let RdC := canonAuthPrimR2 tightWidths Rd0
  obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
    (q_prim := primQueryBudget S b) fp RdC
    ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) Rd0 b.q_total).le.trans
      ((totalQueries_clampIn2 _ _ _ _).le.trans (shcrAuth1KeyKindProgH_q_prim S b)))
  have hStage : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval1 w RAMMacros.none (shcrWire (authGame S)) (fun _ => A.1.run) (pk, sk)
          b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval2 w RAMMacros.none (shcrWire (authGame S)) st y b.q_total))
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false) :=
    runEqD2_wire_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths)
      (pqAuthPrimW_bridgeCompat tightWidths) fp AnsPrim
      (AuthDomShort B_msg B_pt B_ct) RdC (shcrYOK P) (shcrWire (authGame S)) rfl rfl Rshcr w
      b.q_total A.1.run (pk, sk) hSim
      ![isPrimQuery₀] ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      hDef (fun impl himpl g x' u hx hu => by subst himpl; exact hImp g x' u hx hu)
      (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs
        exact ⟨fun _ => True, authPrim_capChalS_of hDef hImp _, trivial⟩)
      (fun j => by fin_cases j; exact hY₁ _ _)
      (fun m y _ j => by fin_cases j; exact hY₂ m y)
  have hCanon2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false)
      ((reSampR2 fp Rd0).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (reSampR2 fp Rd0).eval2 m y b.q_total false) :=
    reSampR2_canonAuthPrimR2_runEqD2 tightWidths fp Rd0
      (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b))
      (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
  have hSamp2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      ((reSampR2 fp Rd0).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (reSampR2 fp Rd0).eval2 m y b.q_total false)
      (Rd0.eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => Rd0.eval2 m y b.q_total false) :=
    runEqD2_reSampR2 fp (pqBaseSampFn_deq w hw)
      (fun impl himpl m => by subst himpl; dsimp only; rw [simulateQ_query_eq', primBaseImpl_inl])
      (fun σ impl s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
      Rd0 (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
  have hClamp2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      (Rd0.eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => Rd0.eval2 m y b.q_total false)
      ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProgH S b).eval2 m y b.q_total false) :=
    runEqD2_clampIn2 (fun _ hy => clampFixedBounded_of_shcrYOK hP hy) (shcrAuth1KeyKindProgH S b)
      (fun _ => A.1.run) (clampFixedBounded_shcr1 hkp) b.q_total b.q_total false
  have hElim2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProgH S b).eval2 m y b.q_total false)
      ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProg S b).eval2 m y b.q_total false) := by
    intro impl himpl β Φ hΦ; subst himpl
    have h1 : simulateQ (primBaseImpl P)
        ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false) =
      simulateQ (primBaseImpl P)
        ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false) :=
      ((simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P)
          (absorb_primBaseImpl P) _).symm.trans
        (congrArg (simulateQ (primBaseImpl P))
          (shcrAuth1KeyKindProgH_eval1_elim S b P (fun _ => A.1.run) (pk, sk)
            b.q_total false))).trans
        (simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P) (absorb_primBaseImpl P) _)
    rw [h1]
    refine EvalDistEq.bind_right _ fun cm => hΦ cm.1 _ _ fun y _ => ?_
    exact runEqD_of_primElim0 P
      (fun σ impl₂ s ⟨hσ, himpl₂, hs⟩ t => by
        cases hσ; cases himpl₂; cases hs; exact absorb_liftImpl_primBaseImpl' P t)
      (shcrAuth1KeyKindProgH_eval2_elim S b P (pk, sk) cm.2 y b.q_total false)
  exact (((hStage.trans hCanon2).trans hSamp2).trans hClamp2).trans hElim2

private theorem authCpa_arm_gen {S : Setup} {b : QueryBudget}
    {w n B_msg B_pt B_ct : ℕ} (hw : 0 < w)
    {AnsPrim : AnsPred pqAuthPrimIface}
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives}
    (hDef : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImp : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (hCpaK : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ())
    (hElimPC : AuthPrfCpaHElim S P b A) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaSplit <$> (R.cpaAdv S b w A).choose) (R.cpaAdv S b w A).dist
      (cpaSplit <$> ((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)
      ((auth1KeyKindDslFamily S).R.eval.cpa b A).dist := by
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ()
  let YOK : Option Bytes → Prop :=
    fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n
  let Rd0 := aeadCpa1KeyKindProgH S b
  let RdC := canonAuthPrimR2 tightWidths Rd0
  obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
    (q_prim := primQueryBudget S b) fp RdC
    ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) Rd0 b.q_total).le.trans
      (aeadCpa1KeyKindProgH_q_prim S b))
  have hStageC : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.cpa.eval1 w RAMMacros.none (cpaWire (authGame S)) (fun _ => A.1.run) () b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (R.cpa.eval2 w RAMMacros.none (cpaWire (authGame S)) st y b.q_total))
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false) :=
    runEqD2_wire_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths)
      (pqAuthPrimW_bridgeCompat tightWidths) fp AnsPrim
      (AuthDomShort B_msg B_pt B_ct) RdC YOK (cpaWire (authGame S)) rfl rfl R.cpa w
      b.q_total A.1.run () hCpaK
      ![isPrimQuery₀] ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      hDef (fun impl himpl g x' u hx hu => by subst himpl; exact hImp g x' u hx hu)
      (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs
        exact ⟨fun _ => True, authPrim_capChalS_of hDef hImp _, trivial⟩)
      (fun j => by fin_cases j; exact hY₁ _ _)
      (fun m y _ j => by fin_cases j; exact hY₂ m y)
  have hCanon2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false)
      ((reSampR2 fp Rd0).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp Rd0).eval2 m y b.q_total false) :=
    (reSampR2_canon_cpaH_runEqD2 S b fp (fun _ => A.1.run) () b.q_total b.q_total false).mono
      (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => trivial)
  have hSamp2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      ((reSampR2 fp Rd0).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp Rd0).eval2 m y b.q_total false)
      (Rd0.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => Rd0.eval2 m y b.q_total false) :=
    runEqD2_reSampR2 fp (pqBaseSampFn_deq w hw)
      (fun impl himpl m => by subst himpl; dsimp only; rw [simulateQ_query_eq', primBaseImpl_inl])
      (fun σ impl s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
      Rd0 (fun _ => A.1.run) () b.q_total b.q_total false
  have hElimY : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      (Rd0.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => Rd0.eval2 m y b.q_total false)
      ((aeadCpa1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProg S b).eval2 m y b.q_total false) :=
    hElimPC.cpa_elim.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => trivial)
  exact runEqD2_cpa_family' (auth1KeyKindDslFamily S).R
    (((hStageC.trans hCanon2).trans hSamp2).trans hElimY)

private theorem authInt_arm_gen {S : Setup} {b : QueryBudget}
    {w B_msg B_pt B_ct : ℕ} (hw : 0 < w)
    {AnsHm : AnsPred pqPrfHmacIface}
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives}
    (hIntReal : ∀ (c : Bool) (key : Bytes) {k : ℕ}
      (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
        (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
        (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y)
        (fun bs => IntCacheShort bs.2))
    (hIntK : KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ())
    (hIntD : CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ())
    (hElimPC : AuthPrfCpaHElim S P b A) :
    PrfHmac P (R.intAdv S b w A) = PrfHmac P ((auth1KeyKindDslFamily S).R.eval.int b A) := by
  let Gint : ImplClass (PrimBaseSpec + prfHmacSpec) := fun σ impl s =>
    ∃ c k, HEq σ (List (Bytes × Bytes)) ∧
      HEq impl (intReal P c k) ∧ HEq s ([] : List (Bytes × Bytes))
  refine prfHmac_eq_of_runEqD (Good := Gint) P _ _ ?_ (fun c k => ⟨c, k, .rfl, .rfl, .rfl⟩)
  have hWInt := runEqD_wire_canon1 (pqPrfHmacWireSecW tightWidths)
    (pqPrfHmacW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
    AnsHm (AuthHmDomShort B_msg B_pt B_ct)
    (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) (prfHmac1KeyKindProgH S b)
    (intWire (authGame S)) rfl R.int w b.q_total A.1.run ()
    hIntK hIntD (reSampR_canon_hmH_eval S b (pqBaseSampFn w hw) (fun _ => A.1.run) ())
  have hIntPrf : IsQueryBoundP (simulateQ (primElimL prfHmacSpec P)
        ((prfHmac1KeyKindProgH S b).eval (fun _ => A.1.run) ()))
      (fun q => q.isRight = true) (S.N_recv_tot + 1) := by
    rw [hElimPC.int_elim]
    exact isQueryBoundP_simulateQ_primElimL P _ (fun _ h => Bool.noConfusion h) _ _
      (((auth1KeyKindDslFamily S).queryBounds.int_bounded b A).1)
  change RunEqD Gint
    (capQ₀ ![fun q => q.isRight, isPrimQuery] ![S.N_recv_tot + 1, primQueryBudget S b]
      (R.int.eval w RAMMacros.none (intWire (authGame S)) (fun _ => A.1.run) () b.q_total))
    ((prfHmac1KeyKindProg S b).eval (fun _ => A.1.run) ())
  rw [capQ₀_eq_capQ]
  refine runEqD_capQ_primElim P ![fun q => q.isRight, isPrimQuery]
    ![S.N_recv_tot + 1, primQueryBudget S b] (capDefault (PrimBaseSpec + prfHmacSpec))
    hWInt ?_ ?_ prfCap_split' ?_ ?_ ?_
  · rintro σ impl s ⟨c, k, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact ⟨coinUnif_capChalS_primL _ _ prfCap_coin_false' _ (coinUnif_intReal P c k),
      _, hIntReal c k _, intCacheShort_nil⟩
  · rintro σ impl s ⟨c, k, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact implS_prim_liftTarget_add P _
  · intro j hj; fin_cases j
    · rcases hj (.inr (.eval [])) rfl with ⟨_, h⟩; cases h
    · exact prfHmac1KeyKindProgH_primBounded S b A ()
  · intro j hj; fin_cases j
    · exact hIntPrf
    · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
  · refine runEqD_of_primElimL P (fun σ impl s ⟨c, k, hσ, himpl, hs⟩ => ?_) hElimPC.int_elim
    cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _

/-- Generic 7-arm `Auth` advantage linker shared by `authAdvLinkAtP_of_canonKernelSim`,
`authAdvLinkAtP_of_canonKernelSimAns`, and `CanonAuFuelsT.authAdvLinkAtP_of_canonKernelSimAnsT`. -/
theorem authAdvLinkAtP_core {S : Setup} {b : QueryBudget}
    {w n B_msg B_pt B_ct : ℕ} (hw : 0 < w)
    {AnsPrim : AnsPred pqAuthPrimIface} {AnsMk : AnsPred pqPrfMkIface}
    {AnsHm : AnsPred pqPrfHmacIface}
    {GoodSig GoodGdh : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hElimPC : AuthPrfCpaHElim S P b A)
    (hDefPrim : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImpPrim : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (hSigWS : ∀ pk : Bytes, SigInHonest pk →
      RunEqD GoodSig
        (R.sig.eval w RAMMacros.none (sigWire (authGame S)) (fun _ => A.1.run) pk b.q_total)
        ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
    (hSigG : ∀ sk : Bytes,
      GoodSig ((Fin 3 → ℕ) × List Bytes)
        (capChalS ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
          (capDefault (PrimBaseSpec + sigAndDdhSpec)) (sigReal P P.isValidDhTriple sk))
        (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b], []))
    (hGdhWG : ∀ U V : Bytes, GdhInHonest (U, V) →
      RunEqD GoodGdh
        (R.gdh.eval w RAMMacros.none (gdhWire (authGame S)) (fun _ => A.1.run) (U, V) b.q_total)
        ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)))
    (hGdhG : ∀ sc : Bytes,
      GoodGdh ((Fin 3 → ℕ) × Unit)
        (capChalS ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
          (capDefault (PrimBaseSpec + sigAndDdhSpec))
          (liftImplS (gdhReal P P.isValidDhTriple sc)))
        (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b], ()))
    (hMkReal : ∀ (c : Bool) (mkSeed : Bytes) {k : ℕ}
      (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfMsgKeysQuery → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec))
        (mkReal P c mkSeed) ∘ₛ wireBridge pqPrfMkIface)
        (fun g x y => AuthMkDomShort B_msg B_pt B_ct g x → AnsMk g x y)
        (fun bs => MkCacheShort bs.2))
    (hIntReal : ∀ (c : Bool) (key : Bytes) {k : ℕ}
      (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
        (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
        (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y)
        (fun bs => IntCacheShort bs.2))
    (hShcrK : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk))
    (hCkK : ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c))
    (hCkD : ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) AnsPrim (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c))
    (hMkK : KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw) AnsMk
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ())
    (hMkD : CanonDom1 (pqBaseSampFn w hw) AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ())
    (hCpaK : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ())
    (hIntK : KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ())
    (hIntD : CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) := by
  let Gs : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ impl s =>
    ∃ sk, HEq σ (List Bytes) ∧ HEq impl (sigReal P P.isValidDhTriple sk) ∧ HEq s ([] : List Bytes)
  let Gg : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ impl s =>
    ∃ sc, HEq σ Unit ∧ HEq impl (liftImplS (gdhReal P P.isValidDhTriple sc)) ∧ HEq s ()
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ()
  let Gmk : ImplClass (PrimBaseSpec + prfMsgKeysSpec) := fun σ impl s =>
    ∃ c mkSeed, HEq σ (List (List.Vector UInt8 32 × MessageKeys)) ∧
      HEq impl (mkReal P c mkSeed) ∧ HEq s ([] : List (List.Vector UInt8 32 × MessageKeys))
  refine
    ⟨gapSigEufCma_eq_of_runEqD_base (Good := Gs) P hP _ _ _ (fun pk hpk => ?_)
        (fun sk => ⟨sk, .rfl, .rfl, .rfl⟩),
      kemShCr_eq_of_runEqD2 (Good₂ := Gp) P hP _ _
        (fun pk sk hkp => authShcr_arm_gen hw hP hDefPrim hImpPrim pk sk hkp (hShcrK pk sk hkp))
        ⟨.rfl, .rfl, .rfl⟩,
      gapDhWithSign_eq_of_runEqD_base (Good := Gg) P _ _ _ _ (fun U V hUV => ?_)
        (fun u => ⟨u, .rfl, .rfl, .rfl⟩),
      prfChainKey_eq_of_runEqD (Good := Gp) P hP _ _ (fun a c hac => ?_) ⟨.rfl, .rfl, .rfl⟩,
      prfMsgKeys_eq_of_runEqD (Good := Gmk) P _ _ ?_
        (fun c mkSeed => ⟨c, mkSeed, .rfl, .rfl, .rfl⟩),
      aeadIndCpa_eq_of_runEqD2 (Good₂ := Gp) (maxIn2 := authNIO n) P _ _
        (aeadEnc_length_le hP) (aeadCpa1KeyKindProg_choose_len_le hFit)
        (authCpa_arm_gen hw hDefPrim hImpPrim hCpaK hElimPC) ⟨.rfl, .rfl, .rfl⟩,
      authInt_arm_gen hw hIntReal hIntK hIntD hElimPC⟩
  · -- Arm 1: `Auth.sig`
    have hpkLen : pk.length ≤ 32 := by
      obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
    obtain ⟨hSigCap, hDdhCap⟩ := a1s2KindProgH_sig_ddh_caps P S b A hP pk hpk
    change RunEqD Gs
      (capQ₀ ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
        ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
        (R.sig.eval w RAMMacros.none (sigWire (authGame S)) (fun _ => A.1.run) pk b.q_total))
      ((a1s2KindProg S b).eval (fun _ => A.1.run) pk)
    rw [capQ₀_eq_capQ]
    refine runEqD_capQ_primElim P ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (capDefault (PrimBaseSpec + sigAndDdhSpec)) (hSigWS pk hpkLen) ?_ ?_ sigCap_split' ?_ ?_ ?_
    · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs; exact hSigG sk
    · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
      exact implS_prim_liftTarget_add P _
    · intro j hj; fin_cases j
      · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
      · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
      · exact hPrimSG.sig_prim pk
    · intro j hj; fin_cases j
      · exact hSigCap
      · exact hDdhCap
      · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
    · refine runEqD_of_authCoinDropRel_primElimL P
        (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _)
        (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact coinUnif_sigReal P P.isValidDhTriple sk)
        (a1s2KindProgH_elim S b P hP (fun _ => A.1.run) pk hpk)
  · -- Arm 3: `Auth.gdh`
    have hUVLen : U.length ≤ 32 ∧ V.length ≤ 32 := by
      obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
      exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    obtain ⟨hDdhCap, hSigCap⟩ := a1g2KindProgH_ddh_sig_caps P S b A hP U V hUV
    change RunEqD Gg
      (capQ₀ ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
        ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
        (R.gdh.eval w RAMMacros.none (gdhWire (authGame S)) (fun _ => A.1.run) (U, V) b.q_total))
      ((a1g2KindProg S b).eval (fun _ => A.1.run) (U, V))
    rw [capQ₀_eq_capQ]
    refine runEqD_capQ_primElim P ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (capDefault (PrimBaseSpec + sigAndDdhSpec)) (hGdhWG U V hUVLen) ?_ ?_ gdhCap_split' ?_ ?_ ?_
    · rintro σ impl s ⟨sc, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs; exact hGdhG sc
    · rintro σ impl s ⟨sc, hσ, himpl, hs⟩ q; cases hσ; cases himpl; cases hs
      exact implS_prim_liftImpl_gdhReal' P P.isValidDhTriple sc q
    · intro j hj; fin_cases j
      · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
      · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
      · exact hPrimSG.gdh_prim U V
    · intro j hj; fin_cases j
      · exact hDdhCap
      · exact hSigCap
      · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
    · refine runEqD_of_authCoinDropRel_primElimL P
        (fun σ impl s ⟨sc, hσ, himpl, hs⟩ t => by
          cases hσ; cases himpl; cases hs; exact absorb_liftImpl_gdhReal' P P.isValidDhTriple sc t)
        (fun σ impl s ⟨sc, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact coinUnif_gdhReal P P.isValidDhTriple sc)
        (a1g2KindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
  · -- Arm 4: `Auth.ck`
    have hWCk := runEqD_wire_canon1 (pqAuthPrimWireSecW tightWidths)
      (pqAuthPrimW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
      AnsPrim (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
      (clampIn1 (prfCk1KeyKindProgH S b)) (ckWire (authGame S)) rfl R.ck w b.q_total A.1.run (a, c)
      (hCkK a c hac) (hCkD a c hac)
      (reSampR_canonAuthPrimR_eval tightWidths (pqBaseSampFn w hw)
        (clampIn1 (prfCk1KeyKindProgH S b)) (redQueriesIn_clampIn1 _ _ (ckH_inRange S b))
        (fun _ => A.1.run) (a, c))
    rw [clampIn1_eval _ _ (clampFixedBounded_ck (mc := (a, c)) hac)] at hWCk
    change RunEqD Gp
      (capQ₀ ![isPrimQuery₀] ![primQueryBudget S b]
        (R.ck.eval w RAMMacros.none (ckWire (authGame S)) (fun _ => A.1.run) (a, c) b.q_total))
      ((prfCk1KeyKindProg S b).eval (fun _ => A.1.run) (a, c))
    rw [capQ₀_eq_capQ]
    refine RunEqD.capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      hWCk ?_ (fun j => by fin_cases j; exact prfCk1KeyKindProgH_primBounded S b A (a, c)) ?_
    · rintro σ impl s ⟨hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
      exact ⟨coinUnif_capChalS_prim0 _ _ prim0Cap_coin_false' _ (coinUnif_primBaseImpl P),
        fun _ => True, authPrim_capChalS_of hDefPrim hImpPrim _, trivial⟩
    · refine runEqD_of_primElim0 P (fun σ impl s ⟨hσ, himpl, hs⟩ t => ?_) (hElimPC.ck_elim a c)
      cases hσ; cases himpl; cases hs; exact absorb_liftImpl_primBaseImpl' P t
  · -- Arm 5: `Auth.mk`
    have hWMk := runEqD_wire_canon1 (pqPrfMkWireSecW tightWidths)
      (pqPrfMkW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
      AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) (prfMsgKeys1KeyKindProgH S b)
      (mkWire (authGame S)) rfl R.msgk w b.q_total A.1.run ()
      hMkK hMkD (reSampR_canon_mkH_eval S b (pqBaseSampFn w hw) (fun _ => A.1.run) ())
    have hMkPrf : IsQueryBoundP (simulateQ (primElimL prfMsgKeysSpec P)
          ((prfMsgKeys1KeyKindProgH S b).eval (fun _ => A.1.run) ()))
        (fun q => q.isRight = true) (S.N_recv_tot + 1) := by
      rw [hElimPC.mk_elim]
      exact isQueryBoundP_simulateQ_primElimL P _ (fun _ h => Bool.noConfusion h) _ _
        (((auth1KeyKindDslFamily S).queryBounds.mk_bounded b A).1)
    change RunEqD Gmk
      (capQ₀ ![fun q => q.isRight, isPrimQuery] ![S.N_recv_tot + 1, primQueryBudget S b]
        (R.msgk.eval w RAMMacros.none (mkWire (authGame S)) (fun _ => A.1.run) () b.q_total))
      ((prfMsgKeys1KeyKindProg S b).eval (fun _ => A.1.run) ())
    rw [capQ₀_eq_capQ]
    refine runEqD_capQ_primElim P ![fun q => q.isRight, isPrimQuery]
      ![S.N_recv_tot + 1, primQueryBudget S b] (capDefault (PrimBaseSpec + prfMsgKeysSpec))
      hWMk ?_ ?_ prfCap_split' ?_ ?_ ?_
    · rintro σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
      exact ⟨coinUnif_capChalS_primL _ _ prfCap_coin_false' _ (coinUnif_mkReal P c mkSeed),
        _, hMkReal c mkSeed _, mkCacheShort_nil⟩
    · rintro σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
      exact implS_prim_liftTarget_add P _
    · intro j hj; fin_cases j
      · rcases hj (.inr (.derive (List.Vector.replicate 32 0))) rfl with ⟨_, h⟩; cases h
      · exact prfMsgKeys1KeyKindProgH_primBounded S b A ()
    · intro j hj; fin_cases j
      · exact hMkPrf
      · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
    · refine runEqD_of_primElimL P (fun σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩ => ?_) hElimPC.mk_elim
      cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _

private theorem authAdvLinkAtP_canonSigGdh {S : Setup} {b : QueryBudget}
    {w n B_msg B_pt B_ct : ℕ} (hw : 0 < w)
    {AnsPrim : AnsPred pqAuthPrimIface} {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    {AnsMk : AnsPred pqPrfMkIface} {AnsHm : AnsPred pqPrfHmacIface}
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hElimPC : AuthPrfCpaHElim S P b A)
    (hDefPrim : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImpPrim : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (hSigReal : ∀ (sk : Bytes) {k : ℕ} (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
        (sigReal P P.isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
        (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True))
    (hGdhReal : ∀ (sc : Bytes) {k : ℕ} (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
        (liftImplS (gdhReal P P.isValidDhTriple sc)) ∘ₛ wireBridge pqAuthSigAndDdhIface)
        (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True))
    (hMkReal : ∀ (c : Bool) (mkSeed : Bytes) {k : ℕ} (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfMsgKeysQuery → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec))
        (mkReal P c mkSeed) ∘ₛ wireBridge pqPrfMkIface)
        (fun g x y => AuthMkDomShort B_msg B_pt B_ct g x → AnsMk g x y)
        (fun bs => MkCacheShort bs.2))
    (hIntReal : ∀ (c : Bool) (key : Bytes) {k : ℕ} (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool),
      AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
        (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
        (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y)
        (fun bs => IntCacheShort bs.2))
    (hSigK : ∀ pk, SigInHonest pk → KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      AnsSigDdh (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
      (sigWire (authGame S)) R.sig w b.q_total A.1.run pk)
    (hSigD : ∀ pk, SigInHonest pk → CanonDom1 (pqBaseSampFn w hw) AnsSigDdh
      (AuthSigDdhDomShort B_msg B_pt B_ct)
      (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk)
    (hShcrK : ∀ pk sk, ShcrIn₁Honest (pk, sk) →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk))
    (hGdhK : ∀ U V, GdhInHonest (U, V) → KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      AnsSigDdh (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V))
    (hGdhD : ∀ U V, GdhInHonest (U, V) → CanonDom1 (pqBaseSampFn w hw) AnsSigDdh
      (AuthSigDdhDomShort B_msg B_pt B_ct)
      (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V))
    (hCkK : ∀ a c, CkInHonest (a, c) → KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      AnsPrim (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
      (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c))
    (hCkD : ∀ a c, CkInHonest (a, c) → CanonDom1 (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c))
    (hMkK : KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw) AnsMk
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ())
    (hMkD : CanonDom1 (pqBaseSampFn w hw) AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ())
    (hCpaK : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ())
    (hIntK : KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ())
    (hIntD : CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) :=
  authAdvLinkAtP_core hw hFit hPrimSG hP hElimPC hDefPrim hImpPrim
    (fun pk hpkLen => clampIn1_eval _ _ (clampFixedBounded_sig hpkLen) ▸
      runEqD_wire_canon1 (pqAuthSigDdhWireSecW tightWidths)
        (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
        AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) (clampIn1 (a1s2KindProgH S b))
        (sigWire (authGame S)) rfl R.sig w b.q_total A.1.run pk (hSigK pk hpkLen) (hSigD pk hpkLen)
        (reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
          (clampIn1 (a1s2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b))
          (fun _ => A.1.run) pk))
    (fun sk => ⟨coinUnif_capChalS_primL _ _ sigCap_coin_false' _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, hSigReal sk _, trivial⟩)
    (fun U V hUVLen => clampIn1_eval _ _ (clampFixedBounded_gdh (uv := (U, V)) hUVLen) ▸
      runEqD_wire_canon1 (pqAuthSigDdhWireSecW tightWidths)
        (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
        AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) (clampIn1 (a1g2KindProgH S b))
        (gdhWire (authGame S)) rfl R.gdh w b.q_total A.1.run (U, V) (hGdhK U V hUVLen)
        (hGdhD U V hUVLen)
        (reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
          (clampIn1 (a1g2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b))
          (fun _ => A.1.run) (U, V)))
    (fun sc => ⟨coinUnif_capChalS_primL _ _ gdhCap_coin_false' _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, hGdhReal sc _, trivial⟩)
    hMkReal hIntReal hShcrK hCkK hCkD hMkK hMkD hCpaK hIntK hIntD

/-- **Per-`P` `w`-free `Auth` advantage equalities from `AuthCanonKernelSim`** and
`SpqrOutBounded2 P B_msg B_st` (directly discharges both `UnboundedAssembly.AuthAdvLinkSpqr` at a
fixed `P` under `spqrOutBounded2_of_linear` with `B_msg = 8192, B_st = 16384` and `AuthAdvLink`
when quantified over `P`). Requires **ZERO `12 * w ≤ nAns` or `w ≤ 192` hypothesis!** -/
theorem authAdvLinkAtP_of_canonKernelSim {S : Setup} {b : QueryBudget}
    {w n nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSim S b w n nAns B_msg B_pt B_ct hw R A)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) := by
  have hBgSD : ∀ g : pqAuthSigAndDdhIface.Tag, authSigDdhBg 1 nAns g ≤ nAns := by
    rintro (t | (_ | ⟨⟩))
    · exact authBg1_le_nAns h16 t
    · exact le_rfl
    · dsimp only [authSigDdhBg]; omega
  have hBgMk : ∀ g : pqPrfMkIface.Tag, authChalBg 1 nAns g ≤ nAns
    | .inl t => authBg1_le_nAns h16 t
    | .inr _ => le_rfl
  have hBgHm : ∀ g : pqPrfHmacIface.Tag, authChalBg 1 nAns g ≤ nAns
    | .inl t => authBg1_le_nAns h16 t
    | .inr _ => le_rfl
  exact authAdvLinkAtP_canonSigGdh hw hFit hPrimSG hP hElimPC
    (authNativeAns_prim_default h16)
    (authNativeAns_primBaseImpl hP hSpqr h16 hB_spqr hB_pt hB_ct)
    (fun sk _ ps => authSigReal_capChalS_of P.isValidDhTriple sk
      (fun g x => pqAuthSigDdhAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgSD
        (authSigDdhBg_default Nat.one_pos (by omega) h16 g x))
      (fun t x hx => authPrim_word1_primVal hP hSpqr h16 hB_spqr hB_pt hB_ct t x hx)
      (fun c x s p hp => pqAuthSigDdhAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgSD
        (authSigDdhBg_sigReal_inr hP P.isValidDhTriple sk Nat.one_pos (by omega) h16 c x s p hp)) ps)
    (fun sc _ ps => authGdhReal_capChalS_of P.isValidDhTriple sc
      (fun g x => pqAuthSigDdhAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgSD
        (authSigDdhBg_default Nat.one_pos (by omega) h16 g x))
      (fun t x hx => authPrim_word1_primVal hP hSpqr h16 hB_spqr hB_pt hB_ct t x hx)
      (fun c x u hu => pqAuthSigDdhAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgSD
        (authSigDdhBg_gdhReal_inr hP P.isValidDhTriple sc Nat.one_pos (by omega) h16 c x u hu)) ps)
    (fun c mkSeed _ ps => authMkReal_capChalS_of c mkSeed
      (fun g x => pqPrfMkAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgMk
        (authChalBg_mk_default Nat.one_pos (by omega) h16 g x))
      (fun t x hx => authPrim_word1_primVal hP hSpqr h16 hB_spqr hB_pt hB_ct t x hx)
      (fun sTag x s hs p hp => pqPrfMkAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgMk
        (authChalBg_mkReal_inr hP c mkSeed Nat.one_pos (by omega) h16 sTag x s hs p hp)) ps)
    (fun c key _ ps => authIntReal_capChalS_of c key
      (fun g x => pqPrfHmacAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgHm
        (authChalBg_hm_default Nat.one_pos (by omega) h16 g x))
      (fun t x hx => authPrim_word1_primVal hP hSpqr h16 hB_spqr hB_pt hB_ct t x hx)
      (fun mTag x s hs p hp => pqPrfHmacAnsBridge.nativeAnsA_of_wordCodec_le Nat.one_pos hBgHm
        (authChalBg_intReal_inr P c key Nat.one_pos (by omega) h16 mTag x s hs p hp)) ps)
    hSim.sig_kernel hSim.sig_dom (fun pk sk hkp => hSim.shcr_kernel pk sk hkp P hP)
    hSim.gdh_kernel hSim.gdh_dom hSim.ck_kernel hSim.ck_dom
    hSim.mk_kernel hSim.mk_dom hSim.cpa_kernel hSim.int_kernel hSim.int_dom

/-- **Quantified-`P` `w`-free `AuthAdvLink` from `AuthCanonKernelSim`** and `SpqrOutBounded2`. -/
theorem authAdvLink_of_canonKernelSim {S : Setup} {b : QueryBudget}
    {w n nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSim S b w n nAns B_msg B_pt B_ct hw R A)
    (hSpqr : ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBounded2 P B_msg B_st)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    (hElimPC : ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → AuthPrfCpaHElim S P b A) :
    AuthAdvLink S (auth1KeyKindDslFamily S).R.eval b w R A :=
  fun P hP => authAdvLinkAtP_of_canonKernelSim hw h16 hB_spqr hB_pt hB_ct hFit hSim hPrimSG hP
    (hSpqr P hP) (hElimPC P hP)

/-- **Linear-SPQR per-`P` specialization (`B_msg = 8192, B_st = 16384, B_pt = 8192, B_ct = 8192`):**
discharges all numeric `nAns` inequalities automatically from `2 ^ 19 ≤ nAns` (`authWireMin = 2 ^ 19`
or `authNIO n ≥ 2 ^ 20`), with **ZERO `w` upper bound** (`0 < w` only). -/
theorem authAdvLinkAtP_linearSpqr_of_canonKernelSim {S : Setup} {b : QueryBudget}
    {w n nAns : ℕ} (hw : 0 < w) (hn19 : 2 ^ 19 ≤ nAns)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSim S b w n nAns 8192 8192 8192 hw R A)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSend : ∀ k r stA salt? pqMsg, P.spqrInitSend k r = some (stA, salt?, pqMsg) →
      stA.length ≤ k.length + r.length + 8128 ∧ pqMsg.length ≤ k.length + r.length + 8128)
    (hRecv : ∀ k m stB salt?, P.spqrInitRecv k m = some (stB, salt?) →
      stB.length ≤ k.length + m.length + 8160)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) :=
  authAdvLinkAtP_of_canonKernelSim hw (by omega) (by omega) (by omega) (by omega) hFit hSim hPrimSG hP
    (spqrOutBounded2_of_linear hSend hRecv) hElimPC

/-! ### Per-tag `AnsPred`-parameterized `AuthCanonKernelSimAns` → `authAdvLinkAtP_of_canonKernelSimAns` -/

/-- Tight `w = 1` per-tag `wordCodec 1` bit cap on `AuthPTag`: `1` on `.isCanonical`/`.sigVerify`,
`2 ^ 17` on the remaining 13 fixed-output `AuthPTag`s, and `nAns` on the 4 variable-output
SPQR/AEAD `FirstMsgPTag`s. -/
@[expose] def auBg1 (nAns : ℕ) : AuthPTag → ℕ
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => nAns
  | t => authBg 1 (2 ^ 17) t

theorem authBg_2pow17_le_auBg1 {nAns : ℕ} (h17 : 2 ^ 17 ≤ nAns) (t : AuthPTag) :
    authBg 1 (2 ^ 17) t ≤ auBg1 nAns t := by
  rcases t with t0 | t0
  · cases t0 <;> exact le_rfl
  · cases t0 <;> dsimp only [auBg1, authBg] <;> omega

theorem authPrim_auBg1_primVal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (_h17 : 2 ^ 17 ≤ nAns) (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (hx : AuthDomShort B_msg B_pt B_ct g x) :
    (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1)
      (pqAuthPrimIface.dec g x (primVal P (AuthPTag.enc g x)))).length ≤ auBg1 nAns g := by
  have h12 : 12 * 1 ≤ 2 ^ 17 := by decide
  have h16 : 2 ^ 16 ≤ 2 ^ 17 := by decide
  rcases g with t | t
  · exact authBg_primVal_inl hP Nat.one_pos h12 h16 t x
  · cases t with
    | rootCreateChain => exact authBg_rootCreateChain hP Nat.one_pos h12 h16 x
    | chainKdfSeed => exact authBg_chainKdfSeed hP Nat.one_pos h12 h16 x
    | chainKdfNext => exact authBg_chainKdfNext hP Nat.one_pos h12 h16 x
    | deriveMsgKeys s => exact authBg_deriveMsgKeys hP Nat.one_pos h12 h16 s x
    | spqrInitSend p c =>
      exact authBg_spqrInitSend_of hP Nat.one_pos p c x B_st B_msg (by omega)
        (fun stA salt? pqMsg hs => hSpqr.1 x.1 x.2 stA salt? pqMsg hx.1 hx.2 hs)
    | spqrInitRecv p c =>
      exact authBg_spqrInitRecv_of hP Nat.one_pos p c x B_st (by omega)
        (fun stB salt? hr => hSpqr.2 x.1 x.2 stB salt? hx.1 hx.2 hr)
    | aeadEnc a m c => exact authBg_aeadEnc_of hP Nat.one_pos a m c x B_pt hx (by omega)
    | aeadDec a c m => exact authBg_aeadDec_of hP Nat.one_pos a c m x B_ct hx (by omega)

/-- **Per-tag `AnsPred`-parameterized `Auth` kernel simulation bundle** (supporting per-tag
`nativeAnsAG` caps such as `au*CapG` without altering `AuthDomShort B_msg B_pt B_ct`). -/
structure AuthCanonKernelSimAns (S : Setup) (b : QueryBudget) (w n B_msg B_pt B_ct : ℕ)
    (hw : 0 < w) (AnsPrim : AnsPred pqAuthPrimIface) (AnsSigDdh : AnsPred pqAuthSigAndDdhIface)
    (AnsMk : AnsPred pqPrfMkIface) (AnsHm : AnsPred pqPrfHmacIface)
    (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  sig_dom :
    ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
        (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  gdh_dom :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  ck_dom :
    ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) AnsPrim (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c)
  mk_kernel :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw) AnsMk
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  mk_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ()
  cpa_kernel :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ()
  int_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()

theorem authAns_primDef {nAns B_msg B_pt B_ct : ℕ} (h17 : 2 ^ 17 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (_ : AuthDomShort B_msg B_pt B_ct g x) :
    AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) :=
  hPrim g x _ (le_trans (authBg_default Nat.one_pos (by decide) (by decide) g x)
    (authBg_2pow17_le_auBg1 h17 g))

theorem authAns_primImp {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (h17 : 2 ^ 17 ≤ nAns) (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (u : PrimBaseSpec.Range (pqAuthPrimIface.enc g x))
    (hx : AuthDomShort B_msg B_pt B_ct g x)
    (hu : u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x))) :
    AnsPrim g x (pqAuthPrimIface.dec g x u) := by
  have heq : primBaseImpl P (pqAuthPrimIface.enc g x) = pure (primVal P (AuthPTag.enc g x)) :=
    primImpl_eq_pure P _
  rw [heq, support_pure, Set.mem_singleton_iff] at hu; subst hu
  exact hPrim g x _ (authPrim_auBg1_primVal hP hSpqr h17 hB_spqr hB_pt hB_ct g x hx)

theorem authAns_shcr_arm {S : Setup} {b : QueryBudget}
    {w nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    {Rshcr : TwoStageRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (pk sk : Bytes) (hkp : ShcrIn₁Honest (pk, sk))
    (hSim : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      AnsPrim (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
      (shcrWire (authGame S)) Rshcr w b.q_total A.1.run (pk, sk)) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (shcrYOK P)
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval1 w RAMMacros.none (shcrWire (authGame S)) (fun _ => A.1.run) (pk, sk)
          b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rshcr.eval2 w RAMMacros.none (shcrWire (authGame S)) st y b.q_total))
      ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProg S b).eval2 m y b.q_total false) :=
  authShcr_arm_gen hw hP (authAns_primDef h17 hPrim)
    (authAns_primImp hP hSpqr h17 hB_spqr hB_pt hB_ct hPrim) pk sk hkp hSim

theorem authAns_sigReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y)
      (fun _ => True) :=
  authSigReal_capChalS_of isValidDhTriple sk
    (fun g x => hSigDdh g x _ (by
      have hd := authSigDdhBg_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _
      · exact le_trans hd (authBg_2pow17_le_auBg1 h17 t)
      · exact hd))
    (fun t x hx => hSigDdh (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr h17 hB_spqr hB_pt hB_ct t x hx))
    (fun c x s p hp => hSigDdh (.inr c) x _
      (authSigDdhBg_sigReal_inr hP isValidDhTriple sk Nat.one_pos (by decide) (by decide) c x s p hp))
    ps

theorem authAns_gdhReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sc : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImplS (gdhReal P isValidDhTriple sc)) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y)
      (fun _ => True) :=
  authGdhReal_capChalS_of isValidDhTriple sc
    (fun g x => hSigDdh g x _ (by
      have hd := authSigDdhBg_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _
      · exact le_trans hd (authBg_2pow17_le_auBg1 h17 t)
      · exact hd))
    (fun t x hx => hSigDdh (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr h17 hB_spqr hB_pt hB_ct t x hx))
    (fun c x u hu => hSigDdh (.inr c) x _
      (authSigDdhBg_gdhReal_inr hP isValidDhTriple sc Nat.one_pos (by decide) (by decide) c x u hu))
    ps

theorem authAns_mkReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (c : Bool) (mkSeed : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsMk : AnsPred pqPrfMkIface}
    (hMk : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr s => authChalBg 1 (2 ^ 17) (.inr s)) →
      AnsMk g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfMsgKeysQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec))
      (mkReal P c mkSeed) ∘ₛ wireBridge pqPrfMkIface)
      (fun g x y => AuthMkDomShort B_msg B_pt B_ct g x → AnsMk g x y)
      (fun bs => MkCacheShort bs.2) :=
  authMkReal_capChalS_of c mkSeed
    (fun g x => hMk g x _ (by
      have hd := authChalBg_mk_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _
      · exact le_trans hd (authBg_2pow17_le_auBg1 h17 t)
      · exact hd))
    (fun t x hx => hMk (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr h17 hB_spqr hB_pt hB_ct t x hx))
    (fun sTag x s hs p hp => hMk (.inr sTag) x _
      (authChalBg_mkReal_inr hP c mkSeed Nat.one_pos (by decide) (by decide) sTag x s hs p hp))
    ps

theorem authAns_intReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (c : Bool) (key : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsHm : AnsPred pqPrfHmacIface}
    (hHm : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      AnsHm g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
      (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
      (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y)
      (fun bs => IntCacheShort bs.2) :=
  authIntReal_capChalS_of c key
    (fun g x => hHm g x _ (by
      have hd := authChalBg_hm_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _
      · exact le_trans hd (authBg_2pow17_le_auBg1 h17 t)
      · exact hd))
    (fun t x hx => hHm (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr h17 hB_spqr hB_pt hB_ct t x hx))
    (fun mTag x s hs p hp => hHm (.inr mTag) x _
      (authChalBg_intReal_inr P c key Nat.one_pos (by decide) (by decide) mTag x s hs p hp))
    ps

theorem authAns_cpa_arm {S : Setup} {b : QueryBudget}
    {w n nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    (hCpaK : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ())
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ())
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaSplit <$> (R.cpaAdv S b w A).choose) (R.cpaAdv S b w A).dist
      (cpaSplit <$> ((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)
      ((auth1KeyKindDslFamily S).R.eval.cpa b A).dist :=
  authCpa_arm_gen hw (authAns_primDef h17 hPrim)
    (authAns_primImp hP hSpqr h17 hB_spqr hB_pt hB_ct hPrim) hCpaK hElimPC

theorem authAns_int_arm {S : Setup} {b : QueryBudget}
    {w nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsHm : AnsPred pqPrfHmacIface}
    (hHm : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      AnsHm g x y)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    (hIntK : KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ())
    (hIntD : CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ())
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    PrfHmac P (R.intAdv S b w A) = PrfHmac P ((auth1KeyKindDslFamily S).R.eval.int b A) :=
  authInt_arm_gen hw
    (fun c key _ ps => authAns_intReal hP hSpqr c key h17 hB_spqr hB_pt hB_ct hHm ps)
    hIntK hIntD hElimPC

/-- **Per-`P` `w`-free `Auth` advantage equalities from `AuthCanonKernelSimAns`** under per-tag
`auBg1 nAns` answer bounds (directly discharging `AuthCanonKernelSimG` at `au*CapG authAnsCap`). -/
theorem authAdvLinkAtP_of_canonKernelSimAns {S : Setup} {b : QueryBudget}
    {w n nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface} {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    {AnsMk : AnsPred pqPrfMkIface} {AnsHm : AnsPred pqPrfHmacIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (hMk : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr s => authChalBg 1 (2 ^ 17) (.inr s)) →
      AnsMk g x y)
    (hHm : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      AnsHm g x y)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSimAns S b w n B_msg B_pt B_ct hw AnsPrim AnsSigDdh AnsMk AnsHm R A)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) :=
  authAdvLinkAtP_canonSigGdh hw hFit hPrimSG hP hElimPC
    (authAns_primDef h17 hPrim) (authAns_primImp hP hSpqr h17 hB_spqr hB_pt hB_ct hPrim)
    (fun sk _ ps => authAns_sigReal hP hSpqr P.isValidDhTriple sk h17 hB_spqr hB_pt hB_ct hSigDdh ps)
    (fun sc _ ps => authAns_gdhReal hP hSpqr P.isValidDhTriple sc h17 hB_spqr hB_pt hB_ct hSigDdh ps)
    (fun c mkSeed _ ps => authAns_mkReal hP hSpqr c mkSeed h17 hB_spqr hB_pt hB_ct hMk ps)
    (fun c key _ ps => authAns_intReal hP hSpqr c key h17 hB_spqr hB_pt hB_ct hHm ps)
    hSim.sig_kernel hSim.sig_dom (fun pk sk hkp => hSim.shcr_kernel pk sk hkp P hP)
    hSim.gdh_kernel hSim.gdh_dom hSim.ck_kernel hSim.ck_dom
    hSim.mk_kernel hSim.mk_dom hSim.cpa_kernel hSim.int_kernel hSim.int_dom

end ReadyLinks

end Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
