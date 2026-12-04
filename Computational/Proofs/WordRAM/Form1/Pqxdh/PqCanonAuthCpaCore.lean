/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# 6-Phase `PhaseOKG` + `< canonSpace` Touched + `KernelSim2` & `AuCpaSimCores_of_19` (`PqCanonAuthCpaCore`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only; zero `sorry`/`admit`,
zero heartbeats/recDepth raises, zero file/section-wide linter suppressions).

Assembles:
1. **Cumulative 2-stage heap schedule `auCpaHp`** (`init`, `chDone`, `resume`, `c0` online steps,
   `c1` offline steps, `finish` bounded by `pqCanon2Hp ≤ pqCanonHm`);
2. **All 6 native phase closers** (`init`, `handlePre`, `chDone`, `resume`, `handlePost`, `finish`)
   via `PqCanonTouchedAt.nat{Init,Pre,CD,Res,Post,Fin2}_phaseOKG_and_touched_at`, simultaneously
   proving `PhaseOKG`, `< canonSpace` touched addresses, and canonical output decoding;
3. **Parametric `(n, q_cap)` `KernelSim2` theorem `auCpa_kernel_of_side`** (`AuCpaSide S b w n` +
   `q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`, **zero `n ≤ ramWireMax` guard** — valid at `n = 2 ^ 130,
   q_cap = 2 ^ 20`!);
4. **Unconditional `auCpaSimCores` & `auCpa_kernel`** instantiating `AuCpaSimCores_of_19` and
   `KernelSim2` for every `hs : UnboundedAuthSide S b w n` (closing `AuthCpaCH S` and `AuthCpaQC S`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore

open OracleComp (IsQueryBoundP isQueryBoundP_pure isQueryBoundP_query_bind_iff)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec RAMCfg
  RAMMacros RAMSnapshot RAMWidthOK ShortAnsAt packBits ramRunPhase runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes QueryBudget Setup
  authMaxAdLen authMaxMsgLen authMaxWireLen authSpec isAuthOnlineQuery isAuthRecvQuery isAuthRoQuery
  isAuthRoRootQuery isAuthSendQuery isGameQuery)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length lawfulBitCodec_prod)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t pbTripleSer_t
  unitSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le boolSer_tS_le
  layW_authQ layW_bool layW_fin2Pair layW_optPb layW_unit natCdPC natFin2PC natHandlePC natInitPC
  natPrePC natResPC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt natDesSerOK_cdVR_at
  natDesSerOK_fin2VR_at natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_time_le boolLay boolSer bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK
  nativeWire_decodeOut_encode optPbLay optPb_layEnc optPb_layOK pbTripleSer pbTripleSer_bits
  pbTripleSer_time_le unitLay unitSer unit_layEnc unit_layOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 (compQFit_true phaseOKG_mono_rel
  stepFuel_pqCanonKindList_one stepFuel_pqCanonKindList_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (gsupp_mono_ans)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag ansBridgeReSamp
  canonAuthPrimC canonAuthPrimC_queriesIn canonAuthPrimR2 pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap authPqMFRedsOf
  canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64 canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO cpaChOK
  isGameKind pqPrimAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T phaseOKG_map_id
  phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isQueryBoundP_min_of
  isQueryBoundP_or_add)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonAuCpaG_redGenOK2HT
  canonAuCpa_hp_le_hm canonSpace_lt_two_pow_w_of_ramWidthOK natCD_phaseOKG_and_touched_at
  natFin2_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at natPost_phaseOKG_and_touched_at
  natPre_phaseOKG_and_touched_at natRes_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon2Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax pqCanonWitnessBudgetA
  pqCanonWitnessSetup q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (isGameKindB
  kernelSim2_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpaChSer_time_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits (valFitsW_of_cpaYOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (AuCpaShortDom auCpaTightCapG
  auCpaTightCapG_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits (AuCpaSide CpaTightPauseInv
  CpaTightStInv canonAuCpa_tightInit canonAuCpa_tightPost canonAuCpa_tightPre canonAuCpa_tightRes
  cpaFullStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ (AuCpaShortDom0 auCpaAns auCpaJ
  auCpaWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes (AuCpaPhaseFacts_of_19 AuCpaPreOut
  AuCpaSimCores_of_19 auCpaShortAns canonAuCpaTrans hw0Of64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynPre (AuCpaReach1 AuCpaReach2
  AuCpaReachP canonAuCpa_cd_reach canonAuCpa_fin_reach canonAuCpa_init_reach
  canonAuCpa_post_reach canonAuCpa_post_ro_len canonAuCpa_pre_reach canonAuCpa_pre_ro_len
  canonAuCpa_res_reach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynClose (canonAuCpa_cd_compXB
  canonAuCpa_costAtS_off_le canonAuCpa_costAtS_on_le canonAuCpa_fin_compXB
  canonAuCpa_init_compXB canonAuCpa_post_compXB canonAuCpa_pre_compXB canonAuCpa_res_compXB)

/-! ## §1. Cumulative 2-Stage Heap Schedule (`auCpaHp`) & Serializer / Deserializer Helpers -/

@[expose] def auCpaDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaR2 S b w hw0).init.cost + 1000000000)

@[expose] def auCpaDeltaCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) : ℕ :=
  30000 + (35 * (canonAuCpaR2 S b w hw0).chDone.cost + 1000000000)

@[expose] def auCpaDeltaRes (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) +
    (35 * (canonAuCpaR2 S b w hw0).resume.cost + (55 * (authNIO n + 1) + 1700000000))

@[expose] def auCpaDeltaFin (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) +
    (35 * (canonAuCpaR2 S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).cpaXF)

@[expose] def auCpaDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).cpa 0

@[expose] def auCpaDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).cpa 1

@[expose] def auCpaHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

/-- Stage-1 heap pointer after `init` + `(c0, c1)` queries. -/
@[expose] def auCpaHp1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) + auCpaDeltaInit S b w hw0 n +
    c0 * auCpaDelta0 S b n + c1 * auCpaDelta1 S b n

/-- Stage-1 `chDone` heap pointer (`auCpaHp1 + auCpaDeltaCD`). -/
@[expose] def auCpaHpCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 + auCpaDeltaCD S b w hw0

/-- Stage-2 heap pointer after `resume` + `(c0, c1)` total queries (`auCpaHp1 + auCpaDeltaRes`). -/
@[expose] def auCpaHp2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 + auCpaDeltaRes S b w hw0 n

private theorem hp2_sub_le {hb dI dCD dRes c0d0 c1d1 dFin hm : ℕ}
    (h : hb + dI + dCD + dRes + c0d0 + c1d1 + dFin ≤ hm) :
    (hb + dI + c0d0 + c1d1 + dCD) + dFin ≤ hm ∧
    (hb + dI + c0d0 + c1d1 + dRes) + dFin ≤ hm :=
  ⟨by omega, by omega⟩

theorem auCpaHp_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ} {hw0 : 0 < w}
    (hSide : AuCpaSide S b w n) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    auCpaHpCD S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n ∧
    auCpaHp2 S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  have hq192 : b.q_total ≤ 2 ^ 192 :=
    q_total_le_two_pow_192_of_ramWidthOK ⟨hSide.1, hSide.2.1⟩ hSide.2.2.2
  exact hp2_sub_le (canonAuCpa_hp_le_hm S b (cpa_hw0 hSide.1) hq192 hc0 hc1)

private theorem compReq_pqECNatAuthPrimG_eq (w : ℕ) (hw : 0 < w) (m cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqAuthEMF w) (pqECNatAuthPrim w hw cap) cm =
      compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw m) cm :=
  (PqCanonSimHoles.compReq_pqECNatAuthPrimG_eq w hw m cap cm).symm

private theorem compReq_cpa_le_2M (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw0 : 0 < w) :
    let R := canonAuCpaR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.chDone ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.resume ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  intro R EC
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩, ⟨_, r4⟩, ⟨_, r5⟩, ⟨_, r6⟩⟩ :=
    Computational.Proofs.WordRAM.Compile.PqMFTightAuth.cpaH_phases_le
      (cap := authAnsCap) S b tightWidths hw hw0
  exact ⟨(compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.init).symm.trans_le r1,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.handlePre).symm.trans_le r2,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.chDone).symm.trans_le r3,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.resume).symm.trans_le r4,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.handlePost).symm.trans_le r5,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap R.finish).symm.trans_le r6⟩

private theorem wordsFor_mono_len {w a b : ℕ} (hab : a ≤ b) :
    wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

private theorem inOK_pqCanonHB_of_len {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len (w := w) hbs
  dsimp only [pqCanonHB, pqCanonFB]
  omega

private theorem inOK_pqCanonHB_of_len_add1 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO + 1) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf1 : wordsFor w bs.length ≤ wordsFor w (nIO + 1) := wordsFor_mono_len hbs
  have hwf2 : wordsFor w (nIO + 1) ≤ wordsFor w nIO + 1 := by
    unfold wordsFor
    split_ifs
    · omega
    · have hdiv : (nIO + 1 + w - 1) / w ≤ ((nIO + w - 1) + w) / w :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hw0] at hdiv
      exact hdiv
  dsimp only [pqCanonHB, pqCanonFB]
  omega

private theorem fits_authNIO_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    Fits w nIO := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  unfold canonSpace at hsp
  unfold Fits
  omega

private theorem cpa_cAOut_len_le (S : Setup) (n : ℕ) (bb : Bool) :
    ((cpaWire (authGame S)).cAOut.encode bb).length ≤ authNIO n := by
  have h1 : ((cpaWire (authGame S)).cAOut.encode bb).length = 1 := by cases bb <;> rfl
  have h2 : 1 ≤ authNIO n := by
    dsimp only [authNIO]
    exact le_trans (by norm_num : 1 ≤ 2 ^ 20) (le_max_right _ _)
  omega

private theorem unitLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD unitLay w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope unitLay + 2 ≤ 70 := by decide
  have hc : layConst unitLay ≤ 29000 := by decide
  have hm : (laySlope unitLay + 2) * len ≤ 70 * nIO := Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem boolLay_ndesSlopeTD_le_30k {w : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]; simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega

private theorem optPbLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (optPbLay authMaxWireLen) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (optPbLay authMaxWireLen) + 2 ≤ 70 := by decide
  have hc : layConst (optPbLay authMaxWireLen) ≤ 29000 := by decide
  have hm : (laySlope (optPbLay authMaxWireLen) + 2) * len ≤ 70 * nIO := Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem fin2PairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192)
    (hlen : len ≤ nIO + 1) :
    ndesSlopeTD (fin2PairLay (optPbLay authMaxWireLen)) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (fin2PairLay (optPbLay authMaxWireLen)) + 2 ≤ 70 := by decide
  have hc : layConst (fin2PairLay (optPbLay authMaxWireLen)) ≤ 29000 := by decide
  have hm : (laySlope (fin2PairLay (optPbLay authMaxWireLen)) + 2) * len ≤ 70 * (nIO + 1) :=
    Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem authGame_kind_cases (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hk : (authGame S).kind t = (authQueryKind t).val := rfl
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  refine ⟨⟨fun h => Fin.ext (by omega), fun h => by rw [hk, h]; rfl⟩,
    ⟨fun h => ⟨by omega, Fin.ext (by omega)⟩, fun h => by omega⟩⟩

private theorem authGame_kind_lt_two (S : Setup) (t : AuthQuery S) :
    (authGame S).kind t < 2 :=
  (authQueryKind t).isLt

private theorem lawful_cpaCh : LawfulBitCodec (Bytes × Bytes × Bytes) :=
  lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)

private noncomputable def cpaImpossibleCh : Bytes × Bytes × Bytes :=
  (List.replicate 12000001 0, [], [])

private noncomputable def cpaStrictDecCh (S : Setup) (bs : List Bool) : Bytes × Bytes × Bytes :=
  match (cpaWire (authGame S)).cCh.decode bs with
  | some (c, _) => c
  | none => cpaImpossibleCh

private theorem cpaStrictDecCh_encode (S : Setup) (c : Bytes × Bytes × Bytes) :
    cpaStrictDecCh S (BitCodec.encode c) = c := by
  unfold cpaStrictDecCh
  have hd : (cpaWire (authGame S)).cCh.decode (BitCodec.encode c) = some (c, []) := by
    change BitCodec.decode (BitCodec.encode c) = some (c, [])
    simpa only [List.append_nil] using lawful_cpaCh c []
  rw [hd]

private theorem cpaCh_decode_some_of_strictDec (S : Setup) {bs : List Bool}
    {c : Bytes × Bytes × Bytes} (hEq : cpaStrictDecCh S bs = c)
    (hlen : (BitCodec.encode c).length ≤ 12000000) :
    ∃ c' tail, (cpaWire (authGame S)).cCh.decode bs = some (c', tail) := by
  unfold cpaStrictDecCh at hEq
  rcases hd : (cpaWire (authGame S)).cCh.decode bs with _ | ⟨c', tail⟩
  · simp only [hd] at hEq
    subst hEq
    rw [encode_prod_length] at hlen
    have h1 : (BitCodec.encode cpaImpossibleCh.1).length = 9 * 12000001 + 1 := by
      simpa only [cpaImpossibleCh, List.length_replicate] using
        bytes_encode_length (List.replicate 12000001 (0 : UInt8))
    rw [h1] at hlen
    omega
  · exact ⟨c', tail, rfl⟩

/-! ## §2. O(1)-Kernel `phaseFuel` / `compQFit` / `{hw0 : 0 < w}` Bridges (Before Irreducibility) -/

private theorem cpaTS_all_le_max (n : ℕ) :
    let nIO := authNIO n
    10000 ≤ pqCanonTSMax nIO ∧
    150000 ≤ pqCanonTSMax nIO ∧
    3300000000 ≤ pqCanonTSMax nIO ∧
    (30 * (nIO + 1) + 40000000) ≤ pqCanonTSMax nIO ∧
    (26 * (n + 1) + 3400000000) ≤ pqCanonTSMax nIO ∧
    (26 * (nIO + 1) + 3400000000) ≤ pqCanonTSMax nIO := by
  have hn := authNIO_ge_n n
  unfold pqCanonTSMax
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- O(1)-kernel `phaseFuel` reflexivity over an **abstract** `(pc, cm)` (prevents kernel/elaborator
from ever unfolding `canonAuCpaR2.*.cost` when checking `pc.tPre + tB + pc.tSuf + 1 ≤ phaseFuel`). -/
private theorem phaseFuel_le_refl {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (B : ℕ) (pc : PhaseCode) (cm : Comp O I Γ t) :
    pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1 ≤ phaseFuel B pc cm :=
  le_rfl

private theorem phaseFuel_canonAuCpaNatRC2_pre (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuCpaNatRC2 S b hw64 n (canonAuthHeadlineFuels S b n)).pre cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem phaseFuel_canonAuCpaNatRC2_post (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuCpaNatRC2 S b hw64 n (canonAuthHeadlineFuels S b n)).post cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem canonAuthHeadlineFuels_cpaKsPre (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).cpaKsPre =
      pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).cpa :=
  rfl

private theorem canonAuthHeadlineFuels_cpaKsPost (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).cpaKsPost =
      pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).cpa :=
  rfl

private theorem auCpa_pre_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) +
      (15 + (2 + 2 * 3300000000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auCpa_pre_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10835 * cOff + 30 * (n + 1) + 400000000) +
      (15 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auCpa_post_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) +
      (7 + (2 + 2 * 3300000000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auCpa_post_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10835 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auCpa_pre_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaR2 S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCpaNatRC2 S b hw64 n F
    let sp := (canonAuthSplitNums S b).cpa
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tS := if (authGame S).kind t = 0 then 3300000000 else 150000
    let tB := if (authGame S).kind t = 0 then
        min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10835 * sp.cOff + 30 * (n + 1) + 400000000)
    (natPrePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
      tD tS authQLay (layW_authQ hw64) (authRSer w [true])
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3).tPre + tB +
    (natPrePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
      tD tS authQLay (layW_authQ hw64) (authRSer w [true])
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3).tSuf + 1 ≤
    stepFuel w (phaseFuel 35 rc.pre R.handlePre) F.cpaKsPre (authGame S) t := by
  intro E EC R F rc sp m0 tD tS tB
  have h1 := phaseFuel_canonAuCpaNatRC2_pre S b hw64 n R.handlePre
  have h2 := canonAuthHeadlineFuels_cpaKsPre S b n
  dsimp only [natPrePC, tD, tB, tS]
  by_cases h0 : (authGame S).kind t = 0
  · simp only [h0, ↓reduceIte]
    rw [h1, h2, stepFuel_pqCanonKindList_zero (hk0 := h0)]
    exact auCpa_pre_stepFuel_on_arith R.handlePre.cost b.q_total sp.cOn m0 n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))
  · simp only [h0, ↓reduceIte]
    have hk1 := ((authGame_kind_cases S t).2.mp h0).1
    rw [h1, h2, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    exact auCpa_pre_stepFuel_off_arith R.handlePre.cost b.q_total sp.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))

private theorem auCpa_post_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaR2 S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCpaNatRC2 S b hw64 n F
    let sp := (canonAuthSplitNums S b).cpa
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tS := if (authGame S).kind t = 0 then 3300000000 else 150000
    let tB := if (authGame S).kind t = 0 then
        min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10835 * sp.cOff + 30 * (n + 1) + 400000000)
    (natHandlePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePost) 0
      (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
    (natHandlePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePost) 0
      (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
    stepFuel w (phaseFuel 35 rc.post R.handlePost) F.cpaKsPost (authGame S) t := by
  intro E EC R F rc sp m0 tD tS tB
  have h1 := phaseFuel_canonAuCpaNatRC2_post S b hw64 n R.handlePost
  have h2 := canonAuthHeadlineFuels_cpaKsPost S b n
  dsimp only [natHandlePC, tD, tB, tS]
  by_cases h0 : (authGame S).kind t = 0
  · simp only [h0, ↓reduceIte]
    rw [h1, h2, stepFuel_pqCanonKindList_zero (hk0 := h0)]
    exact auCpa_post_stepFuel_on_arith R.handlePost.cost b.q_total sp.cOn m0 n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))
  · simp only [h0, ↓reduceIte]
    have hk1 := ((authGame_kind_cases S t).2.mp h0).1
    rw [h1, h2, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    exact auCpa_post_stepFuel_off_arith R.handlePost.cost b.q_total sp.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))

private theorem auCpa_tB_on_arith {cAt cUnif xVal qTot cOn m0 n : ℕ}
    (hu : 35 * cAt ≤ 35 * cUnif) (hc : 35 * cAt ≤ 1575 * cOn)
    (hx : xVal ≤ min (4000000000 * (qTot + 1) + 150 * (n + 1))
      (9100 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))) :
    35 * cAt + xVal ≤ min (35 * cUnif + (4000000000 * (qTot + 1) + 150 * (n + 1)))
      (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) := by
  have h1 := le_trans hx (Nat.min_le_left _ _)
  have h2 := le_trans hx (Nat.min_le_right _ _)
  exact le_min (by omega) (by omega)

private theorem auCpa_tB_off_arith {cAt cUnif xVal qTot cOff n : ℕ}
    (hu : 35 * cAt ≤ 35 * cUnif) (hc : 35 * cAt ≤ 35 * cOff)
    (hx : xVal ≤ min (4000000000 * (qTot + 1) + 150 * (n + 1))
      (10800 * cOff + 30 * (n + 1) + 400000000)) :
    35 * cAt + xVal ≤ min (35 * cUnif + (4000000000 * (qTot + 1) + 150 * (n + 1)))
      (10835 * cOff + 30 * (n + 1) + 400000000) := by
  have h1 := le_trans hx (Nat.min_le_left _ _)
  have h2 := le_trans hx (Nat.min_le_right _ _)
  exact le_min (by omega) (by omega)

private theorem hp1_zero_le (hb dI d0 d1 : ℕ) :
    hb + dI ≤ hb + dI + 0 * d0 + 0 * d1 := by omega

private theorem hp1_add_c0 {base c0 c1 d0 d1 inc : ℕ} (h : inc ≤ d0) :
    base + c0 * d0 + c1 * d1 + inc ≤ base + (c0 + 1) * d0 + c1 * d1 := by
  rw [Nat.add_one_mul]; omega

private theorem hp1_add_c1 {base c0 c1 d0 d1 inc : ℕ} (h : inc ≤ d1) :
    base + c0 * d0 + c1 * d1 + inc ≤ base + c0 * d0 + (c1 + 1) * d1 := by
  rw [Nat.add_one_mul]; omega

private theorem hp2_add_c0 {base c0 c1 d0 d1 dR inc : ℕ} (h : inc ≤ d0) :
    (base + c0 * d0 + c1 * d1 + dR) + inc ≤ (base + (c0 + 1) * d0 + c1 * d1) + dR := by
  rw [Nat.add_one_mul]; omega

private theorem hp2_add_c1 {base c0 c1 d0 d1 dR inc : ℕ} (h : inc ≤ d1) :
    (base + c0 * d0 + c1 * d1 + dR) + inc ≤ (base + c0 * d0 + (c1 + 1) * d1) + dR := by
  rw [Nat.add_one_mul]; omega

/-! ### Short-Answer `compQFit` / `gsupp` Congruence (`auCpaTightCapG` → `auCpaShortAns`) -/

private theorem queriesIn_canonAuthPrimReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths)
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) :=
  (queriesIn_reSampC (I := pqAuthPrimIface) (f := pqBaseSampFn w hw0)
    (CanonAuthPTag tightWidths) _).mpr (canonAuthPrimC_queriesIn tightWidths c)

private theorem foldML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β → m β) (x : α) :
    ∀ (xs : List α) (z : β),
      _root_.ReductionDsl.foldML f z (xs ++ [x]) =
        (_root_.ReductionDsl.foldML f z xs >>= fun acc => f x acc)
  | [], z => by simp [_root_.ReductionDsl.foldML]
  | y :: ys, z => by
    simp only [List.cons_append, _root_.ReductionDsl.foldML, bind_assoc]
    exact bind_congr fun z' => foldML_append_singleton f x ys z'

private theorem compQFit_congr_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, U g → Q₁ g x → Q₂ g x)
    (hA : ∀ g x y, U g → Q₁ g x → A₂ g x y → A₁ g x y) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → compQFit A₁ Q₁ cm ρ →
        compQFit A₂ Q₂ cm ρ ∧
          (gsupp I A₂ (wireEval cm ρ) ⊆ gsupp I A₁ (wireEval cm ρ))
  | _, _, .ret _, _, _, _ => ⟨trivial, Set.Subset.rfl⟩
  | _, _, .sample _ _, _, _, _ =>
      ⟨trivial, fun _ hy => by
        dsimp only [wireEval] at hy ⊢
        rwa [Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_coins_eq A₂,
          ← Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_coins_eq A₁] at hy⟩
  | _, _, .query g e, ρ, hU, hq =>
      ⟨hQ g (e.eval ρ) hU hq, fun y hy =>
        Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A₁ g (e.eval ρ) y
          (hA g (e.eval ρ) y hU hq (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A₂ g (e.eval ρ) hy))⟩
  | _, _, .bind c k, ρ, hU, hq => by
      obtain ⟨hqc2, hsubc⟩ := compQFit_congr_queriesIn hQ hA c ρ hU.1 hq.1
      exact ⟨⟨hqc2, fun x hx2 => (compQFit_congr_queriesIn hQ hA k (.cons x ρ) hU.2 (hq.2 x (hsubc hx2))).1⟩,
        Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁ hsubc
          fun x hx2 => (compQFit_congr_queriesIn hQ hA k (.cons x ρ) hU.2 (hq.2 x (hsubc hx2))).2⟩
  | _, _, .ite _ c d, ρ, hU, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      split_ifs at hq ⊢ <;>
        [exact compQFit_congr_queriesIn hQ hA c ρ hU.1 hq;
         exact compQFit_congr_queriesIn hQ hA d ρ hU.2 hq]
  | _, _, .caseOpt ex n s, ρ, hU, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      cases he : ex.eval ρ <;> rw [he] at hq <;>
        [exact compQFit_congr_queriesIn hQ hA n ρ hU.1 hq;
         exact compQFit_congr_queriesIn hQ hA s (.cons _ ρ) hU.2 hq]
  | _, _, .caseSum ex l r, ρ, hU, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      cases he : ex.eval ρ <;> rw [he] at hq <;>
        [exact compQFit_congr_queriesIn hQ hA l (.cons _ ρ) hU.1 hq;
         exact compQFit_congr_queriesIn hQ hA r (.cons _ ρ) hU.2 hq]
  | _, _, .iter m ex body, ρ, hUb, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      have hSub : ∀ j ≤ m,
          gsupp I A₂ (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) j (ex.eval ρ)) ⊆
            gsupp I A₁ (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) j (ex.eval ρ)) := by
        intro j; induction j with
        | zero =>
            intro _ _ hy
            exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr
              (Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy)
        | succ j ih =>
            intro hjm; rw [iterM_succ']
            exact Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
              (ih (Nat.le_of_succ_le hjm)) fun a ha2 => (compQFit_congr_queriesIn hQ hA body (.cons a ρ) hUb
                (hq j (Nat.lt_of_succ_le hjm) a (ih (Nat.le_of_succ_le hjm) ha2))).2
      exact ⟨fun j hjm a ha2 => (compQFit_congr_queriesIn hQ hA body (.cons a ρ) hUb
        (hq j hjm a (hSub j hjm.le ha2))).1, hSub m le_rfl⟩
  | _, _, .findM K l p, ρ, hUp, hq | _, _, .anyM K l p, ρ, hUp, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      refine ⟨fun x hx => (compQFit_congr_queriesIn hQ hA p (.cons x ρ) hUp (hq x hx)).1, ?_⟩
      have hPure : ∀ {α : Type} {a : α}, gsupp I A₂ (pure a) ⊆ gsupp I A₁ (pure a) := fun hy =>
        (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff A₁).mpr
          (Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy)
      have hbody : ∀ x ∈ (l.eval ρ).take K, gsupp I A₂ (wireEval p (.cons x ρ)) ⊆ gsupp I A₁ (wireEval p (.cons x ρ)) :=
        fun x hx => (compQFit_congr_queriesIn hQ hA p (.cons x ρ) hUp (hq x hx)).2
      generalize (l.eval ρ).take K = xs at hbody
      induction xs with
      | nil => exact hPure
      | cons x xs ih =>
          refine Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
            (hbody x List.mem_cons_self) fun bv _ => ?_
          cases bv
          · exact ih fun y hy => hbody y (List.mem_cons_of_mem x hy)
          · exact hPure
  | _, _, .mapM K l fn, ρ, hUf, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      refine ⟨fun x hx => (compQFit_congr_queriesIn hQ hA fn (.cons x ρ) hUf (hq x hx)).1, ?_⟩
      have hPure : ∀ {α : Type} {a : α}, gsupp I A₂ (pure a) ⊆ gsupp I A₁ (pure a) := fun hy =>
        (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff A₁).mpr
          (Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy)
      have hbody : ∀ x ∈ (l.eval ρ).take K, gsupp I A₂ (wireEval fn (.cons x ρ)) ⊆ gsupp I A₁ (wireEval fn (.cons x ρ)) :=
        fun x hx => (compQFit_congr_queriesIn hQ hA fn (.cons x ρ) hUf (hq x hx)).2
      generalize (l.eval ρ).take K = xs at hbody
      induction xs with
      | nil => exact hPure
      | cons x xs ih =>
          exact Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
            (hbody x List.mem_cons_self) fun _ _ =>
              Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
                (ih fun y hy => hbody y (List.mem_cons_of_mem x hy)) fun _ _ => hPure
  | _, _, .consumeFirstM K l p mk, ρ, hUp, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      refine ⟨fun x hx => (compQFit_congr_queriesIn hQ hA p (.cons x ρ) hUp (hq x hx)).1, ?_⟩
      have hPure : ∀ {α : Type} {a : α}, gsupp I A₂ (pure a) ⊆ gsupp I A₁ (pure a) := fun hy =>
        (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff A₁).mpr
          (Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy)
      have hbody : ∀ x ∈ (l.eval ρ).take K, gsupp I A₂ (wireEval p (.cons x ρ)) ⊆ gsupp I A₁ (wireEval p (.cons x ρ)) :=
        fun x hx => (compQFit_congr_queriesIn hQ hA p (.cons x ρ) hUp (hq x hx)).2
      generalize (l.eval ρ).take K = xs at hbody
      induction xs with
      | nil => exact hPure
      | cons x xs ih =>
          refine Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
            (hbody x List.mem_cons_self) fun bv _ => ?_
          cases bv
          · exact Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
              (ih fun y hy => hbody y (List.mem_cons_of_mem x hy)) fun _ _ => hPure
          · exact hPure
  | _, _, .foldM K l z fn, ρ, hUf, hq => by
      dsimp only [compQFit, wireEval] at hq ⊢
      have hSub : ∀ j ≤ K,
          gsupp I A₂ (_root_.ReductionDsl.foldML
              (fun x acc => wireEval fn (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) ⊆
            gsupp I A₁ (_root_.ReductionDsl.foldML
              (fun x acc => wireEval fn (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) := by
        intro j; induction j with
        | zero =>
            intro _ _ hy; simp only [List.take_zero, _root_.ReductionDsl.foldML] at hy ⊢
            exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr
              (Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy)
        | succ j ih =>
            intro hjK; rw [List.take_add_one]
            rcases hget : (l.eval ρ)[j]? with _ | x
            · simp only [Option.toList, List.append_nil]; exact ih (Nat.le_of_succ_le hjK)
            · simp only [Option.toList]; rw [foldML_append_singleton]
              exact Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_bind_congr_sub A₂ A₁
                (ih (Nat.le_of_succ_le hjK)) fun acc hacc2 => (compQFit_congr_queriesIn hQ hA fn
                  (.cons x (.cons acc ρ)) hUf (hq j (Nat.lt_of_succ_le hjK) x hget acc
                    (ih (Nat.le_of_succ_le hjK) hacc2))).2
      exact ⟨fun j hjK x hget acc hacc2 => (compQFit_congr_queriesIn hQ hA fn (.cons x (.cons acc ρ))
        hUf (hq j hjK x hget acc (hSub j hjK.le hacc2))).1, hSub K le_rfl⟩

private theorem auCpaShortDom_iff_0 (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) :
    AuCpaShortDom g x ↔ AuCpaShortDom0 g x := by
  rcases g with t0 | t0 <;> cases t0 <;> exact Iff.rfl

private theorem auCpaShortAns_to_tightCapG {w : ℕ} (hw0 : 0 < w)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (y : (pqAuthPrimIface.cod g).denote)
    (_hCan : CanonAuthPTag tightWidths g) (hDom : AuCpaShortDom g x)
    (hSA : auCpaShortAns w hw0 g x y) :
    nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG g x y := by
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  have hSh : ShortAnsAt _root_.SignalPqxdh.primSpec pqPrimAnsBudget
      (pqAuthPrimAnsBridge.toQ g x) (pqAuthPrimAnsBridge.ansFwd g x y) := hSA.1
  rw [nativeAnsAG_reSamp_eq]
  exact auCpaTightCapG_of_shortAnsAt g x y hDom hSh

private theorem cpaTight_to_shortAns {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (auCpaJ w hw0) Γ t)
    (hU : QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) cm)
    (ρ : Env Γ)
    (hq : compQFit (I := auCpaJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG)
      AuCpaShortDom cm ρ) :
    compQFit (I := auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0 cm ρ ∧
    ∀ z ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0) (wireEval cm ρ),
      z ∈ gsupp (auCpaJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) auCpaTightCapG)
        (wireEval cm ρ) := by
  have h := compQFit_congr_queriesIn
    (fun g x _ hD => (auCpaShortDom_iff_0 g x).mp hD)
    (fun g x y hC hD hSA => auCpaShortAns_to_tightCapG hw0 g x y hC hD hSA)
    cm ρ hU hq
  exact ⟨h.1, fun z hz => h.2 hz⟩

private theorem reSampR2_canonAuthPrimR2_queriesIn {w : ℕ} (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R0 : _root_.ReductionDsl.TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd
      rIn aIn aOut ch rIn2 out) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths R0)
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) R.init ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) R.handlePre ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) R.resume ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) R.handlePost :=
  ⟨queriesIn_canonAuthPrimReSamp hw0 R0.init,
   queriesIn_canonAuthPrimReSamp hw0 R0.handlePre,
   queriesIn_canonAuthPrimReSamp hw0 R0.resume,
   queriesIn_canonAuthPrimReSamp hw0 R0.handlePost⟩

section CanonQueriesInOpaque
attribute [local irreducible] aeadCpa1KeyKindProgH

private theorem canonAuCpaR2_queriesIn (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) (canonAuCpaR2 S b w hw0).init ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) (canonAuCpaR2 S b w hw0).handlePre ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) (canonAuCpaR2 S b w hw0).resume ∧
    QueriesIn (I := auCpaJ w hw0) (CanonAuthPTag tightWidths) (canonAuCpaR2 S b w hw0).handlePost :=
  reSampR2_canonAuthPrimR2_queriesIn hw0 (aeadCpa1KeyKindProgH S b)

private theorem cpa_pre_compilePhase_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n tD tS : ℕ) (hw0 : 0 < w) :
    let nIO := authNIO n
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaR2 S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCpaNatRC2 S b hw64 n F
    compilePhase w E EC rc.pre R.handlePre =
      compilePhase w E EC
        (natPrePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
          tD tS authQLay (layW_authQ hw64) (authRSer w [true])
          (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3) R.handlePre := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  rfl

private theorem cpa_post_compilePhase_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n tD tS : ℕ) (hw0 : 0 < w) :
    let nIO := authNIO n
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaR2 S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCpaNatRC2 S b hw64 n F
    compilePhase w E EC rc.post R.handlePost =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePost) 0
          (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3)
        R.handlePost := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  rfl

end CanonQueriesInOpaque

/-! ### Proof-Irrelevant `{hw0 : 0 < w}` Bridges Over `(canonAuCpaR2 S b w hw0)` Types -/

@[expose] def AuCpaSt (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) : Type :=
  (canonAuCpaR2 S b w hw0).σ.denote

@[expose] def AuCpaPay (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) : Type :=
  (canonAuCpaR2 S b w hw0).π.denote

def CpaReach1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n q_cap k : ℕ)
    (s : AuCpaSt S b w hw0) : Prop :=
  AuCpaReach1 S b n q_cap k s

def CpaReach2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n q_cap k : ℕ)
    (s : AuCpaSt S b w hw0) : Prop :=
  AuCpaReach2 S b n q_cap k s

def CpaReachP (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n q_cap k : ℕ)
    (pv : AuCpaPay S b w hw0) (s : AuCpaSt S b w hw0) : Prop :=
  AuCpaReachP S b n q_cap k pv s

def CpaTight1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n k : ℕ)
    (s : AuCpaSt S b w hw0) : Prop :=
  CpaTightStInv S b n k s

def CpaTightP (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n k : ℕ)
    (pv : AuCpaPay S b w hw0) (s : AuCpaSt S b w hw0) : Prop :=
  CpaTightPauseInv S b n k pv s

theorem cpaReach1_toReach2 {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w}
    {n q_cap k : ℕ} {s : AuCpaSt S b w hw0}
    (hs : CpaReach1 S b w hw0 n q_cap k s) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20) :
    CpaReach2 S b w hw0 n q_cap k s :=
  AuCpaReach1.toReach2 hqn hq20 hs

private theorem cpa_init_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (hw0 : 0 < w) :
    ∃ XI, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).init XI ∧ XI (.cons () .nil) ≤ 1000000000 := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_init_compXB S b hw64

private theorem cpa_cd_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (hw0 : 0 < w) :
    ∃ XC, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).chDone XC ∧
      ∀ (s : AuCpaSt S b w hw0) (bb : Bool), XC (.cons s (.cons bb .nil)) ≤ 1000000000 := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_cd_compXB S b hw64

private theorem cpa_res_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (hw0 : 0 < w) :
    ∃ XR, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).resume XR ∧
      ∀ {n q_cap k : ℕ} (s : AuCpaSt S b w hw0) (pv : AuCpaPay S b w hw0) (y : Option Bytes),
        q_cap ≤ 2 ^ 20 → CpaReachP S b w hw0 n q_cap k pv s →
        XR (.cons s (.cons pv (.cons y .nil))) ≤ 55 * (authNIO n + 1) + 1700000000 := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_res_compXB S b hw64 hw192

private theorem cpa_fin_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (hw0 : 0 < w) :
    ∃ XF, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).finish XF ∧
      ∀ {n q_cap k : ℕ} (s : AuCpaSt S b w hw0) (bb : Bool) (y : Option Bytes),
        q_cap ≤ 2 ^ 20 → CpaReach2 S b w hw0 n q_cap k s →
        XF (.cons s (.cons bb (.cons y .nil))) ≤ (canonAuthHeadlineFuels S b n).cpaXF := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_fin_compXB S b hw64 hw192

private theorem cpa_pre_compXB (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (hw0 : 0 < w) :
    ∃ XP, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).handlePre XP ∧
      ∀ {q_cap k : ℕ} (s : AuCpaSt S b w hw0) (t : AuthQuery S),
        q_cap ≤ n → q_cap ≤ 2 ^ 20 → CpaReach1 S b w hw0 n q_cap k s →
        ((authGame S).encQ t).length ≤ q_cap →
        ((authGame S).kind t = 0 → 1 ≤ authKindCounts b 0 →
          XP (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (canonAuthSplitNums S b).cpa.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) ∧
        ((authGame S).kind t ≠ 0 →
          XP (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000)) := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_pre_compXB S b n hw64 hw192

private theorem cpa_post_compXB (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (hw0 : 0 < w) :
    ∃ XO, CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0).handlePost XO ∧
      ∀ {q_cap k : ℕ} (s : AuCpaSt S b w hw0) (t : AuthQuery S),
        q_cap ≤ n → q_cap ≤ 2 ^ 20 → CpaReach2 S b w hw0 n q_cap k s →
        ((authGame S).encQ t).length ≤ q_cap →
        ((authGame S).kind t = 0 → 1 ≤ authKindCounts b 0 →
          XO (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (canonAuthSplitNums S b).cpa.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) ∧
        ((authGame S).kind t ≠ 0 →
          XO (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000)) := by
  cases Subsingleton.elim (cpa_hw0 hw64) hw0
  exact canonAuCpa_post_compXB S b n hw64 hw192

theorem cpa_init_reach {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hw0 : 0 < w) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).init (.cons () .nil) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      CpaReach1 S b w hw0 n q_cap 1 v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_init_reach hSide hqn

private theorem cpa_cd_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (bb : Bool) (hs : CpaReach1 S b w hw0 n q_cap k s) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).chDone
      (.cons s (.cons bb .nil)) ∧
    ∀ c ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons bb .nil))),
      (BitCodec.encode c).length ≤ 200 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_cd_reach hSide hk s bb hs.1

theorem cpa_res_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w) (t : AuthQuery S)
    (s : AuCpaSt S b w hw0) (pv : AuCpaPay S b w hw0) (y : Option Bytes)
    (hp : CpaReachP S b w hw0 n q_cap k pv s)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).resume
      (.cons s (.cons pv (.cons y .nil))) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      NoDhSecretsAuth v.1 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ authNIO n + 137000000 ∧
        CpaReach2 S b w hw0 n q_cap (k + 1) v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_res_reach hSide hqn hq20 hk t s pv y hp hy

private theorem cpa_fin_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (bb : Bool) (y : Option Bytes)
    (hs : CpaReach2 S b w hw0 n q_cap k s)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).finish
      (.cons s (.cons bb (.cons y .nil))) := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_fin_reach hSide hk s bb y hs.1 hy

theorem cpa_pre_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hs : CpaReach1 S b w hw0 n q_cap k s)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ r (s' : AuCpaSt S b w hw0),
      .inl (r, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 137000000 ∧
        CpaReach1 S b w hw0 n q_cap (k + 1) s') ∧
    (∀ c (pv : AuCpaPay S b w hw0) (s' : AuCpaSt S b w hw0),
      .inr (c, pv, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      (BitCodec.encode c).length ≤ 12000000 ∧ cpaChOK n c ∧
        CpaReachP S b w hw0 n q_cap (k + 1) pv s') := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_pre_reach hSide hqn hq20 hk s t hs hlen

theorem cpa_post_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hs : CpaReach2 S b w hw0 n q_cap k s)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaR2 S b w hw0).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧ (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 137000000 ∧
        CpaReach2 S b w hw0 n q_cap (k + 1) v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_post_reach hSide hqn hq20 hk s t hs hlen

private theorem cpa_pre_ro_len {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hk1 : authQueryKind t = 1)
    (hs : CpaReach1 S b w hw0 n q_cap k s) (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    (∀ r (s' : AuCpaSt S b w hw0),
      .inl (r, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 3000) ∧
    (∀ c (pv : AuCpaPay S b w hw0) (s' : AuCpaSt S b w hw0),
      .inr (c, pv, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      False) := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_pre_ro_len hSide hqn hk s t hk1 hs hlen

private theorem cpa_post_ro_len {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hk1 : authQueryKind t = 1)
    (hs : CpaReach2 S b w hw0 n q_cap k s) (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  exact canonAuCpa_post_ro_len hSide hqn hk s t hk1 hs hlen

private theorem cpa_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hk0 : authQueryKind t = 0) :
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ 1575 * (canonAuthSplitNums S b).cpa.cOn ∧
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ 1575 * (canonAuthSplitNums S b).cpa.cOn :=
  canonAuCpa_costAtS_on_le S b w hw0 s t hk0

private theorem cpa_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hk1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ 35 * (canonAuthSplitNums S b).cpa.cOff ∧
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ 35 * (canonAuthSplitNums S b).cpa.cOff :=
  canonAuCpa_costAtS_off_le S b w hw0 s t hk1

set_option linter.constructorNameAsVariable false in
/-- Direct `auCpaShortAns` short-domain + tight-invariant bridges for `auCpaSimCores`
(generalizing `canonAuCpaR2.*` to an opaque local `cm` so `wireEval` never unfolds it). -/
private theorem cpa_shortInit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hw0 : 0 < w) :
    compQFit (I := auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (canonAuCpaR2 S b w hw0).init (.cons () .nil) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      CpaTight1 S b w hw0 n 1 v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  have hqIn := (canonAuCpaR2_queriesIn S b w (cpa_hw0 hSide.1)).1
  have ht := canonAuCpa_tightInit hSide hn20
  change compQFit _ _ (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).init (.cons () .nil) ∧
    ∀ v ∈ gsupp _ _ (wireEval (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).init (.cons () .nil)),
      CpaTight1 S b w (cpa_hw0 hSide.1) n 1 v.2 at ht
  generalize (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).init = cm at hqIn ht ⊢
  have htr := cpaTight_to_shortAns (cpa_hw0 hSide.1) cm hqIn (.cons () .nil) ht.1
  exact ⟨htr.1, fun v hv => ht.2 v (htr.2 v hv)⟩

set_option linter.constructorNameAsVariable false in
private theorem cpa_shortPre {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hT : CpaTight1 S b w hw0 n k s)
    (hlen : ((authGame S).encQ t).length ≤ n) :
    compQFit (I := auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
      match v with
      | .inl (_, s') => CpaTight1 S b w hw0 n (k + 1) s'
      | .inr (_, pv, s') => CpaTightP S b w hw0 n (k + 1) pv s' := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  have hqIn := (canonAuCpaR2_queriesIn S b w (cpa_hw0 hSide.1)).2.1
  have ht := canonAuCpa_tightPre hSide hn20 hk s t hT hlen
  change compQFit _ _ (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp _ _ (wireEval (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil))), _ at ht
  generalize (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePre = cm at hqIn ht ⊢
  have htr := cpaTight_to_shortAns (cpa_hw0 hSide.1) cm hqIn
    (.cons s (.cons ((authCodec S).qenc t) .nil)) ht.1
  refine ⟨htr.1, fun v hv => ?_⟩
  have htv := ht.2 v (htr.2 v hv)
  rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩ <;> exact htv

set_option linter.constructorNameAsVariable false in
private theorem cpa_shortRes {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (pv : AuCpaPay S b w hw0) (y : Option Bytes)
    (hTP : CpaTightP S b w hw0 n k pv s)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      CpaTight1 S b w hw0 n (k + 1) v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  have hqIn := (canonAuCpaR2_queriesIn S b w (cpa_hw0 hSide.1)).2.2.1
  have ht := canonAuCpa_tightRes hSide hn20 hk s pv y hTP hy
  change compQFit _ _ (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).resume
      (.cons s (.cons pv (.cons y .nil))) ∧
    ∀ v ∈ gsupp _ _ (wireEval (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).resume
      (.cons s (.cons pv (.cons y .nil)))),
      CpaTight1 S b w (cpa_hw0 hSide.1) n (k + 1) v.2 at ht
  generalize (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).resume = cm at hqIn ht ⊢
  have htr := cpaTight_to_shortAns (cpa_hw0 hSide.1) cm hqIn
    (.cons s (.cons pv (.cons y .nil))) ht.1
  exact fun v hv => ht.2 v (htr.2 v hv)

set_option linter.constructorNameAsVariable false in
private theorem cpa_shortPost {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hSide : AuCpaSide S b w n) (hn20 : n ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4) (hw0 : 0 < w)
    (s : AuCpaSt S b w hw0) (t : AuthQuery S) (hT : CpaTight1 S b w hw0 n k s)
    (hlen : ((authGame S).encQ t).length ≤ n) :
    compQFit (I := auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (canonAuCpaR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0)
        (wireEval (canonAuCpaR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
      CpaTight1 S b w hw0 n (k + 1) v.2 := by
  cases Subsingleton.elim (cpa_hw0 hSide.1) hw0
  have hqIn := (canonAuCpaR2_queriesIn S b w (cpa_hw0 hSide.1)).2.2.2
  have ht := canonAuCpa_tightPost hSide hn20 hk s t hT hlen
  change compQFit _ _ (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp _ _ (wireEval (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil))),
      CpaTight1 S b w (cpa_hw0 hSide.1) n (k + 1) v.2 at ht
  generalize (canonAuCpaR2 S b w (cpa_hw0 hSide.1)).handlePost = cm at hqIn ht ⊢
  have htr := cpaTight_to_shortAns (cpa_hw0 hSide.1) cm hqIn
    (.cons s (.cons ((authCodec S).qenc t) .nil)) ht.1
  exact ⟨htr.1, fun v hv => ht.2 v (htr.2 v hv)⟩

set_option linter.constructorNameAsVariable false in
private theorem rcpa_phases_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    let nIO := authNIO n
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCpaNatRC2 S b hw64 n F
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaR2 S b w hw0
    let pcInit := natInitPC hw0 (pqCanonFB w nIO) (pqCanonHB w nIO) (compReq E EC R.init) F.cpaXI
      (compLen E EC R.init) (70 * (nIO + 1) + 30000) 10000 unitLay (layW_unit w) (unitSer w []) 3
    let pcCD := natCdPC hw0 (pqCanonFB w nIO) (compReq E EC R.chDone) F.cpaXC
      (compLen E EC R.chDone) 30000 (30 * (nIO + 1) + 40000000) boolLay (layW_bool w)
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) 3
    let pcRes := natResPC hw0 (pqCanonFB w nIO) (compReq E EC R.resume) F.cpaXR
      (compLen E EC R.resume) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
      (optPbLay authMaxWireLen) (layW_optPb (w := w) (by omega) authMaxWireLen) (authRSer w []) 3
    let pcFin := natFin2PC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.cpaXF
      (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      (fin2PairLay (optPbLay authMaxWireLen))
      (layW_fin2Pair (layW_optPb (w := w) (by omega) authMaxWireLen)) (boolSer w []) 3
    (canonAuCpaTrans S b hw64 n).initP = compilePhase w E EC pcInit R.init ∧
    (canonAuCpaTrans S b hw64 n).tInit = phaseFuel 35 pcInit R.init ∧
    (canonAuCpaTrans S b hw64 n).chDoneP = compilePhase w E EC pcCD R.chDone ∧
    (canonAuCpaTrans S b hw64 n).tCD = phaseFuel 35 pcCD R.chDone ∧
    (canonAuCpaTrans S b hw64 n).resumeP = compilePhase w E EC pcRes R.resume ∧
    (canonAuCpaTrans S b hw64 n).tRes = phaseFuel 35 pcRes R.resume ∧
    (canonAuCpaTrans S b hw64 n).finishP = compilePhase w E EC pcFin R.finish ∧
    (canonAuCpaTrans S b hw64 n).tFin = phaseFuel 35 pcFin R.finish ∧
    (canonAuCpaTrans S b hw64 n).handlePreP = compilePhase w E EC rc.pre R.handlePre ∧
    (canonAuCpaTrans S b hw64 n).tPre = phaseFuel 35 rc.pre R.handlePre ∧
    (canonAuCpaTrans S b hw64 n).handlePostP = compilePhase w E EC rc.post R.handlePost ∧
    (canonAuCpaTrans S b hw64 n).tPost = phaseFuel 35 rc.post R.handlePost := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option linter.style.haveILetI false in
private theorem cpaG_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) :
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    PqCanonTouchedAt.RedGenOK2HT (I := auCpaJ w hw0) 35 w RAMMacros.none sEnc
      (auCpaAns w hw0) (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) (canonAuCpaR2 S b w hw0) := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact canonAuCpaG_redGenOK2HT S b hw64 hw192

theorem canonAuCpaR2_eq_reSamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    canonAuCpaR2 S b w hw0 =
      reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)) :=
  rfl

theorem auCpaAns_eq_nativeAnsAG (w : ℕ) (hw0 : 0 < w) :
    (nativeAnsAG (I := pqAuthPrimIface) pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) :
      AnsPred (auCpaJ w hw0)) = auCpaAns w hw0 :=
  rfl

set_option linter.constructorNameAsVariable false in
private theorem canonAuCpaTrans_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    canonAuCpaTrans S b hw n =
      arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaR2 S b w hw0)
        (canonAuCpaNatRC2 S b hw n (canonAuthHeadlineFuels S b n))
        (canonAuthHeadlineFuels S b n).cpaKsPre
        (canonAuthHeadlineFuels S b n).cpaKsPost := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  rfl

set_option linter.constructorNameAsVariable false in
theorem headline_cpa_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    (canonAuthHeadlineReds S b w n).cpa =
      arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaR2 S b w hw0)
        (canonAuCpaNatRC2 S b hw n (canonAuthHeadlineFuels S b n))
        (canonAuthHeadlineFuels S b n).cpaKsPre
        (canonAuthHeadlineFuels S b n).cpaKsPost := by
  rw [canonAuthHeadlineReds_of_ge64 S b hw n]
  exact canonAuCpaTrans_eq_arm2T S b hw n hw0

structure TransFieldsEq
    (pI₁ pI₂ pC₁ pC₂ pR₁ pR₂ pF₁ pF₂ pP₁ pP₂ pO₁ pO₂ : _root_.MainSecurity.RAMProgram numRegs)
    (tI₁ tI₂ tC₁ tC₂ tR₁ tR₂ tF₁ tF₂ tP₁ tP₂ tO₁ tO₂ : ℕ)
    (kP₁ kP₂ kO₁ kO₂ : List ℕ) : Prop where
  initP : pI₁ = pI₂
  tInit : tI₁ = tI₂
  chDoneP : pC₁ = pC₂
  tCD : tC₁ = tC₂
  resumeP : pR₁ = pR₂
  tRes : tR₁ = tR₂
  finishP : pF₁ = pF₂
  tFin : tF₁ = tF₂
  handlePreP : pP₁ = pP₂
  tPre : tP₁ = tP₂
  tPreK : kP₁ = kP₂
  handlePostP : pO₁ = pO₂
  tPost : tO₁ = tO₂
  tPostK : kO₁ = kO₂

set_option linter.constructorNameAsVariable false in
theorem canonAuCpaTrans_fields_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    let T₁ := canonAuCpaTrans S b hw n
    let T₂ := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaR2 S b w hw0)
      (canonAuCpaNatRC2 S b hw n (canonAuthHeadlineFuels S b n))
      (canonAuthHeadlineFuels S b n).cpaKsPre
      (canonAuthHeadlineFuels S b n).cpaKsPost
    TransFieldsEq
      T₁.initP T₂.initP T₁.chDoneP T₂.chDoneP T₁.resumeP T₂.resumeP T₁.finishP T₂.finishP
      T₁.handlePreP T₂.handlePreP T₁.handlePostP T₂.handlePostP
      T₁.tInit T₂.tInit T₁.tCD T₂.tCD T₁.tRes T₂.tRes T₁.tFin T₂.tFin T₁.tPre T₂.tPre
      T₁.tPost T₂.tPost T₁.tPreK T₂.tPreK T₁.tPostK T₂.tPostK := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §3. All 6 Native Phase Closers (`PhaseOKG` + `< canonSpace` Touched + Canonical Decode) -/

section OpaquePhaseClosers

attribute [local irreducible] canonAuCpaR2 aeadCpa1KeyKindProgH pqBaseSampFn
  pqAuthEMF pqECNatAuthPrimG canonAuCpaNatRC2

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **1/6 (`init`)**: `PhaseOKG ∧ (touched < canonSpace)` at `hp_init = auCpaHp1 S b w hw0 n 0 0`. -/
theorem auCpa_init_core {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n)
    (x : Unit) (hx : ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.initP Rcpa.tInit
      (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x)
      (canonAuCpaR2 S b w hw0).init (.cons x .nil) id
      (fun p r =>
        (cpaWire (authGame S)).cAIn.decodeOut p.1 = r.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaHp1 S b w hw0 n 0 0)
            (auCpaHm S b n) (canonAuCpaR2 S b w hw0).σ p.2 r.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.initP Rcpa.tInit
          (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x)) →
      ∀ a ∈ c_end.touched, a < Sp) := by
  cases x
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let pcInit := natInitPC hw0 (pqCanonFB w nIO) (pqCanonHB w nIO) (compReq E EC R.init) F.cpaXI
    (compLen E EC R.init) (70 * (nIO + 1) + 30000) 10000 unitLay (layW_unit w) (unitSer w []) 3
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).initP
      (canonAuCpaTrans S b hw64 n).tInit _ _ _ _ _ _ ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).initP (canonAuCpaTrans S b hw64 n).tInit _ _) → _)
  rw [hRcpa.1, hRcpa.2.1]
  have htS := (cpaTS_all_le_max n).1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).1
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XI, hXI, hXI_le⟩ := cpa_init_compXB S b hw64 hw0
  have hg := hGen.init hXI
  have htB : 35 * R.init.cost + XI (.cons () .nil) ≤ 35 * R.init.cost + 1000000000 :=
    Nat.add_le_add_left hXI_le _
  have hHm : auCpaHp1 S b w hw0 n 0 0 ≤ auCpaHm S b n :=
    Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (auCpaHp_le_hm (hw0 := hw0) hSide (Nat.zero_le _) (Nat.zero_le _)).1)
  have hΔ : pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * R.init.cost + 1000000000)) ≤
      auCpaHp1 S b w hw0 n 0 0 :=
    hp1_zero_le _ _ _ _
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hx
  have htD := unitLay_ndesSlopeTD_le hw192 hx
  have hRch := cpa_init_reach hSide hqn hw0
  exact natInit_phaseOKG_and_touched_at (I := auCpaJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (auCpaHp1 S b w hw0 n 0 0) (auCpaHm S b n) F.cpaXI
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 pcInit R.init)
    hB unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) R.init hg le_rfl
    (cpaWire (authGame S)).cAIn.decodeOut hW hL hΔ hHm
    ((cpaWire (authGame S)).cIn₁.encode ()) hin (unit_layEnc ()).symm (unit_layOK ()) trivial
    htD (unitSer_tS_le w) (fun a => by cases a; rfl) htB (phaseFuel_le_refl 35 pcInit R.init) hRch.1

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **2/6 (`chDone`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (cCh.decode = some)`. -/
theorem auCpa_cd_core {S : Setup} {b : QueryBudget} {w n q_cap k c0 c1 : ℕ}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (snap : RAMSnapshot numRegs) (s : AuCpaSt S b w (hw0Of64 hSide.1)) (bb : Bool)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaHp1 S b w (hw0Of64 hSide.1) n c0 c1) (auCpaHm S b n)
      (canonAuCpaR2 S b w (hw0Of64 hSide.1)).σ snap s)
    (hs : CpaReach1 S b w (hw0Of64 hSide.1) n q_cap k s) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.chDoneP Rcpa.tCD snap
      ((cpaWire (authGame S)).cAOut.encode bb)
      (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons bb .nil)) id
      (fun p c' =>
        (cpaWire (authGame S)).cCh.decodeOut p.1 = c' ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaHpCD S b w hw0 n c0 c1)
            (auCpaHm S b n) (canonAuCpaR2 S b w hw0).σ p.2 s) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.chDoneP Rcpa.tCD
            snap ((cpaWire (authGame S)).cAOut.encode bb)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧
          ∃ ch tail, (cpaWire (authGame S)).cCh.decode out = some (ch, tail)) := by
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let SC := pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []
  let pc := natCdPC hw0 (pqCanonFB w nIO) (compReq E EC R.chDone) F.cpaXC
    (compLen E EC R.chDone) 30000 (30 * (nIO + 1) + 40000000) boolLay (layW_bool w) SC 3
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).chDoneP
      (canonAuCpaTrans S b hw64 n).tCD _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).chDoneP (canonAuCpaTrans S b hw64 n).tCD _ _) → _)
  rw [hRcpa.2.2.1, hRcpa.2.2.2.1]
  have htS_max := (cpaTS_all_le_max n).2.2.2.1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).2.2.1
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XC, hXC, hXC_le⟩ := cpa_cd_compXB S b hw64 hw0
  have hg := hGen.chDone hXC
  have htB : 35 * R.chDone.cost + XC (.cons s (.cons bb .nil)) ≤
      35 * R.chDone.cost + 1000000000 :=
    Nat.add_le_add_left (hXC_le s bb) _
  have hHm : auCpaHpCD S b w hw0 n c0 c1 ≤ auCpaHm S b n :=
    Nat.le_of_add_right_le (auCpaHp_le_hm (hw0 := hw0) hSide hc0 hc1).1
  have hΔ : auCpaHp1 S b w hw0 n c0 c1 + (30000 + (35 * R.chDone.cost + 1000000000)) ≤
      auCpaHpCD S b w hw0 n c0 c1 := le_rfl
  have hbs_len := cpa_cAOut_len_le S n bb
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hbs_len
  have htD : ndesSlopeTD boolLay w ((cpaWire (authGame S)).cAOut.encode bb).length ≤ 30000 :=
    boolLay_ndesSlopeTD_le_30k hw192 bb
  obtain ⟨hFits, hGs⟩ := cpa_cd_reach hSide hk hw0 s bb hs
  let Pser : (Bytes × Bytes × Bytes) → Prop := fun c => (BitCodec.encode c).length ≤ 200
  have htSC : ∀ c, Pser c → 5 + SC.time c + 5 ≤ 30 * (nIO + 1) + 40000000 := by
    intro c hc
    have ht := pbTripleSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen c
    dsimp only [SC, Pser] at hc ⊢
    omega
  have hOut_dec : ∀ c, Pser c → (cpaWire (authGame S)).cCh.decodeOut (SC.bits c) = c := by
    intro c _
    rw [pbTripleSer_bits]
    exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c
  have hlB : (compileComp w E EC R.chDone pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.chDone := hg.toGenOKCF.1 _ _ _
  have hfuel := phaseFuel_le_refl 35 pc R.chDone
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.chDone)
    (natDesSerOK_cdVR_at (I := auCpaJ w hw0) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.chDone)
      (auCpaHp1 S b w hw0 n c0 c1) (auCpaHpCD S b w hw0 n c0 c1) (auCpaHm S b n) F.cpaXC
      (compLen E EC R.chDone) (35 * R.chDone.cost + 1000000000) 30000 (30 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl SC
      (compileComp w E EC R.chDone pc.offs pc.dst pc.pre.length) hlB
      (fun bs' c => bs' = SC.bits c) Pser
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.chDone (.cons s (.cons bb .nil))))
      hGs hW hL hΔ hHm htSC (fun _ _ => rfl) snap s hInv
      ((cpaWire (authGame S)).cAOut.encode bb) hin (bool_layEnc bb).symm (bool_layOK bb) trivial htD)
  have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap
    ((cpaWire (authGame S)).cAOut.encode bb) (.cons s (.cons bb .nil)) htB hfuel
    id (fun p c => p.1 = SC.bits c ∧
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHpCD S b w hw0 n c0 c1) (auCpaHm S b n) R.σ p.2 s)
    hdsBits hFits
  refine ⟨phaseOKG_mono_rel hPhaseBits (fun p c ⟨heq, hi⟩ =>
      ⟨by rw [heq, pbTripleSer_bits]; exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c,
        hi⟩),
    fun hsnap_tch out c_end ho => ⟨?_, ?_⟩⟩
  · exact (natCD_phaseOKG_and_touched_at (I := auCpaJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.chDone)
      (auCpaHp1 S b w hw0 n c0 c1) (auCpaHpCD S b w hw0 n c0 c1) (auCpaHm S b n) F.cpaXC
      (35 * R.chDone.cost + 1000000000) 30000 (30 * (nIO + 1) + 40000000)
      (phaseFuel 35 pc R.chDone)
      hB boolLay (layW_bool w) rfl SC (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
      R.chDone hg le_rfl (cpaWire (authGame S)).cCh.decodeOut Pser hGs hW hL hΔ hHm htSC hOut_dec
      snap hsnap_tch hInv ((cpaWire (authGame S)).cAOut.encode bb) hin
      (bool_layEnc bb).symm (bool_layOK bb) trivial htD htB hfuel hFits).2 ho
  · obtain ⟨out', c', hsome, -, -, ch, -, -, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
        snap ((cpaWire (authGame S)).cAOut.encode bb) R.chDone (.cons s (.cons bb .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have hout : out = SC.bits ch := hrel.1
    rw [hout, pbTripleSer_bits]
    refine ⟨ch, [], ?_⟩
    change BitCodec.decode (BitCodec.encode ch) = some (ch, [])
    simpa only [List.append_nil] using lawful_cpaCh ch []

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **3/6 (`resume`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`. -/
theorem auCpa_res_core {S : Setup} {b : QueryBudget} {w n q_cap k c0 c1 : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (t : AuthQuery S) (snap : RAMSnapshot numRegs)
    (pv : AuCpaPay S b w (hw0Of64 hSide.1)) (s : AuCpaSt S b w (hw0Of64 hSide.1)) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaHp1 S b w (hw0Of64 hSide.1) n c0 c1) (auCpaHm S b n)
      (.prod (canonAuCpaR2 S b w (hw0Of64 hSide.1)).π (canonAuCpaR2 S b w (hw0Of64 hSide.1)).σ)
      snap (pv, s))
    (hp : CpaReachP S b w (hw0Of64 hSide.1) n q_cap k pv s) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.resumeP Rcpa.tRes snap
      ((cpaWire (authGame S)).cIn₂.encode y)
      (canonAuCpaR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p z =>
        (authGame S).decR t p.1 = z.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaHp2 S b w hw0 n c0 c1)
            (auCpaHm S b n) (canonAuCpaR2 S b w hw0).σ p.2 z.2) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.resumeP Rcpa.tRes
            snap ((cpaWire (authGame S)).cIn₂.encode y)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let hLY := layW_optPb (w := w) (by omega) authMaxWireLen
  let pcRes := natResPC hw0 (pqCanonFB w nIO) (compReq E EC R.resume) F.cpaXR
    (compLen E EC R.resume) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
    (optPbLay authMaxWireLen) hLY (authRSer w []) 3
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).resumeP
      (canonAuCpaTrans S b hw64 n).tRes _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).resumeP (canonAuCpaTrans S b hw64 n).tRes _ _) → _)
  rw [hRcpa.2.2.2.2.1, hRcpa.2.2.2.2.2.1]
  have htS_max := (cpaTS_all_le_max n).2.2.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).2.2.2.1
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XR, hXR, hXR_le⟩ := cpa_res_compXB S b hw64 hw192 hw0
  have hg := hGen.resume hXR
  have htB : 35 * R.resume.cost + XR (.cons s (.cons pv (.cons y .nil))) ≤
      35 * R.resume.cost + (55 * (nIO + 1) + 1700000000) :=
    Nat.add_le_add_left (hXR_le s pv y hq20 hp) _
  have hHm : auCpaHp2 S b w hw0 n c0 c1 ≤ auCpaHm S b n :=
    Nat.le_of_add_right_le (auCpaHp_le_hm (hw0 := hw0) hSide hc0 hc1).2
  have hΔ : auCpaHp1 S b w hw0 n c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * R.resume.cost + (55 * (nIO + 1) + 1700000000))) ≤
      auCpaHp2 S b w hw0 n c0 c1 := le_rfl
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hy
  have hNIO := fits_authNIO_of_ramWidthOK hSide.2.2.2
  have hyFit := valFitsW_of_cpaYOK S hw0 hNIO hy
  have htD := optPbLay_ndesSlopeTD_le hw192 hy
  obtain ⟨hFits, hGs⟩ := cpa_res_reach hSide hqn hq20 hk hw0 t s pv y hp hy
  let Pser : (authCodec S).R.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ nIO + 137000000
  have hPG : ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Pser v.1 :=
    fun v hv => ⟨(hGs v hv).1, (hGs v hv).2.1⟩
  have htSR : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ 26 * (nIO + 1) + 3400000000 := by
    intro r ⟨hno, hrlen⟩
    have ht := authRSer_time_le w (π := []) (by decide) t hno
    omega
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hno, _⟩
    rw [authRSer_bits w [] t hno, authGame_decR_encode]
  have hfuel := phaseFuel_le_refl 35 pcRes R.resume
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaHm S b n + (26 * (nIO + 1) + 3400000000) ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkRes {B : ℕ} {R' : Type} (hB' : auCpaHm S b n + (26 * (nIO + 1) + 3400000000) ≤ B)
      (hsnap' : ∀ a ∈ snap.touched, a < B) (dec : (authCodec S).R.denote → R') (decR : List Bool → R')
      (hOut : ∀ r, Pser r → decR ((authRSer w []).bits r) = dec r) :=
    natRes_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.resume)
      (auCpaHp1 S b w hw0 n c0 c1) (auCpaHp2 S b w hw0 n c0 c1) (auCpaHm S b n) F.cpaXR
      (35 * R.resume.cost + (55 * (nIO + 1) + 1700000000))
      (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000) (phaseFuel 35 pcRes R.resume)
      hB' (optPbLay authMaxWireLen) hLY rfl (authRSer w []) (authRSer_t w []) R.resume hg le_rfl
      dec decR Pser hPG hW hL (by decide) hΔ hHm htSR hOut
      snap hsnap' hInv ((cpaWire (authGame S)).cIn₂.encode y) hin
      (optPb_layEnc authMaxWireLen y).symm (optPb_layOK authMaxWireLen y) hyFit htD htB hfuel hFits
  refine ⟨(mkRes hB_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => ⟨(mkRes hB hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho, ?_⟩⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((cpaWire (authGame S)).cIn₂.encode y) R.resume (.cons s (.cons pv (.cons y .nil)))
      (fun p => ((authRSer w []).bits p.1, p.2)) _
      (mkRes hB_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
      (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
  rw [hout_eq, authRSer_bits w [] t (hGs v hvg).1, authGame_decR_encode]

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **4/6 (`finish`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (cOut.decode = some)` at any
`hp_cur + auCpaDeltaFin ≤ auCpaHm` (covers both `done` after `chDone` and `postFin` after Stage 2). -/
theorem auCpa_fin_core {S : Setup} {b : QueryBudget} {w n q_cap k hp_cur : ℕ}
    (hSide : AuCpaSide S b w n) (hq20 : q_cap ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 4)
    (hΔ : hp_cur + auCpaDeltaFin S b w (hw0Of64 hSide.1) n ≤ auCpaHm S b n)
    (snap : RAMSnapshot numRegs) (s : AuCpaSt S b w (hw0Of64 hSide.1)) (bb : Bool) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp_cur (auCpaHm S b n)
      (canonAuCpaR2 S b w (hw0Of64 hSide.1)).σ snap s)
    (hs : CpaReach2 S b w (hw0Of64 hSide.1) n q_cap k s) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let bs := (cpaWire (authGame S)).cAOut.encode bb ++ (cpaWire (authGame S)).cIn₂.encode y
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.finishP Rcpa.tFin snap bs
      (canonAuCpaR2 S b w hw0).finish (.cons s (.cons bb (.cons y .nil))) id
      (fun p o => (cpaWire (authGame S)).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.finishP Rcpa.tFin
            snap bs) →
        (∀ a ∈ c_end.touched, a < Sp) ∧
          ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let bs := (cpaWire (authGame S)).cAOut.encode bb ++ (cpaWire (authGame S)).cIn₂.encode y
  let LBY := fin2PairLay (optPbLay authMaxWireLen)
  let hLBY := layW_fin2Pair (layW_optPb (w := w) (by omega) authMaxWireLen)
  let pc := natFin2PC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.cpaXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
    LBY hLBY (boolSer w []) 3
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).finishP
      (canonAuCpaTrans S b hw64 n).tFin _ bs _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).finishP (canonAuCpaTrans S b hw64 n).tFin _ bs) → _)
  rw [hRcpa.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.1]
  have htS_max := (cpaTS_all_le_max n).2.2.2.1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).2.2.2.2.2
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XF, hXF, hXF_le⟩ := cpa_fin_compXB S b hw64 hw192 hw0
  have hg := hGen.finish hXF
  have htB : 35 * R.finish.cost + XF (.cons s (.cons bb (.cons y .nil))) ≤
      35 * R.finish.cost + F.cpaXF :=
    Nat.add_le_add_left (hXF_le s bb y hq20 hs) _
  have hbs_len : bs.length ≤ nIO + 1 := by
    have hbb : ((cpaWire (authGame S)).cAOut.encode bb).length = 1 := by cases bb <;> rfl
    dsimp only [bs]
    rw [List.length_append, hbb]; omega
  have hin := inOK_pqCanonHB_of_len_add1 hw0 hSide.2.2.2 hbs_len
  have hNIO := fits_authNIO_of_ramWidthOK hSide.2.2.2
  have hbyFit : ValFitsW w sEnc (.prod .bool (.opt (PB authMaxWireLen))) (bb, y) :=
    ⟨trivial, valFitsW_of_cpaYOK S hw0 hNIO hy⟩
  have hbyEnc : bs = layEnc sEnc (fin2PairLay (optPbLay authMaxWireLen)) (bb, y) := by
    dsimp only [bs]
    rw [fin2Pair_layEnc, optPb_layEnc]
    rfl
  have hbyOK := fin2Pair_layOK (optPbLay authMaxWireLen) (b := bb) (optPb_layOK authMaxWireLen y)
  have htD := fin2PairLay_ndesSlopeTD_le hw192 hbs_len
  have hFits := cpa_fin_reach hSide hk hw0 s bb y hs hy
  have hlB : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hg.toGenOKCF.1 _ _ _
  have hfuel := phaseFuel_le_refl 35 pc R.finish
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.finish)
    (natDesSerOK_fin2VR_at (I := auCpaJ w hw0) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      hp_cur (auCpaHm S b n) F.cpaXF (compLen E EC R.finish)
      (35 * R.finish.cost + F.cpaXF) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      LBY hLBY rfl (boolSer w [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlB
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval R.finish (.cons s (.cons bb (.cons y .nil)))))
      (fun _ _ => trivial) hW hL (by decide) hΔ
      (fun o _ => boolSer_tS_le w nIO o) (fun _ _ => rfl) snap s hInv
      bs hin hbyEnc hbyOK hbyFit htD)
  have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap bs
    (.cons s (.cons bb (.cons y .nil))) htB hfuel
    id (fun p o => p.1 = (boolSer w []).bits o) hdsBits hFits
  refine ⟨phaseOKG_mono_rel hPhaseBits (fun p o heq => by rw [heq]; cases o <;> rfl),
    fun hsnap_tch out c_end ho => ⟨?_, ?_⟩⟩
  · exact (natFin2_phaseOKG_and_touched_at (I := auCpaJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      hp_cur (auCpaHm S b n) F.cpaXF (35 * R.finish.cost + F.cpaXF)
      (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      (phaseFuel 35 pc R.finish)
      hB LBY hLBY rfl (boolSer w []) (boolSer_t w []) R.finish hg le_rfl
      (cpaWire (authGame S)).cOut.decodeOut (fun _ => True) (fun _ _ => trivial)
      hW hL (by decide) hΔ (fun o _ => boolSer_tS_le w nIO o) (fun o _ => by cases o <;> rfl)
      snap hsnap_tch hInv bs hin hbyEnc hbyOK hbyFit htD htB hfuel hFits).2 ho
  · obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
        snap bs R.finish (.cons s (.cons bb (.cons y .nil))) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **5/6 (`handlePre`)**: per-kind `PhaseOKG (PreRel)` + `(touched < canonSpace) ∧ AuCpaPreOut`. -/
theorem auCpa_pre_core {S : Setup} {b : QueryBudget} {w n q_cap k c0 c1 : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4)
    (snap : RAMSnapshot numRegs) (s : AuCpaSt S b w (hw0Of64 hSide.1)) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hc0_next : (if (authGame S).kind t = 0 then c0 + 1 else c0) ≤ authKindCounts b 0)
    (hc1_next : (if (authGame S).kind t = 0 then c1 else c1 + 1) ≤ authKindCounts b 1)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaHp1 S b w (hw0Of64 hSide.1) n c0 c1) (auCpaHm S b n)
      (canonAuCpaR2 S b w (hw0Of64 hSide.1)).σ snap s)
    (hs : CpaReach1 S b w (hw0Of64 hSide.1) n q_cap k s) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
    let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
    let hp' := auCpaHp1 S b w hw0 n c0' c1'
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.handlePreP
      (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) snap ((authGame S).encQ t)
      (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (PreRel (canonAuCpaR2 S b w hw0) t (authGame S) (cpaWire (authGame S)).cCh
        (NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaHm S b n) (canonAuCpaR2 S b w hw0).σ)
        (fun sn pv s' => NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaHm S b n)
          (.prod (canonAuCpaR2 S b w hw0).π (canonAuCpaR2 S b w hw0).σ) sn (pv, s'))) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) snap ((authGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ AuCpaPreOut S t out) := by
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuCpaNatRC2 S b hw64 n F
  let sp := (canonAuthSplitNums S b).cpa
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
  let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
  let hp_cur := auCpaHp1 S b w hw0 n c0 c1
  let hp_next := auCpaHp1 S b w hw0 n c0' c1'
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 3300000000 else 150000
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * sp.cOff + 30 * (n + 1) + 400000000)
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).handlePreP
      (stepFuel w (canonAuCpaTrans S b hw64 n).tPre F.cpaKsPre (authGame S) t) _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).handlePreP
          (stepFuel w (canonAuCpaTrans S b hw64 n).tPre F.cpaKsPre (authGame S) t) _ _) → _)
  rw [hRcpa.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.1]
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    have hts := cpaTS_all_le_max n
    dsimp only [tS]; split_ifs <;> [exact hts.2.2.1; exact hts.2.1]
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).2.1
  have hHm : hp_next ≤ auCpaHm S b n :=
    Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (auCpaHp_le_hm (hw0 := hw0) hSide hc0_next hc1_next).2)
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hqn
  have hlen_nIO : ((authGame S).encQ t).length ≤ nIO := le_trans hlen_n (authNIO_ge_n n)
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hlen_nIO
  have hqFit := authQ_valFitsW_of_fits hSide.2.2.1 hw64 t hin.1
  have htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD :=
    le_trans (authQ_ndesSlopeTD_le (w := w) t hlen_n) (by dsimp only [tD]; omega)
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XP, hXP, hXP_le⟩ := cpa_pre_compXB S b n hw64 hw192 hw0
  have hg := hGen.handlePreAt hXP
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handlePre ρ)
  have hXB := hXP_le s t hqn hq20 hs hlen
  have htB_ok : 35 * costAtS R.handlePre ρ + XP ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at hc0_next ⊢
      have hm1 : 1 ≤ m0 := by dsimp only [m0]; omega
      have hk0 : authQueryKind t = 0 := (authGame_kind_cases S t).1.mp h0
      exact auCpa_tB_on_arith hCostUnif (cpa_costAtS_on_le S b w hw0 s t hk0).1
        (hXB.1 h0 hm1)
    · simp only [h0, ↓reduceIte]
      have hk1 : authQueryKind t = 1 := ((authGame_kind_cases S t).2.mp h0).2
      exact auCpa_tB_off_arith hCostUnif (cpa_costAtS_off_le S b w hw0 s t hk1).1
        (hXB.2 h0)
  have hΔ : hp_cur + (tD + tB + 2) ≤ hp_next := by
    dsimp only [hp_cur, hp_next, c0', c1', auCpaHp1]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      refine hp1_add_c0 ?_
      dsimp only [tD, tB]
      simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) ?_
      dsimp only [auCpaDelta0, pqCanonDelta, m0, sp]
      omega
    · simp only [h0, ↓reduceIte]
      refine hp1_add_c1 ?_
      dsimp only [tD, tB]
      simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) ?_
      dsimp only [auCpaDelta1, pqCanonDelta, sp]
      omega
  let rSer := authRSer w [true]
  let chSer := pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]
  have hfuel_ok := auCpa_pre_stepFuel_ge S b hw64 (hw0 := hw0) n t
  have hCodeEq : compilePhase w E EC rc.pre R.handlePre =
      compilePhase w E EC
        (natPrePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
          tD tS authQLay (layW_authQ hw64) rSer chSer 3) R.handlePre :=
    cpa_pre_compilePhase_eq S b hw64 n tD tS hw0
  obtain ⟨hFits, hGsL, hGsR⟩ := cpa_pre_reach hSide hqn hq20 hk hw0 s t hs hlen
  let Pser : (Ty.sum (authCodec S).R
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))).denote → Prop :=
    fun u => match u with
      | .inl r => NoDhSecretsAuth r ∧
          (BitCodec.encode ((authCodec S).rdec t r)).length ≤
            if (authGame S).kind t = 0 then 137000000 else 3000
      | .inr c => (authGame S).kind t = 0 ∧ (BitCodec.encode c).length ≤ 12000000
  have hPGL : ∀ r s', .inl (r, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.handlePre ρ) → Pser (.inl r) := by
    intro r s' hv
    obtain ⟨hno, h137, -⟩ := hGsL r s' hv
    refine ⟨hno, ?_⟩
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact h137
    · simp only [h0, ↓reduceIte]
      have hk1 := ((authGame_kind_cases S t).2.mp h0).2
      exact (cpa_pre_ro_len hSide hqn hk hw0 s t hk1 hs hlen).1 r s' hv
  have hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.handlePre ρ) → Pser (.inr c) := by
    intro c pv s' hv
    by_cases h0 : (authGame S).kind t = 0
    · exact ⟨h0, (hGsR c pv s' hv).1⟩
    · have hk1 := ((authGame_kind_cases S t).2.mp h0).2
      exact False.elim ((cpa_pre_ro_len hSide hqn hk hw0 s t hk1 hs hlen).2 c pv s' hv)
  have htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS := by
    intro r ⟨hno, hrlen⟩
    have ht := authRSer_time_le w (π := [true]) (by decide) t hno
    dsimp only [rSer, tS]
    by_cases h0 : (authGame S).kind t = 0 <;> simp only [h0, ↓reduceIte] at hrlen ⊢ <;> omega
  have htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS := by
    intro c ⟨h0, hclen⟩
    have ht := cpaChSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen c
    dsimp only [chSer, tS]
    simp only [h0, ↓reduceIte]; omega
  have hOutL : ∀ r, Pser (.inl r) → (authGame S).decR t (rSer.bits r) = (authCodec S).rdec t r := by
    intro r ⟨hno, _⟩
    rw [authRSer_bits w [true] t hno, authGame_decR_encode]
  have hOutR : ∀ c, Pser (.inr c) → (cpaWire (authGame S)).cCh.decodeOut (chSer.bits c) = c := by
    intro c _
    rw [pbTripleSer_bits]
    exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c
  let pc := natPrePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
    tD tS authQLay (layW_authQ hw64) rSer chSer 3
  have hlB : (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.handlePre := hg.toGenOKCF.1 _ _ _
  have hdsRaw := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.handlePre)
    (natDesSerOK_preV_at (I := auCpaJ w hw0) (π := R.π) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePre)
      hp_cur hp_next hp_next (auCpaHm S b n) 0 (compLen E EC R.handlePre) tB tD tS
      authQLay (layW_authQ hw64) authQLay_noList rSer chSer
      (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length) hlB
      (fun r => rSer.bits r) id (cpaStrictDecCh S) Pser
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.handlePre ρ))
      hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR
      (fun _ _ => rfl) (fun c _ => by rw [pbTripleSer_bits]; exact cpaStrictDecCh_encode S c)
      snap s hInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD)
  have hPhaseRaw := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap ((authGame S).encQ t) ρ htB_ok
    hfuel_ok id _ hdsRaw hFits
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaHm S b n + tS ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkPre {B : ℕ} (hB' : auCpaHm S b n + tS ≤ B) (hsnap' : ∀ a ∈ snap.touched, a < B) :=
    natPre_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      R (authGame S) (cpaWire (authGame S)).cCh (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePre)
      hp_cur hp_next hp_next (auCpaHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.pre R.handlePre) F.cpaKsPre (authGame S) t)
      hB' authQLay (layW_authQ hw64) authQLay_noList
      rSer (authRSer_t w [true]) chSer (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
      hg le_rfl Pser hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR hOutL hOutR
      snap hsnap' hInv hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD htB_ok hfuel_ok hFits
  refine ⟨by rw [hCodeEq]; exact (mkPre hB_any hsnap_any).1, fun hsnap_tch out c_end ho => ?_⟩
  rw [hCodeEq] at ho
  refine ⟨(mkPre hB hsnap_tch).2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((authGame S).encQ t) R.handlePre ρ id _ hPhaseRaw (compQFit_true _ _ _)
      (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, hout, hresp, -⟩ := hrel
    have hout' : out = false :: resp := hout
    rw [hout']; dsimp only [AuCpaPreOut]
    have hno := (hGsL r s' hvg).1
    have hbits : rSer.bits r = BitCodec.encode ((authCodec S).rdec t r) :=
      authRSer_bits w [true] t hno
    have hr_eq : resp = BitCodec.encode ((authCodec S).rdec t r) := by
      dsimp only [id] at hresp; exact hresp.trans hbits
    rw [hr_eq, authGame_decR_encode]
  · obtain ⟨chBits, hout, hch, -⟩ := hrel
    have hout' : out = true :: chBits := hout
    rw [hout']; dsimp only [AuCpaPreOut]
    exact cpaCh_decode_some_of_strictDec S hch (hGsR c pv s' hvg).1

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **6/6 (`handlePost`)**: per-kind `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`. -/
theorem auCpa_post_core {S : Setup} {b : QueryBudget} {w n q_cap k c0 c1 : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4)
    (snap : RAMSnapshot numRegs) (s : AuCpaSt S b w (hw0Of64 hSide.1)) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hc0_next : (if (authGame S).kind t = 0 then c0 + 1 else c0) ≤ authKindCounts b 0)
    (hc1_next : (if (authGame S).kind t = 0 then c1 else c1 + 1) ≤ authKindCounts b 1)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaHp2 S b w (hw0Of64 hSide.1) n c0 c1) (auCpaHm S b n)
      (canonAuCpaR2 S b w (hw0Of64 hSide.1)).σ snap s)
    (hs : CpaReach2 S b w (hw0Of64 hSide.1) n q_cap k s) :
    let hw64 := hSide.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := canonAuCpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
    let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
    let hp' := auCpaHp2 S b w hw0 n c0' c1'
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.handlePostP
      (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) snap ((authGame S).encQ t)
      (canonAuCpaR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p z =>
        (authGame S).decR t p.1 = z.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaHm S b n)
            (canonAuCpaR2 S b w hw0).σ p.2 z.2) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) snap ((authGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 := hSide.1
  have hw192 := hSide.2.1
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuCpaNatRC2 S b hw64 n F
  let sp := (canonAuthSplitNums S b).cpa
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
  let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
  let hp_cur := auCpaHp2 S b w hw0 n c0 c1
  let hp_next := auCpaHp2 S b w hw0 n c0' c1'
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 3300000000 else 150000
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * sp.cOff + 30 * (n + 1) + 400000000)
  have hRcpa := rcpa_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (canonAuCpaTrans S b hw64 n).handlePostP
      (stepFuel w (canonAuCpaTrans S b hw64 n).tPost F.cpaKsPost (authGame S) t) _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (canonAuCpaTrans S b hw64 n).handlePostP
          (stepFuel w (canonAuCpaTrans S b hw64 n).tPost F.cpaKsPost (authGame S) t) _ _) → _)
  rw [hRcpa.2.2.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.2.2]
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    have hts := cpaTS_all_le_max n
    dsimp only [tS]; split_ifs <;> [exact hts.2.2.1; exact hts.2.1]
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := pqCanonLayoutOK (w := w) (nIO := nIO) (compReq_cpa_le_2M S b hw64 hw0).2.2.2.2.1
  have hHm : hp_next ≤ auCpaHm S b n :=
    Nat.le_of_add_right_le (auCpaHp_le_hm (hw0 := hw0) hSide hc0_next hc1_next).2
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hqn
  have hlen_nIO : ((authGame S).encQ t).length ≤ nIO := le_trans hlen_n (authNIO_ge_n n)
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hlen_nIO
  have hqFit := authQ_valFitsW_of_fits hSide.2.2.1 hw64 t hin.1
  have htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD :=
    le_trans (authQ_ndesSlopeTD_le (w := w) t hlen_n) (by dsimp only [tD]; omega)
  have hGen := cpaG_redGenOK2HT S b hw64 hw192 hw0
  obtain ⟨XO, hXO, hXO_le⟩ := cpa_post_compXB S b n hw64 hw192 hw0
  have hg := hGen.handlePostAt hXO
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handlePost ρ)
  have hXB := hXO_le s t hqn hq20 hs hlen
  have htB_ok : 35 * costAtS R.handlePost ρ + XO ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at hc0_next ⊢
      have hm1 : 1 ≤ m0 := by dsimp only [m0]; omega
      have hk0 : authQueryKind t = 0 := (authGame_kind_cases S t).1.mp h0
      exact auCpa_tB_on_arith hCostUnif (cpa_costAtS_on_le S b w hw0 s t hk0).2
        (hXB.1 h0 hm1)
    · simp only [h0, ↓reduceIte]
      have hk1 : authQueryKind t = 1 := ((authGame_kind_cases S t).2.mp h0).2
      exact auCpa_tB_off_arith hCostUnif (cpa_costAtS_off_le S b w hw0 s t hk1).2
        (hXB.2 h0)
  have hΔ : hp_cur + (tD + tB) ≤ hp_next := by
    dsimp only [hp_cur, hp_next, c0', c1', auCpaHp2, auCpaHp1]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      refine hp2_add_c0 ?_
      dsimp only [tD, tB]
      simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
      dsimp only [auCpaDelta0, pqCanonDelta, m0, sp]
      omega
    · simp only [h0, ↓reduceIte]
      refine hp2_add_c1 ?_
      dsimp only [tD, tB]
      simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
      dsimp only [auCpaDelta1, pqCanonDelta, sp]
      omega
  have hfuel_ok := auCpa_post_stepFuel_ge S b hw64 (hw0 := hw0) n t
  have hCodeEq : compilePhase w E EC rc.post R.handlePost =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePost) 0 (compLen E EC R.handlePost)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handlePost :=
    cpa_post_compilePhase_eq S b hw64 n tD tS hw0
  obtain ⟨hFits, hGs⟩ := cpa_post_reach hSide hqn hq20 hk hw0 s t hs hlen
  let Pser : (authCodec S).R.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then 137000000 else 3000
  have hPG : ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.handlePost ρ), Pser v.1 := by
    intro v hv
    obtain ⟨hno, h137, -⟩ := hGs v hv
    refine ⟨hno, ?_⟩
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact h137
    · simp only [h0, ↓reduceIte]
      have hk1 := ((authGame_kind_cases S t).2.mp h0).2
      exact cpa_post_ro_len hSide hqn hk hw0 s t hk1 hs hlen v hv
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hno, hrlen⟩
    have ht := authRSer_time_le w (π := []) (by decide) t hno
    dsimp only [tS]
    by_cases h0 : (authGame S).kind t = 0 <;> simp only [h0, ↓reduceIte] at hrlen ⊢ <;> omega
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hno, _⟩
    rw [authRSer_bits w [] t hno, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaHm S b n + tS ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkPost {B : ℕ} {R' : Type} (hB' : auCpaHm S b n + tS ≤ B)
      (hsnap' : ∀ a ∈ snap.touched, a < B) (dec : (authCodec S).R.denote → R') (decR : List Bool → R')
      (hOut : ∀ r, Pser r → decR ((authRSer w []).bits r) = dec r) :=
    natPost_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePost)
      hp_cur hp_next (auCpaHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.post R.handlePost) F.cpaKsPost (authGame S) t)
      hB' authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handlePost hg le_rfl dec decR Pser hPG hW hL hΔ hHm htS_ok hOut
      snap hsnap' hInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD htB_ok hfuel_ok hFits
  refine ⟨by rw [hCodeEq]; exact (mkPost hB_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => ?_⟩
  rw [hCodeEq] at ho
  refine ⟨(mkPost hB hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((authGame S).encQ t) R.handlePost ρ (fun p => ((authRSer w []).bits p.1, p.2)) _
      (mkPost hB_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
      (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
  rw [hout_eq, authRSer_bits w [] t (hGs v hvg).1, authGame_decR_encode]

/-! ## §4. `(k, rem)` Coupling, Parametric `auCpa_kernel_of_side`, `auCpa_kernel`, & `auCpaSimCores` -/

@[expose] def c0Of (b : QueryBudget) (rem : Fin 2 → ℕ) : ℕ := authKindCounts b 0 - rem 0
@[expose] def c1Of (b : QueryBudget) (rem : Fin 2 → ℕ) : ℕ := authKindCounts b 1 - rem 1

theorem c01_update_eq {S : Setup} (b : QueryBudget) (rem : Fin 2 → ℕ)
    (hrem : ∀ j : Fin 2, rem j ≤ authKindCounts b j) {t : AuthQuery S} {kk : Fin 2}
    (hkind : (authGame S).kind t = kk.val) (hpos : 0 < rem kk) :
    let rem' := Function.update rem kk (rem kk - 1)
    c0Of b rem' = (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ∧
    c1Of b rem' = (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ∧
    (∀ j : Fin 2, rem' j ≤ authKindCounts b j) := by
  intro rem'
  have h0 := hrem 0
  have h1 := hrem 1
  have hkk : kk = 0 ∨ kk = 1 := by omega
  rcases hkk with rfl | rfl
  · simp only [Fin.val_zero] at hkind
    simp only [hkind, ↓reduceIte, c0Of, c1Of, rem']
    have hu0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self 0 _ rem
    have hu1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 :=
      Function.update_of_ne (by decide) _ rem
    rw [hu0, hu1]
    refine ⟨by omega, rfl, fun j => ?_⟩
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> [rw [hu0]; rw [hu1]] <;> omega
  · simp only [Fin.val_one] at hkind
    have hne : (authGame S).kind t ≠ 0 := by omega
    simp only [hne, ↓reduceIte, c0Of, c1Of, rem']
    have hu0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 :=
      Function.update_of_ne (by decide) _ rem
    have hu1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self 1 _ rem
    rw [hu0, hu1]
    refine ⟨rfl, by omega, fun j => ?_⟩
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> [rw [hu0]; rw [hu1]] <;> omega

set_option linter.style.haveILetI false in
private theorem phaseOKG_of_auCpaAns {w : ℕ} (hw0 : 0 < w)
    {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (auCpaJ w hw0) Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc (auCpaAns w hw0) p fuel snap bs cm ρ m Rel) :
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc
      (nativeAnsAG (I := pqAuthPrimIface) pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      p fuel snap bs cm ρ m Rel := by
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  rwa [auCpaAns_eq_nativeAnsAG w hw0]

set_option linter.style.haveILetI false in
theorem phaseOKG_congr_pt {w : ℕ} (hw0 : 0 < w)
    {p₁ p₂ : _root_.MainSecurity.RAMProgram numRegs} {f₁ f₂ : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (auCpaJ w hw0) Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hp : p₁ = p₂) (hf : f₁ = f₂)
    (h : letI := (auCpaWS w hw0).domCodec
      letI := (auCpaWS w hw0).pairCodec
      PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc (auCpaAns w hw0) p₁ f₁ snap bs cm ρ m Rel) :
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc
      (nativeAnsAG (I := pqAuthPrimIface) pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      p₂ f₂ snap bs cm ρ m Rel := by
  subst hp; subst hf
  exact phaseOKG_of_auCpaAns hw0 h

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **Unconditional `AuCpaSimCores_of_19` (`#9` `AuthCpaCH S` core bundle)** across every
`hs : UnboundedAuthSide S b w n`. -/
noncomputable def auCpaSimCores (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuCpaSimCores_of_19 S b hs.1.1 n := by
  have hw64 := hs.1.1
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  have hSide : AuCpaSide S b w n := ⟨hs.1.1, hs.1.2, hs.2.2.2.1, hs.2.2.2.2⟩
  let hw0 := hw0Of64 hw64
  letI : BitCodec (wireSpec (auCpaJ w hw0)).Domain := (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote) :=
    (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw0)).Domain, (wireSpec (auCpaJ w hw0)).Range q) :=
    (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote),
    (wireSpec (auCpaJ w hw0)).Range q) := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let Hm := auCpaHm S b n
  let R := canonAuCpaR2 S b w hw0
  let Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ rem snap s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
        snap s
  let Reach₁ : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun k rem s =>
      k ≤ b.q_total ∧ (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        CpaReach1 S b w hw0 n n (b.q_total - k + 1) s ∧
        CpaTight1 S b w hw0 n (b.q_total - k + 1) s
  let InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ snap s =>
      ∃ c0 c1, c0 ≤ authKindCounts b 0 ∧ c1 ≤ authKindCounts b 1 ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHpCD S b w hw0 n c0 c1) Hm R.σ snap s
  let ReachD : Bool → R.σ.denote → Prop :=
    fun _ s => ∃ ks ≤ 2 * b.q_total + 4, CpaReach2 S b w hw0 n n ks s
  let InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop :=
    fun rem _ snap pv s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm
        (.prod R.π R.σ) snap (pv, s)
  let ReachP : (Fin 2 → ℕ) → AuthQuery S → R.π.denote → R.σ.denote → Prop :=
    fun rem t pv s =>
      ((authGame S).encQ t).length ≤ n ∧ (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        ∃ kp ≤ b.q_total + 1,
          CpaReachP S b w hw0 n n kp pv s ∧ CpaTightP S b w hw0 n kp pv s
  let Inv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun y _ rem snap s =>
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ nIO ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaHp2 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
          snap s
  let Reach₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun _ k rem s =>
      k ≤ b.q_total ∧ (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
        ∃ ks ≤ b.q_total + 2 + (b.q_total - k),
          CpaReach2 S b w hw0 n n ks s ∧ CpaTight1 S b w hw0 n ks s
  have hSubA : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw0)) α) (z : α),
      z ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0) oa →
        z ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) oa :=
    fun oa z hz => gsupp_mono_ans (fun _ _ _ h => h.2) oa hz
  let P : AuCpaPhaseFacts_of_19 S b hw64 n :=
    { Inv₁ := Inv₁
      Reach₁ := Reach₁
      InvD := InvD
      ReachD := ReachD
      InvP := InvP
      ReachP := ReachP
      Inv₂ := Inv₂
      Reach₂ := Reach₂
      init := fun x hx => by
        have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
        have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
        dsimp only [Inv₁]; rw [h0, h1]
        exact phaseOKG_rel_mono (fun _ _ h => h.2) (auCpa_init_core hSide le_rfl x hx).1
      reachInit := fun x _ v hv => by
        cases x
        have ht := cpa_shortInit hSide hn20 hw0
        have hvA := hSubA _ v hv
        have hRch := cpa_init_reach hSide le_rfl hw0
        refine ⟨le_rfl, fun _ => le_rfl, ?_, ?_⟩
        · rw [Nat.sub_self, Nat.zero_add]
          exact hRch.2 v hvA
        · rw [Nat.sub_self, Nat.zero_add]
          exact ht.2 v hv
      cd := fun k rem snap s hI ⟨hk_le, _, hR, _⟩ bb _ =>
        phaseOKG_rel_mono
          (fun _ _ ⟨hd, hi⟩ => ⟨hd, c0Of b rem, c1Of b rem, Nat.sub_le _ _, Nat.sub_le _ _, hi⟩)
          (auCpa_cd_core hSide (by omega : b.q_total - k + 1 ≤ 2 * b.q_total + 4)
            (Nat.sub_le _ _) (Nat.sub_le _ _) snap s bb hI hR).1
      reachCD := fun k _ s _ _ ⟨hk_le, _, hR, _⟩ _ _ =>
        ⟨b.q_total - k + 1, by omega, cpaReach1_toReach2 hR le_rfl hn20⟩
      done := fun bb snap s ⟨c0, c1, hc0, hc1, hI⟩ ⟨ks, hks, hR⟩ x₂ hx₂ =>
        phaseOKG_rel_mono (fun _ _ _ => trivial)
          (auCpa_fin_core hSide hn20 hks
            (auCpaHp_le_hm (hw0 := hw0) hSide hc0 hc1).1 snap s bb x₂ hx₂ hI hR).1
      pre := fun k rem snap s t kk hk hr hlen hI ⟨hk_le, hrem, hR, _⟩ => by
        have hupd := c01_update_eq b rem hrem hk hr
        have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
            authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
        have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
            authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
        have hP := (auCpa_pre_core hSide le_rfl hn20
          (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4)
          snap s t hlen hc0_next hc1_next hI hR).1
        exact phaseOKG_rel_mono
          (preRel_mono R t (authGame S) (cpaWire (authGame S)).cCh
            (fun _ _ hi => by dsimp only [Inv₁]; rw [hupd.1, hupd.2.1]; exact hi)
            (fun _ _ _ hi => by dsimp only [InvP]; rw [hupd.1, hupd.2.1]; exact hi)) hP
      reachPre := fun k rem s t kk hk hr hlen ⟨hk_le, hrem, hR, hT⟩ v hv => by
        have hupd := c01_update_eq b rem hrem hk hr
        have ht := (cpa_shortPre hSide hn20
          (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4) hw0 s t hT hlen).2 v hv
        have hvA := hSubA _ v hv
        have hGs := cpa_pre_reach hSide le_rfl hn20
          (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4) hw0 s t hR hlen
        rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
        · have heq : b.q_total - (k + 1) + 1 + 1 = b.q_total - k + 1 := by omega
          have h1 := (hGs.2.1 r s' hvA).2.2
          have h2 : CpaTight1 S b w hw0 n (b.q_total - (k + 1) + 1 + 1) s' := ht
          rw [heq] at h1 h2
          exact ⟨by omega, hupd.2.2, h1, h2⟩
        · exact ⟨(hGs.2.2 c pv s' hvA).2.1, hlen, hupd.2.2, b.q_total - (k + 1) + 1 + 1, by omega,
            (hGs.2.2 c pv s' hvA).2.2, ht⟩
      res := fun rem t snap pv s hI ⟨_, _, kp, hkp, hR, _⟩ x₂ hx₂ => by
        have hRes := (auCpa_res_core hSide le_rfl hn20 (by omega : kp ≤ 2 * b.q_total + 4)
          (Nat.sub_le _ _) (Nat.sub_le _ _) t snap pv s x₂ hx₂ hI hR).1
        exact phaseOKG_rel_mono (fun _ _ h => ⟨h.1, hx₂, h.2⟩) (phaseOKG_map_id hRes)
      reachRes := fun rem t pv s ⟨_, hrem, kp, hkp, hR, hTP⟩ x₂ hx₂ v hv => by
        have ht := cpa_shortRes hSide hn20 (by omega : kp ≤ 2 * b.q_total + 4)
          hw0 s pv x₂ hTP hx₂ v hv
        have hvA := hSubA _ v hv
        have hGs := cpa_res_reach hSide le_rfl hn20 (by omega : kp ≤ 2 * b.q_total + 4)
          hw0 t s pv x₂ hR hx₂
        exact ⟨le_rfl, hrem, kp + 1, by omega, (hGs.2 v hvA).2.2, ht⟩
      postFin := fun x₂ _ rem snap s ⟨hx₂, hI⟩ ⟨_, _, ks, hks, hR, _⟩ bb _ =>
        phaseOKG_rel_mono (fun _ _ _ => trivial)
          (auCpa_fin_core hSide hn20 (by omega : ks ≤ 2 * b.q_total + 4)
            (auCpaHp_le_hm (hw0 := hw0) hSide (Nat.sub_le _ _) (Nat.sub_le _ _)).2
            snap s bb x₂ hx₂ hI hR).1
      post := fun x₂ k rem snap s t kk hk hr hlen ⟨hx₂, hI⟩ ⟨hk_le, hrem, ks, hks, hR, _⟩ => by
        have hupd := c01_update_eq b rem hrem hk hr
        have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
            authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
        have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
            authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
        have hPost := (auCpa_post_core hSide le_rfl hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          snap s t hlen hc0_next hc1_next hI hR).1
        exact phaseOKG_rel_mono
          (fun _ _ h => ⟨h.1, hx₂, by rw [hupd.1, hupd.2.1]; exact h.2⟩)
          (phaseOKG_map_id hPost)
      reachPost := fun _ k rem s t kk hk hr hlen ⟨hk_le, hrem, ks, hks, hR, hT⟩ v hv => by
        have hupd := c01_update_eq b rem hrem hk hr
        have ht := (cpa_shortPost hSide hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          hw0 s t hT hlen).2 v hv
        have hvA := hSubA _ v hv
        have hGs := cpa_post_reach hSide le_rfl hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          hw0 s t hR hlen
        exact ⟨by omega, hupd.2.2, ks + 1, by omega, (hGs.2 v hvA).2.2, ht⟩ }
  exact
    { phases := P
      tchInit := fun x hx _ _ ho => (auCpa_init_core hSide le_rfl x hx).2 ho
      tchCD := fun k rem snap s hI ⟨hk_le, _, hR, _⟩ hT bb _ _ _ ho =>
        (auCpa_cd_core hSide (by omega : b.q_total - k + 1 ≤ 2 * b.q_total + 4)
          (Nat.sub_le _ _) (Nat.sub_le _ _) snap s bb hI hR).2 hT ho
      tchDone := fun bb snap s ⟨c0, c1, hc0, hc1, hI⟩ ⟨ks, hks, hR⟩ hT _ x₂ hx₂ _ _ ho =>
        (auCpa_fin_core hSide hn20 hks (auCpaHp_le_hm (hw0 := hw0) hSide hc0 hc1).1 snap s bb x₂
          hx₂ hI hR).2 hT ho
      tchPre := fun k rem snap s t kk hk hr hlen hI ⟨hk_le, hrem, hR, _⟩ hT _ _ ho => by
        have hupd := c01_update_eq b rem hrem hk hr
        have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
            authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
        have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
            authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
        exact (auCpa_pre_core hSide le_rfl hn20
          (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4)
          snap s t hlen hc0_next hc1_next hI hR).2 hT ho
      tchRes := fun rem t snap pv s hI ⟨_, _, kp, hkp, hR, _⟩ hT x₂ hx₂ _ _ ho =>
        (auCpa_res_core hSide le_rfl hn20 (by omega : kp ≤ 2 * b.q_total + 4)
          (Nat.sub_le _ _) (Nat.sub_le _ _) t snap pv s x₂ hx₂ hI hR).2 hT ho
      tchPostFin := fun x₂ _ rem snap s ⟨hx₂, hI⟩ ⟨_, _, ks, hks, hR, _⟩ hT bb _ _ _ ho =>
        (auCpa_fin_core hSide hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          (auCpaHp_le_hm (hw0 := hw0) hSide (Nat.sub_le _ _) (Nat.sub_le _ _)).2 snap s bb x₂ hx₂
          hI hR).2 hT ho
      tchPost := fun x₂ k rem snap s t kk hk hr hlen ⟨_, hI⟩ ⟨hk_le, hrem, ks, hks, hR, _⟩ hT
          _ _ ho => by
        have hupd := c01_update_eq b rem hrem hk hr
        have hc0_next : (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ≤
            authKindCounts b 0 := by rw [← hupd.1]; exact Nat.sub_le _ _
        have hc1_next : (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ≤
            authKindCounts b 1 := by rw [← hupd.2.1]; exact Nat.sub_le _ _
        exact (auCpa_post_core hSide le_rfl hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          snap s t hlen hc0_next hc1_next hI hR).2 hT ho
      qPre := fun k _ _ s t _ _ hlen _ ⟨hk_le, _, _, hT⟩ =>
        (cpa_shortPre hSide hn20 (by omega : b.q_total - (k + 1) + 1 ≤ 2 * b.q_total + 4)
          hw0 s t hT hlen).1
      qPost := fun _ k _ _ s t _ _ hlen _ ⟨hk_le, _, ks, hks, _, hT⟩ =>
        (cpa_shortPost hSide hn20 (by omega : ks ≤ 2 * b.q_total + 4)
          hw0 s t hT hlen).1 }

end OpaquePhaseClosers

/-! ## §5. Concrete Regime A/B Witness Adversary & Budget (`pqCanonWitnessBudgetA_cpa`, `pqCanonWitnessCpaAdv1`) -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore
